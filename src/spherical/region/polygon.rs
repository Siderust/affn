//! Geodesic polygons with optional holes.

use alloc::vec::Vec;

use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Transcendental};

use crate::cartesian::Position;
use crate::numerical::negate;
use crate::{ReferenceCenter, ReferenceFrame};

use super::classify::{InteriorSelection, PointClassification, RegionRelation};
use super::error::GeodesicRegionError;
use super::kernel::{
    angular_tolerance, boundaries_meet, distance_to_ring, regions_overlap, RingSide,
};
use super::ring::{surface_direction, GeodesicRing};
use super::{boundary_length, require_same_sphere, GeodesicMultiPolygon, SphericalCap};
use crate::spherical::Sphere;

/// A geodesic polygon: one outer ring and zero or more holes.
///
/// The outer ring uses [`InteriorSelection`] to choose which complementary
/// spherical region is filled. Each hole is itself a validated
/// [`GeodesicRing`] whose [`InteriorSelection::Oriented`] left-hand interior is
/// removed from that filled region. Hole boundaries belong to the polygon
/// boundary.
///
/// # Topology
///
/// - The entire selected hole interior lies in the closed outer region
///   (boundary contact allowed; nested holes that cover most of the sphere are
///   rejected when that selected hole is not contained)
/// - Hole interiors are pairwise disjoint (boundary contact allowed)
/// - Hole boundaries may share points or segments subject to the interior constraints
///
/// # Complexity
///
/// Construction and region relations split boundary arcs at contacts and
/// intersections and check adjacent cells. Point and cap queries scan the
/// polygon edges.
#[derive(Debug, Clone)]
pub struct GeodesicPolygon<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real = f64> {
    outer: GeodesicRing<C, F, U, S>,
    holes: Vec<GeodesicRing<C, F, U, S>>,
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real> GeodesicPolygon<C, F, U, S> {
    /// Returns the outer ring.
    #[inline]
    pub fn outer(&self) -> &GeodesicRing<C, F, U, S> {
        &self.outer
    }

    /// Returns the hole rings.
    #[inline]
    pub fn holes(&self) -> &[GeodesicRing<C, F, U, S>] {
        &self.holes
    }

    /// Returns the shared reference sphere.
    #[inline]
    pub fn sphere(&self) -> &Sphere<C, F, U, S> {
        self.outer.sphere()
    }
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Transcendental>
    GeodesicPolygon<C, F, U, S>
{
    /// Builds a polygon from a validated outer ring and hole rings.
    ///
    /// Each hole must be constructed with [`InteriorSelection::Oriented`]. The
    /// hole's left-hand interior is the cavity removed from the outer region.
    pub fn try_new(
        outer: GeodesicRing<C, F, U, S>,
        holes: impl IntoIterator<Item = GeodesicRing<C, F, U, S>>,
    ) -> Result<Self, GeodesicRegionError> {
        let holes: Vec<_> = holes.into_iter().collect();
        for (index, hole) in holes.iter().enumerate() {
            require_same_sphere(outer.sphere(), hole.sphere())?;
            if hole.interior_selection() != InteriorSelection::Oriented {
                return Err(GeodesicRegionError::InvalidHoleInteriorSelection { hole: index });
            }
        }
        validate_holes(&outer, &holes)?;
        Ok(Self { outer, holes })
    }

    /// Convenience constructor from an outer vertex loop and hole loops.
    pub fn try_from_vertices(
        sphere: &Sphere<C, F, U, S>,
        outer_vertices: impl IntoIterator<Item = Position<C, F, U, S>>,
        interior: InteriorSelection,
        holes: impl IntoIterator<Item = Vec<Position<C, F, U, S>>>,
    ) -> Result<Self, GeodesicRegionError> {
        let outer = GeodesicRing::try_new(sphere, outer_vertices, interior)?;
        let mut hole_rings = Vec::new();
        for hole in holes {
            hole_rings.push(GeodesicRing::try_new(
                sphere,
                hole,
                InteriorSelection::Oriented,
            )?);
        }
        Self::try_new(outer, hole_rings)
    }

    /// Signed solid angle of the polygonal region (outer minus holes).
    ///
    /// This is an oriented measure. Geometric (non-negative) area uses
    /// [`Self::geometric_solid_angle`] or [`Self::surface_area`].
    pub fn signed_solid_angle(&self) -> S {
        let mut area = self.outer.signed_solid_angle();
        for hole in &self.holes {
            let hole_area = hole.geometric_solid_angle();
            if area >= S::ZERO {
                area -= hole_area;
            } else {
                area += hole_area;
            }
        }
        area
    }

    /// Non-negative solid angle of the polygonal region, in steradians.
    #[inline]
    pub fn geometric_solid_angle(&self) -> S {
        self.signed_solid_angle().abs()
    }

    /// Surface area `R² Ω_geom` of the polygonal region.
    pub fn surface_area(&self) -> Quantity<<U as qtty::unit::UnitMul<U>>::Output, S>
    where
        U: qtty::unit::UnitMul<U>,
        S: qtty::convert::ScalarUnitConvert,
    {
        let radius = self.sphere().radius();
        radius * radius * self.geometric_solid_angle()
    }

    /// Classifies a surface point relative to this polygon.
    ///
    /// Returns an error for an invalid surface point or an unresolved query.
    pub fn classify(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<PointClassification, GeodesicRegionError> {
        self.classify_direction(surface_direction(self.sphere(), point)?.as_array())
    }

    /// Shortest geodesic distance to the outer or hole boundaries, in unit `U`.
    ///
    /// Distances within the angular boundary allowance are zero. Returns an
    /// error for an invalid surface point or an unrepresentable length.
    pub fn distance_to_boundary(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<Quantity<U, S>, GeodesicRegionError> {
        let direction = surface_direction(self.sphere(), point)?.as_array();
        boundary_length(self.sphere(), self.boundary_angle(direction))
    }

    /// Geodesic distance to the boundary in unit `U`, negative in the interior,
    /// positive in the exterior (including open holes), and zero on the boundary.
    ///
    /// Returns an error for an invalid surface point, an unrepresentable
    /// length, or an unresolved query.
    pub fn signed_distance(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<Quantity<U, S>, GeodesicRegionError> {
        let direction = surface_direction(self.sphere(), point)?.as_array();
        let angle = self.boundary_angle(direction);
        let signed = if angle > angular_tolerance::<S>() && self.contains_open(direction)? {
            negate(angle)
        } else {
            angle
        };
        boundary_length(self.sphere(), signed)
    }

    /// Returns the closed intersection relation to another polygon.
    ///
    /// Includes containment and contact with outer or hole boundaries.
    /// Requires identical sphere radii and runtime center parameters.
    /// Unresolved topology returns a numerical error.
    pub fn relation_to_polygon(&self, other: &Self) -> Result<RegionRelation, GeodesicRegionError> {
        require_same_sphere(self.sphere(), other.sphere())?;
        let first = self.sides();
        let second = other.sides();
        if regions_overlap(&first, &second)? {
            return Ok(RegionRelation::Overlapping);
        }
        if boundaries_meet(&first, &second) {
            return Ok(RegionRelation::Touching);
        }
        // A polygon can retain its boundary when a coincident hole removes
        // its entire interior. Check enclosed boundaries as well as contacts.
        for (region, rings) in [(self, &second), (other, &first)] {
            for ring in rings {
                if region.classify_direction(ring.vertices[0])? != PointClassification::Exterior {
                    return Ok(RegionRelation::Touching);
                }
            }
        }
        Ok(RegionRelation::Disjoint)
    }

    /// Returns the closed intersection relation to a multipolygon.
    ///
    /// Uses the same sphere and numerical contract as [`Self::relation_to_polygon`].
    pub fn relation_to_multipolygon(
        &self,
        other: &GeodesicMultiPolygon<C, F, U, S>,
    ) -> Result<RegionRelation, GeodesicRegionError> {
        other.relation_to_polygon(self)
    }

    /// Tests whether a closed spherical cap intersects this polygon.
    ///
    /// Tangency within the angular boundary allowance counts as intersection.
    /// Requires the same sphere radius and runtime center parameters.
    /// Unresolved point classification returns a numerical error.
    pub fn intersects_cap(
        &self,
        cap: &SphericalCap<C, F, U, S>,
    ) -> Result<bool, GeodesicRegionError> {
        require_same_sphere(self.sphere(), cap.sphere())?;
        let center = cap.center_direction();
        let reach = cap.angular_radius().value() + angular_tolerance::<S>();
        Ok(self.boundary_angle(center) <= reach || self.contains_open(center)?)
    }

    pub(super) fn classify_direction(
        &self,
        direction: [S; 3],
    ) -> Result<PointClassification, GeodesicRegionError> {
        if self.boundary_angle(direction) <= angular_tolerance::<S>() {
            Ok(PointClassification::Boundary)
        } else if self.contains_open(direction)? {
            Ok(PointClassification::Interior)
        } else {
            Ok(PointClassification::Exterior)
        }
    }

    fn contains_open(&self, direction: [S; 3]) -> Result<bool, GeodesicRegionError> {
        for side in self.ring_sides() {
            if !side.contains_direction(direction)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn boundary_angle(&self, direction: [S; 3]) -> S {
        self.ring_sides()
            .fold(S::from_f64(core::f64::consts::PI), |best, side| {
                best.min(distance_to_ring(direction, side.vertices))
            })
    }

    pub(super) fn sides(&self) -> Vec<RingSide<'_, S>> {
        self.ring_sides().collect()
    }

    fn ring_sides(&self) -> impl Iterator<Item = RingSide<'_, S>> + '_ {
        core::iter::once(self.outer.side(true))
            .chain(self.holes.iter().map(|hole| hole.side(false)))
    }
}
fn validate_holes<C, F, U, S>(
    outer: &GeodesicRing<C, F, U, S>,
    holes: &[GeodesicRing<C, F, U, S>],
) -> Result<(), GeodesicRegionError>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Transcendental,
{
    for (index, hole) in holes.iter().enumerate() {
        if regions_overlap(&[outer.side(false)], &[hole.side(true)])? {
            return Err(GeodesicRegionError::HoleOutsideRegion { hole: index });
        }
    }
    for i in 0..holes.len() {
        for j in (i + 1)..holes.len() {
            if regions_overlap(&[holes[i].side(true)], &[holes[j].side(true)])? {
                return Err(GeodesicRegionError::IntersectingHoles {
                    hole_a: i,
                    hole_b: j,
                });
            }
        }
    }
    Ok(())
}
