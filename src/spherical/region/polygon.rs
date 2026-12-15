//! Geodesic polygons with optional holes.

use alloc::vec::Vec;

use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Transcendental};

use crate::cartesian::Position;
use crate::{ReferenceCenter, ReferenceFrame};

use super::classify::{InteriorSelection, PointClassification};
use super::error::GeodesicRegionError;
use super::kernel::{
    angular_tolerance, arc_relation, distance_to_ring, left_interiors_overlap,
    point_in_left_region, ArcRelation,
};
use super::ring::GeodesicRing;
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
/// - Every hole lies in the closed outer region (boundary contact allowed)
/// - Hole interiors are pairwise disjoint (boundary contact allowed)
/// - Hole edges may touch the outer boundary or each other but must not cross
///
/// # Complexity
///
/// Construction validates hole containment and pairwise overlap in
/// `O((n + Σ m_i)²)` edge comparisons. Classification is linear in the total
/// number of vertices.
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
            if hole.sphere().radius() != outer.sphere().radius()
                || hole.sphere().center_params() != outer.sphere().center_params()
            {
                return Err(GeodesicRegionError::InvalidSurfaceVertex);
            }
            if hole.interior_selection() != InteriorSelection::Oriented {
                return Err(GeodesicRegionError::HoleOutsideRegion { hole: index });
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
    pub fn signed_solid_angle(&self) -> S {
        let mut area = self.outer.signed_solid_angle();
        for hole in &self.holes {
            // Remove the hole's Oriented left-hand solid angle with matching sign
            // relative to the selected outer region measure.
            let hole_area = hole.signed_solid_angle().abs();
            if area >= S::ZERO {
                area -= hole_area;
            } else {
                area += hole_area;
            }
        }
        area
    }

    /// Surface area `R² |Ω|` of the polygonal region.
    pub fn surface_area(&self) -> Quantity<<U as qtty::unit::UnitMul<U>>::Output, S>
    where
        U: qtty::unit::UnitMul<U>,
        S: qtty::convert::ScalarUnitConvert,
    {
        let radius = self.sphere().radius();
        radius * radius * self.signed_solid_angle().abs()
    }

    /// Classifies a surface point relative to this polygon.
    pub fn classify(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<PointClassification, GeodesicRegionError> {
        match self.outer.classify(point)? {
            PointClassification::Exterior => Ok(PointClassification::Exterior),
            PointClassification::Boundary => Ok(PointClassification::Boundary),
            PointClassification::Interior => {
                for hole in &self.holes {
                    match hole.classify(point)? {
                        PointClassification::Interior => {
                            return Ok(PointClassification::Exterior);
                        }
                        PointClassification::Boundary => {
                            return Ok(PointClassification::Boundary);
                        }
                        PointClassification::Exterior => {}
                    }
                }
                Ok(PointClassification::Interior)
            }
        }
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
    let outer_pts = outer.direction_arrays();
    let outer_left = match outer.interior_selection() {
        InteriorSelection::Oriented => true,
        InteriorSelection::Complement => false,
    };

    for (index, hole) in holes.iter().enumerate() {
        let hole_pts = hole.direction_arrays();
        if !ring_in_selected_region(&outer_pts, &hole_pts, outer_left, outer.left_is_positive()) {
            return Err(GeodesicRegionError::HoleOutsideRegion { hole: index });
        }
    }

    for i in 0..holes.len() {
        for j in (i + 1)..holes.len() {
            if left_interiors_overlap(&holes[i].direction_arrays(), &holes[j].direction_arrays()) {
                return Err(GeodesicRegionError::IntersectingHoles {
                    hole_a: i,
                    hole_b: j,
                });
            }
        }
    }
    Ok(())
}

fn ring_in_selected_region<S: Transcendental>(
    outer: &[[S; 3]],
    inner: &[[S; 3]],
    want_left: bool,
    outer_left_is_positive: bool,
) -> bool {
    let tol = angular_tolerance::<S>();
    for &p in inner {
        if distance_to_ring(p, outer) <= tol {
            continue;
        }
        let in_left = point_in_left_region(p, outer, outer_left_is_positive);
        if in_left != want_left {
            return false;
        }
    }
    let n = outer.len();
    let m = inner.len();
    for i in 0..n {
        let a = outer[i];
        let b = outer[(i + 1) % n];
        for j in 0..m {
            let c = inner[j];
            let d = inner[(j + 1) % m];
            if arc_relation(a, b, c, d, tol, true) == ArcRelation::Improper {
                return false;
            }
        }
    }
    true
}
