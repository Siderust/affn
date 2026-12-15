//! Geodesic polygons with optional holes.

use alloc::vec::Vec;

use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Transcendental};

use crate::cartesian::Position;
use crate::{ReferenceCenter, ReferenceFrame};

use super::classify::{InteriorSelection, PointClassification};
use super::error::GeodesicRegionError;
use super::kernel::{
    angular_tolerance, classify_arc_relation, left_interiors_overlap, point_in_left_region,
    right_interior_witness,
};
use super::ring::{classify_against_ring, GeodesicRing};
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
/// - Hole edges may touch the outer boundary or each other but must not cross
///   or overlap with positive length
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
                return Err(GeodesicRegionError::IncompatibleSphere);
            }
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

    /// Classifies a unit direction without allocating surface positions.
    pub(super) fn classify_direction(&self, point: [S; 3]) -> PointClassification {
        match self.outer.classify_direction(point) {
            PointClassification::Exterior => PointClassification::Exterior,
            PointClassification::Boundary => PointClassification::Boundary,
            PointClassification::Interior => {
                for hole in &self.holes {
                    match hole.classify_direction(point) {
                        PointClassification::Interior => return PointClassification::Exterior,
                        PointClassification::Boundary => return PointClassification::Boundary,
                        PointClassification::Exterior => {}
                    }
                }
                PointClassification::Interior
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
    for (index, hole) in holes.iter().enumerate() {
        if !hole_contained_in_outer(outer, hole) {
            return Err(GeodesicRegionError::HoleOutsideRegion { hole: index });
        }
    }

    for i in 0..holes.len() {
        for j in (i + 1)..holes.len() {
            if left_interiors_overlap(
                holes[i].samples(),
                holes[i].left_witness(),
                holes[j].samples(),
                holes[j].left_witness(),
            ) {
                return Err(GeodesicRegionError::IntersectingHoles {
                    hole_a: i,
                    hole_b: j,
                });
            }
        }
    }
    Ok(())
}

/// True when the hole's selected (Oriented/left) interior lies in the closed
/// outer selected region.
///
/// Checks:
/// 1. Every hole vertex is in the closed outer region.
/// 2. The hole left-hand witness is in the open outer selected region.
/// 3. A witness of the outer's *unselected* open region is not in the hole
///    interior — catching large complementary holes whose local witness still
///    sits inside the outer region (e.g. a reversed polar cap in a hemisphere).
/// 4. The hole's geometric solid angle does not exceed the outer's.
/// 5. Boundaries do not cross transversely (shared segments allowed).
fn hole_contained_in_outer<C, F, U, S>(
    outer: &GeodesicRing<C, F, U, S>,
    hole: &GeodesicRing<C, F, U, S>,
) -> bool
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Transcendental,
{
    let tol = angular_tolerance::<S>();
    let outer_samples = outer.samples();
    let hole_samples = hole.samples();

    if hole.geometric_solid_angle() > outer.geometric_solid_angle() + tol {
        return false;
    }

    for &p in hole_samples {
        match classify_against_ring(
            p,
            outer_samples,
            outer.left_witness(),
            outer.interior_selection(),
        ) {
            PointClassification::Exterior => return false,
            PointClassification::Interior | PointClassification::Boundary => {}
        }
    }

    match classify_against_ring(
        hole.left_witness(),
        outer_samples,
        outer.left_witness(),
        outer.interior_selection(),
    ) {
        PointClassification::Interior => {}
        PointClassification::Boundary | PointClassification::Exterior => return false,
    }

    // Outer unselected open region must be disjoint from the hole interior.
    let outer_unselected_in_hole = match outer.interior_selection() {
        InteriorSelection::Oriented => {
            // Unselected = right-hand side of the outer ring.
            right_interior_witness(outer_samples).is_some_and(|right| {
                distance_to_ring_safe(right, hole_samples, tol)
                    && point_in_left_region(right, hole_samples, hole.left_witness())
            })
        }
        InteriorSelection::Complement => {
            // Unselected = left-hand side of the outer ring.
            distance_to_ring_safe(outer.left_witness(), hole_samples, tol)
                && point_in_left_region(outer.left_witness(), hole_samples, hole.left_witness())
        }
    };
    if outer_unselected_in_hole {
        return false;
    }

    let n = outer_samples.len();
    let m = hole_samples.len();
    for i in 0..n {
        for j in 0..m {
            if matches!(
                classify_arc_relation(
                    outer_samples[i],
                    outer_samples[(i + 1) % n],
                    hole_samples[j],
                    hole_samples[(j + 1) % m],
                    tol,
                ),
                super::kernel::ArcRelation::ProperCrossing
            ) {
                return false;
            }
        }
    }
    true
}

#[inline]
fn distance_to_ring_safe<S: Transcendental>(p: [S; 3], ring: &[[S; 3]], tol: S) -> bool {
    super::kernel::distance_to_ring(p, ring) > tol
}
