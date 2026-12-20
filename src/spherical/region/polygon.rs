//! Geodesic polygons with optional holes.

use alloc::vec::Vec;

use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Transcendental};

use crate::cartesian::Position;
use crate::{ReferenceCenter, ReferenceFrame};

use super::classify::{InteriorSelection, PointClassification};
use super::error::GeodesicRegionError;
use super::kernel::{regions_overlap, RingSide};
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
/// - The entire selected hole interior lies in the closed outer region
///   (boundary contact allowed; nested holes that cover most of the sphere are
///   rejected when that selected hole is not contained)
/// - Hole interiors are pairwise disjoint (boundary contact allowed)
/// - Hole boundaries may share points or segments subject to the interior constraints
///
/// # Complexity
///
/// Construction splits boundary arcs at contacts and intersections and checks
/// adjacent cells. Worst-case construction time is cubic in the total number
/// of edges. Classification is linear in the total number of vertices.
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

    pub(super) fn sides(&self) -> Vec<RingSide<'_, S>> {
        core::iter::once(self.outer.side(true))
            .chain(self.holes.iter().map(|hole| hole.side(false)))
            .collect()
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
