//! Geodesic multipolygons with disjoint components.

use alloc::vec::Vec;

use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Transcendental};

use crate::cartesian::Position;
use crate::{ReferenceCenter, ReferenceFrame};

use super::classify::PointClassification;
use super::error::GeodesicRegionError;
use super::kernel::{angular_tolerance, arc_relation, ArcRelation};
use super::polygon::GeodesicPolygon;
use super::ring::GeodesicRing;

/// A multipolygon: one or more disjoint geodesic polygon components.
///
/// Component interiors must be pairwise disjoint. Boundary contact between
/// components is permitted. Classification reports [`PointClassification::Boundary`]
/// when the query lies on any component boundary, [`Interior`] when it lies in
/// any component interior, and [`Exterior`] otherwise.
///
/// # Complexity
///
/// Construction checks pairwise component overlap in time quadratic in the
/// total number of edges. Classification is linear in the total vertex count.
#[derive(Debug, Clone)]
pub struct GeodesicMultiPolygon<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real = f64>
{
    components: Vec<GeodesicPolygon<C, F, U, S>>,
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real>
    GeodesicMultiPolygon<C, F, U, S>
{
    /// Returns the polygon components.
    #[inline]
    pub fn components(&self) -> &[GeodesicPolygon<C, F, U, S>] {
        &self.components
    }
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Transcendental>
    GeodesicMultiPolygon<C, F, U, S>
{
    /// Validates and builds a multipolygon from one or more components.
    pub fn try_new(
        components: impl IntoIterator<Item = GeodesicPolygon<C, F, U, S>>,
    ) -> Result<Self, GeodesicRegionError> {
        let components: Vec<_> = components.into_iter().collect();
        if components.is_empty() {
            return Err(GeodesicRegionError::InsufficientVertices);
        }
        let radius = components[0].sphere().radius();
        let center = components[0].sphere().center_params().clone();
        for component in &components {
            if component.sphere().radius() != radius
                || component.sphere().center_params() != &center
            {
                return Err(GeodesicRegionError::InvalidSurfaceVertex);
            }
        }
        for i in 0..components.len() {
            for j in (i + 1)..components.len() {
                if components_overlap(&components[i], &components[j]) {
                    return Err(GeodesicRegionError::OverlappingComponents {
                        component_a: i,
                        component_b: j,
                    });
                }
            }
        }
        Ok(Self { components })
    }

    /// Signed solid angle of the union (sum of component measures).
    pub fn signed_solid_angle(&self) -> S {
        self.components.iter().fold(S::ZERO, |acc, component| {
            acc + component.signed_solid_angle()
        })
    }

    /// Surface area `R² |Ω|` using the absolute solid angle of the union measure.
    pub fn surface_area(&self) -> Quantity<<U as qtty::unit::UnitMul<U>>::Output, S>
    where
        U: qtty::unit::UnitMul<U>,
        S: qtty::convert::ScalarUnitConvert,
    {
        let radius = self.components[0].sphere().radius();
        radius * radius * self.signed_solid_angle().abs()
    }

    /// Classifies a surface point relative to the multipolygon.
    pub fn classify(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<PointClassification, GeodesicRegionError> {
        let mut saw_interior = false;
        for component in &self.components {
            match component.classify(point)? {
                PointClassification::Boundary => return Ok(PointClassification::Boundary),
                PointClassification::Interior => saw_interior = true,
                PointClassification::Exterior => {}
            }
        }
        if saw_interior {
            Ok(PointClassification::Interior)
        } else {
            Ok(PointClassification::Exterior)
        }
    }
}

fn components_overlap<C, F, U, S>(
    a: &GeodesicPolygon<C, F, U, S>,
    b: &GeodesicPolygon<C, F, U, S>,
) -> bool
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Transcendental,
{
    vertex_in_polygon_interior(a, b)
        || vertex_in_polygon_interior(b, a)
        || rings_improperly_intersect(a, b)
}

fn vertex_in_polygon_interior<C, F, U, S>(
    source: &GeodesicPolygon<C, F, U, S>,
    target: &GeodesicPolygon<C, F, U, S>,
) -> bool
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Transcendental,
{
    for ring in all_rings(source) {
        let Ok(vertices) = ring.vertices() else {
            continue;
        };
        for vertex in vertices {
            if matches!(target.classify(&vertex), Ok(PointClassification::Interior)) {
                return true;
            }
        }
    }
    false
}

fn rings_improperly_intersect<C, F, U, S>(
    a: &GeodesicPolygon<C, F, U, S>,
    b: &GeodesicPolygon<C, F, U, S>,
) -> bool
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Transcendental,
{
    let tol = angular_tolerance::<S>();
    for ring_a in all_rings(a) {
        let pts_a = ring_a.direction_arrays();
        let n = pts_a.len();
        for ring_b in all_rings(b) {
            let pts_b = ring_b.direction_arrays();
            let m = pts_b.len();
            for i in 0..n {
                for j in 0..m {
                    if arc_relation(
                        pts_a[i],
                        pts_a[(i + 1) % n],
                        pts_b[j],
                        pts_b[(j + 1) % m],
                        tol,
                        true,
                    ) == ArcRelation::Improper
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn all_rings<C, F, U, S>(
    polygon: &GeodesicPolygon<C, F, U, S>,
) -> impl Iterator<Item = &GeodesicRing<C, F, U, S>>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Real,
{
    core::iter::once(polygon.outer()).chain(polygon.holes().iter())
}
