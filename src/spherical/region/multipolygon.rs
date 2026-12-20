//! Geodesic multipolygons with disjoint components.

use alloc::vec::Vec;

use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Transcendental};

use crate::cartesian::Position;
use crate::{ReferenceCenter, ReferenceFrame};

use super::classify::PointClassification;
use super::error::GeodesicRegionError;
use super::kernel::regions_overlap;
use super::polygon::GeodesicPolygon;

/// A multipolygon: one or more disjoint geodesic polygon components.
///
/// Component interiors must be pairwise disjoint. Boundary contact between
/// components is permitted. Classification reports [`PointClassification::Boundary`]
/// when the query lies on any component boundary,
/// [`PointClassification::Interior`] when it lies in any component interior, and
/// [`PointClassification::Exterior`] otherwise.
///
/// # Oriented vs geometric measures
///
/// [`Self::signed_solid_angle`] sums component oriented measures and may cancel
/// when components have opposite orientation. [`Self::geometric_solid_angle`] and
/// [`Self::surface_area`] sum absolute component measures so disjoint components
/// never cancel.
///
/// # Complexity
///
/// Construction checks pairwise component overlap using boundary subdivisions;
/// worst-case time is cubic in the total edge count. Classification is linear
/// in the total vertex count.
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
                return Err(GeodesicRegionError::IncompatibleSphere);
            }
        }
        for i in 0..components.len() {
            for j in (i + 1)..components.len() {
                if regions_overlap(&components[i].sides(), &components[j].sides())? {
                    return Err(GeodesicRegionError::OverlappingComponents {
                        component_a: i,
                        component_b: j,
                    });
                }
            }
        }
        Ok(Self { components })
    }

    /// Sum of component signed solid angles (oriented; may cancel).
    pub fn signed_solid_angle(&self) -> S {
        self.components.iter().fold(S::ZERO, |acc, component| {
            acc + component.signed_solid_angle()
        })
    }

    /// Sum of absolute component solid angles (non-negative geometric measure).
    ///
    /// For disjoint interiors this equals the solid angle of the union and is
    /// always `Σ |Ω_i|`, never `|Σ Ω_i|`.
    pub fn geometric_solid_angle(&self) -> S {
        self.components.iter().fold(S::ZERO, |acc, component| {
            acc + component.geometric_solid_angle()
        })
    }

    /// Surface area `R² Σ |Ω_i|` of the multipolygon.
    pub fn surface_area(&self) -> Quantity<<U as qtty::unit::UnitMul<U>>::Output, S>
    where
        U: qtty::unit::UnitMul<U>,
        S: qtty::convert::ScalarUnitConvert,
    {
        let radius = self.components[0].sphere().radius();
        radius * radius * self.geometric_solid_angle()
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
