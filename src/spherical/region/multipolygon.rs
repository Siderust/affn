//! Geodesic multipolygons with disjoint components.

use alloc::vec::Vec;

use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Transcendental};

use crate::cartesian::Position;
use crate::numerical::negate;
use crate::spherical::Sphere;
use crate::{ReferenceCenter, ReferenceFrame};

use super::classify::{PointClassification, RegionRelation};
use super::error::GeodesicRegionError;
use super::kernel::{angular_tolerance, regions_overlap, union_boundary, BoundaryArc};
use super::polygon::GeodesicPolygon;
use super::ring::surface_direction;
use super::{boundary_length, require_same_sphere, SphericalCap};

/// A multipolygon: one or more disjoint geodesic polygon components.
///
/// Component interiors must be pairwise disjoint. Boundary contact between
/// components is permitted. Classification and distance use the boundary of
/// the closed union. A shared edge with filled regions on both sides is
/// interior along that portion of the edge.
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
/// Construction checks pairwise overlap and caches the exterior-facing pieces
/// of component boundaries. Point queries scan the cached boundary pieces
/// and, for membership, the component rings.
#[derive(Debug, Clone)]
pub struct GeodesicMultiPolygon<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real = f64>
{
    components: Vec<GeodesicPolygon<C, F, U, S>>,
    boundary: Vec<BoundaryArc<S>>,
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real>
    GeodesicMultiPolygon<C, F, U, S>
{
    /// Returns the polygon components.
    #[inline]
    pub fn components(&self) -> &[GeodesicPolygon<C, F, U, S>] {
        &self.components
    }

    /// Returns the shared reference sphere.
    pub fn sphere(&self) -> &Sphere<C, F, U, S> {
        self.components[0].sphere()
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
        for component in &components[1..] {
            require_same_sphere(components[0].sphere(), component.sphere())?;
        }
        let sides: Vec<_> = components.iter().map(GeodesicPolygon::sides).collect();
        let rings: Vec<_> = sides.iter().map(Vec::as_slice).collect();
        for (i, first) in rings.iter().enumerate() {
            for (j, second) in rings.iter().enumerate().skip(i + 1) {
                if regions_overlap(first, second)? {
                    return Err(GeodesicRegionError::OverlappingComponents {
                        component_a: i,
                        component_b: j,
                    });
                }
            }
        }
        let boundary = union_boundary(&rings)?;
        Ok(Self {
            components,
            boundary,
        })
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
        let radius = self.sphere().radius();
        radius * radius * self.geometric_solid_angle()
    }

    /// Classifies a surface point relative to the union of the components.
    ///
    /// Returns an error for an invalid surface point or an unresolved query.
    pub fn classify(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<PointClassification, GeodesicRegionError> {
        let direction = surface_direction(self.sphere(), point)?.as_array();
        let Some(angle) = self.boundary_angle(direction) else {
            return Ok(PointClassification::Interior);
        };
        if angle <= angular_tolerance::<S>() {
            Ok(PointClassification::Boundary)
        } else if self.contains_closed(direction)? {
            Ok(PointClassification::Interior)
        } else {
            Ok(PointClassification::Exterior)
        }
    }

    /// Shortest geodesic distance to the union boundary, in unit `U`.
    ///
    /// Distances within the angular boundary allowance are zero. Returns an
    /// error for an invalid surface point or an unrepresentable length. A
    /// full-sphere union returns [`GeodesicRegionError::EmptyBoundary`].
    pub fn distance_to_boundary(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<Quantity<U, S>, GeodesicRegionError> {
        let direction = surface_direction(self.sphere(), point)?.as_array();
        let angle = self
            .boundary_angle(direction)
            .ok_or(GeodesicRegionError::EmptyBoundary)?;
        boundary_length(self.sphere(), angle)
    }

    /// Geodesic distance to the union boundary in unit `U`, negative in the
    /// interior, positive in the exterior, and zero on the boundary.
    ///
    /// Uses the error contract of [`Self::distance_to_boundary`] and can also
    /// return a numerical error if membership is unresolved.
    pub fn signed_distance(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<Quantity<U, S>, GeodesicRegionError> {
        let direction = surface_direction(self.sphere(), point)?.as_array();
        let angle = self
            .boundary_angle(direction)
            .ok_or(GeodesicRegionError::EmptyBoundary)?;
        let signed = if angle > angular_tolerance::<S>() && self.contains_closed(direction)? {
            negate(angle)
        } else {
            angle
        };
        boundary_length(self.sphere(), signed)
    }

    /// Returns the closed intersection relation to a polygon.
    ///
    /// Uses the same sphere and numerical contract as
    /// [`GeodesicPolygon::relation_to_polygon`].
    pub fn relation_to_polygon(
        &self,
        other: &GeodesicPolygon<C, F, U, S>,
    ) -> Result<RegionRelation, GeodesicRegionError> {
        self.relation_to_components(core::slice::from_ref(other))
    }

    /// Returns the closed intersection relation between the two unions.
    ///
    /// Uses the same sphere and numerical contract as [`Self::relation_to_polygon`].
    pub fn relation_to_multipolygon(
        &self,
        other: &Self,
    ) -> Result<RegionRelation, GeodesicRegionError> {
        self.relation_to_components(other.components())
    }

    /// Tests whether a closed spherical cap intersects the union of the components.
    ///
    /// Uses the same sphere and numerical contract as [`GeodesicPolygon::intersects_cap`].
    pub fn intersects_cap(
        &self,
        cap: &SphericalCap<C, F, U, S>,
    ) -> Result<bool, GeodesicRegionError> {
        require_same_sphere(self.sphere(), cap.sphere())?;
        let center = cap.center_direction();
        let Some(angle) = self.boundary_angle(center) else {
            return Ok(true);
        };
        let reach = cap.angular_radius().value() + angular_tolerance::<S>();
        Ok(angle <= reach || self.contains_closed(center)?)
    }

    fn contains_closed(&self, direction: [S; 3]) -> Result<bool, GeodesicRegionError> {
        for component in &self.components {
            if component.classify_direction(direction)? != PointClassification::Exterior {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn boundary_angle(&self, direction: [S; 3]) -> Option<S> {
        self.boundary
            .iter()
            .map(|arc| arc.distance(direction))
            .reduce(S::min)
    }

    fn relation_to_components(
        &self,
        other: &[GeodesicPolygon<C, F, U, S>],
    ) -> Result<RegionRelation, GeodesicRegionError> {
        let mut relation = RegionRelation::Disjoint;
        let mut unresolved_pair = None;
        // A finite collection of geodesic edges has empty interior, so an
        // open overlap between the unions must include a component-pair overlap.
        for first in &self.components {
            for second in other {
                match first.relation_to_polygon(second) {
                    Ok(RegionRelation::Overlapping) => return Ok(RegionRelation::Overlapping),
                    Ok(RegionRelation::Touching) => relation = RegionRelation::Touching,
                    Ok(RegionRelation::Disjoint) => {}
                    Err(error @ GeodesicRegionError::Numerical(_)) => {
                        unresolved_pair.get_or_insert(error);
                    }
                    Err(error) => return Err(error),
                }
            }
        }
        unresolved_pair.map_or(Ok(relation), Err)
    }
}
