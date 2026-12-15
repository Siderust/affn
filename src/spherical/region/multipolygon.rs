//! Geodesic multipolygons with disjoint components.

use alloc::vec::Vec;

use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Transcendental};

use crate::cartesian::Position;
use crate::{ReferenceCenter, ReferenceFrame};

use super::classify::{InteriorSelection, PointClassification};
use super::error::GeodesicRegionError;
use super::kernel::{
    angular_tolerance, classify_arc_relation, distance_to_ring, left_interiors_overlap,
};
use super::polygon::GeodesicPolygon;
use super::ring::GeodesicRing;
use crate::numerical::negate;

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
                return Err(GeodesicRegionError::IncompatibleSphere);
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
    // Selected-region witnesses catch complementary / large components that
    // vertex sampling alone can miss.
    if selected_interior_intersects(a, b) || selected_interior_intersects(b, a) {
        return true;
    }
    if rings_improperly_intersect(a, b) {
        return true;
    }
    false
}

fn selected_interior_intersects<C, F, U, S>(
    source: &GeodesicPolygon<C, F, U, S>,
    target: &GeodesicPolygon<C, F, U, S>,
) -> bool
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Transcendental,
{
    let tol = angular_tolerance::<S>();
    // Outer left witness of source, interpreted in the source selection.
    let witness = source.outer().left_witness();
    let source_selects_left = source.outer().interior_selection() == InteriorSelection::Oriented;
    // Only treat the witness as an interior sample of `source` when that side
    // is the selected region.
    if source_selects_left {
        if distance_to_ring(witness, source.outer().samples()) > tol
            && matches!(
                target.classify_direction(witness),
                PointClassification::Interior
            )
        {
            return true;
        }
    } else {
        // Complement: pick a point known to be in the right-hand region by
        // testing the antipode of the left witness when it is not near the
        // boundary, else fall back to vertex-in-interior checks.
        let anti = [negate(witness[0]), negate(witness[1]), negate(witness[2])];
        if distance_to_ring(anti, source.outer().samples()) > tol
            && matches!(
                target.classify_direction(anti),
                PointClassification::Interior
            )
        {
            // Confirm `anti` is in the source selected (complement) region.
            if matches!(
                source.classify_direction(anti),
                PointClassification::Interior
            ) {
                return true;
            }
        }
    }

    for ring in all_rings(source) {
        for &p in ring.samples() {
            if matches!(target.classify_direction(p), PointClassification::Interior) {
                return true;
            }
        }
        // Hole witnesses of source must not lie in target interiors either
        // when they belong to the filled region (they are cavities).
    }

    // Outer selected interiors of the two outer rings must not overlap when
    // both are Oriented (fast path); Complement is handled via witnesses above.
    source.outer().interior_selection() == InteriorSelection::Oriented
        && target.outer().interior_selection() == InteriorSelection::Oriented
        && source.holes().is_empty()
        && target.holes().is_empty()
        && left_interiors_overlap(
            source.outer().samples(),
            source.outer().left_witness(),
            target.outer().samples(),
            target.outer().left_witness(),
        )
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
        let pts_a = ring_a.samples();
        let n = pts_a.len();
        for ring_b in all_rings(b) {
            let pts_b = ring_b.samples();
            let m = pts_b.len();
            for i in 0..n {
                for j in 0..m {
                    // Shared edges are permitted boundary contact; only
                    // transverse crossings force overlapping interiors.
                    if matches!(
                        classify_arc_relation(
                            pts_a[i],
                            pts_a[(i + 1) % n],
                            pts_b[j],
                            pts_b[(j + 1) % m],
                            tol,
                        ),
                        super::kernel::ArcRelation::ProperCrossing
                    ) {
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
