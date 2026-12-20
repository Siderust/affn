//! Oriented geodesic rings on a spherical reference surface.

use alloc::vec::Vec;

use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Transcendental};

use crate::cartesian::{Direction, Position};
use crate::{ReferenceCenter, ReferenceFrame};

use super::classify::{InteriorSelection, PointClassification};
use super::error::GeodesicRegionError;
use super::kernel::{
    angular_tolerance, classify_arc_relation, distance_to_ring, is_antipodal_pair,
    is_degenerate_edge, left_interior_witness, point_in_left_region, signed_solid_angle,
    ArcRelation, RingSide,
};
use crate::spherical::Sphere;

/// A simple closed geodesic ring on a [`Sphere`].
///
/// Vertices are an open sequence of surface positions: the ring is closed by
/// the geodesic edge from the last vertex back to the first. The first vertex
/// must not repeat the last. Each edge is the minor great-circle arc between
/// consecutive vertices; antipodal endpoints are rejected because that arc is
/// not unique.
///
/// # Orientation and interior
///
/// The vertex order orients every edge. [`InteriorSelection::Oriented`] selects
/// the left-hand region when looking along the outward surface normal;
/// [`InteriorSelection::Complement`] selects the opposite region. Regions larger
/// than a hemisphere, and regions containing antipodal pairs, are supported.
/// Point membership uses geodesic crossing parity from a cached left-hand
/// interior witness (not oriented angle sums alone).
///
/// # Topology enforced at construction
///
/// - At least three distinct vertices
/// - No duplicate consecutive vertices (including closure)
/// - No degenerate or antipodal edges
/// - Adjacent edges meet only at their common endpoint; non-adjacent edges are disjoint
/// - Non-zero oriented solid angle and a constructible interior witness
///
/// # Complexity
///
/// Construction is `O(n²)` in the vertex count for edge-pair checks. Point
/// classification is `O(n)` and does not allocate.
#[derive(Debug, Clone)]
pub struct GeodesicRing<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real = f64> {
    sphere: Sphere<C, F, U, S>,
    /// Unit radial directions of the ring vertices.
    directions: Vec<Direction<F, S>>,
    /// Cached Cartesian samples matching [`Self::directions`].
    samples: Vec<[S; 3]>,
    /// Point in the open left-hand region used for crossing-parity classification.
    left_witness: [S; 3],
    interior: InteriorSelection,
    /// Cached signed solid angle of the Oriented (left-hand) region.
    oriented_solid_angle: S,
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real> GeodesicRing<C, F, U, S> {
    /// Returns the reference sphere.
    #[inline]
    pub fn sphere(&self) -> &Sphere<C, F, U, S> {
        &self.sphere
    }

    /// Returns the interior selection applied to this ring.
    #[inline]
    pub fn interior_selection(&self) -> InteriorSelection {
        self.interior
    }

    /// Returns the unit radial directions of the ring vertices in order.
    #[inline]
    pub fn vertex_directions(&self) -> &[Direction<F, S>] {
        &self.directions
    }

    pub(super) fn side(&self, selected: bool) -> RingSide<'_, S> {
        RingSide {
            vertices: &self.samples,
            witness: self.left_witness,
            left: (self.interior == InteriorSelection::Oriented) == selected,
        }
    }
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Transcendental>
    GeodesicRing<C, F, U, S>
{
    /// Validates and builds a geodesic ring on `sphere`.
    ///
    /// `vertices` are Cartesian surface positions in the sphere's center, frame,
    /// unit, and scalar. They must lie on the sphere within its surface-membership
    /// allowance.
    pub fn try_new(
        sphere: &Sphere<C, F, U, S>,
        vertices: impl IntoIterator<Item = Position<C, F, U, S>>,
        interior: InteriorSelection,
    ) -> Result<Self, GeodesicRegionError> {
        let directions = collect_surface_directions(sphere, vertices)?;
        validate_ring_geometry(&directions)?;
        let samples: Vec<[S; 3]> = directions.iter().map(Direction::as_array).collect();
        let oriented_solid_angle = signed_solid_angle(&samples);
        if oriented_solid_angle.abs() <= angular_tolerance::<S>() {
            return Err(GeodesicRegionError::DegenerateInterior);
        }
        let left_witness =
            left_interior_witness(&samples).ok_or(GeodesicRegionError::DegenerateInterior)?;
        Ok(Self {
            sphere: sphere.clone(),
            directions,
            samples,
            left_witness,
            interior,
            oriented_solid_angle,
        })
    }

    /// Returns surface positions of the ring vertices.
    pub fn vertices(&self) -> Result<Vec<Position<C, F, U, S>>, GeodesicRegionError> {
        self.directions
            .iter()
            .map(|direction| {
                direction
                    .position_with_params(self.sphere.center_params().clone(), self.sphere.radius())
                    .map_err(GeodesicRegionError::from)
            })
            .collect()
    }

    /// Signed solid angle in steradians of the selected interior.
    ///
    /// This is an oriented measure. For a non-negative geometric solid angle use
    /// [`Self::geometric_solid_angle`]. Complement maps the left-hand measure to
    /// the complementary region so magnitudes remain in `(0, 4π)`.
    pub fn signed_solid_angle(&self) -> S {
        match self.interior {
            InteriorSelection::Oriented => self.oriented_solid_angle,
            InteriorSelection::Complement => {
                let four_pi = S::from_f64(4.0 * core::f64::consts::PI);
                if self.oriented_solid_angle > S::ZERO {
                    self.oriented_solid_angle - four_pi
                } else {
                    self.oriented_solid_angle + four_pi
                }
            }
        }
    }

    /// Non-negative solid angle of the selected interior, in steradians.
    #[inline]
    pub fn geometric_solid_angle(&self) -> S {
        self.signed_solid_angle().abs()
    }

    /// Surface area `R² Ω_geom` of the selected interior, in squared length units.
    pub fn surface_area(&self) -> Quantity<<U as qtty::unit::UnitMul<U>>::Output, S>
    where
        U: qtty::unit::UnitMul<U>,
        S: qtty::convert::ScalarUnitConvert,
    {
        let radius = self.sphere.radius();
        radius * radius * self.geometric_solid_angle()
    }

    /// Classifies a surface point relative to this ring.
    pub fn classify(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<PointClassification, GeodesicRegionError> {
        let direction = surface_direction(&self.sphere, point)?;
        self.classify_direction(direction.as_array())
    }

    pub(super) fn classify_direction(
        &self,
        point: [S; 3],
    ) -> Result<PointClassification, GeodesicRegionError> {
        classify_against_ring(point, &self.samples, self.left_witness, self.interior)
    }
}

/// Collects unit directions for validated surface vertices.
pub(super) fn collect_surface_directions<C, F, U, S>(
    sphere: &Sphere<C, F, U, S>,
    vertices: impl IntoIterator<Item = Position<C, F, U, S>>,
) -> Result<Vec<Direction<F, S>>, GeodesicRegionError>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Real,
{
    let mut directions = Vec::new();
    for vertex in vertices {
        directions.push(surface_direction(sphere, &vertex)?);
    }
    Ok(directions)
}

pub(super) fn surface_direction<C, F, U, S>(
    sphere: &Sphere<C, F, U, S>,
    point: &Position<C, F, U, S>,
) -> Result<Direction<F, S>, GeodesicRegionError>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Real,
{
    Ok(sphere.outward_normal(point)?)
}

pub(super) fn validate_ring_geometry<F: ReferenceFrame, S: Real>(
    directions: &[Direction<F, S>],
) -> Result<(), GeodesicRegionError> {
    let n = directions.len();
    if n < 3 {
        return Err(GeodesicRegionError::InsufficientVertices);
    }
    let tol = angular_tolerance::<S>();
    let samples: Vec<[S; 3]> = directions.iter().map(Direction::as_array).collect();

    for i in 0..n {
        let a = samples[i];
        let b = samples[(i + 1) % n];
        if is_degenerate_edge(a, b, tol) {
            return Err(if i + 1 == n {
                GeodesicRegionError::DuplicateVertex { index: 0 }
            } else {
                GeodesicRegionError::DegenerateEdge { index: i }
            });
        }
        if is_antipodal_pair(a, b, tol) {
            return Err(GeodesicRegionError::AmbiguousAntipodalEdge { index: i });
        }
    }

    for i in 0..n {
        for j in (i + 1)..n {
            if crate::components::norm(crate::components::sub(samples[i], samples[j])) <= tol {
                let consecutive = j == i + 1 || (i == 0 && j == n - 1);
                if !consecutive {
                    return Err(GeodesicRegionError::DuplicateVertex { index: j });
                }
            }
        }
    }

    for i in 0..n {
        for j in (i + 1)..n {
            let adjacent = j == i + 1 || (i == 0 && j == n - 1);
            let a = samples[i];
            let b = samples[(i + 1) % n];
            let c = samples[j];
            let d = samples[(j + 1) % n];
            let relation = classify_arc_relation(a, b, c, d, tol);
            if relation
                != if adjacent {
                    ArcRelation::SharedEndpoint
                } else {
                    ArcRelation::Disjoint
                }
            {
                return Err(GeodesicRegionError::SelfIntersectingRing {
                    edge_a: i,
                    edge_b: j,
                });
            }
        }
    }
    Ok(())
}

pub(super) fn classify_against_ring<S: Transcendental>(
    point: [S; 3],
    ring: &[[S; 3]],
    witness: [S; 3],
    interior: InteriorSelection,
) -> Result<PointClassification, GeodesicRegionError> {
    let tol = angular_tolerance::<S>();
    if distance_to_ring(point, ring) <= tol {
        return Ok(PointClassification::Boundary);
    }
    let in_left = point_in_left_region(point, ring, witness)?;
    let in_oriented = match interior {
        InteriorSelection::Oriented => in_left,
        InteriorSelection::Complement => !in_left,
    };
    if in_oriented {
        Ok(PointClassification::Interior)
    } else {
        Ok(PointClassification::Exterior)
    }
}
