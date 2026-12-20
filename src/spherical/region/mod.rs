//! Geodesic surface regions on a [`Sphere`].
//!
//! This module is available with the `alloc` feature. It provides validated,
//! body-independent representations of:
//!
//! - [`GeodesicRing`]: a simple closed chain of minor great-circle edges
//! - [`GeodesicPolygon`]: an outer ring with zero or more holes
//! - [`GeodesicMultiPolygon`]: disjoint polygon components
//!
//! together with point classification, boundary distance, region relations,
//! and intersection with a [`SphericalCap`].
//!
//! # Mathematical model
//!
//! ## Edges
//!
//! Consecutive vertices define the **minor** geodesic (great-circle) arc on the
//! sphere. Vertices are stored as unit radial directions, so poles and
//! antimeridian crossings need no longitude chart. Antipodal endpoints are
//! rejected within `16ε` radians of antipodality: the minor arc is numerically
//! ambiguous.
//!
//! ## Orientation and interior
//!
//! An oriented ring divides the sphere into two complementary open regions.
//! [`InteriorSelection::Oriented`] selects the left-hand region when looking
//! along the outward surface normal; [`InteriorSelection::Complement`] selects
//! the opposite region. The implementation does **not** assume that the
//! interior is the smaller region, nor that a region smaller than a hemisphere
//! cannot contain antipodal points. Point membership uses geodesic crossing
//! parity from a cached left-hand interior witness (O'Rourke-style ray casting
//! on the sphere); oriented angle sums alone fail when the selected region
//! contains both a query and its antipode. Solid angles are obtained from
//! Girard's theorem (Bevis & Cambareri, 1987). Magnitudes greater than `2π`
//! describe regions larger than a hemisphere.
//!
//! Geometric surface area uses non-negative solid-angle magnitudes. For
//! multipolygons with disjoint components the area is `R² Σ |Ω_i|`, never
//! `R² |Σ Ω_i|`.
//!
//! ## Boundary membership
//!
//! A query point within `16ε` radians of the region boundary, where `ε` is the
//! scalar machine epsilon, is classified as [`PointClassification::Boundary`].
//! This is about `3.6e-15` rad for `f64` and `1.9e-6` rad for `f32`.
//! The same angular allowance determines boundary contact and cap tangency.
//! Geometry separated by comparable angles can be indistinguishable at the
//! working precision. Distance accuracy also depends on edge conditioning
//! and input precision.
//!
//! ## Distances and intersections
//!
//! Projecting the query onto an edge's plane and normalizing it gives the
//! closest point on its great circle. If this point is off the minor arc or
//! the projection is zero, the minimum is attained at an endpoint. The
//! smallest central angle over the boundary times the sphere radius gives a distance in
//! the sphere's length unit. Signed distances are negative in the interior,
//! positive in the exterior (including open holes), and zero within the
//! angular boundary allowance. Length overflow or underflow to zero returns
//! a numerical error.
//!
//! [`RegionRelation`] distinguishes disjoint closed sets, contact, and
//! intersecting open interiors. Each open intersection has a cell adjacent
//! to a boundary subarc in the combined arrangement. Checking both sides of
//! those subarcs also detects full containment. Conclusive evidence of an
//! interior overlap resolves the relation even when another subarc or
//! component pair is numerically indeterminate. If the relation remains
//! indeterminate, the query returns a numerical error.
//!
//! A spherical cap intersects when its center belongs to the region or it
//! reaches a point on the boundary. Region and cap operands must share the
//! same radius and runtime center parameters, and their frame, center type,
//! unit, and scalar must match at compile time.
//!
//! ## Holes and components
//!
//! Holes must lie in the closed outer region. Hole interiors are pairwise
//! disjoint. Multipolygon component interiors are pairwise disjoint. In all
//! three cases, **boundary contact is permitted**.
//!
//! Polygon boundaries include all outer and hole edges. Coincident edges
//! remain part of the closed polygon even when the adjoining open cells are
//! excluded. A multipolygon uses the boundary of the closed union. It retains
//! a boundary subarc if at least one adjacent open cell is outside the union.
//! An endpoint of a retained subarc remains on the boundary. If the union
//! covers the full sphere, all points are interior and distance queries
//! return [`GeodesicRegionError::EmptyBoundary`].
//!
//! ## Ring closure
//!
//! Vertex sequences are open: the closing edge from the last vertex to the
//! first is implied. Repeating the first vertex at the end is an error
//! (duplicate / degenerate edge), not a silent repair.
//!
//! ## Degenerate configurations
//!
//! Non-finite inputs, off-surface vertices, insufficient vertices, coincident
//! consecutive vertices, antipodal edges, self-intersections, and numerically
//! zero solid angles produce structured [`GeodesicRegionError`] values.
//! Constructors never panic or silently normalize geometry. Numerically
//! unresolved topology or query routing returns a recoverable numerical error.
//!
//! ## Model scope
//!
//! The supported model is a sphere with an explicit positive radius and
//! reference center. These calculations require no geographic datasets.
//!
//! ## References
//!
//! - Bevis, M. & Cambareri, G. (1987). Computing the area of a spherical
//!   polygon of arbitrary shape. *Mathematical Geology*, 19(4), 335–346.
//! - van Oosterom, A. & Strackee, J. (1983). The solid angle of a plane
//!   triangle. *IEEE Transactions on Biomedical Engineering*, 30(2), 125–126.
//! - O'Rourke, J. (1998). *Computational Geometry in C* (2nd ed.). Cambridge
//!   University Press. Crossing-parity point-in-polygon; adapted to geodesic
//!   arcs on the unit sphere.

mod cap;
mod classify;
mod error;
mod kernel;
mod multipolygon;
mod polygon;
mod ring;

pub use cap::SphericalCap;
pub use classify::{InteriorSelection, PointClassification, RegionRelation};
pub use error::GeodesicRegionError;
pub use multipolygon::GeodesicMultiPolygon;
pub use polygon::GeodesicPolygon;
pub use ring::GeodesicRing;

use crate::{ReferenceCenter, ReferenceFrame};
use qtty::{length::LengthUnit, Quantity, Real, Transcendental};

use crate::spherical::Sphere;
use kernel::angular_tolerance;

fn require_same_sphere<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real>(
    a: &Sphere<C, F, U, S>,
    b: &Sphere<C, F, U, S>,
) -> Result<(), GeodesicRegionError> {
    if a.radius() != b.radius() || a.center_params() != b.center_params() {
        return Err(GeodesicRegionError::IncompatibleSphere);
    }
    Ok(())
}

fn boundary_length<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Transcendental>(
    sphere: &Sphere<C, F, U, S>,
    angle: S,
) -> Result<Quantity<U, S>, GeodesicRegionError> {
    if angle.abs() <= angular_tolerance::<S>() {
        return Ok(Quantity::new(S::ZERO));
    }
    Ok(sphere.arc_length(angle)?)
}
