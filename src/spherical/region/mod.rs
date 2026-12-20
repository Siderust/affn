//! Geodesic surface regions on a spherical [`Sphere`](crate::spherical::Sphere).
//!
//! This module is available with the `alloc` feature. It provides validated,
//! body-independent representations of:
//!
//! - [`GeodesicRing`]: a simple closed chain of minor great-circle edges
//! - [`GeodesicPolygon`]: an outer ring with zero or more holes
//! - [`GeodesicMultiPolygon`]: disjoint polygon components
//!
//! together with [`PointClassification`] of surface query points.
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
//! A query point within `16ε` radians of any edge, where `ε` is the scalar
//! machine epsilon, is classified as [`PointClassification::Boundary`]. The
//! allowance is angular and independent of sphere radius.
//!
//! ## Holes and components
//!
//! Holes must lie in the closed outer region. Hole interiors are pairwise
//! disjoint. Multipolygon component interiors are pairwise disjoint. In all
//! three cases, **boundary contact is permitted**; improper crossings and
//! overlapping open interiors are rejected.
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
//! ## Unsupported models
//!
//! Ellipsoidal geodesics, GeoJSON/TopoJSON, and body-specific constants are out
//! of scope. Predicates beyond point classification belong to follow-up work
//! (affn#59).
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

mod classify;
mod error;
mod kernel;
mod multipolygon;
mod polygon;
mod ring;

pub use classify::{InteriorSelection, PointClassification};
pub use error::GeodesicRegionError;
pub use multipolygon::GeodesicMultiPolygon;
pub use polygon::GeodesicPolygon;
pub use ring::GeodesicRing;
