//! Ellipsoidal coordinate types.
//!
//! - [`Position<C, F, U>`]: an ellipsoidal **position** (longitude, latitude,
//!   height above the reference ellipsoid)
//!
//! This module is the ellipsoidal analogue of [`spherical`](crate::spherical) and
//! [`cartesian`](crate::cartesian).  The reference frame `F` determines _which_
//! ellipsoid is used via the [`HasEllipsoid`](crate::ellipsoid::HasEllipsoid)
//! trait, so conversions to Cartesian are compile-time gated on the frame.
//!
//! # Why a separate coordinate family?
//!
//! An ellipsoidal (geodetic) position cannot be represented as a spherical
//! `Position<C, F, U>` without silently losing meaning:
//!
//! - In a spherical position, `distance` is the **radial distance** from the
//!   origin, *not* the height above an ellipsoid.
//! - Calling `.to_cartesian()` on a spherical position performs a spherical →
//!   Cartesian conversion, which is **geometrically wrong** for geodetic
//!   heights.
//!
//! By using a dedicated `ellipsoidal::Position`, callers must go through an
//! explicit, ellipsoid-aware conversion.

use qtty::{unit::Degree, Quantity, Real};

pub mod position;
pub use position::{GeodeticConvergenceError, GeodeticError, Position};

// =============================================================================
// Shared normalisation helpers
// =============================================================================

/// Normalise geodetic longitude/latitude to their canonical ranges.
///
/// - `lon` → `[-180°, +180°)`
/// - `lat` → `[-90°, +90°]` (pole-crossing reflected into longitude)
pub(crate) fn normalize_lon_lat<S: Real>(
    lon: Quantity<Degree, S>,
    lat: Quantity<Degree, S>,
) -> (Quantity<Degree, S>, Quantity<Degree, S>) {
    let lat = lat.wrap_signed();
    let lon = lon.wrap_signed_lo();
    let quarter = Quantity::<Degree, S>::quarter_turn();
    let half = Quantity::<Degree, S>::half_turn();
    if lat > quarter {
        ((lon + half).wrap_signed_lo(), half - lat)
    } else if lat < Quantity::zero() - quarter {
        ((lon + half).wrap_signed_lo(), Quantity::zero() - half - lat)
    } else {
        (lon, lat)
    }
}
