//! Spherical coordinates, reference surfaces, and geodesic regions.
//!
//! - [`Position<C, F, U>`]: spherical **position** (center + frame + distance)
//! - [`Direction<F>`]: spherical **direction** (frame-only, no center)
//! - [`Sphere<C, F, U>`]: reference surface with an explicit positive radius
//! - [`region`] (`alloc`): geodesic rings, polygons, and multipolygons on a
//!   [`Sphere`], with point classification, boundary distances, and intersection
//!
//! # Ellipsoidal surface extension
//!
//! A surface model defines membership, projection, normals, and intrinsic
//! distance for positions in a common center and frame. An ellipsoid of
//! revolution should use the existing [`Ellipsoid`](crate::ellipsoid::Ellipsoid)
//! shape definition and [`HasEllipsoid`](crate::ellipsoid::HasEllipsoid) frame
//! association where the shape is fixed by the frame. A runtime model would
//! need explicitly supplied, validated axes and an identified frame and center.
//! Geodetic coordinates should retain the semantics of
//! [`ellipsoidal::Position`](crate::ellipsoidal::Position).
//!
//! A radial projection follows a ray from the center. A normal projection
//! follows a line perpendicular to the surface and needs its own domain and
//! uniqueness contract. For an axis-aligned spheroid with equatorial radius
//! `a` and polar radius `b`, the outward normal is parallel to the gradient
//! `(x/a², y/a², z/b²)`. Geocentric latitude measures the radial direction;
//! geodetic latitude measures the surface normal. For `a ≠ b` these generally
//! differ, so a future API should identify which inward direction it returns.
//! Intrinsic ellipsoidal distance requires solving the inverse geodesic problem
//! on that ellipsoid. The spherical great-circle formula applies to [`Sphere`].
//! Geodesic regions in [`region`] are spherical only.
//!
//! See [Karney, *Algorithms for geodesics*](https://doi.org/10.1007/s00190-012-0578-z)
//! for the ellipsoidal model and geodesic problem.

use qtty::unit::{Degree, Radian};
use qtty::{Quantity, Real, Transcendental};

pub mod position;
pub use position::Position;
mod surface;
pub use surface::Sphere;

pub mod direction;
pub use direction::Direction;

#[cfg(feature = "alloc")]
pub mod region;

// =============================================================================
// Shared Helpers
// =============================================================================

/// Canonicalize a spherical angle pair without changing the represented direction.
///
/// - `polar` is folded into `[-90°, +90°]`.
/// - `azimuth` is normalized into `[0°, 360°)`.
/// - Crossing either pole rotates the azimuth by 180° so the resulting pair
///   represents the same unit vector.
#[inline]
#[must_use]
pub(crate) fn canonicalize_polar_azimuth<S: Real>(
    polar: Quantity<Degree, S>,
    azimuth: Quantity<Degree, S>,
) -> (Quantity<Degree, S>, Quantity<Degree, S>) {
    let wrapped = polar.wrap_signed();
    let mut azimuth = azimuth.normalize();

    let polar = if wrapped > Quantity::<Degree, S>::quarter_turn() {
        azimuth += Quantity::<Degree, S>::half_turn();
        Quantity::<Degree, S>::half_turn() - wrapped
    } else if wrapped < (Quantity::zero() - Quantity::<Degree, S>::quarter_turn()) {
        azimuth += Quantity::<Degree, S>::half_turn();
        (Quantity::zero() - Quantity::<Degree, S>::half_turn()) - wrapped
    } else {
        wrapped
    };

    (polar, azimuth.normalize())
}

/// Unit components in the canonical spherical convention. The latitude
/// complement keeps the horizontal component exactly zero at either pole.
fn unit_components<S: Transcendental>(
    polar: Quantity<Degree, S>,
    azimuth: Quantity<Degree, S>,
) -> [S; 3] {
    let horizontal = (Quantity::<Degree, S>::quarter_turn() - polar.abs()).sin();
    let (sin_azimuth, cos_azimuth) = azimuth.to::<Radian>().sin_cos();
    [
        horizontal * cos_azimuth,
        horizontal * sin_azimuth,
        polar.sin(),
    ]
}

/// Converts finite Cartesian components to cylindrical radius and spherical
/// angles. Azimuth is zero on the polar axis, and both angles are zero at
/// the origin. Using the horizontal components preserves near-pole angles
/// even when a normalized vertical component rounds to ±1.
#[inline]
pub(crate) fn xyz_to_spherical_angles<S: Transcendental>(
    x: S,
    y: S,
    z: S,
) -> (S, Quantity<Degree, S>, Quantity<Degree, S>) {
    let horizontal = x.hypot(y);
    let polar = if horizontal == S::ZERO && z == S::ZERO {
        S::ZERO
    } else {
        z.atan2(horizontal)
    };
    let azimuth = if horizontal == S::ZERO {
        Quantity::zero()
    } else {
        Quantity::<Radian, S>::new(y.atan2(x))
            .to::<Degree>()
            .normalize()
    };
    (
        horizontal,
        Quantity::<Radian, S>::new(polar).to::<Degree>(),
        azimuth,
    )
}

/// Calculates the angular separation between two points given their polar and
/// azimuthal angles using the Vincenty formula on a unit sphere.
///
/// This is more numerically stable than the simpler cos-based formula.
#[inline]
pub(crate) fn angular_separation_impl<S: Transcendental>(
    polar1: Quantity<Degree, S>,
    azimuth1: Quantity<Degree, S>,
    polar2: Quantity<Degree, S>,
    azimuth2: Quantity<Degree, S>,
) -> Quantity<Radian, S> {
    let az1 = azimuth1.to::<Radian>();
    let po1 = polar1.to::<Radian>();
    let az2 = azimuth2.to::<Radian>();
    let po2 = polar2.to::<Radian>();

    let x = (po1.cos() * po2.sin()) - (po1.sin() * po2.cos() * (az2 - az1).cos());
    let y = po2.cos() * (az2 - az1).sin();
    let z = (po1.sin() * po2.sin()) + (po1.cos() * po2.cos() * (az2 - az1).cos());

    Quantity::new(x.hypot(y).atan2(z))
}
