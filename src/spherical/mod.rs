//! Spherical coordinate types.
//!
//! - [`Position<C, F, U>`]: spherical **position** (center + frame + distance)
//! - [`Direction<F>`]: spherical **direction** (frame-only, no center)

use qtty::unit::{Degree, Radian};
use qtty::{Quantity, Real, Transcendental};

pub mod position;
pub use position::Position;

pub mod direction;
pub use direction::Direction;

// =============================================================================
// Shared Helpers
// =============================================================================

/// Canonicalize an azimuthal angle to the range `[0°, 360°)`.
#[inline]
pub fn canonicalize_azimuth<S: Real>(angle: Quantity<Degree, S>) -> Quantity<Degree, S> {
    angle.normalize()
}

/// Canonicalize a polar angle to the range `[-90°, +90°]`.
///
/// Out-of-range values are *folded* (reflected at the pole), not clamped.
/// For example, `100° → 80°` and `-100° → -80°`.
///
/// This folds only the polar angle. When canonicalizing a complete spherical
/// coordinate, use [`canonicalize_polar_azimuth`] so pole crossings also rotate
/// the azimuth by 180°.
#[inline]
pub fn canonicalize_polar<S: Real>(angle: Quantity<Degree, S>) -> Quantity<Degree, S> {
    let wrapped = angle.wrap_signed(); // (-180°, 180°]
    if wrapped > Quantity::<Degree, S>::quarter_turn() {
        Quantity::<Degree, S>::half_turn() - wrapped
    } else if wrapped < (Quantity::zero() - Quantity::<Degree, S>::quarter_turn()) {
        (Quantity::zero() - Quantity::<Degree, S>::half_turn()) - wrapped
    } else {
        wrapped
    }
}

/// Canonicalize a spherical angle pair without changing the represented direction.
///
/// - `polar` is folded into `[-90°, +90°]`.
/// - `azimuth` is normalized into `[0°, 360°)`.
/// - Crossing either pole rotates the azimuth by 180° so the resulting pair
///   represents the same unit vector.
#[inline]
#[must_use]
pub fn canonicalize_polar_azimuth<S: Real>(
    polar: Quantity<Degree, S>,
    azimuth: Quantity<Degree, S>,
) -> (Quantity<Degree, S>, Quantity<Degree, S>) {
    let wrapped = polar.wrap_signed();
    let mut azimuth = canonicalize_azimuth(azimuth);

    let polar = if wrapped > Quantity::<Degree, S>::quarter_turn() {
        azimuth += Quantity::<Degree, S>::half_turn();
        Quantity::<Degree, S>::half_turn() - wrapped
    } else if wrapped < (Quantity::zero() - Quantity::<Degree, S>::quarter_turn()) {
        azimuth += Quantity::<Degree, S>::half_turn();
        (Quantity::zero() - Quantity::<Degree, S>::half_turn()) - wrapped
    } else {
        wrapped
    };

    (polar, canonicalize_azimuth(azimuth))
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
        canonicalize_azimuth(Quantity::<Radian, S>::new(y.atan2(x)).to::<Degree>())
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
) -> Quantity<Degree, S> {
    let az1 = azimuth1.to::<Radian>();
    let po1 = polar1.to::<Radian>();
    let az2 = azimuth2.to::<Radian>();
    let po2 = polar2.to::<Radian>();

    let x = (po1.cos() * po2.sin()) - (po1.sin() * po2.cos() * (az2 - az1).cos());
    let y = po2.cos() * (az2 - az1).sin();
    let z = (po1.sin() * po2.sin()) + (po1.cos() * po2.cos() * (az2 - az1).cos());

    let angle_rad = x.hypot(y).atan2(z);
    Quantity::<Radian, S>::new(angle_rad).to::<Degree>()
}
