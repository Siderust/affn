use qtty::{length::LengthUnit, unit::Radian, Quantity, Real, Transcendental};

use crate::cartesian::{Direction, Position};
use crate::spherical::Sphere;
use crate::{ReferenceCenter, ReferenceFrame};

use super::GeodesicRegionError;

/// A closed geodesic disk on a sphere.
///
/// The cap includes every surface point whose central angle from the cap
/// center is at most its angular radius. A zero radius gives one point, and
/// a radius of π radians gives the whole sphere.
///
/// The cap and polygon must use the same frame.
///
/// ```compile_fail,E0308
/// use affn::qtty::unit::Meter;
/// use affn::spherical::region::{GeodesicPolygon, SphericalCap};
/// use affn::DeriveReferenceFrame;
///
/// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
/// struct Frame;
/// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
/// struct OtherFrame;
///
/// fn intersects(
///     polygon: &GeodesicPolygon<(), Frame, Meter>,
///     cap: &SphericalCap<(), OtherFrame, Meter>,
/// ) {
///     polygon.intersects_cap(cap).unwrap();
/// }
/// ```
#[derive(Debug, Clone)]
pub struct SphericalCap<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real = f64> {
    sphere: Sphere<C, F, U, S>,
    center: Direction<F, S>,
    angular_radius: Quantity<Radian, S>,
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real> SphericalCap<C, F, U, S> {
    /// Returns the reference sphere.
    pub fn sphere(&self) -> &Sphere<C, F, U, S> {
        &self.sphere
    }

    /// Returns the cap radius as a central angle in radians.
    pub fn angular_radius(&self) -> Quantity<Radian, S> {
        self.angular_radius
    }

    pub(super) fn center_direction(&self) -> [S; 3] {
        self.center.as_array()
    }
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Transcendental>
    SphericalCap<C, F, U, S>
{
    /// Constructs a cap from a surface position and a radius in `[0, π]` radians.
    ///
    /// # Errors
    ///
    /// The center must satisfy [`Sphere::outward_normal`]. A non-finite angle
    /// returns [`GeodesicRegionError::NonFiniteInput`]. A finite angle outside
    /// the allowed interval returns [`GeodesicRegionError::InvalidCapRadius`].
    pub fn try_new(
        sphere: &Sphere<C, F, U, S>,
        center: &Position<C, F, U, S>,
        angular_radius: Quantity<Radian, S>,
    ) -> Result<Self, GeodesicRegionError> {
        let angle = angular_radius.value();
        if !angle.is_finite() {
            return Err(GeodesicRegionError::NonFiniteInput);
        }
        if angle < S::ZERO || angle > S::from_f64(core::f64::consts::PI) {
            return Err(GeodesicRegionError::InvalidCapRadius);
        }
        Ok(Self {
            sphere: sphere.clone(),
            center: sphere.outward_normal(center)?,
            angular_radius,
        })
    }
}
