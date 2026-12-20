//! Centered spherical reference surfaces.

use core::marker::PhantomData;

use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Transcendental};

use crate::cartesian::{CenterParamsMismatchError, Direction, Position, PositionError};
use crate::numerical::{epsilon, validate_radius};
use crate::{NumericalError, ReferenceCenter, ReferenceFrame};

/// A reference sphere with a finite positive radius `R`, centered at the origin
/// identified by `C` and its runtime parameters. Cartesian components use the
/// axes of `F`, the length unit `U`, and the scalar `S` (`f32` or `f64`).
///
/// The surface satisfies `‖p‖ = R`. On this sphere the outward unit normal is
/// the outward radial direction `p/‖p‖`, and inward (nadir) is its opposite.
/// Projection explicitly accepts points off the surface. Normals and distances
/// require surface membership, tested as `|‖p/R‖ − 1| ≤ 8ε`, where `ε` is the
/// scalar's machine epsilon. The allowance covers rounding in three component
/// divisions and a three-dimensional norm, including coordinates rounded by
/// projection or unit conversion. It is a floating-point allowance in relative
/// radius, independent of the selected unit.
///
/// For mixed units, explicitly convert positions with
/// [`Position::try_to_unit`] before using the surface. The kernels use native
/// scalar arithmetic and require neither allocation nor the standard library.
///
/// # Static compatibility
///
/// A position in a different frame requires an explicit frame transformation.
///
/// ```compile_fail,E0308
/// use affn::{Position, ReferenceFrame, spherical::Sphere, qtty::{Quantity, unit::Meter}};
/// #[derive(Debug, Copy, Clone)]
/// struct OtherFrame;
/// impl ReferenceFrame for OtherFrame {
///     fn frame_name() -> &'static str { "other" }
/// }
/// #[derive(Debug, Copy, Clone, affn::DeriveReferenceFrame)]
/// struct Frame;
/// let sphere = Sphere::<(), Frame, Meter>::try_new((), Quantity::new(1.0)).unwrap();
/// let point = Position::<(), OtherFrame, Meter>::new(1.0, 0.0, 0.0);
/// sphere.project_radially(&point).unwrap();
/// ```
///
/// A position with a different center requires an explicit change of origin.
///
/// ```compile_fail,E0308
/// use affn::{Position, ReferenceCenter, spherical::Sphere, qtty::{Quantity, unit::Meter}};
/// #[derive(Debug, Copy, Clone)]
/// struct OtherCenter;
/// impl ReferenceCenter for OtherCenter {
///     type Params = ();
///     fn center_name() -> &'static str { "other" }
/// }
/// #[derive(Debug, Copy, Clone, affn::DeriveReferenceFrame)]
/// struct Frame;
/// let sphere = Sphere::<(), Frame, Meter>::try_new((), Quantity::new(1.0)).unwrap();
/// let point = Position::<OtherCenter, Frame, Meter>::new(1.0, 0.0, 0.0);
/// sphere.outward_normal(&point).unwrap();
/// ```
///
/// ```compile_fail,E0308
/// use affn::{spherical::Sphere, qtty::{Quantity, unit::{Meter, Second}}};
/// let duration = Quantity::<Second>::new(1.0);
/// #[derive(Debug, Copy, Clone, affn::DeriveReferenceFrame)]
/// struct Frame;
/// Sphere::<(), Frame, Meter>::try_new((), duration).unwrap();
/// ```
///
/// ```compile_fail,E0277
/// use affn::{spherical::Sphere, qtty::{Quantity, unit::Meter}};
/// #[derive(Debug, Copy, Clone, affn::DeriveReferenceFrame)]
/// struct Frame;
/// Sphere::<(), Frame, Meter, i32>::try_new((), Quantity::new(1)).unwrap();
/// ```
#[derive(Debug, Clone)]
pub struct Sphere<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real = f64> {
    center_params: C::Params,
    radius: Quantity<U, S>,
    frame: PhantomData<F>,
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real> Sphere<C, F, U, S> {
    /// Creates a sphere at the given center with the supplied typed radius.
    ///
    /// Returns [`NumericalError::NonFiniteInput`] for NaN or infinity and
    /// [`NumericalError::InvalidCoordinates`] for a nonpositive radius.
    /// Center parameters are supplied explicitly, including `()` for static
    /// centers. Their equality semantics are defined by `C::Params`.
    pub fn try_new(
        center_params: C::Params,
        radius: Quantity<U, S>,
    ) -> Result<Self, NumericalError> {
        validate_radius(radius.value())?;
        if radius.value() == S::ZERO {
            return Err(NumericalError::InvalidCoordinates);
        }
        Ok(Self {
            center_params,
            radius,
            frame: PhantomData,
        })
    }

    /// Returns the positive radius in unit `U` and scalar `S`.
    pub fn radius(&self) -> Quantity<U, S> {
        self.radius
    }

    /// Returns the parameters identifying the sphere's center.
    pub fn center_params(&self) -> &C::Params {
        &self.center_params
    }

    /// Intersects the ray from the center through `point` with the sphere.
    ///
    /// Computes `R (p/‖p‖)` for finite nonzero positions inside, outside, or on
    /// the sphere, preserving the position's center, frame, unit, and scalar.
    /// The direction is scaled before normalization, so the input norm itself
    /// need not be representable. Repeated projection agrees up to rounding.
    ///
    /// # Errors
    ///
    /// Returns [`PositionError::CenterMismatch`] for unequal center parameters,
    /// [`NumericalError::NonFiniteInput`] for non-finite components, and
    /// [`NumericalError::ZeroVector`] at the center, where the ray is undefined.
    /// Returns [`NumericalError::OutOfRange`] if the output fails the relative
    /// radius contract or its recovered unit direction differs by more than
    /// `8ε` in any component. This can occur for very small subnormal radii.
    pub fn project_radially(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<Position<C, F, U, S>, PositionError> {
        let radial = self.radial_direction(point, "project_radially")?;
        let projected = radial.position_with_params(point.center_params().clone(), self.radius)?;
        let recovered = projected
            .direction()
            .map_err(|_| NumericalError::OutOfRange)?;
        if !self.has_surface_radius(&projected)
            || radial
                .as_array()
                .into_iter()
                .zip(recovered.as_array())
                .any(|(a, b)| (a - b).abs() > Self::roundoff())
        {
            return Err(NumericalError::OutOfRange.into());
        }
        Ok(projected)
    }

    /// Returns the outward unit surface normal, `p/‖p‖`, in frame `F`.
    ///
    /// Returns [`PositionError::CenterMismatch`] for unequal center parameters,
    /// [`NumericalError::NonFiniteInput`] for non-finite coordinates,
    /// [`NumericalError::ZeroVector`] at the center, and
    /// [`NumericalError::InvalidCoordinates`] outside the surface radius
    /// allowance. For an arbitrary radial direction, use [`Position::direction`].
    pub fn outward_normal(
        &self,
        point: &Position<C, F, U, S>,
    ) -> Result<Direction<F, S>, PositionError> {
        self.surface_direction(point, "outward_normal")
    }

    /// Returns the inward unit normal, `−p/‖p‖`, at a surface point.
    ///
    /// This is geometric nadir on a sphere. It has the same error conditions
    /// as [`Self::outward_normal`]. For spherical nadir from a finite off-surface
    /// position, negate its [`Position::direction`] or explicitly project first.
    pub fn nadir(&self, point: &Position<C, F, U, S>) -> Result<Direction<F, S>, PositionError> {
        Ok(-self.surface_direction(point, "nadir")?)
    }

    fn radial_direction(
        &self,
        point: &Position<C, F, U, S>,
        operation: &'static str,
    ) -> Result<Direction<F, S>, PositionError> {
        if self.center_params() != point.center_params() {
            return Err(PositionError::CenterMismatch(CenterParamsMismatchError {
                operation,
            }));
        }
        Ok(point.direction()?)
    }

    fn surface_direction(
        &self,
        point: &Position<C, F, U, S>,
        operation: &'static str,
    ) -> Result<Direction<F, S>, PositionError> {
        let direction = self.radial_direction(point, operation)?;
        if !self.has_surface_radius(point) {
            return Err(NumericalError::InvalidCoordinates.into());
        }
        Ok(direction)
    }

    fn has_surface_radius(&self, point: &Position<C, F, U, S>) -> bool {
        // Scale by R before taking the norm to handle radii near either end
        // of the scalar's range, including when a component/R overflows.
        let relative = point
            .as_array()
            .map(|component| component.value() / self.radius.value());
        (crate::components::norm(relative) - S::ONE).abs() <= Self::roundoff()
    }

    fn roundoff() -> S {
        S::from_f64(8.0) * epsilon::<S>()
    }
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Transcendental> Sphere<C, F, U, S> {
    /// Returns the shortest [great-circle] distance between two surface points
    /// in unit `U`. The length is `R θ`, with `θ` the unsigned central angle
    /// in radians computed with [`Direction::angular_separation`].
    ///
    /// The cross-product norm and dot product feed `atan2`, retaining angular
    /// information when the dot product alone rounds to ±1. Angles comparable
    /// to component rounding can lose relative precision and very small
    /// separations can round to zero. Coincident points have distance zero.
    /// Antipodal points have distance `πR` and infinitely many shortest paths.
    ///
    /// # Errors
    ///
    /// Each point must satisfy the domain of [`Self::outward_normal`].
    /// Returns [`NumericalError::OutOfRange`] if the length overflows or a
    /// nonzero computed angle yields a length that underflows to zero.
    ///
    /// [great-circle]: https://mathworld.wolfram.com/GreatCircle.html
    pub fn geodesic_distance(
        &self,
        from: &Position<C, F, U, S>,
        to: &Position<C, F, U, S>,
    ) -> Result<Quantity<U, S>, PositionError> {
        let from = self.surface_direction(from, "geodesic_distance")?;
        let to = self.surface_direction(to, "geodesic_distance")?;
        let angle = from.angular_separation(&to).value();
        Ok(self.arc_length(angle)?)
    }

    pub(super) fn arc_length(&self, angle: S) -> Result<Quantity<U, S>, NumericalError> {
        let distance = self.radius * angle;
        if !distance.value().is_finite() || (angle != S::ZERO && distance.value() == S::ZERO) {
            return Err(NumericalError::OutOfRange);
        }
        Ok(distance)
    }
}
