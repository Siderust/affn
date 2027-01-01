//! 2D affine geometry primitives.
//!
//! The planar API mirrors the Cartesian 3D affine rules in two dimensions:
//! positions are affine points, vectors are free vectors, and directions are
//! normalized frame-only vectors.
//!
//! ```compile_fail
//! use affn::planar::Position;
//! use affn::prelude::*;
//! use qtty::unit::Meter;
//!
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct Frame;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct Center;
//!
//! let a = Position::<Center, Frame, Meter>::new(1.0, 2.0);
//! let b = Position::<Center, Frame, Meter>::new(3.0, 4.0);
//! let _invalid = a + b;
//! ```

use core::marker::PhantomData;
use core::ops::{Add, Mul, Neg, Sub};

use crate::algebra::{Point2, Space, Vector2};
use crate::cartesian::{CenterParamsMismatchError, ExactPositionDifferenceError, PositionError};
use crate::centers::ReferenceCenter;
use crate::frames::ReferenceFrame;
use crate::ops::{Isometry2, Rotation2, Translation2};
use qtty::convert::{ConversionError, ScalarUnitConvert};
use qtty::length::LengthUnit;
use qtty::unit::UnitMul;
use qtty::{Exact, Quantity, Real, Scalar, Transcendental, Unit};

#[derive(Debug, Copy, Clone)]
struct PlanarSpace<C: ReferenceCenter, F: ReferenceFrame>(PhantomData<(C, F)>);

impl<C: ReferenceCenter, F: ReferenceFrame> Space for PlanarSpace<C, F> {}

#[derive(Debug, Copy, Clone)]
struct FrameSpace<F: ReferenceFrame>(PhantomData<F>);

impl<F: ReferenceFrame> Space for FrameSpace<F> {}

/// A free vector in a 2D frame.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Vector<F: ReferenceFrame, U: Unit, S: Scalar = f64> {
    xy: Vector2<FrameSpace<F>, U, S>,
}

/// A displacement vector in a 2D frame.
pub type Displacement<F, U, S = f64> = Vector<F, U, S>;

/// A velocity vector in a 2D frame.
pub type Velocity<F, U, S = f64> = Vector<F, U, S>;

/// A 2D affine point relative to a center and frame.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Position<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Scalar = f64> {
    xy: Point2<PlanarSpace<C, F>, U, S>,
    center_params: C::Params,
}

/// A normalized 2D direction.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Direction<F: ReferenceFrame, S: Real = f64> {
    xy: [S; 2],
    _frame: PhantomData<F>,
}

impl<F: ReferenceFrame, U: Unit, S: Scalar> Vector<F, U, S> {
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U, S>>>(x: T, y: T) -> Self {
        Self {
            xy: Vector2::new(x, y),
        }
    }

    #[inline]
    #[must_use]
    pub const fn from_array(components: [Quantity<U, S>; 2]) -> Self {
        Self {
            xy: Vector2::from_components(components),
        }
    }

    #[inline]
    #[must_use]
    pub fn x(&self) -> Quantity<U, S> {
        self.xy.x()
    }

    #[inline]
    #[must_use]
    pub fn y(&self) -> Quantity<U, S> {
        self.xy.y()
    }

    #[inline]
    #[must_use]
    pub const fn as_array(&self) -> &[Quantity<U, S>; 2] {
        self.xy.as_components()
    }

    #[inline]
    #[must_use]
    pub fn scale(&self, factor: S) -> Self {
        Self {
            xy: self.xy.scale(factor),
        }
    }

    #[inline]
    #[must_use]
    pub fn to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(&self) -> Vector<F, U2, S>
    where
        S: Real,
    {
        Vector {
            xy: self.xy.to_unit(),
        }
    }

    /// Converts under qtty's exact-by-default conversion policy.
    #[inline]
    pub fn try_to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(
        &self,
    ) -> Result<Vector<F, U2, S>, ConversionError>
    where
        S: ScalarUnitConvert,
    {
        Ok(Vector {
            xy: self.xy.try_to_unit()?,
        })
    }

    /// Relabels metadata without changing coordinates. The caller must establish
    /// that the components already use basis `F2`.
    #[inline]
    #[must_use]
    pub fn relabel_frame_unchecked<F2: ReferenceFrame>(self) -> Vector<F2, U, S> {
        Vector::new(self.x(), self.y())
    }
}

impl<F: ReferenceFrame, U: Unit, S: Real> Vector<F, U, S> {
    /// Euclidean magnitude via a hypot fold (avoids intermediate overflow).
    #[inline]
    #[must_use]
    pub fn magnitude(&self) -> Quantity<U, S> {
        Quantity::new(crate::components::norm([
            self.x().value(),
            self.y().value(),
        ]))
    }
}

impl<F: ReferenceFrame, U: Unit + UnitMul<U>, S: ScalarUnitConvert> Vector<F, U, S> {
    /// Squared magnitude in the product unit `U·U`.
    #[inline]
    #[must_use]
    pub fn magnitude_squared(&self) -> Quantity<<U as UnitMul<U>>::Output, S> {
        crate::components::dot_quantities(*self.as_array(), *self.as_array())
    }

    /// Dot product with another planar vector.
    #[inline]
    #[must_use]
    pub fn dot(&self, other: &Self) -> Quantity<<U as UnitMul<U>>::Output, S> {
        crate::components::dot_quantities(*self.as_array(), *other.as_array())
    }
}

impl<F: ReferenceFrame, U: Unit + UnitMul<U>, S: Exact + ScalarUnitConvert> Vector<F, U, S> {
    /// Computes an Exact dot product, reporting an unrepresentable product or
    /// partial sum as a qtty conversion error.
    #[inline]
    pub fn try_dot_exact(
        &self,
        other: &Self,
    ) -> Result<Quantity<<U as UnitMul<U>>::Output, S>, ConversionError> {
        crate::components::try_dot_exact(*self.as_array(), *other.as_array())
    }
}

impl<F: ReferenceFrame, U: Unit + UnitMul<U>, S: Real + ScalarUnitConvert> Vector<F, U, S> {
    /// Fallible dot product with checked multiply and finite accumulation.
    #[inline]
    pub fn try_dot(
        &self,
        other: &Self,
    ) -> Result<Quantity<<U as UnitMul<U>>::Output, S>, crate::NumericalError> {
        crate::components::try_dot_quantities(*self.as_array(), *other.as_array())
    }
}

impl<F: ReferenceFrame, U: LengthUnit, S: Real> Vector<F, U, S> {
    #[inline]
    pub fn normalize(&self) -> Result<Direction<F, S>, crate::NumericalError> {
        Direction::new(self.x().value(), self.y().value())
    }
}

impl<F: ReferenceFrame, U: Unit, S: Scalar> Add for Vector<F, U, S> {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self::Output {
        Self {
            xy: self.xy + rhs.xy,
        }
    }
}

forward_ref_binop! { impl[F: ReferenceFrame, U: Unit, S: Scalar] Add, add for Vector<F, U, S>, Vector<F, U, S> }

impl<F: ReferenceFrame, U: Unit, S: Scalar> Sub for Vector<F, U, S> {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self::Output {
        Self {
            xy: self.xy - rhs.xy,
        }
    }
}

forward_ref_binop! { impl[F: ReferenceFrame, U: Unit, S: Scalar] Sub, sub for Vector<F, U, S>, Vector<F, U, S> }

impl<F: ReferenceFrame, U: Unit, S: Scalar + Neg<Output = S>> Neg for Vector<F, U, S> {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self::Output {
        Self { xy: -self.xy }
    }
}

forward_ref_unop! { impl[F: ReferenceFrame, U: Unit, S: Scalar + Neg<Output = S>] Neg, neg for Vector<F, U, S> }

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Scalar> Position<C, F, U, S> {
    #[inline]
    #[must_use]
    pub fn new_with_params<T: Into<Quantity<U, S>>>(center_params: C::Params, x: T, y: T) -> Self {
        Self {
            xy: Point2::new(x, y),
            center_params,
        }
    }

    #[inline]
    #[must_use]
    pub fn center_params(&self) -> &C::Params {
        &self.center_params
    }

    /// Creates a position from typed Cartesian components and center context.
    #[inline]
    pub const fn from_array(center_params: C::Params, coordinates: [Quantity<U, S>; 2]) -> Self {
        Self {
            xy: Point2::from_coordinates(coordinates),
            center_params,
        }
    }

    /// Returns the typed Cartesian components.
    #[inline]
    pub const fn as_array(&self) -> &[Quantity<U, S>; 2] {
        self.xy.as_coordinates()
    }

    /// Computes a displacement after checking that both positions use the same center parameters.
    ///
    /// Component subtraction follows the scalar's ordinary arithmetic semantics.
    /// For recoverable numerical validation of distances, use [`Self::try_distance_to`].
    pub fn checked_sub(
        &self,
        rhs: &Self,
    ) -> Result<Displacement<F, U, S>, crate::cartesian::CenterParamsMismatchError> {
        if self.center_params != rhs.center_params {
            return Err(crate::cartesian::CenterParamsMismatchError {
                operation: "planar position subtraction",
            });
        }
        Ok(Vector::from_array((self.xy - rhs.xy).components()))
    }

    #[inline]
    #[must_use]
    pub fn x(&self) -> Quantity<U, S> {
        self.xy.x()
    }

    #[inline]
    #[must_use]
    pub fn y(&self) -> Quantity<U, S> {
        self.xy.y()
    }

    #[inline]
    #[must_use]
    pub fn to_unit<U2: LengthUnit>(&self) -> Position<C, F, U2, S>
    where
        S: Real,
        C::Params: Clone,
    {
        Position::new_with_params(self.center_params.clone(), self.x().to(), self.y().to())
    }

    /// Converts under qtty's exact-by-default conversion policy.
    #[inline]
    pub fn try_to_unit<U2: LengthUnit>(&self) -> Result<Position<C, F, U2, S>, ConversionError>
    where
        S: ScalarUnitConvert,
        C::Params: Clone,
    {
        let [x, y] = crate::components::try_to_unit([self.x(), self.y()])?;
        Ok(Position::new_with_params(self.center_params.clone(), x, y))
    }

    /// Relabels metadata without changing coordinates. The caller must establish
    /// that the components already use basis `F2`.
    #[inline]
    #[must_use]
    pub fn relabel_frame_unchecked<F2: ReferenceFrame>(self) -> Position<C, F2, U, S>
    where
        C::Params: Clone,
    {
        Position::new_with_params(self.center_params.clone(), self.x(), self.y())
    }
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Exact> Position<C, F, U, S> {
    /// Translates this point by an Exact displacement, checking each sum.
    pub fn try_add_exact(&self, rhs: &Displacement<F, U, S>) -> Result<Self, ConversionError> {
        Ok(Self {
            xy: self
                .xy
                .try_add_exact(Vector2::from_components(*rhs.as_array()))?,
            center_params: self.center_params.clone(),
        })
    }

    /// Translates this point backwards by an Exact displacement, checking each difference.
    pub fn try_sub_vector_exact(
        &self,
        rhs: &Displacement<F, U, S>,
    ) -> Result<Self, ConversionError> {
        Ok(Self {
            xy: self
                .xy
                .try_sub_vector_exact(Vector2::from_components(*rhs.as_array()))?,
            center_params: self.center_params.clone(),
        })
    }

    /// Computes an Exact displacement after checking that the center parameters match.
    pub fn try_sub_exact(
        &self,
        rhs: &Self,
    ) -> Result<Displacement<F, U, S>, ExactPositionDifferenceError> {
        if self.center_params != rhs.center_params {
            return Err(ExactPositionDifferenceError::CenterMismatch(
                CenterParamsMismatchError {
                    operation: "planar try_sub_exact (Position - Position)",
                },
            ));
        }
        self.xy
            .try_sub_exact(rhs.xy)
            .map(|delta| Vector::from_array(delta.components()))
            .map_err(ExactPositionDifferenceError::Arithmetic)
    }
}

impl<C: ReferenceCenter<Params = ()>, F: ReferenceFrame, U: LengthUnit, S: Real>
    Position<C, F, U, S>
{
    /// Computes the Euclidean distance between two points in the same static
    /// center, frame, and unit.
    ///
    /// Like the magnitude of the displacement, this follows the scalar's
    /// arithmetic semantics and can yield a non-finite floating-point result.
    /// Use [`Self::try_distance_to`] for numeric validation or runtime centers.
    #[inline]
    #[must_use]
    pub fn distance_to(&self, other: &Self) -> Quantity<U, S> {
        (self - other).magnitude()
    }
}

impl<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real> Position<C, F, U, S> {
    /// Computes Euclidean distance with the same unit and scalar.
    ///
    /// Reports mismatched center parameters, non-finite inputs, and differences
    /// or distances outside the representable range.
    pub fn try_distance_to(&self, other: &Self) -> Result<Quantity<U, S>, PositionError> {
        if self.center_params != other.center_params {
            return Err(PositionError::CenterMismatch(CenterParamsMismatchError {
                operation: "try_distance_to",
            }));
        }
        let delta = crate::components::finite_difference(*other.as_array(), *self.as_array())?;
        let distance = Vector::<F, U, S>::from_array(delta).magnitude();
        if !distance.is_finite() {
            return Err(crate::NumericalError::OutOfRange.into());
        }
        Ok(distance)
    }

    /// Radial distance from the origin using a hypot fold.
    #[inline]
    #[must_use]
    pub fn distance(&self) -> Quantity<U, S> {
        Quantity::new(crate::components::norm([
            self.x().value(),
            self.y().value(),
        ]))
    }
}

impl<C, F, U, S> Position<C, F, U, S>
where
    C: ReferenceCenter<Params = ()>,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Scalar,
{
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U, S>>>(x: T, y: T) -> Self {
        Self::new_with_params((), x, y)
    }
}

impl<C, F, U, S> Sub for Position<C, F, U, S>
where
    C: ReferenceCenter<Params = ()>,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Scalar,
{
    type Output = Displacement<F, U, S>;

    #[inline]
    fn sub(self, rhs: Self) -> Self::Output {
        Vector::from_array((self.xy - rhs.xy).components())
    }
}

forward_ref_binop! {
    impl[C, F, U, S] Sub, sub for Position<C, F, U, S>, Position<C, F, U, S>
    where (
        C: ReferenceCenter<Params = ()>,
        F: ReferenceFrame,
        U: LengthUnit,
        S: Scalar,
    )
}

impl<C, F, U, S> Add<Displacement<F, U, S>> for Position<C, F, U, S>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Scalar,
    C::Params: Clone,
{
    type Output = Self;

    #[inline]
    fn add(self, rhs: Displacement<F, U, S>) -> Self::Output {
        Self {
            xy: self.xy + Vector2::from_components(*rhs.as_array()),
            center_params: self.center_params.clone(),
        }
    }
}

forward_ref_binop! {
    impl[C, F, U, S] Add, add for Position<C, F, U, S>, Displacement<F, U, S>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        S: Scalar,
        C::Params: Copy,
    )
}

impl<C, F, U, S> Sub<Displacement<F, U, S>> for Position<C, F, U, S>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Scalar,
    C::Params: Clone,
{
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Displacement<F, U, S>) -> Self::Output {
        Self {
            xy: self.xy - Vector2::from_components(*rhs.as_array()),
            center_params: self.center_params.clone(),
        }
    }
}

forward_ref_binop! {
    impl[C, F, U, S] Sub, sub for Position<C, F, U, S>, Displacement<F, U, S>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        S: Scalar,
        C::Params: Copy,
    )
}

impl<F: ReferenceFrame, S: Real> Direction<F, S> {
    /// Normalizes finite, nonzero components.
    #[inline]
    pub fn new(x: S, y: S) -> Result<Self, crate::NumericalError> {
        crate::numerical::normalize([x, y]).map(Self::from_unit_components)
    }

    /// Validates that finite components have unit norm within a Real tolerance.
    #[inline]
    pub fn new_unit(x: S, y: S) -> Result<Self, crate::NumericalError> {
        if !x.is_finite() || !y.is_finite() {
            return Err(crate::NumericalError::NonFiniteInput);
        }
        let tol = crate::numerical::tolerance::<S>(1e-10, 16.0);
        if (x.hypot(y) - S::ONE).abs() > tol {
            return Err(crate::NumericalError::InvalidCoordinates);
        }
        Ok(Self::from_unit_components([x, y]))
    }

    pub(crate) fn from_unit_components(xy: [S; 2]) -> Self {
        Self {
            xy,
            _frame: PhantomData,
        }
    }

    #[inline]
    #[must_use]
    pub fn x(&self) -> S {
        self.xy[0]
    }

    #[inline]
    #[must_use]
    pub fn y(&self) -> S {
        self.xy[1]
    }

    #[inline]
    #[must_use]
    pub fn angle(self) -> Quantity<qtty::unit::Radian, S>
    where
        S: Transcendental,
    {
        Quantity::new(self.y().atan2(self.x()))
    }

    #[inline]
    #[must_use]
    pub fn scale<U: LengthUnit>(&self, magnitude: Quantity<U, S>) -> Displacement<F, U, S> {
        Displacement::new(
            Quantity::new(magnitude.value() * self.x()),
            Quantity::new(magnitude.value() * self.y()),
        )
    }

    /// Constructs a point at a finite, nonnegative radius along the direction.
    /// Zero radius returns the center.
    pub fn position<C: ReferenceCenter<Params = ()>, U: LengthUnit>(
        &self,
        radius: Quantity<U, S>,
    ) -> Result<Position<C, F, U, S>, crate::NumericalError> {
        self.position_with_params((), radius)
    }

    /// Constructs a radial point with explicit center parameters.
    pub fn position_with_params<C: ReferenceCenter, U: LengthUnit>(
        &self,
        center_params: C::Params,
        radius: Quantity<U, S>,
    ) -> Result<Position<C, F, U, S>, crate::NumericalError> {
        crate::numerical::validate_radius(radius.value())?;
        let [x, y] = *self.scale(radius).as_array();
        if !x.value().is_finite() || !y.value().is_finite() {
            return Err(crate::NumericalError::OutOfRange);
        }
        Ok(Position::new_with_params(center_params, x, y))
    }
}

impl<F: ReferenceFrame, U: Unit, S: Real> Mul<Vector<F, U, S>> for Rotation2<S> {
    type Output = Vector<F, U, S>;

    #[inline]
    fn mul(self, rhs: Vector<F, U, S>) -> Self::Output {
        let [x, y] = self.apply_array([rhs.x().value(), rhs.y().value()]);
        Vector::new(Quantity::new(x), Quantity::new(y))
    }
}

forward_ref_binop! { impl[F: ReferenceFrame, U: Unit, S: Real] Mul, mul for Rotation2<S>, Vector<F, U, S> }

impl<F: ReferenceFrame, S: Real> Mul<Direction<F, S>> for Rotation2<S> {
    type Output = Direction<F, S>;

    #[inline]
    fn mul(self, rhs: Direction<F, S>) -> Self::Output {
        let [x, y] = self.apply_array([rhs.x(), rhs.y()]);
        Direction::from_unit_components([x, y])
    }
}

forward_ref_binop! { impl[F: ReferenceFrame, S: Real] Mul, mul for Rotation2<S>, Direction<F, S> }

impl<C, F, U, S> Mul<Position<C, F, U, S>> for Rotation2<S>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Real,
    C::Params: Clone,
{
    type Output = Position<C, F, U, S>;

    #[inline]
    fn mul(self, rhs: Position<C, F, U, S>) -> Self::Output {
        let [x, y] = self.apply_array([rhs.x().value(), rhs.y().value()]);
        Position::new_with_params(
            rhs.center_params.clone(),
            Quantity::new(x),
            Quantity::new(y),
        )
    }
}

forward_ref_binop! {
    impl[C, F, U, S] Mul, mul for Rotation2<S>, Position<C, F, U, S>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        S: Real,
        C::Params: Copy,
    )
}

impl<C, F, U, S> Mul<Position<C, F, U, S>> for Translation2<U, S>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Real,
    C::Params: Clone,
{
    type Output = Result<Position<C, F, U, S>, crate::NumericalError>;

    #[inline]
    fn mul(self, rhs: Position<C, F, U, S>) -> Self::Output {
        let [x, y] = self.apply_array([rhs.x().value(), rhs.y().value()])?;
        Ok(Position::new_with_params(
            rhs.center_params.clone(),
            Quantity::new(x),
            Quantity::new(y),
        ))
    }
}

forward_ref_binop! {
    impl[C, F, U, S] Mul, mul for Translation2<U, S>, Position<C, F, U, S>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        S: Real,
        C::Params: Copy,
    )
}

impl<C, F, U, S> Mul<Position<C, F, U, S>> for Isometry2<U, S>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Real,
    C::Params: Clone,
{
    type Output = Result<Position<C, F, U, S>, crate::NumericalError>;

    #[inline]
    fn mul(self, rhs: Position<C, F, U, S>) -> Self::Output {
        let [x, y] = self.apply_point([rhs.x().value(), rhs.y().value()])?;
        Ok(Position::new_with_params(
            rhs.center_params.clone(),
            Quantity::new(x),
            Quantity::new(y),
        ))
    }
}

forward_ref_binop! {
    impl[C, F, U, S] Mul, mul for Isometry2<U, S>, Position<C, F, U, S>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        S: Real,
        C::Params: Copy,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};
    use qtty::angular::Radians;
    use qtty::unit::Meter;
    use qtty::Quantity;

    #[derive(Debug, Copy, Clone, ReferenceFrame)]
    struct TestFrame;

    #[derive(Debug, Copy, Clone, ReferenceCenter)]
    struct TestCenter;

    #[test]
    fn affine_position_ops() {
        let a = Position::<TestCenter, TestFrame, Meter>::new(1.0, 2.0);
        let b = Position::<TestCenter, TestFrame, Meter>::new(4.0, 6.0);
        let d = b - a;
        assert_eq!(d.x(), Quantity::<Meter>::new(3.0));
        assert_eq!(d.y(), Quantity::<Meter>::new(4.0));
        let c = a + d;
        assert_eq!(c.x(), Quantity::<Meter>::new(4.0));
        assert_eq!(c.y(), Quantity::<Meter>::new(6.0));
    }

    #[test]
    fn rotation_translation_isometry() {
        let p = Position::<TestCenter, TestFrame, Meter>::new(1.0, 0.0);
        let rotated =
            Rotation2::from_angle(Radians::new(core::f64::consts::FRAC_PI_2)).unwrap() * p;
        assert!(rotated.x().value().abs() < 1e-12);
        assert!((rotated.y().value() - 1.0).abs() < 1e-12);

        let iso = Isometry2::new(
            Rotation2::from_angle(Radians::new(core::f64::consts::FRAC_PI_2)).unwrap(),
            Translation2::<Meter>::new(1.0, 2.0).unwrap(),
        );
        let result = (iso * p).unwrap();
        assert!((result.x().value() - 1.0).abs() < 1e-12);
        assert!((result.y().value() - 3.0).abs() < 1e-12);
    }

    #[test]
    fn direction_normalizes_and_scales() {
        let dir = Direction::<TestFrame>::new(3.0, 4.0).unwrap();
        assert!((dir.x() - 0.6).abs() < 1e-12);
        assert!((dir.y() - 0.8).abs() < 1e-12);
        let displacement = dir.scale(Quantity::<Meter>::new(10.0));
        assert!((displacement.x().value() - 6.0).abs() < 1e-12);
        assert!((displacement.y().value() - 8.0).abs() < 1e-12);
    }

    #[test]
    fn vector_arithmetic() {
        let a = Vector::<TestFrame, Meter>::new(1.0, 2.0);
        let b = Vector::<TestFrame, Meter>::new(3.0, 4.0);
        let sum = a + b;
        assert_eq!(sum.x(), Quantity::<Meter>::new(4.0));
        assert_eq!(sum.y(), Quantity::<Meter>::new(6.0));
        let diff = b - a;
        assert_eq!(diff.x(), Quantity::<Meter>::new(2.0));
        assert_eq!(diff.y(), Quantity::<Meter>::new(2.0));
        let neg = -a;
        assert_eq!(neg.x(), Quantity::<Meter>::new(-1.0));
        assert_eq!(neg.y(), Quantity::<Meter>::new(-2.0));
    }

    #[test]
    fn vector_from_components() {
        use qtty::unit::Meter;
        let qs = [Quantity::<Meter>::new(5.0), Quantity::<Meter>::new(-3.0)];
        let v = Vector::<TestFrame, Meter>::from_array(qs);
        assert_eq!(v.as_array()[0], Quantity::<Meter>::new(5.0));
        assert_eq!(v.as_array()[1], Quantity::<Meter>::new(-3.0));
    }

    #[test]
    fn vector_magnitude() {
        let v = Vector::<TestFrame, Meter>::new(3.0, 4.0);
        assert!((v.magnitude().value() - 5.0).abs() < 1e-12);
    }

    #[test]
    fn vector_scale() {
        let v = Vector::<TestFrame, Meter>::new(1.0, 2.0);
        let scaled = v.scale(3.0);
        assert_eq!(scaled.x(), Quantity::<Meter>::new(3.0));
        assert_eq!(scaled.y(), Quantity::<Meter>::new(6.0));
    }

    #[test]
    fn vector_to_unit() {
        use qtty::unit::Kilometer;
        let v = Vector::<TestFrame, Meter>::new(1000.0, 2000.0);
        let vkm: Vector<TestFrame, Kilometer> = v.to_unit();
        assert!((vkm.x().value() - 1.0).abs() < 1e-10);
        assert!((vkm.y().value() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn vector_relabel_frame_unchecked() {
        #[derive(Debug, Copy, Clone, ReferenceFrame)]
        struct OtherFrame;
        let v = Vector::<TestFrame, Meter>::new(1.0, 2.0);
        let v2: Vector<OtherFrame, Meter> = v.relabel_frame_unchecked();
        assert_eq!(v2.x(), Quantity::<Meter>::new(1.0));
    }

    #[test]
    fn vector_normalize_zero_returns_none() {
        let v = Vector::<TestFrame, Meter>::new(0.0, 0.0);
        assert!(v.normalize().is_err());
    }

    #[test]
    fn vector_normalize_nonzero() {
        let v = Vector::<TestFrame, Meter>::new(3.0, 4.0);
        let dir = v.normalize().unwrap();
        assert!((dir.x() - 0.6).abs() < 1e-12);
        assert!((dir.y() - 0.8).abs() < 1e-12);
    }

    #[test]
    fn position_distance() {
        let p = Position::<TestCenter, TestFrame, Meter>::new(3.0, 4.0);
        assert!((p.distance().value() - 5.0).abs() < 1e-12);
    }

    #[test]
    fn position_to_unit() {
        use qtty::unit::Kilometer;
        let p = Position::<TestCenter, TestFrame, Meter>::new(1000.0, 2000.0);
        let pkm: Position<TestCenter, TestFrame, Kilometer> = p.to_unit();
        assert!((pkm.x().value() - 1.0).abs() < 1e-10);
        assert!((pkm.y().value() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn position_relabel_frame_unchecked() {
        #[derive(Debug, Copy, Clone, ReferenceFrame)]
        struct OtherFrame;
        let p = Position::<TestCenter, TestFrame, Meter>::new(1.0, 2.0);
        let p2: Position<TestCenter, OtherFrame, Meter> = p.relabel_frame_unchecked();
        assert_eq!(p2.x(), Quantity::<Meter>::new(1.0));
    }

    #[test]
    fn position_sub_displacement() {
        let p = Position::<TestCenter, TestFrame, Meter>::new(5.0, 6.0);
        let d = Vector::<TestFrame, Meter>::new(1.0, 2.0);
        let result = p - d;
        assert_eq!(result.x(), Quantity::<Meter>::new(4.0));
        assert_eq!(result.y(), Quantity::<Meter>::new(4.0));
    }

    #[test]
    fn direction_try_new_zero_returns_none() {
        assert!(Direction::<TestFrame>::new(0.0, 0.0).is_err());
    }

    #[test]
    fn direction_new_unit() {
        let dir = Direction::<TestFrame>::new_unit(1.0, 0.0).unwrap();
        assert_eq!(dir.x(), 1.0);
        assert_eq!(dir.y(), 0.0);
    }

    #[test]
    fn direction_angle() {
        let dir = Direction::<TestFrame>::new(1.0, 0.0).unwrap();
        assert!((dir.angle().value()).abs() < 1e-12);
        let dir_up = Direction::<TestFrame>::new(0.0, 1.0).unwrap();
        assert!((dir_up.angle().value() - core::f64::consts::FRAC_PI_2).abs() < 1e-12);
    }

    #[test]
    fn rotation2_mul_vector() {
        let r = Rotation2::from_angle(Radians::new(core::f64::consts::FRAC_PI_2)).unwrap();
        let v = Vector::<TestFrame, Meter>::new(1.0, 0.0);
        let rv = r * v;
        assert!(rv.x().value().abs() < 1e-12);
        assert!((rv.y().value() - 1.0).abs() < 1e-12);
    }

    #[test]
    fn rotation2_mul_direction() {
        let r = Rotation2::from_angle(Radians::new(core::f64::consts::FRAC_PI_2)).unwrap();
        let d = Direction::<TestFrame>::new(1.0, 0.0).unwrap();
        let rd = r * d;
        assert!(rd.x().abs() < 1e-12);
        assert!((rd.y() - 1.0).abs() < 1e-12);
    }

    #[test]
    fn translation2_mul_position() {
        let t = Translation2::<Meter>::new(3.0, 4.0).unwrap();
        let p = Position::<TestCenter, TestFrame, Meter>::new(1.0, 2.0);
        let result = (t * p).unwrap();
        assert_eq!(result.x(), Quantity::<Meter>::new(4.0));
        assert_eq!(result.y(), Quantity::<Meter>::new(6.0));
    }

    #[test]
    fn position_with_params() {
        #[derive(Debug, Copy, Clone, ReferenceCenter)]
        #[center(params = u32)]
        struct ParamCenter;
        let p = Position::<ParamCenter, TestFrame, Meter>::new_with_params(42u32, 1.0f64, 2.0f64);
        assert_eq!(*p.center_params(), 42u32);
    }
}
