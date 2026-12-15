//! # Affine Operators Module
//!
//! This module provides pure mathematical operators for geometric transformations.
//! All types are domain-agnostic and contain no astronomy-specific vocabulary.
//!
//! ## Design Philosophy
//!
//! Operators in this module are:
//! - **Pure**: They perform only mathematical operations, no time-dependence or model selection.
//! - **Allocation-free**: All operations use stack-allocated storage.
//! - **Inline-friendly**: Heavily annotated with `#[inline]` for optimal performance.
//!
//! ## Operator Types
//!
//! - [`Rotation3`], [`UnitQuaternion`], [`AxisAngle`]: Equivalent forms of proper 3D rotations.
//!   [`UnitQuaternion::slerp`](UnitQuaternion::slerp) provides shortest-path
//!   geodesic interpolation without requiring the `alloc` interpolation module.
//! - [`Translation3`]: A translation vector for pure center shifts.
//! - [`Isometry3`]: Combines rotation and translation for rigid body transforms.
//!
//! Operators carry a trailing real scalar `S` (default `f64`). Algebraic
//! application, composition and inversion require only [`Real`]; angle
//! constructors additionally require [`qtty::Transcendental`].
//!
//! ## Unit-Aware Operations
//!
//! All operators integrate seamlessly with [`qtty`] typed quantities and `affn`'s
//! coordinate types. The following `Mul` implementations are provided for each
//! operator:
//!
//! | Operand | Result | Use case |
//! |---------|--------|----------|
//! | `[Quantity<U, S>; 3]` | `[Quantity<U, S>; 3]` | Raw typed array rotation |
//! | `XYZ<Quantity<U, S>>` | `XYZ<Quantity<U, S>>` | Internal storage rotation |
//! | `Position<C, F, U, S>` | `Position<C, F, U, S>` | Rotate/translate an affine point |
//! | `Vector<F, U, S>` | `Vector<F, U, S>` | Rotate a free vector (rotation only) |
//! | `Direction<F, S>` | `Direction<F, S>` | Rotate a unit direction (rotation only) |
//!
//! These operators preserve frame and center tags and the operand scalar.
//! Use a typed [reference transform](crate::transform) to change the reference context.
//!
//! **Note**: translations apply to affine points (positions), not to free vectors
//! like directions.

mod isometry;
mod isometry2;
mod rotation;
mod rotation2;
mod rotation_repr;
mod translation;
mod translation2;

pub use isometry::Isometry3;
pub use isometry2::Isometry2;
pub use rotation::Rotation3;
pub use rotation2::Rotation2;
pub use rotation_repr::{AxisAngle, UnitQuaternion};
pub use translation::Translation3;
pub use translation2::Translation2;

use crate::cartesian::xyz::XYZ;
use crate::cartesian::{Direction, Position, Vector};
use crate::centers::ReferenceCenter;
use crate::frames::ReferenceFrame;
use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Unit};

/// Converts a finite offset and rejects overflow or underflow to zero.
fn convert_offset<U, V, S, const N: usize>(source: [S; N]) -> Result<[S; N], crate::NumericalError>
where
    U: Unit,
    V: Unit<Dim = U::Dim, Kind = U::Kind>,
    S: Real,
{
    let values =
        crate::components::to_unit(source.map(Quantity::<U, S>::new)).map(Quantity::<V, S>::value);
    if source
        .iter()
        .zip(values)
        .any(|(&from, to)| from != S::ZERO && to == S::ZERO)
    {
        return Err(crate::NumericalError::OutOfRange);
    }
    Ok(values)
}

// =============================================================================
// Quantity-array and XYZ impls
// =============================================================================

/// Generates `Mul<[Quantity<U, S>; 3]>` and `Mul<XYZ<Quantity<U, S>>>` for rotations.
macro_rules! impl_quantity_mul {
    ($OpType:ident, $apply_fn:ident, $apply_xyz_fn:ident) => {
        impl<U: Unit, S: Real> core::ops::Mul<[Quantity<U, S>; 3]> for $OpType<S> {
            type Output = [Quantity<U, S>; 3];

            #[inline]
            fn mul(self, rhs: [Quantity<U, S>; 3]) -> [Quantity<U, S>; 3] {
                let [x, y, z] = self.$apply_fn([rhs[0].value(), rhs[1].value(), rhs[2].value()]);
                [Quantity::new(x), Quantity::new(y), Quantity::new(z)]
            }
        }

        forward_ref_binop! { impl[U: Unit, S: Real] Mul, mul for $OpType<S>, [Quantity<U, S>; 3] }

        impl<U: Unit, S: Real> core::ops::Mul<XYZ<Quantity<U, S>>> for $OpType<S> {
            type Output = XYZ<Quantity<U, S>>;

            #[inline]
            fn mul(self, rhs: XYZ<Quantity<U, S>>) -> XYZ<Quantity<U, S>> {
                XYZ::from_raw(self.$apply_xyz_fn(rhs.to_raw()))
            }
        }

        forward_ref_binop! { impl[U: Unit, S: Real] Mul, mul for $OpType<S>, XYZ<Quantity<U, S>> }
    };
}

impl_quantity_mul!(Rotation3, apply_array, apply_xyz);

/// Fallible application for translations and isometries.
macro_rules! impl_checked_quantity_mul {
    ($operator:ident, $apply:ident) => {
        impl<U: Unit, S: Real> core::ops::Mul<[Quantity<U, S>; 3]> for $operator<U, S> {
            type Output = Result<[Quantity<U, S>; 3], crate::NumericalError>;

            #[inline]
            fn mul(self, rhs: [Quantity<U, S>; 3]) -> Self::Output {
                self.$apply(rhs.map(Quantity::value))
                    .map(|values| values.map(Quantity::new))
            }
        }

        forward_ref_binop! { impl[U: Unit, S: Real] Mul, mul for $operator<U, S>, [Quantity<U, S>; 3] }

        impl<U: Unit, S: Real> core::ops::Mul<XYZ<Quantity<U, S>>> for $operator<U, S> {
            type Output = Result<XYZ<Quantity<U, S>>, crate::NumericalError>;

            #[inline]
            fn mul(self, rhs: XYZ<Quantity<U, S>>) -> Self::Output {
                self.apply_xyz(rhs.to_raw()).map(XYZ::from_raw)
            }
        }

        forward_ref_binop! { impl[U: Unit, S: Real] Mul, mul for $operator<U, S>, XYZ<Quantity<U, S>> }
    };
}

impl_checked_quantity_mul!(Translation3, apply_array);
impl_checked_quantity_mul!(Isometry3, apply_point);

// =============================================================================
// Coordinate-type impls: Position, Vector, Direction
// =============================================================================

/// Rotates a point about its reference center within its existing frame.
impl<C, F, U, S> core::ops::Mul<Position<C, F, U, S>> for Rotation3<S>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Real,
{
    type Output = Position<C, F, U, S>;

    #[inline]
    fn mul(self, rhs: Position<C, F, U, S>) -> Self::Output {
        Position::from_array(rhs.center_params().clone(), self * *rhs.as_array())
    }
}

forward_ref_binop! {
    impl[C, F, U, S] Mul, mul for Rotation3<S>, Position<C, F, U, S>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        S: Real,
        C::Params: Copy,
    )
}

impl<C, F, U, S> core::ops::Mul<Position<C, F, U, S>> for Translation3<U, S>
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
        Ok(Position::from_array(
            rhs.center_params().clone(),
            (self * *rhs.as_array())?,
        ))
    }
}

forward_ref_binop! {
    impl[C, F, U, S] Mul, mul for Translation3<U, S>, Position<C, F, U, S>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        S: Real,
        C::Params: Copy,
    )
}

impl<C, F, U, S> core::ops::Mul<Position<C, F, U, S>> for Isometry3<U, S>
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
        Ok(Position::from_array(
            rhs.center_params().clone(),
            (self * *rhs.as_array())?,
        ))
    }
}

forward_ref_binop! {
    impl[C, F, U, S] Mul, mul for Isometry3<U, S>, Position<C, F, U, S>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        S: Real,
        C::Params: Copy,
    )
}

/// `Rotation3 * Vector` — rotates a free vector, preserving frame, unit and scalar.
impl<F, U, S> core::ops::Mul<Vector<F, U, S>> for Rotation3<S>
where
    F: ReferenceFrame,
    U: Unit,
    S: Real,
{
    type Output = Vector<F, U, S>;

    #[inline]
    fn mul(self, rhs: Vector<F, U, S>) -> Vector<F, U, S> {
        Vector::from_array(self * *rhs.as_array())
    }
}

forward_ref_binop! {
    impl[F, U, S] Mul, mul for Rotation3<S>, Vector<F, U, S>
    where (
        F: ReferenceFrame,
        U: Unit,
        S: Real,
    )
}

/// `Rotation3 * Direction` — rotates a unit direction, preserving frame and scalar.
impl<F: ReferenceFrame, S: Real> core::ops::Mul<Direction<F, S>> for Rotation3<S> {
    type Output = Direction<F, S>;

    #[inline]
    fn mul(self, rhs: Direction<F, S>) -> Direction<F, S> {
        let rotated = self.apply_xyz(crate::cartesian::XYZ::from_array(rhs.as_array()));
        // A proper rotation maps a unit direction to a finite, nonzero vector
        // close to unit length. Remove the residual from matrix rounding.
        Direction::from_xyz_unchecked(rotated.raw_normalize_unchecked())
    }
}

forward_ref_binop! { impl[F: ReferenceFrame, S: Real] Mul, mul for Rotation3<S>, Direction<F, S> }
