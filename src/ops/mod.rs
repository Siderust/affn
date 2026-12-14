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
//! - [`Rotation3`]: A 3x3 rotation matrix for pure orientation transforms.
//! - [`Translation3`]: A translation vector for pure center shifts.
//! - [`Isometry3`]: Combines rotation and translation for rigid body transforms.
//!
//! ## Unit-Aware Operations
//!
//! All operators integrate seamlessly with [`qtty`] typed quantities and `affn`'s
//! coordinate types. The following `Mul` implementations are provided for each
//! operator:
//!
//! | Operand | Result | Use case |
//! |---------|--------|----------|
//! | `[Quantity<U>; 3]` | `[Quantity<U>; 3]` | Raw typed array rotation |
//! | `XYZ<Quantity<U>>` | `XYZ<Quantity<U>>` | Internal storage rotation |
//! | `Position<C, F, U>` | `Position<C, F, U>` | Rotate/translate an affine point |
//! | `Vector<F, U>` | `Vector<F, U>` | Rotate a free vector (rotation only) |
//! | `Direction<F>` | `Direction<F>` | Rotate a unit direction (rotation only) |
//!
//! These operators preserve frame and center tags. Use a typed
//! [reference transform](crate::transform) to change the reference context.
//!
//! **Note**: translations apply to affine points (positions), not to free vectors
//! like directions.

mod isometry;
mod isometry2;
mod rotation;
mod rotation2;
mod translation;
mod translation2;

pub use isometry::Isometry3;
pub use isometry2::Isometry2;
pub use rotation::Rotation3;
pub use rotation2::Rotation2;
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
// Quantity-array and XYZ impls (all three operator types)
// =============================================================================

/// Generates `Mul<[Quantity<U>; 3]>` and `Mul<XYZ<Quantity<U>>>` implementations
/// for an affine operator type, eliminating boilerplate for unit-aware operations.
macro_rules! impl_quantity_mul {
    ($OpType:ty, $apply_fn:ident, $apply_xyz_fn:ident) => {
        impl<U: Unit> core::ops::Mul<[Quantity<U>; 3]> for $OpType {
            type Output = [Quantity<U>; 3];

            #[inline]
            fn mul(self, rhs: [Quantity<U>; 3]) -> [Quantity<U>; 3] {
                let [x, y, z] = self.$apply_fn([rhs[0].value(), rhs[1].value(), rhs[2].value()]);
                [Quantity::new(x), Quantity::new(y), Quantity::new(z)]
            }
        }

        forward_ref_binop! { impl[U: Unit] Mul, mul for $OpType, [Quantity<U>; 3] }

        impl<U: Unit> core::ops::Mul<XYZ<Quantity<U>>> for $OpType {
            type Output = XYZ<Quantity<U>>;

            #[inline]
            fn mul(self, rhs: XYZ<Quantity<U>>) -> XYZ<Quantity<U>> {
                XYZ::from_raw(self.$apply_xyz_fn(rhs.to_raw()))
            }
        }

        forward_ref_binop! { impl[U: Unit] Mul, mul for $OpType, XYZ<Quantity<U>> }
    };
}

impl_quantity_mul!(Rotation3, apply_array, apply_xyz);

// These operators apply to finite points and may overflow.
macro_rules! impl_checked_quantity_mul {
    ($operator:ident, $apply:ident) => {
        impl<U: Unit> core::ops::Mul<[Quantity<U>; 3]> for $operator<U> {
            type Output = Result<[Quantity<U>; 3], crate::NumericalError>;

            #[inline]
            fn mul(self, rhs: [Quantity<U>; 3]) -> Self::Output {
                self.$apply(rhs.map(Quantity::value))
                    .map(|values| values.map(Quantity::new))
            }
        }

        forward_ref_binop! { impl[U: Unit] Mul, mul for $operator<U>, [Quantity<U>; 3] }

        impl<U: Unit> core::ops::Mul<XYZ<Quantity<U>>> for $operator<U> {
            type Output = Result<XYZ<Quantity<U>>, crate::NumericalError>;

            #[inline]
            fn mul(self, rhs: XYZ<Quantity<U>>) -> Self::Output {
                self.apply_xyz(rhs.to_raw()).map(XYZ::from_raw)
            }
        }

        forward_ref_binop! { impl[U: Unit] Mul, mul for $operator<U>, XYZ<Quantity<U>> }
    };
}

impl_checked_quantity_mul!(Translation3, apply_array);
impl_checked_quantity_mul!(Isometry3, apply_point);

// =============================================================================
// Coordinate-type impls: Position, Vector, Direction
// =============================================================================

/// Rotates a point about its reference center within its existing frame.
impl<C, F, U> core::ops::Mul<Position<C, F, U>> for Rotation3
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
{
    type Output = Position<C, F, U>;

    #[inline]
    fn mul(self, rhs: Position<C, F, U>) -> Self::Output {
        Position::from_array(rhs.center_params().clone(), self * *rhs.as_array())
    }
}

forward_ref_binop! {
    impl[C, F, U] Mul, mul for Rotation3, Position<C, F, U>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        C::Params: Copy,
    )
}

// Translation3<U> and Isometry3<U> enforce that the translation unit matches
// the position unit at compile time.
impl<C, F, U> core::ops::Mul<Position<C, F, U>> for Translation3<U>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    C::Params: Clone,
{
    type Output = Result<Position<C, F, U>, crate::NumericalError>;

    #[inline]
    fn mul(self, rhs: Position<C, F, U>) -> Self::Output {
        Ok(Position::from_array(
            rhs.center_params().clone(),
            (self * *rhs.as_array())?,
        ))
    }
}

forward_ref_binop! {
    impl[C, F, U] Mul, mul for Translation3<U>, Position<C, F, U>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        C::Params: Copy,
    )
}

impl<C, F, U> core::ops::Mul<Position<C, F, U>> for Isometry3<U>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    C::Params: Clone,
{
    type Output = Result<Position<C, F, U>, crate::NumericalError>;

    #[inline]
    fn mul(self, rhs: Position<C, F, U>) -> Self::Output {
        Ok(Position::from_array(
            rhs.center_params().clone(),
            (self * *rhs.as_array())?,
        ))
    }
}

forward_ref_binop! {
    impl[C, F, U] Mul, mul for Isometry3<U>, Position<C, F, U>
    where (
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        C::Params: Copy,
    )
}

/// `Rotation3 * Vector<F, U>` — rotates a free vector, preserving frame and unit.
///
/// Translations do **not** apply to free vectors (they are translation-invariant),
/// so this is only implemented for `Rotation3`.
impl<F, U> core::ops::Mul<Vector<F, U>> for Rotation3
where
    F: ReferenceFrame,
    U: Unit,
{
    type Output = Vector<F, U>;

    #[inline]
    fn mul(self, rhs: Vector<F, U>) -> Vector<F, U> {
        Vector::from_array(self * *rhs.as_array())
    }
}

forward_ref_binop! {
    impl[F, U] Mul, mul for Rotation3, Vector<F, U>
    where (
        F: ReferenceFrame,
        U: Unit,
    )
}

/// `Rotation3 * Direction<F>` — rotates a unit direction, preserving frame.
///
/// Translations do **not** apply to directions; only rotation changes their
/// orientation. The result is guaranteed to remain a unit vector because
/// rotation preserves norms.
impl<F: ReferenceFrame> core::ops::Mul<Direction<F>> for Rotation3 {
    type Output = Direction<F>;

    #[inline]
    fn mul(self, rhs: Direction<F>) -> Direction<F> {
        let rotated = self.apply_xyz(crate::cartesian::XYZ::from_array(rhs.as_array()));
        // A proper rotation maps a unit direction to a finite, nonzero vector
        // close to unit length. Remove the residual from matrix rounding.
        Direction::from_xyz_unchecked(rotated.normalize_unchecked())
    }
}

forward_ref_binop! { impl[F: ReferenceFrame] Mul, mul for Rotation3, Direction<F> }
