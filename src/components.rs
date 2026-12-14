//! Dimension-independent arithmetic on affine coordinates and vector components.
//!
//! Callers enforce frame, center and geometric-kind constraints before invoking
//! these operations, and determine the type of the resulting geometry.

use core::ops::{Add, Mul, Neg, Sub};

use qtty::convert::{ConversionError, ScalarUnitConvert};
use qtty::unit::UnitMul;
use qtty::{Quantity, Real, Scalar, Unit};

use crate::numerical::NumericalError;

#[inline]
pub(crate) fn add<T: Copy + Add<Output = T>, const N: usize>(lhs: [T; N], rhs: [T; N]) -> [T; N] {
    core::array::from_fn(|i| lhs[i] + rhs[i])
}

#[inline]
pub(crate) fn sub<T: Copy + Sub<Output = T>, const N: usize>(lhs: [T; N], rhs: [T; N]) -> [T; N] {
    core::array::from_fn(|i| lhs[i] - rhs[i])
}

#[inline]
pub(crate) fn neg<T: Neg, const N: usize>(values: [T; N]) -> [T::Output; N] {
    values.map(Neg::neg)
}

#[inline]
pub(crate) fn scale<S: Copy, T: Mul<S>, const N: usize>(
    values: [T; N],
    factor: S,
) -> [T::Output; N] {
    values.map(|value| value * factor)
}

#[inline]
pub(crate) fn to_unit<U: Unit, V: Unit<Dim = U::Dim, Kind = U::Kind>, S: Real, const N: usize>(
    values: [Quantity<U, S>; N],
) -> [Quantity<V, S>; N] {
    values.map(Quantity::to::<V>)
}

/// Converts every component under qtty's exact-by-default conversion policy.
#[inline]
pub(crate) fn try_to_unit<U, V, S, const N: usize>(
    values: [Quantity<U, S>; N],
) -> Result<[Quantity<V, S>; N], ConversionError>
where
    U: Unit,
    V: Unit<Dim = U::Dim, Kind = U::Kind>,
    S: ScalarUnitConvert,
{
    let mut converted = [Quantity::<V, S>::zero(); N];
    for (out, value) in converted.iter_mut().zip(values) {
        *out = value.try_to::<V>()?;
    }
    Ok(converted)
}

#[inline]
pub(crate) fn dot<S: Scalar, const N: usize>(lhs: [S; N], rhs: [S; N]) -> S {
    lhs.into_iter()
        .zip(rhs)
        .map(|(a, b)| a * b)
        .reduce(|sum, product| sum + product)
        .unwrap_or(S::ZERO)
}

/// Unit-aware dot product using qtty's quantity multiplication contract.
#[inline]
pub(crate) fn dot_quantities<A, B, S, const N: usize>(
    lhs: [Quantity<A, S>; N],
    rhs: [Quantity<B, S>; N],
) -> Quantity<<A as UnitMul<B>>::Output, S>
where
    A: Unit + UnitMul<B>,
    B: Unit,
    S: ScalarUnitConvert,
{
    lhs.into_iter()
        .zip(rhs)
        .map(|(a, b)| a * b)
        .fold(Quantity::zero(), |sum, product| sum + product)
}

/// Fallible unit-aware dot product for [`Real`] scalars.
///
/// Restricted to real scalars because qtty 0.9 provides checked multiply but
/// not checked add. After each `try_mul`, the running sum is validated with
/// [`Real::is_finite`]: overflow to infinity is reported as
/// [`NumericalError::OutOfRange`] instead of returning a wrapped Exact sum.
/// Exact scalars keep the ordinary [`dot_quantities`] operator, which inherits
/// qtty's unchecked `Quantity` addition contract.
pub(crate) fn try_dot_quantities<A, B, S, const N: usize>(
    lhs: [Quantity<A, S>; N],
    rhs: [Quantity<B, S>; N],
) -> Result<Quantity<<A as UnitMul<B>>::Output, S>, NumericalError>
where
    A: Unit + UnitMul<B>,
    B: Unit,
    S: Real + ScalarUnitConvert,
{
    if !lhs.iter().all(|q| q.value().is_finite()) || !rhs.iter().all(|q| q.value().is_finite()) {
        return Err(NumericalError::NonFiniteInput);
    }
    let mut sum = Quantity::zero();
    for (a, b) in lhs.into_iter().zip(rhs) {
        sum += a.try_mul(b)?;
        if !sum.value().is_finite() {
            return Err(NumericalError::OutOfRange);
        }
    }
    Ok(sum)
}

/// Euclidean norm without intermediate overflow of squared components.
///
/// Uses the scalar's [`Real::hypot`] fold so that, for example,
/// `[1e30_f32, 0, 0]` yields `1e30` instead of overflowing `1e30²`.
#[inline]
pub(crate) fn norm<S: Real, const N: usize>(values: [S; N]) -> S {
    values
        .into_iter()
        .fold(S::ZERO, |acc, value| acc.hypot(value))
}

/// Divides components directly to preserve the calling operation's norm and
/// degeneracy policy without introducing reciprocal rounding.
#[inline]
pub(crate) fn divide<S: Real, const N: usize>(values: [S; N], divisor: S) -> [S; N] {
    values.map(|value| value / divisor)
}

/// Right-handed cross product in three dimensions.
#[inline]
pub(crate) fn cross<T, O>([ax, ay, az]: [T; 3], [bx, by, bz]: [T; 3]) -> [O; 3]
where
    T: Copy + core::ops::Mul<Output = O>,
    O: core::ops::Sub<Output = O>,
{
    [ay * bz - az * by, az * bx - ax * bz, ax * by - ay * bx]
}
