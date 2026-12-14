//! Dimension-independent arithmetic on affine coordinates and vector components.
//!
//! Callers enforce frame, center and geometric-kind constraints before invoking
//! these operations, and determine the type of the resulting geometry.

use core::ops::{Add, Mul, Neg, Sub};

use qtty::convert::{ConversionError, ScalarUnitConvert};
use qtty::unit::UnitMul;
use qtty::{Quantity, Real, Scalar, Unit};

use crate::numerical::{is_finite, NumericalError};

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

/// Fallible unit-aware dot product.
///
/// Each product uses [`Quantity::try_mul`], so overflow, flushing nonzero
/// factors to zero and exact precision loss are reported instead of panicking
/// or rounding silently. Floating-point accumulation is validated afterwards.
/// Exact accumulation inherits qtty's `Add` contract because qtty does not yet
/// provide a checked quantity addition.
pub(crate) fn try_dot_quantities<A, B, S, const N: usize>(
    lhs: [Quantity<A, S>; N],
    rhs: [Quantity<B, S>; N],
) -> Result<Quantity<<A as UnitMul<B>>::Output, S>, NumericalError>
where
    A: Unit + UnitMul<B>,
    B: Unit,
    S: ScalarUnitConvert,
{
    if !lhs.iter().all(|q| is_finite(q.value())) || !rhs.iter().all(|q| is_finite(q.value())) {
        return Err(NumericalError::NonFiniteInput);
    }
    let mut sum = Quantity::zero();
    for (a, b) in lhs.into_iter().zip(rhs) {
        sum += a.try_mul(b)?;
    }
    if is_finite(sum.value()) {
        Ok(sum)
    } else {
        Err(NumericalError::OutOfRange)
    }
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
