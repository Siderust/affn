//! Dimension-independent arithmetic on affine coordinates and vector components.
//!
//! Callers enforce frame, center and geometric-kind constraints before invoking
//! these operations, and determine the type of the resulting geometry.

use core::ops::{Add, Mul, Neg, Sub};

use qtty::{Quantity, Real, Scalar, Unit};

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

#[inline]
pub(crate) fn dot<S: Scalar, const N: usize>(lhs: [S; N], rhs: [S; N]) -> S {
    lhs.into_iter()
        .zip(rhs)
        .map(|(a, b)| a * b)
        .reduce(|sum, product| sum + product)
        .unwrap_or(S::ZERO)
}

/// Divides components directly to preserve the calling operation's norm and
/// degeneracy policy without introducing reciprocal rounding.
#[inline]
pub(crate) fn divide<const N: usize>(values: [f64; N], divisor: f64) -> [f64; N] {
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
