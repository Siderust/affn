//! Dimension-independent arithmetic on affine coordinates and vector components.
//!
//! Callers enforce frame, center and geometric-kind constraints before invoking
//! these operations, and determine the type of the resulting geometry.

use core::ops::{Add, Mul, Neg, Sub};

use qtty::{Quantity, Unit};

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
pub(crate) fn scale<T: Mul<f64>, const N: usize>(values: [T; N], factor: f64) -> [T::Output; N] {
    values.map(|value| value * factor)
}

#[inline]
pub(crate) fn to_unit<U: Unit, V: Unit<Dim = U::Dim>, const N: usize>(
    values: [Quantity<U>; N],
) -> [Quantity<V>; N] {
    values.map(Quantity::to::<V>)
}

#[inline]
pub(crate) fn dot<const N: usize>(lhs: [f64; N], rhs: [f64; N]) -> f64 {
    lhs.into_iter()
        .zip(rhs)
        .map(|(a, b)| a * b)
        .reduce(|sum, product| sum + product)
        .unwrap_or(0.0)
}

/// Divides components directly to preserve the calling operation's norm and
/// degeneracy policy without introducing reciprocal rounding.
#[inline]
pub(crate) fn divide<const N: usize>(values: [f64; N], divisor: f64) -> [f64; N] {
    values.map(|value| value / divisor)
}
