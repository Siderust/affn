//! Interpolation abscissa types.

use super::InterpolationError;
use core::cmp::Ordering;
use qtty::{Quantity, Real, Unit};

mod sealed {
    pub trait Sealed {}
    impl Sealed for f32 {}
    impl Sealed for f64 {}
    impl<U: qtty::Unit, S: qtty::Real> Sealed for qtty::Quantity<U, S> {}
}

/// An ordered interpolation abscissa.
///
/// Use a quantity for physical domains. A bare floating-point abscissa is a
/// dimensionless parameter. Basis arithmetic uses the abscissa's scalar.
pub trait InterpolationAbscissa: sealed::Sealed + Copy {
    /// Representation of dimensionless basis coefficients.
    type Coefficient: Real;
    /// Difference between two abscissae, in their original unit.
    type Delta: Copy;

    /// Returns whether this abscissa is finite.
    fn is_finite(self) -> bool;

    /// Compares abscissae, treating signed zeros as equal and NaNs as last.
    fn cmp_abscissa(self, other: Self) -> Ordering;

    /// Returns `self - origin` as a typed delta.
    fn delta_since(self, origin: Self) -> Self::Delta;

    /// Scales a typed difference by a dimensionless coefficient.
    fn scale_delta(delta: Self::Delta, factor: Self::Coefficient) -> Self::Delta;

    /// Returns whether the width is finite and strictly positive.
    fn valid_width(width: Self::Delta) -> bool;

    /// Returns the normalized segment coordinate in `[0, 1]`.
    fn normalize_between(
        self,
        start: Self,
        end: Self,
    ) -> Result<Self::Coefficient, InterpolationError>;

    /// Returns a diagnostic value in the declared abscissa unit.
    fn diagnostic_raw(self) -> f64;
}

fn normalize_offset<S: Real>(offset: S, width: S) -> Result<S, InterpolationError> {
    if !width.is_finite() || width <= S::ZERO {
        return Err(InterpolationError::InvalidSegmentWidth);
    }
    let fraction = offset / width;
    if !(S::ZERO..=S::ONE).contains(&fraction) {
        return Err(InterpolationError::Numerical(
            crate::NumericalError::OutOfRange,
        ));
    }
    Ok(fraction)
}

fn compare<S: Real>(left: S, right: S) -> Ordering {
    left.partial_cmp(&right)
        .unwrap_or_else(|| left.is_nan().cmp(&right.is_nan()))
}

macro_rules! impl_scalar_abscissa {
    ($($scalar:ty),+ $(,)?) => {$(
        impl InterpolationAbscissa for $scalar {
            type Coefficient = Self;
            type Delta = Self;

            fn is_finite(self) -> bool {
                self.is_finite()
            }

            fn cmp_abscissa(self, other: Self) -> Ordering {
                compare(self, other)
            }

            fn delta_since(self, origin: Self) -> Self::Delta {
                self - origin
            }

            fn scale_delta(delta: Self::Delta, factor: Self::Coefficient) -> Self::Delta {
                delta * factor
            }

            fn valid_width(width: Self::Delta) -> bool {
                width.is_finite() && width > 0.0
            }

            fn normalize_between(self, start: Self, end: Self) -> Result<Self, InterpolationError> {
                normalize_offset(self - start, end - start)
            }

            fn diagnostic_raw(self) -> f64 {
                f64::from(self)
            }
        }
    )+};
}

impl_scalar_abscissa!(f32, f64);

impl<U: Unit, S: Real> InterpolationAbscissa for Quantity<U, S> {
    type Coefficient = S;
    type Delta = Self;

    fn is_finite(self) -> bool {
        self.value().is_finite()
    }

    fn cmp_abscissa(self, other: Self) -> Ordering {
        compare(self.value(), other.value())
    }

    fn delta_since(self, origin: Self) -> Self::Delta {
        self - origin
    }

    fn scale_delta(delta: Self::Delta, factor: S) -> Self::Delta {
        delta * factor
    }

    fn valid_width(width: Self::Delta) -> bool {
        width.is_finite() && width > Quantity::zero()
    }

    fn normalize_between(self, start: Self, end: Self) -> Result<S, InterpolationError> {
        normalize_offset((self - start).value(), (end - start).value())
    }

    fn diagnostic_raw(self) -> f64 {
        self.value().to_f64()
    }
}
