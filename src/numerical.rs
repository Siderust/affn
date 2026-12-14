//! Validation shared by geometric constructors.
//!
//! The helpers are generic over qtty's [`Real`] scalars (`f32` and `f64`).
//! Tolerances that were tuned for `f64` are expressed through [`tolerance`],
//! which keeps the historical `f64` threshold and widens it to a small multiple
//! of machine epsilon for narrower formats.

use qtty::convert::ConversionError;
use qtty::{Real, Scalar};

/// A numerical input or result lies outside a geometry operation's domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum NumericalError {
    /// An input component is NaN or infinite.
    NonFiniteInput,
    /// All direction components are zero.
    ZeroVector,
    /// A finite result satisfying the numerical contract cannot be represented.
    OutOfRange,
    /// The input does not represent a proper rotation.
    InvalidRotation,
    /// The input does not satisfy the geometric representation's domain.
    InvalidCoordinates,
}

impl core::fmt::Display for NumericalError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::NonFiniteInput => "non-finite geometric input",
            Self::ZeroVector => "zero vector has no direction",
            Self::OutOfRange => "geometric result is outside the representable range",
            Self::InvalidRotation => "matrix is not a proper rotation",
            Self::InvalidCoordinates => "coordinates are outside the supported domain",
        })
    }
}

impl core::error::Error for NumericalError {}

/// Maps a failed qtty scalar operation onto the geometry error contract.
///
/// [`ConversionError::NonFinite`] reports a NaN or infinite operand and maps to
/// [`NumericalError::NonFiniteInput`]. Every other variant (overflow,
/// underflow to zero, precision loss of an exact scalar, invalid factors and
/// unsupported policies) means that the exact result cannot be represented in
/// the requested scalar and maps to [`NumericalError::OutOfRange`].
impl From<ConversionError> for NumericalError {
    #[inline]
    fn from(error: ConversionError) -> Self {
        match error {
            ConversionError::NonFinite => Self::NonFiniteInput,
            _ => Self::OutOfRange,
        }
    }
}

/// Returns `true` when `value` is neither NaN nor infinite.
///
/// Prefer [`Real::is_finite`] for floating-point inputs. Exact scalars have no
/// NaN or infinity states, so this helper always returns `true` for them
/// without performing arithmetic: `value - value` is not a valid probe for
/// every scalar family (signed integer overflow at `MIN` panics in debug).
#[inline]
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn is_finite_exact<S: Scalar>(_value: S) -> bool {
    true
}

/// Returns `true` when a [`Real`] value is finite.
#[inline]
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn is_finite<S: Real>(value: S) -> bool {
    value.is_finite()
}

/// Machine epsilon of a [`Real`] scalar.
///
/// [`Real`] is sealed to `f32` and `f64` and does not expose `EPSILON`, so the
/// storage width selects the constant.
#[inline]
pub(crate) fn epsilon<S: Real>() -> S {
    if core::mem::size_of::<S>() == core::mem::size_of::<f32>() {
        S::from_f64(f32::EPSILON as f64)
    } else {
        S::from_f64(f64::EPSILON)
    }
}

/// Tolerance that preserves an `f64`-tuned threshold and never falls below
/// `ulps` units of the scalar's machine epsilon.
#[inline]
pub(crate) fn tolerance<S: Real>(f64_threshold: f64, ulps: f64) -> S {
    S::from_f64(f64_threshold).max(S::from_f64(ulps) * epsilon::<S>())
}

/// Exact negation for [`Real`] scalars, which do not require `Neg`.
#[inline]
pub(crate) fn negate<S: Real>(value: S) -> S {
    value * (S::ZERO - S::ONE)
}

/// Validates the output of arithmetic on finite inputs.
#[inline]
pub(crate) fn finite_result<S: Real, const N: usize>(
    values: [S; N],
) -> Result<[S; N], NumericalError> {
    if values.iter().all(|value| value.is_finite()) {
        Ok(values)
    } else {
        Err(NumericalError::OutOfRange)
    }
}

/// Checks external input before running an affine operator.
#[inline]
pub(crate) fn checked_apply<S: Real, const N: usize>(
    input: [S; N],
    apply: impl FnOnce([S; N]) -> [S; N],
) -> Result<[S; N], NumericalError> {
    if !input.iter().all(|value| value.is_finite()) {
        return Err(NumericalError::NonFiniteInput);
    }
    finite_result(apply(input))
}

/// Validates a radial position input in its existing unit.
#[inline]
pub(crate) fn validate_radius<S: Real>(radius: S) -> Result<(), NumericalError> {
    if !radius.is_finite() {
        Err(NumericalError::NonFiniteInput)
    } else if radius < S::ZERO {
        Err(NumericalError::InvalidCoordinates)
    } else {
        Ok(())
    }
}

/// `const` form of [`validate_radius`] for `f64` constructors.
#[inline]
pub(crate) const fn validate_radius_f64(radius: f64) -> Result<(), NumericalError> {
    if !radius.is_finite() {
        Err(NumericalError::NonFiniteInput)
    } else if radius < 0.0 {
        Err(NumericalError::InvalidCoordinates)
    } else {
        Ok(())
    }
}

/// Scale first so evaluating the norm cannot overflow or underflow, even for
/// finite inputs whose absolute norm is unrepresentable.
pub(crate) fn normalize<S: Real, const N: usize>(values: [S; N]) -> Result<[S; N], NumericalError> {
    if !values.iter().all(|value| value.is_finite()) {
        return Err(NumericalError::NonFiniteInput);
    }

    let scale = values
        .iter()
        .fold(S::ZERO, |max, value| max.max(value.abs()));
    if scale == S::ZERO {
        return Err(NumericalError::ZeroVector);
    }

    let scaled = values.map(|value| value / scale);
    let norm = scaled
        .iter()
        .fold(S::ZERO, |sum, value| sum + *value * *value)
        .sqrt();
    Ok(scaled.map(|value| value / norm))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn epsilon_matches_storage_width() {
        assert_eq!(epsilon::<f32>(), f32::EPSILON);
        assert_eq!(epsilon::<f64>(), f64::EPSILON);
    }

    #[test]
    fn tolerance_keeps_f64_threshold() {
        assert_eq!(tolerance::<f64>(1e-10, 16.0), 1e-10);
        assert_eq!(tolerance::<f32>(1e-10, 16.0), 16.0 * f32::EPSILON);
    }

    #[test]
    fn negate_preserves_signed_zero() {
        assert_eq!(negate(2.0_f32), -2.0);
        assert!(negate(0.0_f64).is_sign_negative());
    }

    #[test]
    fn generic_finiteness_accepts_exact_scalars() {
        assert!(is_finite_exact(i32::MAX));
        assert!(is_finite_exact(i32::MIN));
        assert!(is_finite(1.5_f32));
        assert!(!is_finite(f64::NAN));
        assert!(!is_finite(f32::INFINITY));
    }

    #[test]
    fn conversion_errors_map_to_geometry_errors() {
        assert_eq!(
            NumericalError::from(ConversionError::NonFinite),
            NumericalError::NonFiniteInput
        );
        assert_eq!(
            NumericalError::from(ConversionError::Overflow),
            NumericalError::OutOfRange
        );
        assert_eq!(
            NumericalError::from(ConversionError::PrecisionLoss),
            NumericalError::OutOfRange
        );
    }

    #[test]
    fn normalize_handles_f32() {
        let unit = normalize([3.0_f32, 0.0, 4.0]).unwrap();
        assert!((unit[0] - 0.6).abs() <= f32::EPSILON);
        assert_eq!(normalize([0.0_f32; 3]), Err(NumericalError::ZeroVector));
    }
}
