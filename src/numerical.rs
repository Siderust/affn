//! Validation shared by geometric constructors.

#[cfg(not(feature = "std"))]
use qtty::Real;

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

/// Validates the output of arithmetic on finite inputs.
#[inline]
pub(crate) fn finite_result<const N: usize>(values: [f64; N]) -> Result<[f64; N], NumericalError> {
    if values.iter().all(|value| value.is_finite()) {
        Ok(values)
    } else {
        Err(NumericalError::OutOfRange)
    }
}

/// Checks external input before running an affine operator.
#[inline]
pub(crate) fn checked_apply<const N: usize>(
    input: [f64; N],
    apply: impl FnOnce([f64; N]) -> [f64; N],
) -> Result<[f64; N], NumericalError> {
    if !input.iter().all(|value| value.is_finite()) {
        return Err(NumericalError::NonFiniteInput);
    }
    finite_result(apply(input))
}

/// Validates a radial position input in its existing unit.
#[inline]
pub(crate) const fn validate_radius(radius: f64) -> Result<(), NumericalError> {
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
pub(crate) fn normalize<const N: usize>(values: [f64; N]) -> Result<[f64; N], NumericalError> {
    if !values.iter().all(|value| value.is_finite()) {
        return Err(NumericalError::NonFiniteInput);
    }

    let scale = values
        .iter()
        .fold(0.0_f64, |max, value| max.max(value.abs()));
    if scale == 0.0 {
        return Err(NumericalError::ZeroVector);
    }

    let scaled = values.map(|value| value / scale);
    let norm = scaled.iter().map(|value| value * value).sum::<f64>().sqrt();
    Ok(scaled.map(|value| value / norm))
}
