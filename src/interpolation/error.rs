//! Error types for interpolation routines.

use core::fmt;

/// Errors returned by interpolation constructors and evaluators.
#[derive(Debug, Clone, PartialEq)]
pub enum InterpolationError {
    /// The interpolation table contains no samples.
    EmptyTable,
    /// The interpolation table does not contain enough samples.
    TooFewSamples {
        /// Required sample count.
        required: usize,
        /// Actual sample count.
        actual: usize,
    },
    /// An abscissa value is not finite.
    NonFiniteAbscissa,
    /// A sample value or derivative is not finite.
    NonFiniteValue,
    /// Two adjacent samples have the same abscissa.
    DuplicateAbscissa,
    /// Input samples are not sorted by increasing abscissa.
    UnsortedAbscissa,
    /// The distance between adjacent abscissae cannot be represented as a positive finite width.
    InvalidSegmentWidth,
    /// Interpolation arithmetic failed to produce a finite result.
    Numerical(crate::NumericalError),
    /// The query abscissa is outside the interpolation table range.
    OutOfRange {
        /// Query abscissa, raw diagnostic value only.
        requested_raw: f64,
        /// Minimum supported abscissa, raw diagnostic value only.
        min_raw: f64,
        /// Maximum supported abscissa, raw diagnostic value only.
        max_raw: f64,
    },
}

impl fmt::Display for InterpolationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyTable => write!(f, "interpolation table is empty"),
            Self::TooFewSamples { required, actual } => write!(
                f,
                "interpolation table has too few samples: required {required}, got {actual}"
            ),
            Self::NonFiniteAbscissa => write!(f, "interpolation abscissa is not finite"),
            Self::NonFiniteValue => write!(f, "interpolation value is not finite"),
            Self::DuplicateAbscissa => {
                write!(f, "interpolation samples contain duplicate abscissae")
            }
            Self::UnsortedAbscissa => write!(f, "interpolation samples are not sorted"),
            Self::InvalidSegmentWidth => {
                write!(f, "interpolation segment width is not finite and positive")
            }
            Self::Numerical(error) => error.fmt(f),
            Self::OutOfRange {
                requested_raw,
                min_raw,
                max_raw,
            } => {
                write!(
                    f,
                    "interpolation query {requested_raw} is outside diagnostic range [{min_raw}, {max_raw}]"
                )
            }
        }
    }
}

impl core::error::Error for InterpolationError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Numerical(error) => Some(error),
            _ => None,
        }
    }
}
