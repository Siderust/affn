//! Periapsis-based conic parameterisations and typed classification wrappers.

use core::marker::PhantomData;

use qtty::length::LengthUnit;
use qtty::unit::Meter;
use qtty::{Quantity, Real};

use super::internal::{
    classify_eccentricity_unchecked, validate_eccentricity, validate_positive_length,
};
use super::{
    sealed, ConicKind, ConicShape, ConicValidationError, Elliptic, Hyperbolic, KindMarker,
    Parabolic, SemiMajorAxisParam, TypedSemiMajorAxisParam,
};

/// Conic geometry expressed using periapsis distance.
///
/// Valid for all conic kinds (elliptic, parabolic, hyperbolic).
///
/// Construct via `try_new`. The fields are private; use accessors.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PeriapsisParam<U: LengthUnit = Meter, S: Real = f64> {
    periapsis_distance: Quantity<U, S>,
    eccentricity: S,
}

impl<U: LengthUnit, S: Real> sealed::ConicShapeSealed for PeriapsisParam<U, S> {}

impl<U: LengthUnit, S: Real> ConicShape for PeriapsisParam<U, S> {
    type Scalar = S;

    fn shape_name() -> &'static str {
        "periapsis_distance"
    }

    fn eccentricity(&self) -> S {
        self.eccentricity
    }

    fn kind(&self) -> ConicKind {
        classify_eccentricity_unchecked(self.eccentricity)
    }
}

impl<U: LengthUnit, S: Real> PeriapsisParam<U, S> {
    /// Constructs a validated periapsis-based conic shape.
    ///
    /// `periapsis_distance` must be finite and strictly positive, and
    /// `eccentricity` must be finite and non-negative.
    pub fn try_new(
        periapsis_distance: Quantity<U, S>,
        eccentricity: S,
    ) -> Result<Self, ConicValidationError> {
        validate_positive_length(
            periapsis_distance,
            ConicValidationError::InvalidPeriapsisDistance,
        )?;
        validate_eccentricity(eccentricity)?;
        Ok(Self {
            periapsis_distance,
            eccentricity,
        })
    }

    /// The periapsis distance.
    #[inline]
    pub const fn periapsis_distance(&self) -> Quantity<U, S> {
        self.periapsis_distance
    }

    /// The orbital eccentricity.
    #[inline]
    pub const fn eccentricity(&self) -> S {
        self.eccentricity
    }

    /// Converts to semi-major-axis form using `a = q / |1 - e|`.
    ///
    /// Returns `None` for parabolic shapes (`e == 1`) and for any non-finite or
    /// non-positive derived semi-major axis.
    pub fn to_semi_major_axis(&self) -> Option<SemiMajorAxisParam<U, S>> {
        let e = self.eccentricity;
        if e == S::ONE {
            return None;
        }
        let a = self.periapsis_distance / (S::ONE - e).abs();
        SemiMajorAxisParam::try_new(a, e).ok()
    }

    /// Classifies this shape, returning a kind-typed wrapper with identical data.
    pub fn classify(self) -> ClassifiedPeriapsisParam<U, S> {
        match self.kind() {
            ConicKind::Elliptic => {
                ClassifiedPeriapsisParam::Elliptic(TypedPeriapsisParam::from_inner(self))
            }
            ConicKind::Parabolic => {
                ClassifiedPeriapsisParam::Parabolic(TypedPeriapsisParam::from_inner(self))
            }
            ConicKind::Hyperbolic => {
                ClassifiedPeriapsisParam::Hyperbolic(TypedPeriapsisParam::from_inner(self))
            }
        }
    }
}

impl<U: LengthUnit> PeriapsisParam<U> {
    /// Validates and constructs an `f64` shape in a const context.
    ///
    /// The length must be finite and positive. Eccentricity must be finite and
    /// nonnegative.
    pub const fn try_new_const(
        periapsis_distance: Quantity<U>,
        eccentricity: f64,
    ) -> Result<Self, ConicValidationError> {
        let length = periapsis_distance.value();
        if !length.is_finite() || length <= 0.0 {
            return Err(ConicValidationError::InvalidPeriapsisDistance);
        }
        if !eccentricity.is_finite() || eccentricity < 0.0 {
            return Err(ConicValidationError::InvalidEccentricity);
        }
        Ok(Self {
            periapsis_distance,
            eccentricity,
        })
    }
}

/// Result of classifying an erased `PeriapsisParam`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ClassifiedPeriapsisParam<U: LengthUnit = Meter, S: Real = f64> {
    /// Elliptic conic (`0 <= e < 1`).
    Elliptic(TypedPeriapsisParam<U, Elliptic, S>),
    /// Parabolic conic (`e == 1`).
    Parabolic(TypedPeriapsisParam<U, Parabolic, S>),
    /// Hyperbolic conic (`e > 1`).
    Hyperbolic(TypedPeriapsisParam<U, Hyperbolic, S>),
}

/// Periapsis-distance parameterisation branded with a specific conic kind `K`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TypedPeriapsisParam<U: LengthUnit, K: KindMarker, S: Real = f64> {
    inner: PeriapsisParam<U, S>,
    _kind: PhantomData<K>,
}

impl<U: LengthUnit, K: KindMarker, S: Real> sealed::ConicShapeSealed
    for TypedPeriapsisParam<U, K, S>
{
}

impl<U: LengthUnit, K: KindMarker, S: Real> ConicShape for TypedPeriapsisParam<U, K, S> {
    type Scalar = S;

    fn shape_name() -> &'static str {
        "periapsis_distance"
    }

    fn eccentricity(&self) -> S {
        self.inner.eccentricity()
    }

    fn kind(&self) -> ConicKind {
        K::KIND
    }
}

impl<U: LengthUnit, K: KindMarker, S: Real> TypedPeriapsisParam<U, K, S> {
    /// Wraps an erased periapsis shape that is already known to match `K`.
    pub(super) const fn from_inner(inner: PeriapsisParam<U, S>) -> Self {
        Self {
            inner,
            _kind: PhantomData,
        }
    }

    /// The periapsis distance.
    #[inline]
    pub const fn periapsis_distance(&self) -> Quantity<U, S> {
        self.inner.periapsis_distance()
    }

    /// The orbital eccentricity.
    #[inline]
    pub const fn eccentricity(&self) -> S {
        self.inner.eccentricity()
    }

    /// Returns the inner erased shape, dropping the compile-time kind marker.
    #[inline]
    pub const fn into_inner(self) -> PeriapsisParam<U, S> {
        self.inner
    }
}

impl<U: LengthUnit, S: Real> TypedPeriapsisParam<U, Elliptic, S> {
    /// Converts to elliptic semi-major-axis form.
    ///
    /// Returns `None` if the derived semi-major axis overflows or becomes
    /// non-finite.
    pub fn to_semi_major_axis(&self) -> Option<TypedSemiMajorAxisParam<U, Elliptic, S>> {
        self.inner
            .to_semi_major_axis()
            .map(TypedSemiMajorAxisParam::from_inner)
    }
}

impl<U: LengthUnit, S: Real> TypedPeriapsisParam<U, Hyperbolic, S> {
    /// Converts to hyperbolic semi-major-axis form.
    ///
    /// Returns `None` if the derived semi-major axis overflows or becomes
    /// non-finite.
    pub fn to_semi_major_axis(&self) -> Option<TypedSemiMajorAxisParam<U, Hyperbolic, S>> {
        self.inner
            .to_semi_major_axis()
            .map(TypedSemiMajorAxisParam::from_inner)
    }
}

#[cfg(feature = "serde")]
mod periapsis_serde {
    use super::*;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    #[derive(Serialize, Deserialize)]
    #[serde(bound(serialize = "S: Serialize", deserialize = "S: Deserialize<'de>"))]
    struct PeriapsisParamProxy<U: LengthUnit, S: Real> {
        periapsis_distance: Quantity<U, S>,
        eccentricity: S,
    }

    impl<U: LengthUnit, S: Real + Serialize> Serialize for PeriapsisParam<U, S> {
        fn serialize<Ser: Serializer>(&self, s: Ser) -> Result<Ser::Ok, Ser::Error> {
            PeriapsisParamProxy {
                periapsis_distance: self.periapsis_distance,
                eccentricity: self.eccentricity,
            }
            .serialize(s)
        }
    }

    impl<'de, U: LengthUnit, S: Real + Deserialize<'de>> Deserialize<'de> for PeriapsisParam<U, S> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            let proxy = PeriapsisParamProxy::<U, S>::deserialize(d)?;
            PeriapsisParam::try_new(proxy.periapsis_distance, proxy.eccentricity)
                .map_err(serde::de::Error::custom)
        }
    }

    impl<U: LengthUnit, K: KindMarker, S: Real> Serialize for TypedPeriapsisParam<U, K, S>
    where
        PeriapsisParam<U, S>: Serialize,
    {
        fn serialize<Ser: Serializer>(&self, s: Ser) -> Result<Ser::Ok, Ser::Error> {
            self.inner.serialize(s)
        }
    }

    impl<'de, U: LengthUnit, K: KindMarker, S: Real> Deserialize<'de> for TypedPeriapsisParam<U, K, S>
    where
        PeriapsisParam<U, S>: Deserialize<'de>,
    {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            let inner = PeriapsisParam::<U, S>::deserialize(d)?;
            if inner.kind() != K::KIND {
                return Err(serde::de::Error::custom(
                    "eccentricity does not match the expected conic kind",
                ));
            }
            Ok(Self {
                inner,
                _kind: PhantomData,
            })
        }
    }
}
