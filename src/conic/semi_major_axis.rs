//! Semi-major-axis-based conic parameterisations and typed classification wrappers.

use core::marker::PhantomData;

use qtty::length::LengthUnit;
use qtty::unit::Meter;
use qtty::{Quantity, Real};

use super::internal::{
    classify_eccentricity_unchecked, validate_eccentricity, validate_positive_length,
};
use super::{
    sealed, ConicKind, ConicShape, ConicValidationError, Elliptic, Hyperbolic,
    NonParabolicKindMarker, PeriapsisParam, TypedPeriapsisParam,
};

/// Conic geometry expressed using semi-major axis.
///
/// Only valid for non-parabolic conics (`e != 1`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SemiMajorAxisParam<U: LengthUnit = Meter, S: Real = f64> {
    semi_major_axis: Quantity<U, S>,
    eccentricity: S,
}

impl<U: LengthUnit, S: Real> sealed::ConicShapeSealed for SemiMajorAxisParam<U, S> {}

impl<U: LengthUnit, S: Real> ConicShape for SemiMajorAxisParam<U, S> {
    type Scalar = S;

    fn shape_name() -> &'static str {
        "semi_major_axis"
    }

    fn eccentricity(&self) -> S {
        self.eccentricity
    }

    fn kind(&self) -> ConicKind {
        classify_eccentricity_unchecked(self.eccentricity)
    }
}

impl<U: LengthUnit, S: Real> SemiMajorAxisParam<U, S> {
    /// Constructs a validated semi-major-axis-based conic shape.
    ///
    /// `semi_major_axis` must be finite and strictly positive, and
    /// `eccentricity` must be finite, non-negative, and not equal to `1`.
    pub fn try_new(
        semi_major_axis: Quantity<U, S>,
        eccentricity: S,
    ) -> Result<Self, ConicValidationError> {
        validate_positive_length(semi_major_axis, ConicValidationError::InvalidSemiMajorAxis)?;
        validate_eccentricity(eccentricity)?;
        if eccentricity == S::ONE {
            return Err(ConicValidationError::ParabolicSemiMajorAxis);
        }
        Ok(Self {
            semi_major_axis,
            eccentricity,
        })
    }

    /// Constructs a semi-major-axis conic shape without validation.
    ///
    /// The caller must ensure the same invariants enforced by
    /// [`try_new`](Self::try_new), including `e != 1`.
    pub const fn new_unchecked(semi_major_axis: Quantity<U, S>, eccentricity: S) -> Self {
        Self {
            semi_major_axis,
            eccentricity,
        }
    }

    /// The semi-major axis.
    #[inline]
    pub const fn semi_major_axis(&self) -> Quantity<U, S> {
        self.semi_major_axis
    }

    /// The orbital eccentricity.
    #[inline]
    pub const fn eccentricity(&self) -> S {
        self.eccentricity
    }

    /// Converts to periapsis-distance form using `q = a * |1 - e|`.
    ///
    /// Returns `None` for any non-finite or non-positive derived periapsis
    /// distance.
    pub fn to_periapsis(&self) -> Option<PeriapsisParam<U, S>> {
        let e = self.eccentricity;
        let q = self.semi_major_axis * (S::ONE - e).abs();
        if !q.is_finite() || q <= Quantity::zero() {
            return None;
        }
        Some(PeriapsisParam::new_unchecked(q, e))
    }

    /// Classifies this shape, returning a kind-typed wrapper with identical data.
    pub fn classify(self) -> ClassifiedSemiMajorAxisParam<U, S> {
        match self.kind() {
            ConicKind::Elliptic => {
                ClassifiedSemiMajorAxisParam::Elliptic(TypedSemiMajorAxisParam::from_inner(self))
            }
            ConicKind::Hyperbolic => {
                ClassifiedSemiMajorAxisParam::Hyperbolic(TypedSemiMajorAxisParam::from_inner(self))
            }
            ConicKind::Parabolic => {
                unreachable!("SemiMajorAxisParam rejects e == 1 at construction")
            }
        }
    }
}

/// Result of classifying an erased `SemiMajorAxisParam`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ClassifiedSemiMajorAxisParam<U: LengthUnit = Meter, S: Real = f64> {
    /// Elliptic conic (`0 <= e < 1`).
    Elliptic(TypedSemiMajorAxisParam<U, Elliptic, S>),
    /// Hyperbolic conic (`e > 1`).
    Hyperbolic(TypedSemiMajorAxisParam<U, Hyperbolic, S>),
}

/// Semi-major-axis parameterisation branded with a non-parabolic kind `K`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TypedSemiMajorAxisParam<U: LengthUnit, K: NonParabolicKindMarker, S: Real = f64> {
    inner: SemiMajorAxisParam<U, S>,
    _kind: PhantomData<K>,
}

impl<U: LengthUnit, K: NonParabolicKindMarker, S: Real> sealed::ConicShapeSealed
    for TypedSemiMajorAxisParam<U, K, S>
{
}

impl<U: LengthUnit, K: NonParabolicKindMarker, S: Real> ConicShape
    for TypedSemiMajorAxisParam<U, K, S>
{
    type Scalar = S;

    fn shape_name() -> &'static str {
        "semi_major_axis"
    }

    fn eccentricity(&self) -> S {
        self.inner.eccentricity()
    }

    fn kind(&self) -> ConicKind {
        K::conic_kind()
    }
}

impl<U: LengthUnit, K: NonParabolicKindMarker, S: Real> TypedSemiMajorAxisParam<U, K, S> {
    /// Wraps an erased semi-major-axis shape that is already known to match `K`.
    pub(super) const fn from_inner(inner: SemiMajorAxisParam<U, S>) -> Self {
        Self {
            inner,
            _kind: PhantomData,
        }
    }

    /// Wraps `inner` without checking that its eccentricity matches kind `K`.
    ///
    /// Intended for `const` contexts where the eccentricity is a known-correct
    /// compile-time constant. For all other cases prefer [`new`](Self::new).
    pub const fn new_unchecked(inner: SemiMajorAxisParam<U, S>) -> Self {
        Self {
            inner,
            _kind: PhantomData,
        }
    }

    /// Returns `Some` if `inner`'s eccentricity matches kind `K`, `None` otherwise.
    ///
    /// Prefer this over [`new_unchecked`](Self::new_unchecked) whenever the kind
    /// is only known at runtime.
    pub fn new(inner: SemiMajorAxisParam<U, S>) -> Option<Self> {
        if inner.kind() == K::conic_kind() {
            Some(Self {
                inner,
                _kind: PhantomData,
            })
        } else {
            None
        }
    }

    /// The semi-major axis.
    #[inline]
    pub const fn semi_major_axis(&self) -> Quantity<U, S> {
        self.inner.semi_major_axis()
    }

    /// The orbital eccentricity.
    #[inline]
    pub const fn eccentricity(&self) -> S {
        self.inner.eccentricity()
    }

    /// Returns the inner erased shape, dropping the compile-time kind marker.
    #[inline]
    pub const fn into_inner(self) -> SemiMajorAxisParam<U, S> {
        self.inner
    }

    /// Converts to periapsis-distance form, preserving the compile-time kind.
    ///
    /// Returns `None` if the derived periapsis distance overflows or becomes
    /// non-finite.
    pub fn to_periapsis(&self) -> Option<TypedPeriapsisParam<U, K, S>> {
        self.inner
            .to_periapsis()
            .map(TypedPeriapsisParam::from_inner)
    }
}

#[cfg(feature = "serde")]
mod semi_major_axis_serde {
    use super::*;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    #[derive(Serialize, Deserialize)]
    #[serde(bound(serialize = "S: Serialize", deserialize = "S: Deserialize<'de>"))]
    struct SemiMajorAxisParamProxy<U: LengthUnit, S: Real> {
        semi_major_axis: Quantity<U, S>,
        eccentricity: S,
    }

    impl<U: LengthUnit, S: Real + Serialize> Serialize for SemiMajorAxisParam<U, S> {
        fn serialize<Ser: Serializer>(&self, s: Ser) -> Result<Ser::Ok, Ser::Error> {
            SemiMajorAxisParamProxy {
                semi_major_axis: self.semi_major_axis,
                eccentricity: self.eccentricity,
            }
            .serialize(s)
        }
    }

    impl<'de, U: LengthUnit, S: Real + Deserialize<'de>> Deserialize<'de> for SemiMajorAxisParam<U, S> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            let proxy = SemiMajorAxisParamProxy::<U, S>::deserialize(d)?;
            SemiMajorAxisParam::try_new(proxy.semi_major_axis, proxy.eccentricity)
                .map_err(serde::de::Error::custom)
        }
    }

    impl<U: LengthUnit, K: NonParabolicKindMarker, S: Real> Serialize
        for TypedSemiMajorAxisParam<U, K, S>
    where
        SemiMajorAxisParam<U, S>: Serialize,
    {
        fn serialize<Ser: Serializer>(&self, s: Ser) -> Result<Ser::Ok, Ser::Error> {
            self.inner.serialize(s)
        }
    }

    impl<'de, U: LengthUnit, K: NonParabolicKindMarker, S: Real> Deserialize<'de>
        for TypedSemiMajorAxisParam<U, K, S>
    where
        SemiMajorAxisParam<U, S>: Deserialize<'de>,
    {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            let inner = SemiMajorAxisParam::<U, S>::deserialize(d)?;
            if inner.kind() != K::conic_kind() {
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
