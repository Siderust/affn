//! 2D unit-typed translation operator.

use crate::{numerical, NumericalError};
use core::marker::PhantomData;
use qtty::convert::{ConversionError, ScalarUnitConvert};
use qtty::{Exact, Quantity, Real, Scalar, Unit};

/// A finite unit-typed translation vector in 2D space.
///
/// Real offsets are checked for finiteness at construction. Exact offsets
/// use checked arithmetic through the Exact methods.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Translation2<U: Unit, S: Scalar = f64> {
    v: [S; 2],
    _unit: PhantomData<U>,
}

impl<U: Unit, S: Scalar> Translation2<U, S> {
    /// Zero translation.
    pub const ZERO: Self = Self {
        v: [S::ZERO, S::ZERO],
        _unit: PhantomData,
    };

    /// Constructs an offset whose scalar values already satisfy its domain.
    #[inline]
    pub(crate) const fn from_array_unchecked(v: [S; 2]) -> Self {
        Self {
            v,
            _unit: PhantomData,
        }
    }

    #[inline]
    #[must_use]
    pub const fn as_array(&self) -> &[S; 2] {
        &self.v
    }

    #[inline]
    #[must_use]
    pub fn as_quantities(&self) -> [Quantity<U, S>; 2] {
        [Quantity::new(self.v[0]), Quantity::new(self.v[1])]
    }
}

impl<U: Unit, S: Real> Translation2<U, S> {
    #[inline]
    pub(super) fn shift(&self, input: [S; 2]) -> [S; 2] {
        crate::components::add(input, self.v)
    }

    /// Creates a translation from finite components in unit `U`.
    #[inline]
    pub fn new(x: S, y: S) -> Result<Self, NumericalError> {
        Self::from_array([x, y])
    }

    /// Creates a translation from an array, rejecting non-finite offsets.
    #[inline]
    pub fn from_array(v: [S; 2]) -> Result<Self, NumericalError> {
        if !v[0].is_finite() || !v[1].is_finite() {
            return Err(NumericalError::NonFiniteInput);
        }
        Ok(Self::from_array_unchecked(v))
    }

    /// Creates an offset from arithmetic whose inputs are finite.
    #[inline]
    pub(super) fn from_result(v: [S; 2]) -> Result<Self, NumericalError> {
        Ok(Self {
            v: numerical::finite_result(v)?,
            _unit: PhantomData,
        })
    }

    /// Creates a translation from finite components in the chosen unit.
    pub fn from_quantities(v: [Quantity<U, S>; 2]) -> Result<Self, NumericalError> {
        Self::from_array(v.map(Quantity::value))
    }

    /// Returns the inverse translation.
    #[inline]
    #[must_use]
    pub fn inverse(&self) -> Self {
        Self {
            v: self.v.map(numerical::negate),
            _unit: PhantomData,
        }
    }

    /// Composes two translations. Returns an error if the sum overflows.
    #[inline]
    pub fn compose(&self, other: &Self) -> Result<Self, NumericalError> {
        Self::from_result(crate::components::add(self.v, other.v))
    }

    #[inline]
    pub fn apply_array(&self, v: [S; 2]) -> Result<[S; 2], NumericalError> {
        numerical::checked_apply(v, |input| self.shift(input))
    }

    #[inline]
    pub fn to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(
        &self,
    ) -> Result<Translation2<U2, S>, NumericalError> {
        Translation2::from_result(super::convert_offset::<U, U2, S, 2>(self.v)?)
    }
}

impl<U: Unit, S: Exact> Translation2<U, S> {
    /// Constructs a translation from Exact components expressed in unit `U`.
    #[must_use]
    pub const fn from_exact(v: [Quantity<U, S>; 2]) -> Self {
        Self::from_array_unchecked([v[0].value(), v[1].value()])
    }

    /// Applies this Exact offset to typed coordinates, checking each sum.
    pub fn try_apply_quantities(
        &self,
        point: [Quantity<U, S>; 2],
    ) -> Result<[Quantity<U, S>; 2], ConversionError> {
        crate::components::try_zip_exact(point, self.as_quantities(), Quantity::try_add)
    }

    /// Applies this Exact offset to values expressed in unit `U`.
    pub fn try_apply_array(&self, point: [S; 2]) -> Result<[S; 2], ConversionError> {
        self.try_apply_quantities(point.map(Quantity::new))
            .map(|result| result.map(Quantity::value))
    }

    /// Composes Exact offsets, reporting overflow of any component.
    pub fn try_compose(&self, other: &Self) -> Result<Self, ConversionError> {
        self.try_apply_quantities(other.as_quantities())
            .map(Self::from_exact)
    }

    /// Converts components to another unit under qtty's exact conversion policy.
    pub fn try_to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(
        &self,
    ) -> Result<Translation2<U2, S>, ConversionError>
    where
        S: ScalarUnitConvert,
    {
        crate::components::try_to_unit(self.as_quantities()).map(Translation2::from_exact)
    }

    /// Returns the inverse of a signed Exact offset, or overflow if a
    /// component cannot be negated.
    ///
    /// ```compile_fail
    /// use affn::ops::Translation2;
    /// use qtty::unit::Meter;
    /// let _ = Translation2::<Meter, u32>::ZERO.try_inverse();
    /// ```
    pub fn try_inverse(&self) -> Result<Self, ConversionError>
    where
        S: core::ops::Neg<Output = S>,
    {
        let mut inverse = self.as_quantities();
        for component in &mut inverse {
            *component = component.try_neg()?;
        }
        Ok(Self::from_exact(inverse))
    }
}

impl<U: Unit, S: Scalar> Default for Translation2<U, S> {
    fn default() -> Self {
        Self::ZERO
    }
}

impl<U: Unit, S: Real> core::ops::Add for Translation2<U, S> {
    type Output = Result<Self, NumericalError>;

    #[inline]
    fn add(self, rhs: Self) -> Self::Output {
        self.compose(&rhs)
    }
}

forward_ref_binop! { impl[U: Unit, S: Real] Add, add for Translation2<U, S>, Translation2<U, S> }

impl<U: Unit, S: Real> core::ops::Neg for Translation2<U, S> {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self::Output {
        self.inverse()
    }
}

forward_ref_unop! { impl[U: Unit, S: Real] Neg, neg for Translation2<U, S> }

impl<U: Unit, S: Real> core::ops::Mul<[S; 2]> for Translation2<U, S> {
    type Output = Result<[S; 2], NumericalError>;

    #[inline]
    fn mul(self, rhs: [S; 2]) -> Self::Output {
        self.apply_array(rhs)
    }
}

forward_ref_binop! { impl[U: Unit, S: Real] Mul, mul for Translation2<U, S>, [S; 2] }

#[cfg(test)]
mod tests {
    use super::*;
    use qtty::unit::Meter;
    use qtty::M;

    #[test]
    fn zero_is_default() {
        let t: Translation2<Meter> = Default::default();
        assert_eq!(t, Translation2::ZERO);
    }

    #[test]
    fn new_stores_components() {
        let t = Translation2::<Meter>::new(3.0, 4.0).unwrap();
        assert_eq!(t.v, [3.0, 4.0]);
    }

    #[test]
    fn from_quantities_round_trip() {
        let qs = [1.0 * M, 2.0 * M];
        let t = Translation2::from_quantities(qs).unwrap();
        let back = t.as_quantities();
        assert_eq!(back[0], 1.0 * M);
        assert_eq!(back[1], 2.0 * M);
    }

    #[test]
    fn inverse_negates() {
        let t = Translation2::<Meter>::new(3.0, -4.0).unwrap();
        assert_eq!(t.inverse().v, [-3.0, 4.0]);
    }

    #[test]
    fn compose_adds() {
        let a = Translation2::<Meter>::new(1.0, 2.0).unwrap();
        let b = Translation2::<Meter>::new(3.0, 4.0).unwrap();
        assert_eq!(a.compose(&b).unwrap().v, [4.0, 6.0]);
    }

    #[test]
    fn rejects_non_finite() {
        assert_eq!(
            Translation2::<Meter>::new(f64::NAN, 0.0).err(),
            Some(NumericalError::NonFiniteInput)
        );
    }

    #[test]
    fn f32_translation_preserves_scalar() {
        let t = Translation2::<Meter, f32>::new(1.0, 2.0).unwrap();
        assert_eq!(t.apply_array([3.0_f32, 4.0]).unwrap(), [4.0, 6.0]);
    }

    #[test]
    fn to_unit_converts() {
        use qtty::unit::Kilometer;
        let t = Translation2::<Meter>::new(1000.0, 2000.0).unwrap();
        let t_km: Translation2<Kilometer> = t.to_unit().unwrap();
        assert!((t_km.v[0] - 1.0).abs() < 1e-10);
        assert!((t_km.v[1] - 2.0).abs() < 1e-10);
    }
}
