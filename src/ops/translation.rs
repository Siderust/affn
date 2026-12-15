//! Translation vector operator.

use crate::cartesian::xyz::XYZ;
use crate::{numerical, NumericalError};
use core::marker::PhantomData;
use qtty::convert::{ConversionError, ScalarUnitConvert};
use qtty::unit::Meter;
use qtty::{Exact, Quantity, Real, Scalar, Unit};

/// A finite unit-typed translation in 3D space.
///
/// Real offsets are checked for finiteness at construction. Exact offsets
/// use checked arithmetic through the Exact methods.
///
/// ```compile_fail
/// use affn::{ops::Translation3, qtty::unit::Meter};
/// let mut translation = Translation3::<Meter>::ZERO;
/// translation.v[0] = f64::NAN;
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Translation3<U: Unit = Meter, S: Scalar = f64> {
    /// The translation vector components, in unit `U`.
    v: [S; 3],
    _unit: PhantomData<U>,
}

impl<U: Unit, S: Scalar> Translation3<U, S> {
    /// Zero translation (no displacement).
    pub const ZERO: Self = Self {
        v: [S::ZERO, S::ZERO, S::ZERO],
        _unit: PhantomData,
    };

    /// Constructs an offset whose scalar values already satisfy its domain.
    #[inline]
    pub(crate) const fn from_array_unchecked(v: [S; 3]) -> Self {
        Self {
            v,
            _unit: PhantomData,
        }
    }

    /// Returns the translation as an array.
    #[inline]
    pub const fn as_array(&self) -> &[S; 3] {
        &self.v
    }

    /// Returns the stored components in unit `U`.
    #[inline]
    pub fn as_quantities(&self) -> [Quantity<U, S>; 3] {
        self.v.map(Quantity::new)
    }

    /// Returns the translation as an `XYZ<S>`.
    #[inline]
    pub fn as_xyz(&self) -> XYZ<S> {
        XYZ::from_array(self.v)
    }
}

impl<U: Unit, S: Real> Translation3<U, S> {
    #[inline]
    pub(super) fn shift(&self, input: [S; 3]) -> [S; 3] {
        crate::components::add(input, self.v)
    }

    /// Creates a new translation from raw component values in unit `U`.
    #[inline]
    pub fn new(x: S, y: S, z: S) -> Result<Self, NumericalError> {
        Self::from_array([x, y, z])
    }

    /// Creates a translation from an array, rejecting non-finite offsets.
    #[inline]
    pub fn from_array(v: [S; 3]) -> Result<Self, NumericalError> {
        if !v[0].is_finite() || !v[1].is_finite() || !v[2].is_finite() {
            return Err(NumericalError::NonFiniteInput);
        }
        Ok(Self::from_array_unchecked(v))
    }

    /// Creates an offset from arithmetic whose inputs are finite.
    #[inline]
    pub(crate) fn from_result(v: [S; 3]) -> Result<Self, NumericalError> {
        Ok(Self {
            v: numerical::finite_result(v)?,
            _unit: PhantomData,
        })
    }

    /// Creates a translation from finite Cartesian components.
    #[inline]
    pub fn from_xyz(xyz: XYZ<S>) -> Result<Self, NumericalError> {
        Self::from_array(*xyz.as_array())
    }

    /// Creates a translation from typed [`Quantity`] values.
    #[inline]
    pub fn from_quantities(v: [Quantity<U, S>; 3]) -> Result<Self, NumericalError> {
        Self::from_array(v.map(Quantity::value))
    }

    /// Returns the inverse translation.
    ///
    /// Negating a finite real offset is exact in IEEE arithmetic and cannot
    /// overflow the representation the way signed-integer negation can.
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

    /// Applies this translation to a raw array.
    #[inline]
    pub fn apply_array(&self, v: [S; 3]) -> Result<[S; 3], NumericalError> {
        numerical::checked_apply(v, |input| self.shift(input))
    }

    /// Applies this translation to an `XYZ<S>`.
    #[inline]
    pub fn apply_xyz(&self, xyz: XYZ<S>) -> Result<XYZ<S>, NumericalError> {
        self.apply_array(*xyz.as_array()).map(XYZ::from_array)
    }

    /// Converts this translation to a different unit of the same dimension.
    #[inline]
    pub fn to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(
        &self,
    ) -> Result<Translation3<U2, S>, NumericalError> {
        Translation3::from_result(super::convert_offset::<U, U2, S, 3>(self.v)?)
    }
}

impl<U: Unit, S: Exact> Translation3<U, S> {
    /// Constructs a translation from Exact components expressed in unit `U`.
    #[must_use]
    pub const fn from_exact(v: [Quantity<U, S>; 3]) -> Self {
        Self::from_array_unchecked([v[0].value(), v[1].value(), v[2].value()])
    }

    /// Applies this Exact offset to typed coordinates, checking each sum.
    pub fn try_apply_quantities(
        &self,
        point: [Quantity<U, S>; 3],
    ) -> Result<[Quantity<U, S>; 3], ConversionError> {
        crate::components::try_zip_exact(point, self.as_quantities(), Quantity::try_add)
    }

    /// Applies this Exact offset to values expressed in unit `U`.
    pub fn try_apply_array(&self, point: [S; 3]) -> Result<[S; 3], ConversionError> {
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
    ) -> Result<Translation3<U2, S>, ConversionError>
    where
        S: ScalarUnitConvert,
    {
        crate::components::try_to_unit(self.as_quantities()).map(Translation3::from_exact)
    }

    /// Returns the inverse of a signed Exact offset, or overflow if a
    /// component cannot be negated.
    ///
    /// ```compile_fail
    /// use affn::ops::Translation3;
    /// use qtty::unit::Meter;
    /// let _ = Translation3::<Meter, u32>::ZERO.try_inverse();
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

impl<U: Unit, S: Scalar> Default for Translation3<U, S> {
    fn default() -> Self {
        Self::ZERO
    }
}

impl<U: Unit, S: Real> core::ops::Add for Translation3<U, S> {
    type Output = Result<Self, NumericalError>;

    #[inline]
    fn add(self, rhs: Self) -> Self::Output {
        self.compose(&rhs)
    }
}

forward_ref_binop! { impl[U: Unit, S: Real] Add, add for Translation3<U, S>, Translation3<U, S> }

impl<U: Unit, S: Real> core::ops::Neg for Translation3<U, S> {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self::Output {
        self.inverse()
    }
}

forward_ref_unop! { impl[U: Unit, S: Real] Neg, neg for Translation3<U, S> }

/// Applies a translation to a raw point: `p + t`.
impl<U: Unit, S: Real> core::ops::Mul<[S; 3]> for Translation3<U, S> {
    type Output = Result<[S; 3], NumericalError>;

    #[inline]
    fn mul(self, rhs: [S; 3]) -> Self::Output {
        self.apply_array(rhs)
    }
}

forward_ref_binop! { impl[U: Unit, S: Real] Mul, mul for Translation3<U, S>, [S; 3] }

#[cfg(test)]
mod tests {
    use super::*;
    use qtty::unit::{Kilometer, Meter};

    const EPSILON: f64 = 1e-12;

    fn assert_array_eq(a: [f64; 3], b: [f64; 3], msg: &str) {
        assert!(
            (a[0] - b[0]).abs() < EPSILON
                && (a[1] - b[1]).abs() < EPSILON
                && (a[2] - b[2]).abs() < EPSILON,
            "{}: {:?} != {:?}",
            msg,
            a,
            b
        );
    }

    #[test]
    fn test_translation_zero() {
        let t = Translation3::<Meter>::ZERO;
        let v = [1.0, 2.0, 3.0];
        assert_array_eq(
            t.apply_array(v).unwrap(),
            v,
            "Zero translation should not change point",
        );
    }

    #[test]
    fn test_translation_apply() {
        let t = Translation3::<Meter>::new(1.0, 2.0, 3.0).unwrap();
        let p = [0.0, 0.0, 0.0];
        assert_array_eq(
            t.apply_array(p).unwrap(),
            [1.0, 2.0, 3.0],
            "Translation should offset point",
        );
    }

    #[test]
    fn test_translation_inverse() {
        let t = Translation3::<Meter>::new(1.0, 2.0, 3.0).unwrap();
        let t_inv = t.inverse();
        let p = [0.0, 0.0, 0.0];
        let result = t_inv.apply_array(t.apply_array(p).unwrap()).unwrap();
        assert_array_eq(result, p, "T * T^-1 should return to origin");
    }

    #[test]
    fn test_translation_compose() {
        let t1 = Translation3::<Meter>::new(1.0, 0.0, 0.0).unwrap();
        let t2 = Translation3::<Meter>::new(0.0, 1.0, 0.0).unwrap();
        let composed = t1.compose(&t2).unwrap();
        let p = [0.0, 0.0, 0.0];
        assert_array_eq(
            composed.apply_array(p).unwrap(),
            [1.0, 1.0, 0.0],
            "Composed translation",
        );
    }

    #[test]
    fn rejects_non_finite() {
        assert_eq!(
            Translation3::<Meter>::new(f64::NAN, 0.0, 0.0).err(),
            Some(NumericalError::NonFiniteInput)
        );
        assert_eq!(
            Translation3::<Meter, f32>::from_array([f32::INFINITY, 0.0, 0.0]).err(),
            Some(NumericalError::NonFiniteInput)
        );
    }

    #[test]
    fn f32_translation_preserves_scalar() {
        let t = Translation3::<Meter, f32>::new(1.0, 2.0, 3.0).unwrap();
        assert_eq!(t.apply_array([0.0_f32, 0.0, 0.0]).unwrap(), [1.0, 2.0, 3.0]);
        assert_eq!((-t).as_array(), &[-1.0, -2.0, -3.0]);
    }

    #[test]
    fn test_translation_to_unit() {
        let t_m = Translation3::<Meter>::new(1500.0, 0.0, 0.0).unwrap();
        let t_km: Translation3<Kilometer> = t_m.to_unit().unwrap();
        assert!((t_km.v[0] - 1.5).abs() < EPSILON);
    }

    #[test]
    fn test_translation_from_quantities() {
        let q = [
            Quantity::<Meter>::new(1.0),
            Quantity::<Meter>::new(0.5),
            Quantity::<Meter>::new(-0.3),
        ];
        let t = Translation3::from_quantities(q).unwrap();
        assert!((t.v[0] - 1.0).abs() < EPSILON);
        assert!((t.v[1] - 0.5).abs() < EPSILON);
        assert!((t.v[2] - (-0.3)).abs() < EPSILON);
    }
}
