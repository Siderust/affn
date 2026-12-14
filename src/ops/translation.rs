//! Translation vector operator.

use crate::cartesian::xyz::XYZ;
use crate::{numerical, NumericalError};
use core::marker::PhantomData;
use core::ops::Neg;
use qtty::unit::Meter;
use qtty::{Quantity, Real, Scalar, Unit};

/// A finite unit-typed translation in 3D space.
///
/// ```compile_fail
/// use affn::{ops::Translation3, qtty::unit::Meter};
/// let mut translation = Translation3::<Meter>::ZERO;
/// translation.v[0] = f64::NAN;
/// ```
///
/// This is a pure mathematical operator representing a displacement.
/// The type parameter `U` carries the unit of the displacement components,
/// so that mixing translations built from different units is a compile-time
/// error when applied to typed coordinates.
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

    /// Creates a translation without finiteness checks.
    #[inline]
    pub const fn from_array_unchecked(v: [S; 3]) -> Self {
        Self {
            v,
            _unit: PhantomData,
        }
    }

    #[inline]
    pub(super) fn shift(&self, input: [S; 3]) -> [S; 3] {
        crate::components::add(input, self.v)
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

impl<U: Unit, S: Scalar + Neg<Output = S>> Translation3<U, S> {
    /// Returns the inverse translation. Negating a finite offset is exact.
    #[inline]
    #[must_use]
    pub fn inverse(&self) -> Self {
        Self {
            v: self.v.map(|component| -component),
            _unit: PhantomData,
        }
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

impl<U: Unit, S: Scalar + Neg<Output = S>> core::ops::Neg for Translation3<U, S> {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self::Output {
        self.inverse()
    }
}

forward_ref_unop! { impl[U: Unit, S: Scalar + Neg<Output = S>] Neg, neg for Translation3<U, S> }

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

    use qtty::unit::{Kilometer, Meter};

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
    fn test_translation_helpers_and_ops() {
        let t = Translation3::<Meter>::from_array([1.0, 2.0, 3.0]).unwrap();
        assert_eq!(t.as_array(), &[1.0, 2.0, 3.0]);

        let applied = t
            .apply_xyz(crate::cartesian::xyz::XYZ::new(0.0, 0.0, 0.0))
            .unwrap();
        assert_array_eq(
            [applied.x(), applied.y(), applied.z()],
            [1.0, 2.0, 3.0],
            "apply_xyz",
        );

        let sum = (t + Translation3::<Meter>::new(1.0, 0.0, 0.0).unwrap()).unwrap();
        assert_eq!(sum.as_array(), &[2.0, 2.0, 3.0]);
        let neg = -t;
        assert_eq!(neg.as_array(), &[-1.0, -2.0, -3.0]);

        let default = Translation3::<Meter>::default();
        assert_eq!(default, Translation3::<Meter>::ZERO);
        let as_xyz = t.as_xyz();
        assert_array_eq(
            [as_xyz.x(), as_xyz.y(), as_xyz.z()],
            [1.0, 2.0, 3.0],
            "as_xyz",
        );
    }

    #[test]
    fn test_translation_mul_f64_array() {
        let t = Translation3::<Meter>::new(1.0, 2.0, 3.0).unwrap();
        let result = (t * [0.0, 0.0, 0.0]).unwrap();
        assert_array_eq(result, [1.0, 2.0, 3.0], "Translation * [f64; 3]");
    }

    #[test]
    fn test_translation_mul_quantity_array() {
        use qtty::Quantity;
        let t = Translation3::<Meter>::new(1.0, 2.0, 3.0).unwrap();
        let v = [
            Quantity::<Meter>::new(10.0),
            Quantity::<Meter>::new(20.0),
            Quantity::<Meter>::new(30.0),
        ];
        let result = (t * v).unwrap();
        assert!((result[0].value() - 11.0).abs() < EPSILON);
        assert!((result[1].value() - 22.0).abs() < EPSILON);
        assert!((result[2].value() - 33.0).abs() < EPSILON);
    }

    #[test]
    fn test_translation_from_quantities() {
        use qtty::Quantity;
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

    #[test]
    fn test_translation_as_quantities() {
        use qtty::Quantity;
        let t = Translation3::<Kilometer>::new(100.0, 200.0, 300.0).unwrap();
        let q: [Quantity<Kilometer>; 3] = t.as_quantities();
        assert!((q[0].value() - 100.0).abs() < EPSILON);
        assert!((q[1].value() - 200.0).abs() < EPSILON);
        assert!((q[2].value() - 300.0).abs() < EPSILON);
    }

    #[test]
    fn test_translation_to_unit() {
        let t_m = Translation3::<Meter>::new(1500.0, 0.0, 0.0).unwrap();
        let t_km: Translation3<Kilometer> = t_m.to_unit().unwrap();
        assert!((t_km.v[0] - 1.5).abs() < EPSILON);
    }

    #[test]
    fn test_translation_from_as_quantities_roundtrip() {
        use qtty::Quantity;
        let original = [
            Quantity::<Meter>::new(1.5),
            Quantity::<Meter>::new(-2.3),
            Quantity::<Meter>::new(4.7),
        ];
        let t = Translation3::from_quantities(original).unwrap();
        let back: [Quantity<Meter>; 3] = t.as_quantities();
        assert!((back[0].value() - original[0].value()).abs() < EPSILON);
        assert!((back[1].value() - original[1].value()).abs() < EPSILON);
        assert!((back[2].value() - original[2].value()).abs() < EPSILON);
    }

    #[test]
    fn f32_translation_preserves_scalar() {
        let t = Translation3::<Meter, f32>::new(1.0, 2.0, 3.0).unwrap();
        assert_eq!(t.apply_array([0.0_f32, 0.0, 0.0]).unwrap(), [1.0, 2.0, 3.0]);
    }
}
