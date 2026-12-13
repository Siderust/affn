//! Rigid body transformation (rotation + translation).

use super::{Rotation3, Translation3};
use crate::cartesian::xyz::XYZ;
use crate::{numerical, NumericalError};
use core::marker::PhantomData;
use qtty::units::Meter;
use qtty::Unit;

/// A rigid body transformation combining rotation and translation.
///
/// An isometry preserves distances and angles. It consists of:
/// 1. A rotation component (`Rotation3`)
/// 2. A translation component (`Translation3<U>`)
///
/// The type parameter `U` is the unit of the translation component.
/// When applying an isometry to a `Position<C, F, U>`, the translation
/// is interpreted in unit `U`, matching the position's unit.
///
/// # Application Order
///
/// When applying an isometry to a point:
/// 1. First, the rotation is applied.
/// 2. Then, the translation is applied.
///
/// Mathematically: `p' = R * p + t`
///
/// The additive offset `t` is expressed in the output basis. If `d` is
/// the displacement from the source origin to the destination origin in the
/// input basis, the offset is `-R * d`. Free vectors and directions use
/// only the rotation.
///
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Isometry3<U: Unit = Meter> {
    /// The rotation component.
    rotation: Rotation3,
    /// The translation component (applied after rotation), in unit `U`.
    translation: Translation3<U>,
    _unit: PhantomData<U>,
}

impl<U: Unit> Isometry3<U> {
    /// The identity isometry (no transformation).
    pub const IDENTITY: Self = Self {
        rotation: Rotation3::IDENTITY,
        translation: Translation3::ZERO,
        _unit: PhantomData,
    };

    /// Creates a new isometry from rotation and translation.
    #[inline]
    #[must_use]
    pub const fn new(rotation: Rotation3, translation: Translation3<U>) -> Self {
        Self {
            rotation,
            translation,
            _unit: PhantomData,
        }
    }

    /// Creates an isometry with only rotation (no translation).
    #[inline]
    #[must_use]
    pub const fn from_rotation(rotation: Rotation3) -> Self {
        Self {
            rotation,
            translation: Translation3::ZERO,
            _unit: PhantomData,
        }
    }

    /// Creates an isometry with only translation (no rotation).
    #[inline]
    #[must_use]
    pub const fn from_translation(translation: Translation3<U>) -> Self {
        Self {
            rotation: Rotation3::IDENTITY,
            translation,
            _unit: PhantomData,
        }
    }

    /// Returns the proper rotation component.
    pub const fn rotation(&self) -> Rotation3 {
        self.rotation
    }

    /// Returns the finite translation in the output basis.
    pub const fn translation(&self) -> &Translation3<U> {
        &self.translation
    }

    /// Returns the inverse, `(Rᵀ, -Rᵀ t)`, if its offset is representable.
    #[inline]
    pub fn inverse(&self) -> Result<Self, NumericalError> {
        let rotation = self.rotation.inverse();
        let offset = rotation
            .apply_array(*self.translation.as_array())
            .map(|value| -value);
        Ok(Self::new(rotation, Translation3::from_result(offset)?))
    }

    /// Applies `other` before `self`, returning an error for an unrepresentable offset.
    #[inline]
    pub fn compose(&self, other: &Self) -> Result<Self, NumericalError> {
        let offset = self.map_point(*other.translation.as_array());
        Ok(Self::new(
            self.rotation.compose(&other.rotation),
            Translation3::from_result(offset)?,
        ))
    }

    /// Applies `R p + t` to a point in the translation's unit.
    /// Non-finite inputs and non-representable arithmetic return recoverable errors.
    #[inline]
    pub fn apply_point(&self, p: [f64; 3]) -> Result<[f64; 3], NumericalError> {
        numerical::checked_apply(p, |input| self.map_point(input))
    }

    #[inline]
    fn map_point(&self, input: [f64; 3]) -> [f64; 3] {
        self.translation.shift(self.rotation.apply_array(input))
    }

    /// Applies this isometry to a point with finite components.
    #[inline]
    pub fn apply_xyz(&self, xyz: XYZ<f64>) -> Result<XYZ<f64>, NumericalError> {
        self.apply_point(*xyz.as_array()).map(XYZ::from_array)
    }

    /// Applies only the rotation component (for vectors/directions).
    ///
    /// Use this for free vectors that are translation-invariant.
    #[inline]
    pub fn apply_vector(&self, v: [f64; 3]) -> Result<[f64; 3], NumericalError> {
        numerical::checked_apply(v, |input| self.rotation.apply_array(input))
    }

    /// Applies only the rotation component to an `XYZ<f64>`.
    #[inline]
    pub fn apply_vector_xyz(&self, xyz: XYZ<f64>) -> Result<XYZ<f64>, NumericalError> {
        self.apply_vector(*xyz.as_array()).map(XYZ::from_array)
    }
}

impl<U: Unit> Default for Isometry3<U> {
    fn default() -> Self {
        Self::IDENTITY
    }
}

impl<U: Unit> core::ops::Mul for Isometry3<U> {
    type Output = Result<Self, NumericalError>;

    #[inline]
    fn mul(self, rhs: Self) -> Self::Output {
        self.compose(&rhs)
    }
}

forward_ref_binop! { impl[U: Unit] Mul, mul for Isometry3<U>, Isometry3<U> }

/// Applies an isometry (rotation + translation) to a raw `[f64; 3]` point: `R * p + t`.
///
/// The caller is responsible for ensuring the array values are in the same unit
/// as the isometry's translation component.
impl<U: Unit> core::ops::Mul<[f64; 3]> for Isometry3<U> {
    type Output = Result<[f64; 3], NumericalError>;

    #[inline]
    fn mul(self, rhs: [f64; 3]) -> Self::Output {
        self.apply_point(rhs)
    }
}

forward_ref_binop! { impl[U: Unit] Mul, mul for Isometry3<U>, [f64; 3] }

// Mul<[Quantity<U>; 3]>, Mul<XYZ<Quantity<U>>>, and Mul<Position<C,F,U>>
// are implemented directly in the parent module (ops/mod.rs).

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cartesian::xyz::XYZ;
    use core::f64::consts::FRAC_PI_2;
    use qtty::angular::Radians;
    use qtty::units::Meter;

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
    fn test_isometry_identity() {
        let iso = Isometry3::<Meter>::IDENTITY;
        let p = [1.0, 2.0, 3.0];
        assert_array_eq(
            iso.apply_point(p).unwrap(),
            p,
            "Identity isometry should not change point",
        );
    }

    #[test]
    fn test_isometry_rotation_only() {
        let rot = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let iso = Isometry3::<Meter>::from_rotation(rot);

        let p = [1.0, 0.0, 0.0];
        let result = iso.apply_point(p).unwrap();
        assert_array_eq(result, [0.0, 1.0, 0.0], "Rotation-only isometry");
    }

    #[test]
    fn test_isometry_translation_only() {
        let trans = Translation3::<Meter>::new(1.0, 2.0, 3.0).unwrap();
        let iso = Isometry3::from_translation(trans);

        let p = [0.0, 0.0, 0.0];
        let result = iso.apply_point(p).unwrap();
        assert_array_eq(result, [1.0, 2.0, 3.0], "Translation-only isometry");
    }

    #[test]
    fn test_isometry_combined() {
        let rot = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let trans = Translation3::<Meter>::new(1.0, 0.0, 0.0).unwrap();
        let iso = Isometry3::new(rot, trans);

        let p = [1.0, 0.0, 0.0];
        let result = iso.apply_point(p).unwrap();
        assert_array_eq(result, [1.0, 1.0, 0.0], "Combined isometry");
    }

    #[test]
    fn test_isometry_inverse() {
        let rot = Rotation3::rz(Radians::new(0.5)).unwrap();
        let trans = Translation3::<Meter>::new(1.0, 2.0, 3.0).unwrap();
        let iso = Isometry3::new(rot, trans);
        let iso_inv = iso.inverse().unwrap();

        let p = [4.0, 5.0, 6.0];
        let transformed = iso.apply_point(p).unwrap();
        let recovered = iso_inv.apply_point(transformed).unwrap();
        assert_array_eq(recovered, p, "Isometry inverse should recover original");
    }

    #[test]
    fn test_isometry_composition() {
        let iso1 = Isometry3::new(
            Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap(),
            Translation3::<Meter>::new(1.0, 0.0, 0.0).unwrap(),
        );
        let iso2 = Isometry3::new(
            Rotation3::rx(Radians::new(FRAC_PI_2)).unwrap(),
            Translation3::<Meter>::new(0.0, 1.0, 0.0).unwrap(),
        );

        let composed = iso1.compose(&iso2).unwrap();
        let p = [0.0, 0.0, 0.0];

        let result = composed.apply_point(p).unwrap();
        assert_array_eq(result, [0.0, 0.0, 0.0], "Composed isometry");
    }

    #[test]
    fn test_isometry_apply_vector() {
        let rot = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let trans = Translation3::<Meter>::new(100.0, 200.0, 300.0).unwrap();
        let iso = Isometry3::new(rot, trans);

        let v = [1.0, 0.0, 0.0];
        let result = iso.apply_vector(v).unwrap();
        assert_array_eq(result, [0.0, 1.0, 0.0], "Vector ignores translation");
    }

    #[test]
    fn test_isometry_helpers_and_ops() {
        let iso: Isometry3<Meter> = Isometry3::default();
        assert_eq!(iso, Isometry3::<Meter>::IDENTITY);

        let iso1 = Isometry3::new(
            Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap(),
            Translation3::<Meter>::new(1.0, 0.0, 0.0).unwrap(),
        );
        let iso2 = Isometry3::from_translation(Translation3::<Meter>::new(0.0, 1.0, 0.0).unwrap());
        let composed = (iso1 * iso2).unwrap();

        let p = XYZ::new(1.0, 0.0, 0.0);
        let applied = composed.apply_xyz(p).unwrap();
        assert_array_eq(
            [applied.x(), applied.y(), applied.z()],
            [0.0, 1.0, 0.0],
            "apply_xyz",
        );

        let v = XYZ::new(1.0, 0.0, 0.0);
        let vec_only = composed.apply_vector_xyz(v).unwrap();
        assert_array_eq(
            [vec_only.x(), vec_only.y(), vec_only.z()],
            [0.0, 1.0, 0.0],
            "apply_vector_xyz",
        );
    }

    #[test]
    fn test_isometry_mul_f64_array() {
        let rot = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let trans = Translation3::<Meter>::new(1.0, 0.0, 0.0).unwrap();
        let iso = Isometry3::new(rot, trans);
        let result = (iso * [1.0, 0.0, 0.0]).unwrap();
        assert_array_eq(result, [1.0, 1.0, 0.0], "Isometry * [f64; 3]");
    }

    #[test]
    fn test_isometry_mul_quantity_array() {
        use qtty::Quantity;
        let rot = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let trans = Translation3::<Meter>::new(1.0, 0.0, 0.0).unwrap();
        let iso = Isometry3::new(rot, trans);
        let v = [
            Quantity::<Meter>::new(1.0),
            Quantity::<Meter>::new(0.0),
            Quantity::<Meter>::new(0.0),
        ];
        let result = (iso * v).unwrap();
        assert!((result[0].value() - 1.0).abs() < EPSILON);
        assert!((result[1].value() - 1.0).abs() < EPSILON);
        assert!((result[2].value()).abs() < EPSILON);
    }
}
