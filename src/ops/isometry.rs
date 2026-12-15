//! Rigid body transformation (rotation + translation).

use super::{Rotation3, Translation3};
use crate::cartesian::xyz::XYZ;
use crate::{numerical, NumericalError};
use core::marker::PhantomData;
use qtty::unit::Meter;
use qtty::{Real, Unit};

/// A rigid body transformation combining rotation and translation.
///
/// An isometry preserves distances and angles. It consists of:
/// 1. A rotation component (`Rotation3<S>`)
/// 2. A translation component (`Translation3<U, S>`)
///
/// Mathematically: `p' = R * p + t`
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Isometry3<U: Unit = Meter, S: Real = f64> {
    /// The rotation component.
    rotation: Rotation3<S>,
    /// The translation component (applied after rotation), in unit `U`.
    translation: Translation3<U, S>,
    _unit: PhantomData<U>,
}

impl<U: Unit, S: Real> Isometry3<U, S> {
    /// The identity isometry (no transformation).
    pub const IDENTITY: Self = Self {
        rotation: Rotation3::IDENTITY,
        translation: Translation3::ZERO,
        _unit: PhantomData,
    };

    /// Creates a new isometry from rotation and translation.
    #[inline]
    #[must_use]
    pub const fn new(rotation: Rotation3<S>, translation: Translation3<U, S>) -> Self {
        Self {
            rotation,
            translation,
            _unit: PhantomData,
        }
    }

    /// Creates an isometry with only rotation (no translation).
    #[inline]
    #[must_use]
    pub const fn from_rotation(rotation: Rotation3<S>) -> Self {
        Self {
            rotation,
            translation: Translation3::ZERO,
            _unit: PhantomData,
        }
    }

    /// Creates an isometry with only translation (no rotation).
    #[inline]
    #[must_use]
    pub const fn from_translation(translation: Translation3<U, S>) -> Self {
        Self {
            rotation: Rotation3::IDENTITY,
            translation,
            _unit: PhantomData,
        }
    }

    /// Returns the proper rotation component.
    pub const fn rotation(&self) -> Rotation3<S> {
        self.rotation
    }

    /// Returns the finite translation in the output basis.
    pub const fn translation(&self) -> &Translation3<U, S> {
        &self.translation
    }

    /// Returns the inverse, `(Rᵀ, -Rᵀ t)`, if its offset is representable.
    #[inline]
    pub fn inverse(&self) -> Result<Self, NumericalError> {
        let rotation = self.rotation.inverse();
        let offset = rotation
            .apply_array(*self.translation.as_array())
            .map(numerical::negate);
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
    #[inline]
    pub fn apply_point(&self, p: [S; 3]) -> Result<[S; 3], NumericalError> {
        numerical::checked_apply(p, |input| self.map_point(input))
    }

    #[inline]
    fn map_point(&self, input: [S; 3]) -> [S; 3] {
        self.translation.shift(self.rotation.apply_array(input))
    }

    /// Applies this isometry to a point with finite components.
    #[inline]
    pub(crate) fn apply_xyz(&self, xyz: XYZ<S>) -> Result<XYZ<S>, NumericalError> {
        self.apply_point(*xyz.as_array()).map(XYZ::from_array)
    }

    /// Applies only the rotation component (for vectors/directions).
    #[inline]
    pub fn apply_vector(&self, v: [S; 3]) -> Result<[S; 3], NumericalError> {
        numerical::checked_apply(v, |input| self.rotation.apply_array(input))
    }

    /// Applies only the rotation component to an `XYZ<S>`.
    #[inline]
    pub fn apply_vector_xyz(&self, xyz: XYZ<S>) -> Result<XYZ<S>, NumericalError> {
        self.apply_vector(*xyz.as_array()).map(XYZ::from_array)
    }
}

impl<U: Unit, S: Real> Default for Isometry3<U, S> {
    fn default() -> Self {
        Self::IDENTITY
    }
}

impl<U: Unit, S: Real> core::ops::Mul for Isometry3<U, S> {
    type Output = Result<Self, NumericalError>;

    #[inline]
    fn mul(self, rhs: Self) -> Self::Output {
        self.compose(&rhs)
    }
}

forward_ref_binop! { impl[U: Unit, S: Real] Mul, mul for Isometry3<U, S>, Isometry3<U, S> }

impl<U: Unit, S: Real> core::ops::Mul<[S; 3]> for Isometry3<U, S> {
    type Output = Result<[S; 3], NumericalError>;

    #[inline]
    fn mul(self, rhs: [S; 3]) -> Self::Output {
        self.apply_point(rhs)
    }
}

forward_ref_binop! { impl[U: Unit, S: Real] Mul, mul for Isometry3<U, S>, [S; 3] }

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ops::{Rotation3, Translation3};
    use core::f64::consts::FRAC_PI_2;
    use qtty::angular::Radians;
    use qtty::unit::Meter;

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
    fn identity_is_default() {
        let iso = Isometry3::<Meter>::IDENTITY;
        assert_array_eq(
            iso.apply_point([1.0, 2.0, 3.0]).unwrap(),
            [1.0, 2.0, 3.0],
            "id",
        );
    }

    #[test]
    fn rotation_then_translation() {
        let rot = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let trans = Translation3::<Meter>::new(1.0, 0.0, 0.0).unwrap();
        let iso = Isometry3::new(rot, trans);
        assert_array_eq(
            iso.apply_point([1.0, 0.0, 0.0]).unwrap(),
            [1.0, 1.0, 0.0],
            "R+t",
        );
    }

    #[test]
    fn inverse_round_trip() {
        let rot = Rotation3::rz(Radians::new(0.5)).unwrap();
        let trans = Translation3::<Meter>::new(1.0, 2.0, 3.0).unwrap();
        let iso = Isometry3::new(rot, trans);
        let p = [4.0, 5.0, 6.0];
        let mapped = iso.apply_point(p).unwrap();
        let back = iso.inverse().unwrap().apply_point(mapped).unwrap();
        assert_array_eq(back, p, "inverse");
    }

    #[test]
    fn f32_isometry_preserves_scalar() {
        let iso = Isometry3::<Meter, f32>::from_translation(
            Translation3::<Meter, f32>::new(1.0, 2.0, 3.0).unwrap(),
        );
        assert_eq!(
            iso.apply_point([0.0_f32, 0.0, 0.0]).unwrap(),
            [1.0, 2.0, 3.0]
        );
    }
}
