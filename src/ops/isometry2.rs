//! 2D rigid body transform.

use super::{Rotation2, Translation2};
use crate::{numerical, NumericalError};
use core::marker::PhantomData;
use qtty::{Real, Unit};

/// A 2D isometry combining rotation and unit-typed translation.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Isometry2<U: Unit, S: Real = f64> {
    rotation: Rotation2<S>,
    translation: Translation2<U, S>,
    _unit: PhantomData<U>,
}

impl<U: Unit, S: Real> Isometry2<U, S> {
    /// Identity isometry.
    pub const IDENTITY: Self = Self {
        rotation: Rotation2::IDENTITY,
        translation: Translation2::ZERO,
        _unit: PhantomData,
    };

    #[inline]
    #[must_use]
    pub const fn new(rotation: Rotation2<S>, translation: Translation2<U, S>) -> Self {
        Self {
            rotation,
            translation,
            _unit: PhantomData,
        }
    }

    #[inline]
    #[must_use]
    pub const fn from_rotation(rotation: Rotation2<S>) -> Self {
        Self {
            rotation,
            translation: Translation2::ZERO,
            _unit: PhantomData,
        }
    }

    #[inline]
    #[must_use]
    pub const fn from_translation(translation: Translation2<U, S>) -> Self {
        Self {
            rotation: Rotation2::IDENTITY,
            translation,
            _unit: PhantomData,
        }
    }

    /// Returns the proper rotation component.
    pub const fn rotation(&self) -> Rotation2<S> {
        self.rotation
    }

    /// Returns the finite translation in the output basis.
    pub const fn translation(&self) -> &Translation2<U, S> {
        &self.translation
    }

    /// Returns the inverse, `(Rᵀ, -Rᵀ t)`, if its offset is representable.
    #[inline]
    pub fn inverse(&self) -> Result<Self, NumericalError> {
        let rotation = self.rotation.inverse();
        let offset = rotation
            .apply_array(*self.translation.as_array())
            .map(numerical::negate);
        Ok(Self::new(rotation, Translation2::from_result(offset)?))
    }

    /// Applies `other` before `self`, returning an error for an unrepresentable offset.
    #[inline]
    pub fn compose(&self, other: &Self) -> Result<Self, NumericalError> {
        let offset = self.map_point(*other.translation.as_array());
        Ok(Self::new(
            self.rotation.compose(&other.rotation),
            Translation2::from_result(offset)?,
        ))
    }

    /// Applies `R p + t` to a point in the translation's unit.
    #[inline]
    pub fn apply_point(&self, p: [S; 2]) -> Result<[S; 2], NumericalError> {
        numerical::checked_apply(p, |input| self.map_point(input))
    }

    #[inline]
    fn map_point(&self, input: [S; 2]) -> [S; 2] {
        self.translation.shift(self.rotation.apply_array(input))
    }

    #[inline]
    pub fn apply_vector(&self, v: [S; 2]) -> Result<[S; 2], NumericalError> {
        numerical::checked_apply(v, |input| self.rotation.apply_array(input))
    }
}

impl<U: Unit, S: Real> Default for Isometry2<U, S> {
    fn default() -> Self {
        Self::IDENTITY
    }
}

impl<U: Unit, S: Real> core::ops::Mul for Isometry2<U, S> {
    type Output = Result<Self, NumericalError>;

    #[inline]
    fn mul(self, rhs: Self) -> Self::Output {
        self.compose(&rhs)
    }
}

forward_ref_binop! { impl[U: Unit, S: Real] Mul, mul for Isometry2<U, S>, Isometry2<U, S> }

impl<U: Unit, S: Real> core::ops::Mul<[S; 2]> for Isometry2<U, S> {
    type Output = Result<[S; 2], NumericalError>;

    #[inline]
    fn mul(self, rhs: [S; 2]) -> Self::Output {
        self.apply_point(rhs)
    }
}

forward_ref_binop! { impl[U: Unit, S: Real] Mul, mul for Isometry2<U, S>, [S; 2] }

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ops::{Rotation2, Translation2};
    use core::f64::consts::FRAC_PI_2;
    use qtty::angular::Radians;
    use qtty::unit::Meter;

    fn approx_eq(a: [f64; 2], b: [f64; 2]) -> bool {
        (a[0] - b[0]).abs() < 1e-12 && (a[1] - b[1]).abs() < 1e-12
    }

    #[test]
    fn identity_is_default() {
        let id: Isometry2<Meter> = Default::default();
        assert_eq!(id, Isometry2::IDENTITY);
    }

    #[test]
    fn rotation_only() {
        let rot = Rotation2::from_angle(Radians::new(FRAC_PI_2)).unwrap();
        let iso = Isometry2::<Meter>::from_rotation(rot);
        let out = iso.apply_point([1.0, 0.0]).unwrap();
        assert!(approx_eq(out, [0.0, 1.0]));
    }

    #[test]
    fn translation_only() {
        let trans = Translation2::<Meter>::new(1.0, 2.0).unwrap();
        let iso = Isometry2::from_translation(trans);
        assert!(approx_eq(iso.apply_point([0.0, 0.0]).unwrap(), [1.0, 2.0]));
    }

    #[test]
    fn compose_and_inverse() {
        let rot = Rotation2::from_angle(Radians::new(FRAC_PI_2)).unwrap();
        let trans = Translation2::<Meter>::new(1.0, 0.0).unwrap();
        let iso = Isometry2::new(rot, trans);
        let p = [1.0, 0.0];
        let mapped = iso.apply_point(p).unwrap();
        let back = iso.inverse().unwrap().apply_point(mapped).unwrap();
        assert!(approx_eq(back, p));
    }

    #[test]
    fn f32_isometry_preserves_scalar() {
        let rot = Rotation2::<f32>::IDENTITY;
        let trans = Translation2::<Meter, f32>::new(1.0, 2.0).unwrap();
        let iso = Isometry2::new(rot, trans);
        assert_eq!(iso.apply_point([0.0_f32, 0.0]).unwrap(), [1.0, 2.0]);
    }
}
