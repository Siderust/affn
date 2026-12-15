//! 2D rotation operator.

use crate::numerical::{self, NumericalError};
use qtty::angular::Rad;
use qtty::{Quantity, Real, Transcendental};

/// A 2x2 rotation matrix for planar orientation transforms.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Rotation2<S: Real = f64> {
    m: [[S; 2]; 2],
}

impl<S: Real> Rotation2<S> {
    /// The identity rotation.
    pub const IDENTITY: Self = Self {
        m: [[S::ONE, S::ZERO], [S::ZERO, S::ONE]],
    };

    /// Creates a rotation from finite row-major coefficients whose columns
    /// are orthonormal and whose determinant is +1, within a scalar-scaled
    /// tolerance derived from the historical `f64` threshold of `1e-7`.
    /// The stored rotation uses the normalized first column and its
    /// perpendicular.
    #[inline]
    pub fn try_from_matrix(m: [[S; 2]; 2]) -> Result<Self, NumericalError> {
        let tol = numerical::tolerance::<S>(1e-7, 32.0);
        let [[a, b], [c, d]] = m;
        if ![a, b, c, d].iter().all(|value| value.is_finite()) {
            return Err(NumericalError::NonFiniteInput);
        }
        let residuals = [
            a * a + c * c - S::ONE,
            b * b + d * d - S::ONE,
            a * b + c * d,
            a * d - b * c - S::ONE,
        ];
        if !residuals.iter().all(|value| value.abs() <= tol) {
            return Err(NumericalError::InvalidRotation);
        }
        Ok(Self::from_first_column(a, c))
    }

    #[inline]
    fn from_first_column(c: S, s: S) -> Self {
        let squared_norm = c * c + s * s;
        let renorm_tol = numerical::epsilon::<S>() * S::from_f64(16.0);
        let (c, s) = if (squared_norm - S::ONE).abs() > renorm_tol {
            let norm = squared_norm.sqrt();
            (c / norm, s / norm)
        } else {
            (c, s)
        };
        Self {
            m: [[c, numerical::negate(s)], [s, c]],
        }
    }

    /// Creates a 2D counter-clockwise rotation from a finite angle.
    #[inline]
    pub fn from_angle(angle: Quantity<Rad, S>) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if !angle.value().is_finite() {
            return Err(NumericalError::NonFiniteInput);
        }
        let (s, c) = angle.sin_cos();
        Ok(Self {
            m: [[c, numerical::negate(s)], [s, c]],
        })
    }

    /// Returns the transpose, which is the inverse for a rotation matrix.
    #[inline]
    #[must_use]
    pub fn transpose(&self) -> Self {
        Self {
            m: [[self.m[0][0], self.m[1][0]], [self.m[0][1], self.m[1][1]]],
        }
    }

    /// Returns the inverse rotation.
    #[inline]
    #[must_use]
    pub fn inverse(&self) -> Self {
        self.transpose()
    }

    /// Composes two rotations. The result applies `other` first, then `self`.
    #[inline]
    #[must_use]
    pub fn compose(&self, other: &Self) -> Self {
        *self * *other
    }

    /// Applies this rotation to a raw column vector.
    #[inline]
    #[must_use]
    pub fn apply_array(&self, v: [S; 2]) -> [S; 2] {
        [
            self.m[0][0] * v[0] + self.m[0][1] * v[1],
            self.m[1][0] * v[0] + self.m[1][1] * v[1],
        ]
    }

    /// Returns the underlying row-major matrix.
    #[inline]
    #[must_use]
    pub const fn as_matrix(&self) -> &[[S; 2]; 2] {
        &self.m
    }
}

impl<S: Real> Default for Rotation2<S> {
    fn default() -> Self {
        Self::IDENTITY
    }
}

impl<S: Real> core::ops::Mul for Rotation2<S> {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self::Output {
        let [c, s] = self.apply_array([rhs.m[0][0], rhs.m[1][0]]);
        Self::from_first_column(c, s)
    }
}

forward_ref_binop! { impl[S: Real] Mul, mul for Rotation2<S>, Rotation2<S> }

impl<S: Real> core::ops::Mul<[S; 2]> for Rotation2<S> {
    type Output = [S; 2];

    #[inline]
    fn mul(self, rhs: [S; 2]) -> Self::Output {
        self.apply_array(rhs)
    }
}

forward_ref_binop! { impl[S: Real] Mul, mul for Rotation2<S>, [S; 2] }

#[cfg(test)]
mod tests {
    use super::*;
    use core::f64::consts::{FRAC_PI_2, PI};
    use qtty::angular::Radians;

    fn approx_eq(a: f64, b: f64) -> bool {
        (a - b).abs() < 1e-12
    }

    fn approx_eq_arr(a: [f64; 2], b: [f64; 2]) -> bool {
        approx_eq(a[0], b[0]) && approx_eq(a[1], b[1])
    }

    #[test]
    fn identity_is_default() {
        let id: Rotation2 = Default::default();
        assert_eq!(id, Rotation2::IDENTITY);
    }

    #[test]
    fn from_matrix_round_trip() {
        let m = [[0.0_f64, -1.0], [1.0, 0.0]];
        let r = Rotation2::try_from_matrix(m).unwrap();
        assert_eq!(r.as_matrix(), &m);
    }

    #[test]
    fn new_90_deg_rotation() {
        let r = Rotation2::from_angle(Radians::new(FRAC_PI_2)).unwrap();
        let result = r.apply_array([1.0, 0.0]);
        assert!(approx_eq(result[0], 0.0));
        assert!(approx_eq(result[1], 1.0));
    }

    #[test]
    fn f32_rotation_preserves_scalar() {
        let r = Rotation2::<f32>::from_angle(Quantity::new(core::f32::consts::FRAC_PI_2)).unwrap();
        let result = r.apply_array([1.0_f32, 0.0]);
        assert!((result[0]).abs() < 1e-6);
        assert!((result[1] - 1.0).abs() < 1e-6);
    }

    #[test]
    fn transpose_is_inverse() {
        let r = Rotation2::from_angle(Radians::new(PI / 4.0)).unwrap();
        let rt = r.transpose();
        let composed = r * rt;
        assert!(approx_eq(composed.as_matrix()[0][0], 1.0));
        assert!(approx_eq(composed.as_matrix()[0][1], 0.0));
        assert!(approx_eq(composed.as_matrix()[1][0], 0.0));
        assert!(approx_eq(composed.as_matrix()[1][1], 1.0));
    }

    #[test]
    fn inverse_undoes_rotation() {
        let r = Rotation2::from_angle(Radians::new(FRAC_PI_2)).unwrap();
        let v = [1.0, 0.0];
        let rotated = r.apply_array(v);
        let back = r.inverse().apply_array(rotated);
        assert!(approx_eq_arr(back, v));
    }

    #[test]
    fn compose_adds_angles() {
        let r1 = Rotation2::from_angle(Radians::new(FRAC_PI_2)).unwrap();
        let r2 = Rotation2::from_angle(Radians::new(FRAC_PI_2)).unwrap();
        let combined = r1.compose(&r2);
        let result = combined.apply_array([1.0, 0.0]);
        assert!(approx_eq(result[0], -1.0));
        assert!(approx_eq(result[1], 0.0));
    }

    #[test]
    fn mul_rotation_same_as_compose() {
        let r1 = Rotation2::from_angle(Radians::new(1.0)).unwrap();
        let r2 = Rotation2::from_angle(Radians::new(0.5)).unwrap();
        let via_mul = r1 * r2;
        let via_compose = r1.compose(&r2);
        assert_eq!(via_mul, via_compose);
    }

    #[test]
    fn mul_array_same_as_apply_array() {
        let r = Rotation2::from_angle(Radians::new(0.7)).unwrap();
        let v = [3.0, 4.0];
        assert_eq!(r * v, r.apply_array(v));
    }

    #[test]
    fn apply_array_identity_is_noop() {
        let v = [5.0, -3.0];
        assert_eq!(Rotation2::IDENTITY.apply_array(v), v);
    }
}
