//! Alternative representations of the proper rotations implemented by [`Rotation3`].

use super::Rotation3;
use crate::cartesian::Vector;
use crate::frames::ReferenceFrame;
use crate::numerical::{self, negate};
use crate::NumericalError;
use qtty::{angular::Rad, Quantity, Real, Transcendental, Unit};

/// A finite unit quaternion in scalar-first Hamilton order `[w, x, y, z]`.
///
/// In a right-handed frame it actively rotates a column vector via
/// `q (0, v) q⁻¹`. Hamilton composition applies the right operand first,
/// matching [`Rotation3::compose`]. Both signs represent the same rotation.
/// Use [`Self::rotation_eq`] for approximate rotational comparison.
/// To express a passive map, supply the coordinate matrix to
/// [`crate::transform::BasisChange::new`] with explicit source and destination.
#[derive(Debug, Clone, Copy)]
pub struct UnitQuaternion<S: Real = f64> {
    components: [S; 4],
}

impl<S: Real> UnitQuaternion<S> {
    /// Identity rotation with positive scalar component.
    pub const IDENTITY: Self = Self {
        components: [S::ONE, S::ZERO, S::ZERO, S::ZERO],
    };

    /// Normalizes finite, nonzero components, preserving their common sign.
    ///
    /// Scaling before computing the norm allows even subnormal or very large
    /// inputs. Returns [`NumericalError::NonFiniteInput`] or
    /// [`NumericalError::ZeroVector`] for invalid input, or
    /// [`NumericalError::OutOfRange`] if a nonzero vector part rounds to zero.
    pub fn try_from_components(components: [S; 4]) -> Result<Self, NumericalError> {
        let normalized = numerical::normalize(components)?;
        if components[1..] != [S::ZERO; 3] && normalized[1..] == [S::ZERO; 3] {
            return Err(NumericalError::OutOfRange);
        }
        Ok(Self {
            components: normalized,
        })
    }

    /// Returns scalar-first Hamilton components.
    #[must_use]
    pub const fn components(&self) -> [S; 4] {
        self.components
    }

    /// Compares the maximum absolute component difference, allowing either
    /// sign of the other quaternion. The tolerance is finite, nonnegative
    /// and dimensionless. Invalid tolerances return false.
    #[must_use]
    pub fn rotation_eq(&self, other: &Self, tolerance: S) -> bool {
        tolerance.is_finite()
            && tolerance >= S::ZERO
            && ([S::ONE, negate(S::ONE)].into_iter().any(|sign| {
                self.components
                    .into_iter()
                    .zip(other.components)
                    .all(|(a, b)| (a - sign * b).abs() <= tolerance)
            }))
    }

    /// Returns the conjugate, which represents the inverse rotation.
    #[must_use]
    pub fn inverse(&self) -> Self {
        let [w, x, y, z] = self.components;
        Self {
            components: [w, negate(x), negate(y), negate(z)],
        }
    }

    /// Computes the Hamilton product, applying `other` before `self`.
    ///
    /// Unit operands bound every intermediate. Each product is normalized
    /// with one square root, so norm error stays at working precision over
    /// long chains. Orientation error can still accumulate from rounding.
    #[must_use]
    pub fn compose(&self, other: &Self) -> Self {
        let [w, x, y, z] = self.components;
        let [a, b, c, d] = other.components;
        let product = [
            w * a - x * b - y * c - z * d,
            w * b + x * a + y * d - z * c,
            w * c - x * d + y * a + z * b,
            w * d + x * c - y * b + z * a,
        ];
        let norm = product.iter().fold(S::ZERO, |sum, &v| sum + v * v).sqrt();
        Self {
            components: product.map(|v| v / norm),
        }
    }

    /// Returns the equivalent row-major DCM.
    #[must_use]
    pub fn to_rotation(&self) -> Rotation3<S> {
        Rotation3::from_unit_quaternion(*self)
    }

    /// Actively rotates a vector, preserving its frame, unit and scalar.
    ///
    /// Returns an error for non-finite inputs or non-finite arithmetic results.
    pub fn try_apply_vec<F: ReferenceFrame, U: Unit>(
        &self,
        vector: Vector<F, U, S>,
    ) -> Result<Vector<F, U, S>, NumericalError> {
        self.to_rotation().try_apply_vec(vector)
    }

    /// Extracts the shortest angle in `[0, π]` radians using `atan2`.
    /// Near identity, recovers the full angle before rounding subnormal
    /// results.
    ///
    /// Identity uses +X. When the scalar component is zero, the first nonzero
    /// axis component is positive. Both quaternion signs yield the same
    /// result. The axis can flip across a half turn.
    #[must_use]
    pub fn to_axis_angle(&self) -> AxisAngle<S>
    where
        S: Transcendental,
    {
        let [w, x, y, z] = self.components;
        let vector = [x, y, z];
        let scale = x.abs().max(y.abs()).max(z.abs());
        if scale == S::ZERO {
            return AxisAngle::IDENTITY;
        }

        let first = vector.into_iter().find(|&v| v != S::ZERO);
        let sign = if w < S::ZERO || (w == S::ZERO && first.is_some_and(|v| v < S::ZERO)) {
            negate(S::ONE)
        } else {
            S::ONE
        };
        let scaled = vector.map(|v| v / scale);
        let norm = scaled.iter().fold(S::ZERO, |sum, &v| sum + v * v).sqrt();
        let two = S::ONE + S::ONE;
        let angle = if scale <= numerical::epsilon::<S>() {
            // Unit norm implies |w| = 1 + O(epsilon²) here. Apply the
            // factor of two before rounding the subnormal vector norm.
            scale * (two * norm)
        } else {
            two * (scale * norm).atan2(w.abs())
        };
        AxisAngle::from_normalized(scaled.map(|v| sign * v / norm), Quantity::new(angle))
    }
}

/// A right-handed active rotation about a unit axis, with a signed angle in radians.
///
/// Construction retains finite angles of any sign and magnitude. Positive angles
/// turn from +X toward +Y about +Z. Converting from another representation
/// gives the shortest angle. At identity the axis is conventionally +X.
#[derive(Debug, Clone, Copy)]
pub struct AxisAngle<S: Real = f64> {
    axis: [S; 3],
    angle: Quantity<Rad, S>,
}

impl<S: Real> AxisAngle<S> {
    /// Identity with the canonical +X axis.
    pub const IDENTITY: Self = Self {
        axis: [S::ONE, S::ZERO, S::ZERO],
        angle: Quantity::new(S::ZERO),
    };

    /// Normalizes a finite axis and stores the supplied finite angle.
    ///
    /// For an exactly zero angle, any finite axis is accepted and canonicalized
    /// to +X. A zero axis with a nonzero angle returns
    /// [`NumericalError::ZeroVector`]. Non-finite inputs are rejected.
    pub fn try_new(axis: [S; 3], angle: Quantity<Rad, S>) -> Result<Self, NumericalError> {
        if !angle.value().is_finite() {
            return Err(NumericalError::NonFiniteInput);
        }
        if angle.value() == S::ZERO {
            if !axis.iter().all(|v| v.is_finite()) {
                return Err(NumericalError::NonFiniteInput);
            }
            return Ok(Self::IDENTITY);
        }
        Ok(Self::from_normalized(numerical::normalize(axis)?, angle))
    }

    pub(super) const fn from_normalized(axis: [S; 3], angle: Quantity<Rad, S>) -> Self {
        Self { axis, angle }
    }

    /// Returns the unit axis.
    #[must_use]
    pub const fn axis(&self) -> [S; 3] {
        self.axis
    }

    /// Returns the signed rotation angle in radians.
    #[must_use]
    pub const fn angle(&self) -> Quantity<Rad, S> {
        self.angle
    }

    /// Reverses the rotation by negating its angle.
    #[must_use]
    pub fn inverse(&self) -> Self {
        Self {
            angle: Quantity::new(negate(self.angle.value())),
            ..*self
        }
    }
}

impl<S: Transcendental> AxisAngle<S> {
    /// Returns the equivalent scalar-first unit quaternion.
    ///
    /// Returns [`NumericalError::OutOfRange`] if a nonzero angle is too small
    /// to encode in the quaternion's vector part.
    pub fn to_quaternion(&self) -> Result<UnitQuaternion<S>, NumericalError> {
        let angle = self.angle.value();
        let two = S::ONE + S::ONE;
        let (vector, cos) = if angle.abs() <= numerical::epsilon::<S>() {
            // sin(angle / 2) differs from angle / 2 by O(epsilon²)
            // relatively. Round each component at its final scale.
            (self.axis.map(|v| (v / two) * angle), S::ONE)
        } else {
            let (sin, cos) = (angle / two).sin_cos();
            (self.axis.map(|v| v * sin), cos)
        };
        let [x, y, z] = vector;
        if x == S::ZERO && y == S::ZERO && z == S::ZERO && self.angle.value() != S::ZERO {
            return Err(NumericalError::OutOfRange);
        }
        UnitQuaternion::try_from_components([cos, x, y, z])
    }

    /// Returns the equivalent row-major DCM using Rodrigues' formula.
    #[must_use]
    pub fn to_rotation(&self) -> Rotation3<S> {
        Rotation3::from_normalized_axis_angle(self.axis, self.angle)
    }

    /// Composes two active rotations, applying `other` first, and returns
    /// the shortest axis-angle form. Propagates conversion range errors.
    pub fn compose(&self, other: &Self) -> Result<Self, NumericalError> {
        self.to_rotation()
            .compose(&other.to_rotation())
            .to_axis_angle()
    }

    /// Actively rotates a vector, preserving its frame, unit and scalar.
    ///
    /// Returns an error for non-finite inputs or non-finite arithmetic results.
    pub fn try_apply_vec<F: ReferenceFrame, U: Unit>(
        &self,
        vector: Vector<F, U, S>,
    ) -> Result<Vector<F, U, S>, NumericalError> {
        self.to_rotation().try_apply_vec(vector)
    }
}
