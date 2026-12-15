//! 3x3 rotation matrix operator.

use super::{AxisAngle, UnitQuaternion};
use crate::cartesian::xyz::XYZ;
use crate::cartesian::Vector;
use crate::frames::ReferenceFrame;
use crate::numerical::{self, NumericalError};
use qtty::angular::Rad;
use qtty::{Quantity, Real, Transcendental, Unit};

/// A proper 3×3 rotation matrix (direction cosine matrix, or DCM).
///
/// Internally stores row-major data as `[[S; 3]; 3]`.
/// This is a pure mathematical operator with no frame semantics—
/// frame tagging is handled by the caller.
///
/// # Conventions
///
/// - Right-handed coordinate system assumed.
/// - Matrix applied as `y = R * x` (column vector convention).
/// - The stored matrix has positive orientation. Acceptance uses a scalar-
///   aware tolerance (`max(1e-7, 32 ε)`); composition restores orthogonality
///   when residuals exceed roughly `16 ε`. Its transpose is the inverse to
///   that accuracy for the active [`Real`] scalar.
///
/// # Example
///
/// ```rust
/// use affn::Rotation3;
/// use qtty::angular::Radians;
/// use core::f64::consts::FRAC_PI_2;
///
/// // Rotate 90° around the Z axis
/// let rot = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
/// let x_axis = [1.0, 0.0, 0.0];
/// let rotated = rot.apply_array(x_axis);
///
/// // X-axis becomes Y-axis (within numerical tolerance)
/// assert!((rotated[0]).abs() < 1e-10);
/// assert!((rotated[1] - 1.0).abs() < 1e-10);
/// assert!((rotated[2]).abs() < 1e-10);
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Rotation3<S: Real = f64> {
    /// Row-major 3x3 rotation matrix.
    /// `m[row][col]`
    m: [[S; 3]; 3],
}

impl<S: Real> Rotation3<S> {
    /// The identity rotation (no change in orientation).
    pub const IDENTITY: Self = Self {
        m: [
            [S::ONE, S::ZERO, S::ZERO],
            [S::ZERO, S::ONE, S::ZERO],
            [S::ZERO, S::ZERO, S::ONE],
        ],
    };

    /// Creates a rotation matrix from raw row-major data, validating orthogonality.
    ///
    /// Returns an error if `m` is not a proper rotation matrix (i.e., `Mᵀ·M` is not
    /// close to the identity within `max(1e-7, 32 ε)`, or `det(M)` is not close to +1).
    ///
    /// Accepted matrices with residuals above roundoff are orthonormalized
    /// by preserving the first axis and the plane of the first two axes.
    ///
    /// # Arguments
    /// - `m`: A 3x3 array in row-major order where `m[row][col]`.
    #[inline]
    pub fn try_from_matrix(m: [[S; 3]; 3]) -> Result<Self, NumericalError> {
        let tol = numerical::tolerance::<S>(1e-7, 32.0);

        if !m.iter().flatten().all(|value| value.is_finite()) {
            return Err(NumericalError::NonFiniteInput);
        }

        let columns = Self::columns(m);
        let [x, y, z] = columns;
        let determinant = x.raw_cross(&y).raw_dot(&z);
        if !Self::orthogonal(columns, tol) || (determinant - S::ONE).abs() > tol {
            return Err(NumericalError::InvalidRotation);
        }

        Ok(Self::restore_if_needed(m, columns))
    }

    #[inline]
    fn columns(m: [[S; 3]; 3]) -> [XYZ<S>; 3] {
        core::array::from_fn(|i| XYZ::new(m[0][i], m[1][i], m[2][i]))
    }

    #[inline]
    fn orthogonal([x, y, z]: [XYZ<S>; 3], tolerance: S) -> bool {
        (x.raw_dot(&x) - S::ONE).abs() <= tolerance
            && (y.raw_dot(&y) - S::ONE).abs() <= tolerance
            && (z.raw_dot(&z) - S::ONE).abs() <= tolerance
            && x.raw_dot(&y).abs() <= tolerance
            && x.raw_dot(&z).abs() <= tolerance
            && y.raw_dot(&z).abs() <= tolerance
    }

    #[inline]
    fn restore_if_needed(m: [[S; 3]; 3], columns: [XYZ<S>; 3]) -> Self {
        if Self::orthogonal(columns, numerical::epsilon::<S>() * S::from_f64(16.0)) {
            return Self { m };
        }

        // Both callers supply nearly orthonormal, positively oriented columns.
        // Orthogonalize the first two, then construct the right-handed third.
        // The intermediate norms are near one, so direct normalization is safe.
        let [x, y, _] = columns;
        let x = x.raw_normalize_unchecked();
        let y = y.sub(&x.raw_scale(x.raw_dot(&y))).raw_normalize_unchecked();
        let z = x.raw_cross(&y);
        Self {
            m: [
                [x.x(), y.x(), z.x()],
                [x.y(), y.y(), z.y()],
                [x.z(), y.z(), z.z()],
            ],
        }
    }

    /// Returns the transpose (inverse) of this rotation.
    ///
    /// For rotation matrices, transpose equals inverse.
    #[inline]
    #[must_use]
    pub fn transpose(&self) -> Self {
        Self {
            m: [
                [self.m[0][0], self.m[1][0], self.m[2][0]],
                [self.m[0][1], self.m[1][1], self.m[2][1]],
                [self.m[0][2], self.m[1][2], self.m[2][2]],
            ],
        }
    }

    /// Returns the inverse of this rotation.
    ///
    /// Alias for [`transpose`](Self::transpose).
    #[inline]
    #[must_use]
    pub fn inverse(&self) -> Self {
        self.transpose()
    }

    /// Composes two rotations: `self * other`.
    ///
    /// The result applies `other` first, then `self`.
    #[inline]
    #[must_use]
    pub fn compose(&self, other: &Self) -> Self {
        *self * *other
    }

    /// Applies this rotation to a raw `[S; 3]` array.
    ///
    /// Computes `R * v` where `v` is treated as a column vector.
    #[inline]
    #[must_use]
    pub fn apply_array(&self, v: [S; 3]) -> [S; 3] {
        [
            self.m[0][0] * v[0] + self.m[0][1] * v[1] + self.m[0][2] * v[2],
            self.m[1][0] * v[0] + self.m[1][1] * v[1] + self.m[1][2] * v[2],
            self.m[2][0] * v[0] + self.m[2][1] * v[1] + self.m[2][2] * v[2],
        ]
    }

    /// Applies this rotation to an `XYZ<S>`.
    #[inline]
    #[must_use]
    pub(crate) fn apply_xyz(&self, xyz: XYZ<S>) -> XYZ<S> {
        let [x, y, z] = self.apply_array([xyz.x(), xyz.y(), xyz.z()]);
        XYZ::new(x, y, z)
    }

    /// Actively rotates a free vector within its existing frame.
    ///
    /// The matrix acts on a column vector with the right-hand rotation convention.
    /// Use a typed [frame transform](crate::transform::FrameTransform) to change
    /// the basis of the coordinates.
    ///
    /// ```compile_fail
    /// use affn::{frames::ReferenceFrame, cartesian::Vector, Rotation3};
    /// use qtty::unit::Meter;
    /// #[derive(Debug, Copy, Clone)]
    /// struct Source;
    /// impl ReferenceFrame for Source { fn frame_name() -> &'static str { "source" } }
    /// #[derive(Debug, Copy, Clone)]
    /// struct Destination;
    /// impl ReferenceFrame for Destination { fn frame_name() -> &'static str { "destination" } }
    /// let input = Vector::<Source, Meter>::new(1.0, 0.0, 0.0);
    /// let _: Vector<Destination, Meter> = Rotation3::IDENTITY.apply_vec(input);
    /// ```
    #[inline]
    #[must_use]
    pub fn apply_vec<F: ReferenceFrame, U: Unit>(&self, v: Vector<F, U, S>) -> Vector<F, U, S> {
        Vector::from_array(
            self.apply_array(v.as_array().map(qtty::Quantity::value))
                .map(qtty::Quantity::new),
        )
    }

    /// Returns the underlying matrix as a row-major array.
    #[inline]
    pub const fn as_matrix(&self) -> &[[S; 3]; 3] {
        &self.m
    }

    /// Actively rotates a free vector, preserving its frame, unit and scalar.
    ///
    /// Returns an error for non-finite input or non-finite arithmetic results.
    pub fn try_apply_vec<F: ReferenceFrame, U: Unit>(
        &self,
        vector: Vector<F, U, S>,
    ) -> Result<Vector<F, U, S>, NumericalError> {
        Ok(Vector::from_array(
            self.try_apply_components(*vector.as_array())?,
        ))
    }

    pub(crate) fn try_apply_components<U: Unit>(
        &self,
        components: [Quantity<U, S>; 3],
    ) -> Result<[Quantity<U, S>; 3], NumericalError> {
        numerical::checked_apply(components.map(Quantity::value), |v| self.apply_array(v))
            .map(|values| values.map(Quantity::new))
    }

    /// Extracts a scalar-first unit quaternion.
    ///
    /// Uses the largest component to condition the calculation at both zero
    /// and half turns. Its largest component is positive, with ties resolved
    /// in scalar-first order. Returns [`NumericalError::OutOfRange`] if a
    /// nonzero rotation rounds to identity in the quaternion representation.
    /// This can occur only in the scalar-component branch. In each other
    /// branch a vector component is maximal and survives normalization.
    /// In the scalar branch, the vector is the DCM skew scaled by a
    /// bounded norm near four when its components underflow.
    pub fn to_quaternion(&self) -> Result<UnitQuaternion<S>, NumericalError> {
        let [[a, b, c], [d, e, f], [g, h, i]] = self.m;
        let trace = a + e + i;
        let skew = [h - f, c - g, d - b];

        // Each candidate is proportional to the same unit quaternion.
        // Choose the candidate whose diagonal coefficient is largest (≥ 1
        // in exact arithmetic), so normalization is well conditioned.
        let components = if trace >= a && trace >= e && trace >= i {
            [S::ONE + trace, skew[0], skew[1], skew[2]]
        } else if a >= e && a >= i {
            [skew[0], S::ONE + a - e - i, b + d, c + g]
        } else if e >= i {
            [skew[1], b + d, S::ONE + e - a - i, f + h]
        } else {
            [skew[2], c + g, f + h, S::ONE + i - a - e]
        };
        UnitQuaternion::try_from_components(components)
    }

    /// Extracts the shortest axis-angle form, using +X at identity.
    ///
    /// Near identity, recovers the full angle directly from the DCM skew
    /// part to avoid rounding through a subnormal quaternion half-angle.
    /// Returns [`NumericalError::OutOfRange`] if the angle rounds to zero.
    pub fn to_axis_angle(&self) -> Result<AxisAngle<S>, NumericalError>
    where
        S: Transcendental,
    {
        let [[a, b, c], [d, e, f], [g, h, i]] = self.m;
        let skew = [h - f, c - g, d - b];
        let scale = skew[0].abs().max(skew[1].abs()).max(skew[2].abs());
        // trace > 1 implies |angle| < π/2 for a proper rotation, excluding
        // half turns even when the skew vanishes. At this skew threshold,
        // replacing asin(sin(angle)) by sin(angle) has O(epsilon²) relative
        // error. The scaled evaluation rounds the full angle only once
        // at subnormal precision.
        if a + e + i > S::ONE && scale != S::ZERO && scale <= numerical::epsilon::<S>() {
            let scaled = skew.map(|v| v / scale);
            let norm = scaled
                .into_iter()
                .fold(S::ZERO, |sum, v| sum + v * v)
                .sqrt();
            let angle = scale * (norm / (S::ONE + S::ONE));
            if angle == S::ZERO {
                return Err(NumericalError::OutOfRange);
            }
            return Ok(AxisAngle::from_normalized(
                scaled.map(|v| v / norm),
                Quantity::new(angle),
            ));
        }
        Ok(self.to_quaternion()?.to_axis_angle())
    }

    /// Creates a rotation from a finite axis and signed angle in radians.
    ///
    /// See [`AxisAngle::try_new`] for validation and identity conventions.
    #[inline]
    pub fn from_axis_angle(axis: [S; 3], angle: Quantity<Rad, S>) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        Ok(AxisAngle::try_new(axis, angle)?.to_rotation())
    }

    pub(super) fn from_normalized_axis_angle([x, y, z]: [S; 3], angle: Quantity<Rad, S>) -> Self
    where
        S: Transcendental,
    {
        let (s, c) = angle.sin_cos();
        // Recover 1 - cos(angle) without cancellation near identity.
        let t = if c > S::ZERO {
            s * s / (S::ONE + c)
        } else {
            S::ONE - c
        };
        Self {
            m: [
                [t * x * x + c, t * x * y - s * z, t * x * z + s * y],
                [t * x * y + s * z, t * y * y + c, t * y * z - s * x],
                [t * x * z - s * y, t * y * z + s * x, t * z * z + c],
            ],
        }
    }

    pub(super) fn from_unit_quaternion(quaternion: UnitQuaternion<S>) -> Self {
        let [w, x, y, z] = quaternion.components();
        let two = S::ONE + S::ONE;
        let (xx, yy, zz) = ((two * x) * x, (two * y) * y, (two * z) * z);
        let (xy, xz, yz) = ((two * x) * y, (two * x) * z, (two * y) * z);
        let (wx, wy, wz) = ((two * w) * x, (two * w) * y, (two * w) * z);
        Self {
            m: [
                [S::ONE - (yy + zz), xy - wz, xz + wy],
                [xy + wz, S::ONE - (xx + zz), yz - wx],
                [xz - wy, yz + wx, S::ONE - (xx + yy)],
            ],
        }
    }

    #[inline]
    fn from_x_rotation_sc(s: S, c: S) -> Self {
        Self {
            m: [
                [S::ONE, S::ZERO, S::ZERO],
                [S::ZERO, c, numerical::negate(s)],
                [S::ZERO, s, c],
            ],
        }
    }

    #[inline]
    fn from_y_rotation_sc(s: S, c: S) -> Self {
        Self {
            m: [
                [c, S::ZERO, s],
                [S::ZERO, S::ONE, S::ZERO],
                [numerical::negate(s), S::ZERO, c],
            ],
        }
    }

    #[inline]
    fn from_z_rotation_sc(s: S, c: S) -> Self {
        Self {
            m: [
                [c, numerical::negate(s), S::ZERO],
                [s, c, S::ZERO],
                [S::ZERO, S::ZERO, S::ONE],
            ],
        }
    }

    /// Creates a rotation from Euler angles (XYZ convention).
    #[inline]
    pub fn from_euler_xyz(
        x: Quantity<Rad, S>,
        y: Quantity<Rad, S>,
        z: Quantity<Rad, S>,
    ) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if ![x, y, z].iter().all(|angle| angle.value().is_finite()) {
            return Err(NumericalError::NonFiniteInput);
        }
        let (sx, cx) = x.sin_cos();
        let (sy, cy) = y.sin_cos();
        let (sz, cz) = z.sin_cos();
        let cz_sy = cz * sy;
        let sz_sy = sz * sy;
        Ok(Self {
            m: [
                [cz * cy, cz_sy * sx - sz * cx, cz_sy * cx + sz * sx],
                [sz * cy, sz_sy * sx + cz * cx, sz_sy * cx - cz * sx],
                [numerical::negate(sy), cy * sx, cy * cx],
            ],
        })
    }

    /// Creates a rotation from Euler angles (ZXZ convention).
    #[inline]
    pub fn from_euler_zxz(
        z1: Quantity<Rad, S>,
        x: Quantity<Rad, S>,
        z2: Quantity<Rad, S>,
    ) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if ![z1, x, z2].iter().all(|angle| angle.value().is_finite()) {
            return Err(NumericalError::NonFiniteInput);
        }
        let (s1, c1) = z1.sin_cos();
        let (sx, cx) = x.sin_cos();
        let (s2, c2) = z2.sin_cos();
        let c2_cx = c2 * cx;
        let s2_cx = s2 * cx;
        Ok(Self {
            m: [
                [
                    c2 * c1 - s2_cx * s1,
                    numerical::negate(c2 * s1 + s2_cx * c1),
                    s2 * sx,
                ],
                [
                    s2 * c1 + c2_cx * s1,
                    numerical::negate(s2 * s1) + c2_cx * c1,
                    numerical::negate(c2 * sx),
                ],
                [sx * s1, sx * c1, cx],
            ],
        })
    }

    /// Creates a rotation around the X axis from a typed angle.
    #[inline]
    pub fn rx(angle: Quantity<Rad, S>) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if !angle.value().is_finite() {
            return Err(NumericalError::NonFiniteInput);
        }
        let (s, c) = angle.sin_cos();
        Ok(Self::from_x_rotation_sc(s, c))
    }

    /// Creates a rotation around the Y axis from a typed angle.
    #[inline]
    pub fn ry(angle: Quantity<Rad, S>) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if !angle.value().is_finite() {
            return Err(NumericalError::NonFiniteInput);
        }
        let (s, c) = angle.sin_cos();
        Ok(Self::from_y_rotation_sc(s, c))
    }

    /// Creates a rotation around the Z axis from a typed angle.
    #[inline]
    pub fn rz(angle: Quantity<Rad, S>) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if !angle.value().is_finite() {
            return Err(NumericalError::NonFiniteInput);
        }
        let (s, c) = angle.sin_cos();
        Ok(Self::from_z_rotation_sc(s, c))
    }

    // ─── Fused multi-rotation constructors ───
    //
    // These construct a rotation matrix from multiple angles in a single
    // step, computing the 9 matrix elements directly from trigonometric
    // products. This avoids constructing intermediate rotation matrices
    // and performing matrix multiplications.

    /// Constructs the rotation `Rx(a) · Rz(b)` directly.
    ///
    /// Faster than `Rotation3::rx(a).unwrap() * Rotation3::rz(b).unwrap()` because it avoids
    /// the intermediate 3×3 matrix multiply and computes each element
    /// from trig products.
    ///
    /// # Arguments
    /// - `a`: Angle for the X rotation (applied second / left factor).
    /// - `b`: Angle for the Z rotation (applied first / right factor).
    #[inline]
    pub fn fused_rx_rz(a: Quantity<Rad, S>, b: Quantity<Rad, S>) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if ![a, b].iter().all(|angle| angle.value().is_finite()) {
            return Err(NumericalError::NonFiniteInput);
        }
        let (sa, ca) = a.sin_cos();
        let (sb, cb) = b.sin_cos();
        Ok(Self {
            m: [
                [cb, numerical::negate(sb), S::ZERO],
                [ca * sb, ca * cb, numerical::negate(sa)],
                [sa * sb, sa * cb, ca],
            ],
        })
    }

    /// Constructs the rotation `Rz(a) · Rx(b)` directly.
    ///
    /// Faster than `Rotation3::rz(a).unwrap() * Rotation3::rx(b).unwrap()` because it avoids
    /// the intermediate 3×3 matrix multiply.
    ///
    /// # Arguments
    /// - `a`: Angle for the Z rotation (applied second / left factor).
    /// - `b`: Angle for the X rotation (applied first / right factor).
    #[inline]
    pub fn fused_rz_rx(a: Quantity<Rad, S>, b: Quantity<Rad, S>) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if ![a, b].iter().all(|angle| angle.value().is_finite()) {
            return Err(NumericalError::NonFiniteInput);
        }
        let (sa, ca) = a.sin_cos();
        let (sb, cb) = b.sin_cos();
        Ok(Self {
            m: [
                [ca, numerical::negate(sa) * cb, sa * sb],
                [sa, ca * cb, numerical::negate(ca) * sb],
                [S::ZERO, sb, cb],
            ],
        })
    }

    /// Constructs the rotation `Rx(a) · Rz(b) · Rx(c)` directly.
    ///
    /// Used in nutation: `N = Rx(ε+Δε) · Rz(Δψ) · Rx(−ε)`.
    ///
    /// Computes the 9 elements from 3 sin/cos pairs and their products,
    /// avoiding 2 intermediate matrix multiplications.
    ///
    /// # Arguments
    /// - `a`: Angle for the outer X rotation (left).
    /// - `b`: Angle for the Z rotation (middle).
    /// - `c`: Angle for the inner X rotation (right).
    #[inline]
    pub fn fused_rx_rz_rx(
        a: Quantity<Rad, S>,
        b: Quantity<Rad, S>,
        c: Quantity<Rad, S>,
    ) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if ![a, b, c].iter().all(|angle| angle.value().is_finite()) {
            return Err(NumericalError::NonFiniteInput);
        }
        let (sa, ca) = a.sin_cos();
        let (sb, cb) = b.sin_cos();
        let (sc, cc) = c.sin_cos();

        // M = Rx(a) * Rz(b) * Rx(c)
        // Row 0: [cb, -sb*cc, sb*sc]
        // Row 1: [ca*sb, ca*cb*cc - sa*sc, -ca*cb*sc - sa*cc]
        // Row 2: [sa*sb, sa*cb*cc + ca*sc, -sa*cb*sc + ca*cc]
        let ca_cb = ca * cb;
        let sa_cb = sa * cb;
        Ok(Self {
            m: [
                [cb, numerical::negate(sb) * cc, sb * sc],
                [
                    ca * sb,
                    ca_cb * cc - sa * sc,
                    numerical::negate(ca_cb * sc + sa * cc),
                ],
                [
                    sa * sb,
                    sa_cb * cc + ca * sc,
                    numerical::negate(sa_cb * sc) + ca * cc,
                ],
            ],
        })
    }

    /// Constructs the rotation `Rz(a) · Ry(b) · Rz(c)` directly.
    ///
    /// Used in Meeus precession: `P = Rz(z) · Ry(−θ) · Rz(ζ)`.
    ///
    /// # Arguments
    /// - `a`: Angle for the outer Z rotation (left).
    /// - `b`: Angle for the Y rotation (middle).
    /// - `c`: Angle for the inner Z rotation (right).
    #[inline]
    pub fn fused_rz_ry_rz(
        a: Quantity<Rad, S>,
        b: Quantity<Rad, S>,
        c: Quantity<Rad, S>,
    ) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if ![a, b, c].iter().all(|angle| angle.value().is_finite()) {
            return Err(NumericalError::NonFiniteInput);
        }
        let (sa, ca) = a.sin_cos();
        let (sb, cb) = b.sin_cos();
        let (sc, cc) = c.sin_cos();

        // M = Rz(a) * Ry(b) * Rz(c)
        let ca_cb = ca * cb;
        let sa_cb = sa * cb;
        Ok(Self {
            m: [
                [
                    ca_cb * cc - sa * sc,
                    numerical::negate(ca_cb * sc + sa * cc),
                    ca * sb,
                ],
                [
                    sa_cb * cc + ca * sc,
                    numerical::negate(sa_cb * sc) + ca * cc,
                    sa * sb,
                ],
                [numerical::negate(sb) * cc, sb * sc, cb],
            ],
        })
    }

    /// Constructs the Fukushima-Williams rotation `Rx(a) · Rz(b) · Rx(c) · Rz(d)` directly.
    ///
    /// This is the standard form for IAU 2006 precession and precession-nutation
    /// matrices. In the SOFA convention (translated to standard rotations):
    ///
    /// ```text
    /// P = Rx(ε_A) · Rz(ψ̄) · Rx(−φ̄) · Rz(−γ̄)
    /// ```
    ///
    /// This fused constructor computes all 9 matrix elements directly from
    /// 4 sin/cos pairs, avoiding 3 intermediate matrix multiplications.
    /// Provides a ~45% speedup over the sequential composition.
    ///
    /// # Arguments
    /// - `a`: Angle for the outer X rotation (left, e.g., ε_A).
    /// - `b`: Angle for the first Z rotation (e.g., ψ̄).
    /// - `c`: Angle for the inner X rotation (e.g., −φ̄).
    /// - `d`: Angle for the innermost Z rotation (e.g., −γ̄).
    #[inline]
    pub fn fused_rx_rz_rx_rz(
        a: Quantity<Rad, S>,
        b: Quantity<Rad, S>,
        c: Quantity<Rad, S>,
        d: Quantity<Rad, S>,
    ) -> Result<Self, NumericalError>
    where
        S: Transcendental,
    {
        if ![a, b, c, d].iter().all(|angle| angle.value().is_finite()) {
            return Err(NumericalError::NonFiniteInput);
        }
        let (sa, ca) = a.sin_cos();
        let (sb, cb) = b.sin_cos();
        let (sc, cc) = c.sin_cos();
        let (sd, cd) = d.sin_cos();

        // M = Rx(a) * Rz(b) * Rx(c) * Rz(d)
        //
        // Let P = Rx(a) * Rz(b) * Rx(c)  (the 3-rotation from fused_rx_rz_rx)
        // Then M = P * Rz(d)
        //
        // P = [[cb,        -sb*cc,          sb*sc      ],
        //      [ca*sb,      ca*cb*cc-sa*sc, -ca*cb*sc-sa*cc],
        //      [sa*sb,      sa*cb*cc+ca*sc, -sa*cb*sc+ca*cc]]
        //
        // Rz(d) = [[cd, -sd, 0],
        //          [sd,  cd, 0],
        //          [0,   0,  1]]
        //
        // M[i][0] = P[i][0]*cd + P[i][1]*sd
        // M[i][1] = -P[i][0]*sd + P[i][1]*cd
        // M[i][2] = P[i][2]

        // Precompute P columns 0 and 1
        let ca_cb = ca * cb;
        let sa_cb = sa * cb;
        let sb_cc = sb * cc;
        let sb_sc = sb * sc;

        let p00 = cb;
        let p01 = numerical::negate(sb_cc);
        let p10 = ca * sb;
        let p11 = ca_cb * cc - sa * sc;
        let p20 = sa * sb;
        let p21 = sa_cb * cc + ca * sc;

        Ok(Self {
            m: [
                [
                    p00 * cd + p01 * sd,
                    numerical::negate(p00) * sd + p01 * cd,
                    sb_sc,
                ],
                [
                    p10 * cd + p11 * sd,
                    numerical::negate(p10) * sd + p11 * cd,
                    numerical::negate(ca_cb * sc + sa * cc),
                ],
                [
                    p20 * cd + p21 * sd,
                    numerical::negate(p20) * sd + p21 * cd,
                    numerical::negate(sa_cb * sc) + ca * cc,
                ],
            ],
        })
    }
}

impl<S: Real> Default for Rotation3<S> {
    fn default() -> Self {
        Self::IDENTITY
    }
}

// Matrix multiplication for composing rotations
impl<S: Real> core::ops::Mul for Rotation3<S> {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self::Output {
        let m = self.m.map(|row| {
            core::array::from_fn(|j| {
                row[0] * rhs.m[0][j] + row[1] * rhs.m[1][j] + row[2] * rhs.m[2][j]
            })
        });
        Self::restore_if_needed(m, Self::columns(m))
    }
}

forward_ref_binop! { impl[S: Real] Mul, mul for Rotation3<S>, Rotation3<S> }

/// Applies a rotation to a raw `[S; 3]` column vector: `R * v`.
impl<S: Real> core::ops::Mul<[S; 3]> for Rotation3<S> {
    type Output = [S; 3];

    #[inline]
    fn mul(self, rhs: [S; 3]) -> [S; 3] {
        self.apply_array(rhs)
    }
}

forward_ref_binop! { impl[S: Real] Mul, mul for Rotation3<S>, [S; 3] }

// Mul<[Quantity<U>; 3]> and Mul<XYZ<Quantity<U>>> are generated
// by impl_quantity_mul! in the parent module.

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cartesian::xyz::XYZ;
    use core::f64::consts::{FRAC_PI_2, PI};
    use qtty::angular::Radians;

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
    fn test_rotation_identity() {
        let r = Rotation3::IDENTITY;
        let v = [1.0, 2.0, 3.0];
        assert_array_eq(r.apply_array(v), v, "Identity should not change vector");
    }

    #[test]
    fn test_rotation_z_90() {
        let r = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let x = [1.0, 0.0, 0.0];
        let result = r.apply_array(x);
        assert_array_eq(result, [0.0, 1.0, 0.0], "X-axis should rotate to Y-axis");
    }

    #[test]
    fn test_rotation_x_90() {
        let r = Rotation3::rx(Radians::new(FRAC_PI_2)).unwrap();
        let y = [0.0, 1.0, 0.0];
        let result = r.apply_array(y);
        assert_array_eq(result, [0.0, 0.0, 1.0], "Y-axis should rotate to Z-axis");
    }

    #[test]
    fn test_rotation_y_90() {
        let r = Rotation3::ry(Radians::new(FRAC_PI_2)).unwrap();
        let z = [0.0, 0.0, 1.0];
        let result = r.apply_array(z);
        assert_array_eq(result, [1.0, 0.0, 0.0], "Z-axis should rotate to X-axis");
    }

    #[test]
    fn test_rotation_axis_angle() {
        let r = Rotation3::from_axis_angle([0.0, 0.0, 1.0], Radians::new(PI)).unwrap();
        let x = [1.0, 0.0, 0.0];
        let result = r.apply_array(x);
        assert_array_eq(result, [-1.0, 0.0, 0.0], "180° around Z should flip X");
    }

    #[test]
    fn test_rotation_inverse() {
        let r = Rotation3::rz(Radians::new(0.7)).unwrap();
        let r_inv = r.inverse();
        let composed = r.compose(&r_inv);

        let v = [1.0, 2.0, 3.0];
        let result = composed.apply_array(v);
        assert_array_eq(result, v, "R * R^-1 should be identity");
    }

    #[test]
    fn test_rotation_composition() {
        let r90 = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let r180 = r90.compose(&r90);

        let x = [1.0, 0.0, 0.0];
        let result = r180.apply_array(x);
        assert_array_eq(result, [-1.0, 0.0, 0.0], "Two 90° rotations = 180°");
    }

    #[test]
    fn test_rotation_xyz_type() {
        let r = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let xyz = XYZ::new(1.0, 0.0, 0.0);
        let result = r.apply_xyz(xyz);
        assert!((result.x()).abs() < EPSILON);
        assert!((result.y() - 1.0).abs() < EPSILON);
        assert!((result.z()).abs() < EPSILON);
    }

    #[test]
    fn test_rotation_euler_and_matrix_helpers() {
        let v = [1.0, 2.0, 3.0];
        let r_xyz =
            Rotation3::from_euler_xyz(Radians::new(0.1), Radians::new(0.2), Radians::new(0.3))
                .unwrap();
        let manual = Rotation3::rz(Radians::new(0.3)).unwrap()
            * Rotation3::ry(Radians::new(0.2)).unwrap()
            * Rotation3::rx(Radians::new(0.1)).unwrap();
        assert_array_eq(r_xyz.apply_array(v), manual.apply_array(v), "Euler XYZ");

        let r_zxz =
            Rotation3::from_euler_zxz(Radians::new(0.1), Radians::new(0.2), Radians::new(0.3))
                .unwrap();
        let manual_zxz = Rotation3::rz(Radians::new(0.3)).unwrap()
            * Rotation3::rx(Radians::new(0.2)).unwrap()
            * Rotation3::rz(Radians::new(0.1)).unwrap();
        assert_array_eq(r_zxz.apply_array(v), manual_zxz.apply_array(v), "Euler ZXZ");

        let identity = Rotation3::<f64>::default();
        assert_eq!(identity, Rotation3::IDENTITY);
        let matrix = *identity.as_matrix();
        let from_matrix = Rotation3::try_from_matrix(matrix).unwrap();
        assert_eq!(from_matrix, Rotation3::IDENTITY);
    }

    #[test]
    fn accepted_matrix_rounding_does_not_change_direction_norm() {
        let rotation = Rotation3::try_from_matrix([
            [1.0 + 2.0e-8, 0.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, 0.0, 1.0],
        ])
        .unwrap();
        #[derive(Debug, Copy, Clone)]
        struct Frame;
        impl crate::frames::ReferenceFrame for Frame {
            fn frame_name() -> &'static str {
                "test"
            }
        }
        let direction = crate::cartesian::Direction::<Frame>::new(1.0, 0.0, 0.0).unwrap();
        assert_eq!((rotation * direction).as_array(), [1.0, 0.0, 0.0]);
    }

    #[test]
    fn test_try_from_matrix_rejects_non_orthogonal() {
        // Scaling matrix — not orthogonal
        let bad = [[2.0, 0.0, 0.0], [0.0, 2.0, 0.0], [0.0, 0.0, 2.0]];
        assert!(Rotation3::try_from_matrix(bad).is_err());

        // Reflection (det = -1)
        let refl = [[-1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]];
        assert!(Rotation3::try_from_matrix(refl).is_err());

        // Non-finite input
        let nan = [[f64::NAN, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]];
        assert!(Rotation3::try_from_matrix(nan).is_err());

        // Valid rotation: Rz(π/2)
        let rz = *Rotation3::rz(Radians::new(core::f64::consts::FRAC_PI_2))
            .unwrap()
            .as_matrix();
        assert!(Rotation3::try_from_matrix(rz).is_ok());
    }

    #[test]
    fn test_rotation_mul_f64_array() {
        let r = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let result = r * [1.0, 0.0, 0.0];
        assert_array_eq(result, [0.0, 1.0, 0.0], "Rotation * [f64; 3]");
    }

    #[test]
    fn test_rotation_mul_quantity_array() {
        use qtty::unit::Meter;
        use qtty::Quantity;
        let r = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let v = [
            Quantity::<Meter>::new(1.0),
            Quantity::<Meter>::new(0.0),
            Quantity::<Meter>::new(0.0),
        ];
        let result = r * v;
        assert!((result[0].value()).abs() < EPSILON);
        assert!((result[1].value() - 1.0).abs() < EPSILON);
        assert!((result[2].value()).abs() < EPSILON);
    }

    #[test]
    fn test_rotation_mul_xyz_quantity() {
        use qtty::unit::Meter;
        use qtty::Quantity;
        let r = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let xyz: XYZ<Quantity<Meter>> = XYZ::new(
            Quantity::<Meter>::new(1.0),
            Quantity::<Meter>::new(0.0),
            Quantity::<Meter>::new(0.0),
        );
        let result = r * xyz;
        assert!((result.x().value()).abs() < EPSILON);
        assert!((result.y().value() - 1.0).abs() < EPSILON);
        assert!((result.z().value()).abs() < EPSILON);
    }

    #[test]
    fn test_rotation_mul_quantity_preserves_unit() {
        use qtty::unit::Kilometer;
        use qtty::Quantity;
        let r = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let v = [
            Quantity::<Kilometer>::new(3.0),
            Quantity::<Kilometer>::new(0.0),
            Quantity::<Kilometer>::new(0.0),
        ];
        let result = r * v;
        assert!((result[0].value()).abs() < EPSILON);
        assert!((result[1].value() - 3.0).abs() < EPSILON);
        assert!((result[2].value()).abs() < EPSILON);
    }

    #[test]
    fn test_rotation_mul_quantity_roundtrip() {
        use qtty::unit::Meter;
        use qtty::Quantity;
        let r = Rotation3::rz(Radians::new(0.7)).unwrap();
        let r_inv = r.inverse();
        let v = [
            Quantity::<Meter>::new(1.0),
            Quantity::<Meter>::new(2.0),
            Quantity::<Meter>::new(3.0),
        ];
        let result = r_inv * (r * v);
        assert!((result[0].value() - 1.0).abs() < EPSILON);
        assert!((result[1].value() - 2.0).abs() < EPSILON);
        assert!((result[2].value() - 3.0).abs() < EPSILON);
    }

    // =========================================================================
    // Fused constructor correctness tests
    // =========================================================================

    fn assert_matrix_eq(a: &Rotation3, b: &Rotation3, msg: &str) {
        let ma = a.as_matrix();
        let mb = b.as_matrix();
        for i in 0..3 {
            for j in 0..3 {
                assert!(
                    (ma[i][j] - mb[i][j]).abs() < EPSILON,
                    "{}: element [{i}][{j}] differs: {} vs {}",
                    msg,
                    ma[i][j],
                    mb[i][j]
                );
            }
        }
    }

    #[test]
    fn test_fused_rx_rz() {
        let a = Radians::new(0.409_092_804);
        let b = Radians::new(0.001_234_567);
        let naive = Rotation3::rx(a).unwrap() * Rotation3::rz(b).unwrap();
        let fused = Rotation3::fused_rx_rz(a, b).unwrap();
        assert_matrix_eq(&naive, &fused, "fused_rx_rz");
    }

    #[test]
    fn test_fused_rz_rx() {
        let a = Radians::new(1.234_567_890);
        let b = Radians::new(-0.123_456_789);
        let naive = Rotation3::rz(a).unwrap() * Rotation3::rx(b).unwrap();
        let fused = Rotation3::fused_rz_rx(a, b).unwrap();
        assert_matrix_eq(&naive, &fused, "fused_rz_rx");
    }

    #[test]
    fn test_fused_rx_rz_rx() {
        let a = Radians::new(0.409_092_804);
        let b = Radians::new(0.001_234_567);
        let c = Radians::new(-0.409_000_000);
        let naive =
            Rotation3::rx(a).unwrap() * Rotation3::rz(b).unwrap() * Rotation3::rx(c).unwrap();
        let fused = Rotation3::fused_rx_rz_rx(a, b, c).unwrap();
        assert_matrix_eq(&naive, &fused, "fused_rx_rz_rx");
    }

    #[test]
    fn test_fused_rz_ry_rz() {
        let a = Radians::new(0.409_092_804);
        let b = Radians::new(-0.001_234_567);
        let c = Radians::new(0.000_012_345);
        let naive =
            Rotation3::rz(a).unwrap() * Rotation3::ry(b).unwrap() * Rotation3::rz(c).unwrap();
        let fused = Rotation3::fused_rz_ry_rz(a, b, c).unwrap();
        assert_matrix_eq(&naive, &fused, "fused_rz_ry_rz");
    }

    #[test]
    fn test_fused_rx_rz_rx_rz() {
        // Fukushima-Williams angles
        let epsa = Radians::new(0.409_092_804);
        let psib = Radians::new(0.001_234_567);
        let phib = Radians::new(-0.409_000_000);
        let gamb = Radians::new(-1.234_567_890);
        let naive = Rotation3::rx(epsa).unwrap()
            * Rotation3::rz(psib).unwrap()
            * Rotation3::rx(phib).unwrap()
            * Rotation3::rz(gamb).unwrap();
        let fused = Rotation3::fused_rx_rz_rx_rz(epsa, psib, phib, gamb).unwrap();
        assert_matrix_eq(&naive, &fused, "fused_rx_rz_rx_rz");
    }

    #[test]
    fn test_fused_fw_precession_equivalent() {
        // Simulate the exact Fukushima-Williams call pattern:
        // fw_matrix(gamb, phib, psib, epsa) = Rx(epsa) * Rz(psib) * Rx(-phib) * Rz(-gamb)
        let gamb = Radians::new(0.000_001_234);
        let phib = Radians::new(0.409_350_000);
        let psib = Radians::new(0.024_500_000);
        let epsa = Radians::new(0.409_092_804);
        let naive = Rotation3::rx(epsa).unwrap()
            * Rotation3::rz(psib).unwrap()
            * Rotation3::rx(-phib).unwrap()
            * Rotation3::rz(-gamb).unwrap();
        let fused = Rotation3::fused_rx_rz_rx_rz(epsa, psib, -phib, -gamb).unwrap();
        assert_matrix_eq(&naive, &fused, "FW precession");
    }

    #[test]
    fn test_fused_nutation_equivalent() {
        // Nutation: Rx(eps+deps) * Rz(dpsi) * Rx(-eps)
        let eps = Radians::new(0.409_092_804);
        let dpsi = Radians::new(0.000_012_345);
        let deps = Radians::new(-0.000_006_789);
        let naive = Rotation3::rx(eps + deps).unwrap()
            * Rotation3::rz(dpsi).unwrap()
            * Rotation3::rx(-eps).unwrap();
        let fused = Rotation3::fused_rx_rz_rx(eps + deps, dpsi, -eps).unwrap();
        assert_matrix_eq(&naive, &fused, "nutation");
    }

    #[test]
    fn test_fused_vectors_match() {
        // Verify that fused rotations rotate vectors identically
        let v = [0.123_456_789, 0.987_654_321, 0.456_789_012];
        let a = Radians::new(0.409_092_804);
        let b = Radians::new(0.001_234_567);
        let c = Radians::new(-0.409_000_000);
        let d = Radians::new(-1.234_567_890);

        let naive = Rotation3::rx(a).unwrap()
            * Rotation3::rz(b).unwrap()
            * Rotation3::rx(c).unwrap()
            * Rotation3::rz(d).unwrap();
        let fused = Rotation3::fused_rx_rz_rx_rz(a, b, c, d).unwrap();

        let v_naive = naive.apply_array(v);
        let v_fused = fused.apply_array(v);
        assert_array_eq(v_naive, v_fused, "fused FW rotation vector result");
    }

    // =========================================================================
    // Coordinate-type Mul tests: Position, Vector, Direction
    // =========================================================================

    mod coordinate_types {
        use super::*;
        use crate::{
            DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame,
        };

        use qtty::unit::{Kilometer, Meter};

        #[allow(unused_imports)]
        use qtty::angular::{Degrees, Radians};
        #[allow(unused_imports)]
        use qtty::length::{Kilometers, Meters};
        #[derive(Debug, Copy, Clone, ReferenceFrame)]
        struct FrameA;
        #[derive(Debug, Copy, Clone, ReferenceFrame)]
        struct FrameB;
        #[derive(Debug, Copy, Clone, ReferenceCenter)]
        struct Origin;

        type Pos = crate::cartesian::Position<Origin, FrameA, Kilometer>;
        type Vec3 = crate::cartesian::Vector<FrameA, Meter>;
        type Dir = crate::cartesian::Direction<FrameA>;

        #[test]
        fn test_rotation_mul_position() {
            let r = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
            let pos = Pos::new(3.0, 0.0, 0.0);
            let result: Pos = r * pos;
            assert!((result.x().value()).abs() < EPSILON);
            assert!((result.y().value() - 3.0).abs() < EPSILON);
            assert!((result.z().value()).abs() < EPSILON);
        }

        #[test]
        fn test_rotation_mul_position_roundtrip() {
            let r = Rotation3::rz(Radians::new(0.7)).unwrap();
            let r_inv = r.inverse();
            let pos = Pos::new(1.0, 2.0, 3.0);
            let result = r_inv * (r * pos);
            assert!((result.x().value() - 1.0).abs() < EPSILON);
            assert!((result.y().value() - 2.0).abs() < EPSILON);
            assert!((result.z().value() - 3.0).abs() < EPSILON);
        }

        #[test]
        fn test_rotation_mul_position_relabel_frame_unchecked() {
            let r = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
            let pos_a = Pos::new(1.0, 0.0, 0.0);
            // Rotate and reinterpret to FrameB
            let pos_b: crate::cartesian::Position<Origin, FrameB, Kilometer> =
                (r * pos_a).relabel_frame_unchecked::<FrameB>();
            assert!((pos_b.x().value()).abs() < EPSILON);
            assert!((pos_b.y().value() - 1.0).abs() < EPSILON);
        }

        #[test]
        fn test_rotation_mul_vector() {
            let r = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
            let v = Vec3::new(1.0, 0.0, 0.0);
            let result: Vec3 = r * v;
            assert!((result.x().value()).abs() < EPSILON);
            assert!((result.y().value() - 1.0).abs() < EPSILON);
            assert!((result.z().value()).abs() < EPSILON);
        }

        #[test]
        fn test_rotation_mul_vector_relabel_frame_unchecked() {
            let r = Rotation3::rx(Radians::new(FRAC_PI_2)).unwrap();
            let v = Vec3::new(0.0, 1.0, 0.0);
            let v_b: crate::cartesian::Vector<FrameB, Meter> =
                (r * v).relabel_frame_unchecked::<FrameB>();
            assert!((v_b.x().value()).abs() < EPSILON);
            assert!((v_b.y().value()).abs() < EPSILON);
            assert!((v_b.z().value() - 1.0).abs() < EPSILON);
        }

        #[test]
        fn test_rotation_mul_direction() {
            let r = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
            let dir = Dir::new(1.0, 0.0, 0.0).unwrap();
            let result: Dir = r * dir;
            assert!((result.x()).abs() < EPSILON);
            assert!((result.y() - 1.0).abs() < EPSILON);
            assert!((result.z()).abs() < EPSILON);
        }

        #[test]
        fn test_rotation_mul_direction_preserves_norm() {
            let r =
                Rotation3::from_euler_xyz(Radians::new(0.3), Radians::new(0.7), Radians::new(1.1))
                    .unwrap();
            let dir = Dir::new(1.0, 2.0, 3.0).unwrap(); // will be normalized
            let rotated = r * dir;
            let norm = (rotated.x().powi(2) + rotated.y().powi(2) + rotated.z().powi(2)).sqrt();
            assert!((norm - 1.0).abs() < EPSILON, "rotation must preserve norm");
        }

        #[test]
        fn test_rotation_mul_direction_relabel_frame_unchecked() {
            let r = Rotation3::ry(Radians::new(FRAC_PI_2)).unwrap();
            let dir = Dir::new(0.0, 0.0, 1.0).unwrap();
            let dir_b: crate::cartesian::Direction<FrameB> =
                (r * dir).relabel_frame_unchecked::<FrameB>();
            assert!((dir_b.x() - 1.0).abs() < EPSILON);
            assert!((dir_b.y()).abs() < EPSILON);
            assert!((dir_b.z()).abs() < EPSILON);
        }

        #[test]
        fn test_translation_mul_position() {
            use crate::ops::Translation3;
            let t = Translation3::new(1.0, 2.0, 3.0).unwrap();
            let pos = Pos::new(10.0, 20.0, 30.0);
            let result: Pos = (t * pos).unwrap();
            assert!((result.x().value() - 11.0).abs() < EPSILON);
            assert!((result.y().value() - 22.0).abs() < EPSILON);
            assert!((result.z().value() - 33.0).abs() < EPSILON);
        }

        #[test]
        fn test_isometry_mul_position() {
            use crate::ops::{Isometry3, Translation3};
            let iso = Isometry3::new(
                Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap(),
                Translation3::new(10.0, 0.0, 0.0).unwrap(),
            );
            let pos = Pos::new(1.0, 0.0, 0.0);
            let result: Pos = (iso * pos).unwrap();
            // Rotate (1,0,0) → (0,1,0), then translate by (10,0,0): (10,1,0)
            assert!((result.x().value() - 10.0).abs() < EPSILON);
            assert!((result.y().value() - 1.0).abs() < EPSILON);
            assert!((result.z().value()).abs() < EPSILON);
        }
    }
}
