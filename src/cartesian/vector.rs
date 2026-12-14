//! # Cartesian Free Vector
//!
//! This module defines [`Vector<F, U>`], a **free vector** in 3D Cartesian space.
//!
//! ## Mathematical Model
//!
//! A free vector represents a directed magnitude in space. It is:
//! - **Frame-dependent**: The orientation is relative to a reference frame `F`
//! - **Center-independent**: Free vectors are translation-invariant
//! - **Dimensioned**: Has a unit `U` (length, velocity, acceleration, etc.)
//!
//! Free vectors form a vector space and support:
//! - Addition: `Vector + Vector -> Vector`
//! - Subtraction: `Vector - Vector -> Vector`
//! - Scalar multiplication: `Vector * f64 -> Vector`
//! - Normalization (for length units): `normalize(Vector) -> Result<Direction, NumericalError>`
//!
//! ## Semantic Type Aliases
//!
//! This module provides semantic aliases for clarity:
//! - [`Displacement<F, U>`] — displacement vector with length unit
//! - [`Velocity<F, U>`] — velocity vector with velocity unit
//!
//! ## Example
//!
//! ```rust
//! use affn::cartesian::{Vector, Displacement, Velocity};
//! use affn::frames::ReferenceFrame;
//! use qtty::unit::{Meter, Second};
//! use qtty::Per;
//!
//! // Define a custom frame (astronomy frames are defined in downstream crates)
//! #[derive(Debug, Copy, Clone)]
//! struct MyFrame;
//! impl ReferenceFrame for MyFrame {
//!     fn frame_name() -> &'static str { "MyFrame" }
//! }
//!
//! // Displacement with length unit
//! let _displacement = Displacement::<MyFrame, Meter>::new(1.0, 2.0, 3.0);
//!
//! // Velocity with velocity unit
//! type MPerS = Per<Meter, Second>;
//! let velocity = Velocity::<MyFrame, MPerS>::new(0.01, 0.02, 0.0);
//!
//! // Both are just Vector<F, U> with different units
//! let _v: Vector<MyFrame, MPerS> = velocity;
//! ```

use super::xyz::XYZ;
use crate::frames::ReferenceFrame;
use qtty::convert::{ConversionError, ScalarUnitConvert};
use qtty::dimensionless::Ratio;
use qtty::length::LengthUnit;
use qtty::unit::{UnitDiv, UnitMul};
use qtty::{Quantity, Real, Scalar, Unit};

use core::marker::PhantomData;
use core::ops::{Add, Div, Mul, Neg, Sub};

/// A free vector in 3D Cartesian coordinates.
///
/// Free vectors are frame-dependent but center-independent. They represent
/// directed magnitudes (displacement, velocity, acceleration, etc.) in space.
///
/// # Type Parameters
/// - `F`: The reference frame (e.g., `ICRS`, `EclipticMeanJ2000`, `Equatorial`)
/// - `U`: The unit (e.g., `AstronomicalUnit`, `Per<Kilometer, Second>`)
/// - `S`: The qtty scalar representation (default `f64`)
///
/// # Scalar capabilities
///
/// Storage, access, addition, subtraction and scaling work for every qtty
/// [`Scalar`]. Negation requires `S: Neg`. Dot and cross products and squared
/// magnitudes require a scalar with a qtty unit-conversion kernel. Magnitudes,
/// finiteness checks and normalization require a [`Real`] scalar:
///
/// ```compile_fail
/// use affn::cartesian::Displacement;
/// use affn::DeriveReferenceFrame as ReferenceFrame;
/// use qtty::unit::Meter;
///
/// #[derive(Debug, Copy, Clone, ReferenceFrame)]
/// struct Lab;
///
/// let v = Displacement::<Lab, Meter, i64>::new(3, 4, 0);
/// let _ = v.normalize();
/// ```
///
/// # Zero-Cost Abstraction
///
/// This type uses `#[repr(transparent)]` over the internal storage,
/// ensuring no runtime overhead compared to raw `[Quantity<U, S>; 3]`.
#[repr(transparent)]
#[derive(Debug, Clone, Copy)]
pub struct Vector<F: ReferenceFrame, U: Unit, S: Scalar = f64> {
    pub(in crate::cartesian) xyz: XYZ<Quantity<U, S>>,
    _frame: PhantomData<F>,
}

// =============================================================================
// Constructors
// =============================================================================

impl<F: ReferenceFrame, U: Unit, S: Scalar> Vector<F, U, S> {
    /// Creates a new vector from component values.
    ///
    /// # Arguments
    /// - `x`, `y`, `z`: Component values (converted to `Quantity<U, S>`)
    #[inline]
    pub fn new<T: Into<Quantity<U, S>>>(x: T, y: T, z: T) -> Self {
        Self {
            xyz: XYZ::new(x.into(), y.into(), z.into()),
            _frame: PhantomData,
        }
    }

    /// Creates a vector from a `[Quantity<U, S>; 3]` array.
    #[inline]
    pub fn from_array(arr: [Quantity<U, S>; 3]) -> Self {
        Self {
            xyz: XYZ::from_array(arr),
            _frame: PhantomData,
        }
    }

    /// Creates a vector from the internal XYZ storage.
    #[inline]
    pub(crate) fn from_xyz(xyz: XYZ<Quantity<U, S>>) -> Self {
        Self {
            xyz,
            _frame: PhantomData,
        }
    }

    /// The zero vector.
    pub const ZERO: Self = Self {
        xyz: XYZ::new(
            Quantity::<U, S>::new(S::ZERO),
            Quantity::<U, S>::new(S::ZERO),
            Quantity::<U, S>::new(S::ZERO),
        ),
        _frame: PhantomData,
    };
}

// =============================================================================
// Component Access
// =============================================================================

impl<F: ReferenceFrame, U: Unit, S: Scalar> Vector<F, U, S> {
    /// Returns the x-component.
    #[inline]
    pub fn x(&self) -> Quantity<U, S> {
        self.xyz.x()
    }

    /// Returns the y-component.
    #[inline]
    pub fn y(&self) -> Quantity<U, S> {
        self.xyz.y()
    }

    /// Returns the z-component.
    #[inline]
    pub fn z(&self) -> Quantity<U, S> {
        self.xyz.z()
    }

    /// Returns a reference to the underlying `[Quantity<U, S>; 3]` array.
    #[inline]
    pub fn as_array(&self) -> &[Quantity<U, S>; 3] {
        self.xyz.as_array()
    }

    /// Converts this vector to another unit of the same dimension.
    ///
    /// The frame is preserved and each component is converted independently
    /// via `qtty::Quantity::to`.
    #[inline]
    pub fn to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(&self) -> Vector<F, U2, S>
    where
        S: Real,
    {
        Vector::from_xyz(XYZ::from_array(crate::components::to_unit(
            *self.as_array(),
        )))
    }

    /// Converts this vector to another unit under qtty's exact conversion policy.
    ///
    /// Available for exact scalars as well as real ones. Fails with the
    /// [`ConversionError`] of the first component whose converted value cannot
    /// be represented exactly, for example `1 m` as an integer kilometre count.
    #[inline]
    pub fn try_to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(
        &self,
    ) -> Result<Vector<F, U2, S>, ConversionError>
    where
        S: ScalarUnitConvert,
    {
        crate::components::try_to_unit(*self.as_array())
            .map(|xyz| Vector::from_xyz(XYZ::from_array(xyz)))
    }

    /// Reinterprets this vector as belonging to a different reference frame.
    ///
    /// This is a **zero-cost** operation: the components are preserved
    /// unchanged; only the compile-time frame tag `F` is replaced by `F2`.
    ///
    /// The caller must establish that the components already use basis `F2`.
    /// This operation changes metadata only.
    #[inline]
    pub fn relabel_frame_unchecked<F2: ReferenceFrame>(self) -> Vector<F2, U, S> {
        Vector::from_xyz(self.xyz)
    }

    /// Scales the vector by a dimensionless scalar factor.
    ///
    /// Inherits qtty's `Quantity * S` contract for the scalar family.
    #[inline]
    pub fn scale(&self, factor: S) -> Self {
        Self::from_xyz(XYZ::from_array(crate::components::scale(
            *self.as_array(),
            factor,
        )))
    }
}

// =============================================================================
// Real-scalar operations
// =============================================================================

impl<F: ReferenceFrame, U: Unit, S: Real> Vector<F, U, S> {
    /// Computes the Euclidean magnitude of the vector.
    #[inline]
    pub fn magnitude(&self) -> Quantity<U, S> {
        self.xyz.magnitude()
    }

    /// Returns whether all vector components are finite.
    #[inline]
    pub fn is_finite(&self) -> bool {
        self.x().value().is_finite() && self.y().value().is_finite() && self.z().value().is_finite()
    }
}

impl<F: ReferenceFrame, U: Unit, S: ScalarUnitConvert> Vector<F, U, S> {
    /// Divides this vector by a typed quantity, carrying the resulting unit in
    /// the output vector.
    ///
    /// This is the dimensional counterpart to [`scale`](Self::scale). It is an
    /// inherent method rather than a `/` operator so it can coexist with the
    /// established same-unit division operator that returns a dimensionless
    /// ratio vector. Each component follows qtty's quantity division contract.
    #[inline]
    pub fn div_quantity<X>(&self, rhs: Quantity<X, S>) -> Vector<F, <U as UnitDiv<X>>::Output, S>
    where
        X: Unit,
        U: UnitDiv<X>,
        <U as UnitDiv<X>>::Output: Unit,
    {
        Vector::<F, <U as UnitDiv<X>>::Output, S>::new(
            self.x() / rhs,
            self.y() / rhs,
            self.z() / rhs,
        )
    }
}

// =============================================================================
// Squared-unit operations (require U: UnitMul<U>)
// =============================================================================

impl<F: ReferenceFrame, U: Unit + UnitMul<U>, S: ScalarUnitConvert> Vector<F, U, S> {
    /// Computes the squared magnitude (avoids sqrt, useful for comparisons).
    ///
    /// Returns a quantity in the squared unit `U·U` (e.g. `m·m` for a
    /// length vector), produced by the [`UnitMul`] machinery in `qtty`.
    #[inline]
    pub fn magnitude_squared(&self) -> Quantity<<U as UnitMul<U>>::Output, S> {
        self.xyz.magnitude_squared()
    }

    /// Computes the dot product with another vector.
    ///
    /// Returns a quantity in the squared unit `U·U`. Products follow qtty's
    /// quantity multiplication contract; exact scalars panic on an
    /// unrepresentable product. For floating-point scalars,
    /// [`try_dot`](Self::try_dot) reports non-finite intermediate results.
    #[inline]
    pub fn dot(&self, other: &Self) -> Quantity<<U as UnitMul<U>>::Output, S> {
        crate::components::dot_quantities(*self.as_array(), *other.as_array())
    }

    /// Computes the cross product with another vector.
    ///
    /// Returns a vector whose components are in the squared unit `U·U`.
    /// Intermediate products inherit qtty's unchecked `Quantity` multiplication;
    /// exact-scalar overflow follows the primitive arithmetic contract.
    #[inline]
    pub fn cross(&self, other: &Self) -> Vector<F, <U as UnitMul<U>>::Output, S> {
        Vector::from_xyz(XYZ::from_array(crate::components::cross(
            *self.as_array(),
            *other.as_array(),
        )))
    }
}

impl<F: ReferenceFrame, U: Unit + UnitMul<U>, S: Real + ScalarUnitConvert> Vector<F, U, S> {
    /// Computes the dot product, reporting unrepresentable results.
    ///
    /// Restricted to [`Real`] scalars so overflow is observable as a
    /// non-finite running sum (qtty 0.9 has no checked quantity addition).
    /// Non-finite components return
    /// [`NumericalError::NonFiniteInput`](crate::NumericalError::NonFiniteInput).
    /// Product overflow or a non-finite sum return
    /// [`NumericalError::OutOfRange`](crate::NumericalError::OutOfRange).
    ///
    /// ```compile_fail
    /// use affn::cartesian::Vector;
    /// use affn::DeriveReferenceFrame as ReferenceFrame;
    /// use qtty::unit::Meter;
    /// #[derive(Debug, Copy, Clone, ReferenceFrame)]
    /// struct Lab;
    /// let a = Vector::<Lab, Meter, i64>::new(1, 2, 3);
    /// let b = Vector::<Lab, Meter, i64>::new(4, 5, 6);
    /// let _ = a.try_dot(&b);
    /// ```
    #[inline]
    pub fn try_dot(
        &self,
        other: &Self,
    ) -> Result<Quantity<<U as UnitMul<U>>::Output, S>, crate::NumericalError> {
        crate::components::try_dot_quantities(*self.as_array(), *other.as_array())
    }
}

// =============================================================================
// Length-Specific Operations (only for LengthUnit)
// =============================================================================

impl<F: ReferenceFrame, U: LengthUnit, S: Real> Vector<F, U, S> {
    /// Normalizes this vector to a unit direction.
    ///
    /// Returns an error for zero or non-finite components.
    ///
    /// # Example
    /// ```rust
    /// use affn::cartesian::Displacement;
    /// use affn::frames::ReferenceFrame;
    /// use qtty::unit::Meter;
    ///
    /// #[derive(Debug, Copy, Clone)]
    /// struct MyFrame;
    /// impl ReferenceFrame for MyFrame {
    ///     fn frame_name() -> &'static str { "MyFrame" }
    /// }
    ///
    /// let v = Displacement::<MyFrame, Meter>::new(3.0, 4.0, 0.0);
    /// let dir = v.normalize().expect("non-zero vector");
    /// // dir is now a unit Direction<MyFrame>
    /// ```
    #[inline]
    pub fn normalize(&self) -> Result<super::Direction<F, S>, crate::NumericalError> {
        self.xyz
            .to_raw()
            .raw_try_normalize()
            .map(super::Direction::from_xyz_unchecked)
    }
}

// =============================================================================
// Operator Implementations
// =============================================================================

impl<F: ReferenceFrame, U: Unit, S: Scalar> Add for Vector<F, U, S> {
    type Output = Self;

    /// Vector + Vector -> Vector
    #[inline]
    fn add(self, other: Self) -> Self::Output {
        Self::from_xyz(self.xyz + other.xyz)
    }
}

forward_ref_binop! { impl[F: ReferenceFrame, U: Unit, S: Scalar] Add, add for Vector<F, U, S>, Vector<F, U, S> }

impl<F: ReferenceFrame, U: Unit, S: Scalar> Sub for Vector<F, U, S> {
    type Output = Self;

    /// Vector - Vector -> Vector
    #[inline]
    fn sub(self, other: Self) -> Self::Output {
        Self::from_xyz(self.xyz - other.xyz)
    }
}

forward_ref_binop! { impl[F: ReferenceFrame, U: Unit, S: Scalar] Sub, sub for Vector<F, U, S>, Vector<F, U, S> }

impl<F: ReferenceFrame, U: Unit, S: Scalar + Neg<Output = S>> Neg for Vector<F, U, S> {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self::Output {
        Self::from_xyz(-self.xyz)
    }
}

forward_ref_unop! { impl[F: ReferenceFrame, U: Unit, S: Scalar + Neg<Output = S>] Neg, neg for Vector<F, U, S> }

// =============================================================================
// Dimensional Operations: Vector<F, U, S> * Quantity<X, S> and / Quantity<U, S>
// =============================================================================

impl<F, U, X, S> Mul<Quantity<X, S>> for Vector<F, U, S>
where
    F: ReferenceFrame,
    U: Unit + UnitMul<X>,
    X: Unit,
    S: ScalarUnitConvert,
{
    type Output = Vector<F, <U as UnitMul<X>>::Output, S>;

    /// Multiplies every component by a typed quantity.
    #[inline]
    fn mul(self, rhs: Quantity<X, S>) -> Self::Output {
        Vector::<F, <U as UnitMul<X>>::Output, S>::new(
            self.x() * rhs,
            self.y() * rhs,
            self.z() * rhs,
        )
    }
}

forward_ref_binop! { impl[F: ReferenceFrame, U: Unit + UnitMul<X>, X: Unit, S: ScalarUnitConvert] Mul, mul for Vector<F, U, S>, Quantity<X, S> }

impl<F: ReferenceFrame, U: Unit, S: Real> Div<Quantity<U, S>> for Vector<F, U, S> {
    type Output = Vector<F, Ratio, S>;

    /// Divides each component by a scalar with the same unit, producing a
    /// dimensionless vector (e.g. beta = v/c for aberration).
    ///
    /// Restricted to real scalars so integer storage is never truncated.
    #[inline]
    fn div(self, rhs: Quantity<U, S>) -> Vector<F, Ratio, S> {
        let c = rhs.value();
        Vector::<F, Ratio, S>::new(
            Quantity::new(self.x().value() / c),
            Quantity::new(self.y().value() / c),
            Quantity::new(self.z().value() / c),
        )
    }
}

forward_ref_binop! { impl[F: ReferenceFrame, U: Unit, S: Real] Div, div for Vector<F, U, S>, Quantity<U, S> }

// =============================================================================
// PartialEq
// =============================================================================

impl<F: ReferenceFrame, U: Unit, S: Scalar> PartialEq for Vector<F, U, S> {
    fn eq(&self, other: &Self) -> bool {
        self.xyz == other.xyz
    }
}

// =============================================================================
// Display
// =============================================================================

impl_quantity_fmt_triplet! {
    impl[F, U, S] for Vector<F, U, S>
    where {
        F: ReferenceFrame,
        U: Unit,
        S: Scalar,
    },
    fmt_each: { Quantity<U, S>, },
    |this, f, FmtOne| {
        write!(f, "Vector<{}> X: ", F::frame_name())?;
        FmtOne::fmt(&this.x(), f)?;
        write!(f, ", Y: ")?;
        FmtOne::fmt(&this.y(), f)?;
        write!(f, ", Z: ")?;
        FmtOne::fmt(&this.z(), f)
    }
}

// =============================================================================
// Type Aliases
// =============================================================================

/// A displacement vector (free vector with length unit).
///
/// This is a semantic alias for [`Vector<F, U, S>`] where `U` is a length unit.
/// Displacements represent directed distances in space.
pub type Displacement<F, U, S = f64> = Vector<F, U, S>;

/// A velocity vector (free vector with velocity unit).
///
/// This is a semantic alias for [`Vector<F, U, S>`] where `U` is a velocity unit.
/// Velocities represent rates of change of position.
pub type Velocity<F, U, S = f64> = Vector<F, U, S>;

/// An acceleration vector (free vector with acceleration unit).
///
/// This is a semantic alias for [`Vector<F, U, S>`] where `U` is an acceleration
/// unit (e.g. `Per<Per<Kilometer, Second>, Second>`).
/// Accelerations represent the second time-derivative of position.
pub type Acceleration<F, U, S = f64> = Vector<F, U, S>;

/// A force vector (free vector with force unit).
///
/// This is a semantic alias for [`Vector<F, U, S>`] where `U` is a force unit
/// (e.g. `Newton`, `Kilonewton`).
/// Forces represent the physical cause of acceleration via Newton's second law.
pub type Force<F, U, S = f64> = Vector<F, U, S>;

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    // Import the derive
    use crate::DeriveReferenceFrame as ReferenceFrame;
    use qtty::unit::{Kilometer, Meter, Second};
    use qtty::{Per, Quantity};

    // Define a test frame using the macro
    #[derive(Debug, Copy, Clone, ReferenceFrame)]
    struct TestFrame;

    type DispM = Displacement<TestFrame, Meter>;
    type MPerS = Per<Meter, Second>;
    type VelMPerS = Velocity<TestFrame, MPerS>;

    #[test]
    fn test_vector_add_sub() {
        let a = DispM::new(1.0, 2.0, 3.0);
        let b = DispM::new(4.0, 5.0, 6.0);

        let sum = a + b;
        assert!((sum.x().value() - 5.0).abs() < 1e-12);
        assert!((sum.y().value() - 7.0).abs() < 1e-12);
        assert!((sum.z().value() - 9.0).abs() < 1e-12);

        let diff = b - a;
        assert!((diff.x().value() - 3.0).abs() < 1e-12);
        assert!((diff.y().value() - 3.0).abs() < 1e-12);
        assert!((diff.z().value() - 3.0).abs() < 1e-12);
    }

    /// Smoke test: every reference combination of a representative binary
    /// operator (`Vector + Vector`) and unary operator (`-Vector`) must
    /// produce identical results to the by-value form.
    #[test]
    #[allow(clippy::op_ref)]
    fn ref_ops_uniformity_smoke() {
        let a = DispM::new(1.0, 2.0, 3.0);
        let b = DispM::new(4.0, 5.0, 6.0);
        let expected = DispM::new(5.0, 7.0, 9.0);

        let by_value = a + b;
        let lhs_ref = &a + b;
        let rhs_ref = a + &b;
        let both_ref = &a + &b;

        let check = |got: DispM| {
            assert!((got.x().value() - expected.x().value()).abs() < 1e-12);
            assert!((got.y().value() - expected.y().value()).abs() < 1e-12);
            assert!((got.z().value() - expected.z().value()).abs() < 1e-12);
        };
        check(by_value);
        check(lhs_ref);
        check(rhs_ref);
        check(both_ref);

        // Unary Neg: by-value and &T must agree.
        let n_value = -a;
        let n_ref = -&a;
        assert!((n_value.x().value() - n_ref.x().value()).abs() < 1e-12);
        assert!((n_value.y().value() - n_ref.y().value()).abs() < 1e-12);
        assert!((n_value.z().value() - n_ref.z().value()).abs() < 1e-12);
    }

    #[test]
    fn test_vector_magnitude() {
        let v = DispM::new(3.0, 4.0, 0.0);
        assert!((v.magnitude().value() - 5.0).abs() < 1e-12);
    }

    #[test]
    fn test_displacement_normalize() {
        let v = DispM::new(3.0, 4.0, 0.0);
        let dir = v.normalize().expect("non-zero displacement");
        let norm = (dir.x() * dir.x() + dir.y() * dir.y() + dir.z() * dir.z()).sqrt();
        assert!((norm - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_zero_displacement_normalize() {
        let zero = DispM::ZERO;
        assert!(zero.normalize().is_err());
    }

    #[test]
    fn test_velocity_add_sub() {
        let v1 = VelMPerS::new(
            Quantity::<MPerS>::new(1.0),
            Quantity::<MPerS>::new(2.0),
            Quantity::<MPerS>::new(3.0),
        );
        let v2 = VelMPerS::new(
            Quantity::<MPerS>::new(0.5),
            Quantity::<MPerS>::new(1.0),
            Quantity::<MPerS>::new(1.5),
        );

        let sum = v1 + v2;
        assert!((sum.x().value() - 1.5).abs() < 1e-12);
        assert!((sum.y().value() - 3.0).abs() < 1e-12);
        assert!((sum.z().value() - 4.5).abs() < 1e-12);

        let diff = v1 - v2;
        assert!((diff.x().value() - 0.5).abs() < 1e-12);
        assert!((diff.y().value() - 1.0).abs() < 1e-12);
        assert!((diff.z().value() - 1.5).abs() < 1e-12);
    }

    #[test]
    fn test_velocity_magnitude() {
        let v = VelMPerS::new(
            Quantity::<MPerS>::new(3.0),
            Quantity::<MPerS>::new(4.0),
            Quantity::<MPerS>::new(0.0),
        );
        assert!((v.magnitude().value() - 5.0).abs() < 1e-12);
    }

    #[test]
    fn test_vector_misc_ops() {
        let v = DispM::new(1.0, 2.0, 3.0);
        let scaled = v.scale(2.0);
        assert_eq!(scaled, DispM::new(2.0, 4.0, 6.0));

        let neg = -v;
        assert!((neg.x().value() + 1.0).abs() < 1e-12);
        assert!((neg.y().value() + 2.0).abs() < 1e-12);

        let dot = v.dot(&DispM::new(0.0, 1.0, 0.0));
        assert!((dot.value() - 2.0).abs() < 1e-12);

        let cross = v.cross(&DispM::new(0.0, 1.0, 0.0));
        assert!((cross.x().value() + 3.0).abs() < 1e-12);
        assert!(cross.y().value().abs() < 1e-12);
        assert!((cross.z().value() - 1.0).abs() < 1e-12);

        let magnitude_sq = v.magnitude_squared();
        assert!((magnitude_sq.value() - 14.0).abs() < 1e-12);

        let from_arr = DispM::from_array([
            Quantity::<Meter>::new(1.0),
            Quantity::<Meter>::new(2.0),
            Quantity::<Meter>::new(3.0),
        ]);
        assert_eq!(from_arr, v);

        let dir = v.normalize().unwrap();
        let norm = (dir.x() * dir.x() + dir.y() * dir.y() + dir.z() * dir.z()).sqrt();
        assert!((norm - 1.0).abs() < 1e-12);

        let neg_op = -v;
        assert_eq!(neg_op, neg);
    }

    #[test]
    fn test_typed_dot_cross_magnitude_squared() {
        // Typed dot/cross/magnitude_squared return Quantity<Prod<U, U>>.
        use qtty::Prod;

        let v = Displacement::<TestFrame, Meter>::new(1.0, 0.0, 0.0);
        let w = Displacement::<TestFrame, Meter>::new(1.0, 0.0, 0.0);

        // Type assertion: dot returns Quantity<Prod<Meter, Meter>>
        let d: Quantity<Prod<Meter, Meter>> = v.dot(&w);
        assert!((d.value() - 1.0).abs() < 1e-12);

        // magnitude_squared also returns Quantity<Prod<Meter, Meter>>
        let m2: Quantity<Prod<Meter, Meter>> = v.magnitude_squared();
        assert!((m2.value() - 1.0).abs() < 1e-12);

        // sqrt round-trips back to Quantity<Meter>
        let m: Quantity<Meter> = m2.sqrt();
        assert!((m.value() - 1.0).abs() < 1e-12);

        // cross returns Vector<F, Prod<Meter, Meter>>
        let a = Displacement::<TestFrame, Meter>::new(1.0, 0.0, 0.0);
        let b = Displacement::<TestFrame, Meter>::new(0.0, 1.0, 0.0);
        let c: Vector<TestFrame, Prod<Meter, Meter>> = a.cross(&b);
        assert!((c.x().value()).abs() < 1e-12);
        assert!((c.y().value()).abs() < 1e-12);
        assert!((c.z().value() - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_vector_display_and_accessors() {
        let v = Displacement::<TestFrame, Meter>::new(1.0, 2.0, 3.0);
        let arr = v.as_array();
        assert!((arr[0].value() - 1.0).abs() < 1e-12);
        assert!((arr[1].value() - 2.0).abs() < 1e-12);
        assert!((arr[2].value() - 3.0).abs() < 1e-12);

        let text = v.to_string();
        assert!(text.contains("Vector<TestFrame>"));

        let text_prec = format!("{:.1}", v);
        let expected_x_prec = format!("{:.1}", v.x());
        assert!(text_prec.contains(&format!("X: {expected_x_prec}")));

        let text_exp = format!("{:.2e}", v);
        let expected_y_exp = format!("{:.2e}", v.y());
        assert!(text_exp.contains(&format!("Y: {expected_y_exp}")));
    }

    #[test]
    fn test_vector_to_unit_roundtrip() {
        let v_m = DispM::new(1.0, -2.0, 0.5);
        let v_km: Displacement<TestFrame, Kilometer> = v_m.to_unit();
        let back: DispM = v_km.to_unit();

        assert!((back.x().value() - v_m.x().value()).abs() < 1e-12);
        assert!((back.y().value() - v_m.y().value()).abs() < 1e-12);
        assert!((back.z().value() - v_m.z().value()).abs() < 1e-12);
    }

    #[test]
    fn test_velocity_to_unit_roundtrip() {
        type KmPerS = Per<Kilometer, Second>;

        let v_m_s = VelMPerS::new(
            Quantity::<MPerS>::new(0.01),
            Quantity::<MPerS>::new(-0.02),
            Quantity::<MPerS>::new(0.03),
        );
        let v_km_s: Velocity<TestFrame, KmPerS> = v_m_s.to_unit();
        let back: VelMPerS = v_km_s.to_unit();

        assert!((back.x().value() - v_m_s.x().value()).abs() < 1e-12);
        assert!((back.y().value() - v_m_s.y().value()).abs() < 1e-12);
        assert!((back.z().value() - v_m_s.z().value()).abs() < 1e-12);
    }

    #[test]
    fn vector_has_xyz_layout() {
        assert_eq!(
            core::mem::size_of::<DispM>(),
            core::mem::size_of::<XYZ<Quantity<Meter>>>()
        );
        assert_eq!(
            core::mem::align_of::<DispM>(),
            core::mem::align_of::<XYZ<Quantity<Meter>>>()
        );
    }
}
