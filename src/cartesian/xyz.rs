//! # XYZ: Shared Storage for Cartesian Types
//!
//! This module provides the internal `XYZ<T>` type, a thin `#[repr(transparent)]`
//! wrapper around a `[T; 3]` array.
//!
//! ## Purpose
//!
//! `XYZ<T>` centralises all component-wise mathematical operations in one place:
//! - Addition, subtraction, scaling
//! - Dot product, magnitude, normalization
//!
//! The semantic types (`Position`, `Vector`, `Direction`) are thin wrappers over
//! `XYZ<T>` with `PhantomData` markers for center, frame, and unit information.
//! This eliminates code duplication while maintaining zero-cost abstractions.
//!
//! ## Design Notes
//!
//! - Uses `#[repr(transparent)]` for zero-cost ABI compatibility with `[T; 3]`
//! - All operations are `#[inline]` for optimal performance
//! - Generic over the component type `T` (typically a qtty scalar `S` or
//!   `Quantity<U, S>`)
//! - Raw-scalar helpers (`magnitude`, `dot`, `try_normalize`, ...) are
//!   implemented for the real scalars `f32` and `f64`; quantity helpers are
//!   generic over the scalar with the capability each operation needs
//! - No external linear-algebra dependencies; all arithmetic is hand-coded

use core::ops::{Add, Mul, Neg, Sub};

use qtty::convert::ScalarUnitConvert;
use qtty::{Real, Scalar};

#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

/// Internal shared storage for 3D Cartesian coordinates.
///
/// This is a thin wrapper around `[T; 3]` that provides centralised
/// implementations of component-wise operations.
///
/// # Type Parameter
/// - `T`: The component type (e.g., `f64`, `Quantity<U>`)
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[repr(transparent)]
pub struct XYZ<T>(pub(crate) [T; 3]);

// =============================================================================
// Constructors
// =============================================================================

impl<T> XYZ<T> {
    /// Creates a new XYZ from individual components.
    #[inline]
    pub const fn new(x: T, y: T, z: T) -> Self {
        Self([x, y, z])
    }

    /// Creates an XYZ from a `[T; 3]` array.
    #[inline]
    pub const fn from_array(arr: [T; 3]) -> Self {
        Self(arr)
    }

    /// Returns a reference to the underlying `[T; 3]` array.
    #[inline]
    pub const fn as_array(&self) -> &[T; 3] {
        &self.0
    }

    /// Consumes self and returns the underlying `[T; 3]` array.
    #[inline]
    pub fn into_array(self) -> [T; 3] {
        self.0
    }
}

// =============================================================================
// Component Access
// =============================================================================

impl<T: Copy> XYZ<T> {
    /// Returns the x-component.
    #[inline]
    pub fn x(&self) -> T {
        self.0[0]
    }

    /// Returns the y-component.
    #[inline]
    pub fn y(&self) -> T {
        self.0[1]
    }

    /// Returns the z-component.
    #[inline]
    pub fn z(&self) -> T {
        self.0[2]
    }

    /// Returns components as a tuple.
    #[inline]
    pub fn components(&self) -> (T, T, T) {
        (self.x(), self.y(), self.z())
    }
}

// =============================================================================
// Arithmetic Operations shared by every component type
// =============================================================================

impl<T: Copy + Add<Output = T>> XYZ<T> {
    /// Component-wise addition.
    #[inline]
    pub fn add(&self, other: &Self) -> Self {
        Self(crate::components::add(self.0, other.0))
    }
}

impl<T: Copy + Sub<Output = T>> XYZ<T> {
    /// Component-wise subtraction.
    #[inline]
    pub fn sub(&self, other: &Self) -> Self {
        Self(crate::components::sub(self.0, other.0))
    }
}

impl<T: Copy + Neg<Output = T>> XYZ<T> {
    /// Negates all components.
    #[inline]
    pub fn neg(&self) -> Self {
        Self(crate::components::neg(self.0))
    }
}

/// Crate-internal kernels for any real scalar, used by the semantic types.
impl<S: Real> XYZ<S> {
    #[inline]
    pub(crate) fn raw_dot(&self, other: &Self) -> S {
        crate::components::dot(self.0, other.0)
    }

    #[inline]
    pub(crate) fn raw_norm(&self) -> S {
        crate::components::norm(self.0)
    }

    #[inline]
    pub(crate) fn raw_cross(&self, other: &Self) -> Self {
        Self(crate::components::cross(self.0, other.0))
    }

    #[inline]
    pub(crate) fn raw_try_normalize(&self) -> Result<Self, crate::NumericalError> {
        crate::numerical::normalize(self.0).map(Self)
    }

    #[inline]
    pub(crate) fn raw_normalize_unchecked(&self) -> Self {
        Self(crate::components::divide(self.0, self.raw_norm()))
    }

    #[inline]
    pub(crate) fn raw_scale(&self, factor: S) -> Self {
        Self(crate::components::scale(self.0, factor))
    }
}

// =============================================================================
// Arithmetic Operations for real scalar components
// =============================================================================

macro_rules! impl_real_xyz {
    ($($s:ty),* $(,)?) => {$(
        impl XYZ<$s> {
            /// The zero vector.
            pub const ZERO: Self = Self::new(0.0, 0.0, 0.0);

            /// Computes the Euclidean magnitude (length) of the vector.
            #[inline]
            pub fn magnitude(&self) -> $s {
                self.raw_norm()
            }

            /// Computes the squared magnitude (avoids sqrt).
            #[inline]
            pub fn magnitude_squared(&self) -> $s {
                self.raw_dot(self)
            }

            /// Computes the dot product with another vector.
            #[inline]
            pub fn dot(&self, other: &Self) -> $s {
                self.raw_dot(other)
            }

            /// Computes the cross product with another vector.
            #[inline]
            pub fn cross(&self, other: &Self) -> Self {
                self.raw_cross(other)
            }

            /// Returns the unit direction of any finite, nonzero vector.
            /// The result has Euclidean norm one to within floating-point rounding.
            #[inline]
            pub fn try_normalize(&self) -> Result<Self, crate::NumericalError> {
                self.raw_try_normalize()
            }

            /// Returns a normalized version, assuming non-zero magnitude.
            ///
            /// A zero or non-finite vector produces non-finite components.
            #[inline]
            pub fn normalize_unchecked(&self) -> Self {
                self.raw_normalize_unchecked()
            }

            /// Scales the vector by a scalar factor.
            #[inline]
            pub fn scale(&self, factor: $s) -> Self {
                Self(crate::components::scale(self.0, factor))
            }
        }

        impl Mul<$s> for XYZ<$s> {
            type Output = Self;

            #[inline]
            fn mul(self, scalar: $s) -> Self::Output {
                Self(crate::components::scale(self.0, scalar))
            }
        }

        forward_ref_binop! { impl Mul, mul for XYZ<$s>, $s }

        impl Mul<XYZ<$s>> for $s {
            type Output = XYZ<$s>;

            #[inline]
            fn mul(self, xyz: XYZ<$s>) -> Self::Output {
                xyz.scale(self)
            }
        }

        forward_ref_binop! { impl Mul, mul for $s, XYZ<$s> }
    )*};
}

impl_real_xyz!(f32, f64);

// =============================================================================
// Operator Implementations
// =============================================================================

impl<T: Copy + Add<Output = T>> Add for XYZ<T> {
    type Output = Self;

    #[inline]
    fn add(self, other: Self) -> Self::Output {
        Self(crate::components::add(self.0, other.0))
    }
}

forward_ref_binop! { impl[T] Add, add for XYZ<T>, XYZ<T> where (T: Copy + Add<Output = T>,) }

impl<T: Copy + Sub<Output = T>> Sub for XYZ<T> {
    type Output = Self;

    #[inline]
    fn sub(self, other: Self) -> Self::Output {
        Self(crate::components::sub(self.0, other.0))
    }
}

forward_ref_binop! { impl[T] Sub, sub for XYZ<T>, XYZ<T> where (T: Copy + Sub<Output = T>,) }

impl<T: Copy + Neg<Output = T>> Neg for XYZ<T> {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self::Output {
        Self(crate::components::neg(self.0))
    }
}

forward_ref_unop! { impl[T] Neg, neg for XYZ<T> where (T: Copy + Neg<Output = T>,) }

// =============================================================================
// Quantity-aware operations
// =============================================================================

use qtty::unit::UnitMul;
use qtty::{Quantity, Unit};

impl<U: Unit, S: Scalar> XYZ<Quantity<U, S>> {
    /// The zero vector for this unit type.
    pub const ZERO: Self = Self::new(
        Quantity::<U, S>::new(S::ZERO),
        Quantity::<U, S>::new(S::ZERO),
        Quantity::<U, S>::new(S::ZERO),
    );

    /// Extracts the raw scalar values as an `XYZ<S>`.
    #[inline]
    pub fn to_raw(&self) -> XYZ<S> {
        XYZ(self.0.map(Quantity::value))
    }

    /// Creates from raw scalar values in unit `U`.
    #[inline]
    pub fn from_raw(raw: XYZ<S>) -> Self {
        Self(raw.0.map(Quantity::new))
    }
}

impl<U: Unit, S: Real> XYZ<Quantity<U, S>> {
    /// Computes the Euclidean magnitude in the same unit.
    #[inline]
    pub fn magnitude(&self) -> Quantity<U, S> {
        Quantity::new(self.to_raw().raw_norm())
    }
}

impl<U: Unit + UnitMul<U>, S: ScalarUnitConvert> XYZ<Quantity<U, S>> {
    /// Computes the squared magnitude as a typed quantity in unit `U·U`.
    ///
    /// Products follow qtty's quantity multiplication contract: for any
    /// `U: UnitMul<U>` the output unit is `<U as UnitMul<U>>::Output` (e.g.
    /// `Prod<Meter, Meter>` for length), including any scale between `U·U` and
    /// that unit. If you only need a raw value for ordering or comparison, use
    /// [`to_raw`](Self::to_raw) and the raw-scalar `magnitude_squared`.
    #[inline]
    pub fn magnitude_squared(&self) -> Quantity<<U as UnitMul<U>>::Output, S> {
        crate::components::dot_quantities(self.0, self.0)
    }
}

// =============================================================================
// Default Implementation
// =============================================================================

impl<T: Default> Default for XYZ<T> {
    fn default() -> Self {
        Self([T::default(), T::default(), T::default()])
    }
}

// =============================================================================
// Display
// =============================================================================

impl_quantity_fmt_triplet! {
    impl[T] for XYZ<T>
    where { T: Copy, },
    fmt_each: { T, },
    |this, f, FmtOne| {
        write!(f, "(")?;
        FmtOne::fmt(&this.x(), f)?;
        write!(f, ", ")?;
        FmtOne::fmt(&this.y(), f)?;
        write!(f, ", ")?;
        FmtOne::fmt(&this.z(), f)?;
        write!(f, ")")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use qtty::unit::Meter;
    use qtty::{Quantity, M};

    #[test]
    fn test_xyz_basic_ops() {
        let a = XYZ::<f64>::new(1.0, 2.0, 3.0);
        let b = XYZ::<f64>::new(4.0, 5.0, 6.0);

        // Addition
        let sum = a + b;
        assert!((sum.x() - 5.0).abs() < f64::EPSILON);
        assert!((sum.y() - 7.0).abs() < f64::EPSILON);
        assert!((sum.z() - 9.0).abs() < f64::EPSILON);

        // Subtraction
        let diff = b - a;
        assert!((diff.x() - 3.0).abs() < f64::EPSILON);
        assert!((diff.y() - 3.0).abs() < f64::EPSILON);
        assert!((diff.z() - 3.0).abs() < f64::EPSILON);

        // Scaling
        let scaled = a.scale(2.0);
        assert!((scaled.x() - 2.0).abs() < f64::EPSILON);
        assert!((scaled.y() - 4.0).abs() < f64::EPSILON);
        assert!((scaled.z() - 6.0).abs() < f64::EPSILON);
    }

    #[test]
    fn test_xyz_magnitude_and_normalize() {
        let v = XYZ::<f64>::new(3.0, 4.0, 0.0);
        assert!((v.magnitude() - 5.0).abs() < f64::EPSILON);

        let n = v.try_normalize().unwrap();
        assert!((n.magnitude() - 1.0).abs() < f64::EPSILON);
        assert!((n.x() - 0.6).abs() < f64::EPSILON);
        assert!((n.y() - 0.8).abs() < f64::EPSILON);
    }

    #[test]
    fn test_xyz_dot_and_cross() {
        let a = XYZ::<f64>::new(1.0, 0.0, 0.0);
        let b = XYZ::<f64>::new(0.0, 1.0, 0.0);

        // Dot product of perpendicular vectors
        assert!(a.dot(&b).abs() < f64::EPSILON);

        // Cross product
        let c = a.cross(&b);
        assert!((c.x()).abs() < f64::EPSILON);
        assert!((c.y()).abs() < f64::EPSILON);
        assert!((c.z() - 1.0).abs() < f64::EPSILON);
    }

    #[test]
    fn test_xyz_zero_normalize() {
        let zero = XYZ::<f64>::ZERO;
        assert!(zero.try_normalize().is_err());
    }

    #[test]
    fn test_xyz_quantity_ops() {
        let a = XYZ::new(3.0 * M, 4.0 * M, 0.0 * M);
        let b = XYZ::new(1.0 * M, 2.0 * M, 3.0 * M);

        let sum = a + b;
        assert!((sum.x().value() - 4.0).abs() < f64::EPSILON);
        assert!((sum.y().value() - 6.0).abs() < f64::EPSILON);

        let diff = a - b;
        assert!((diff.x().value() - 2.0).abs() < f64::EPSILON);
        assert!((diff.y().value() - 2.0).abs() < f64::EPSILON);

        let mag = a.magnitude();
        assert!((mag.value() - 5.0).abs() < f64::EPSILON);
        let mag_sq = a.magnitude_squared();
        assert!((mag_sq.value() - 25.0).abs() < f64::EPSILON);

        // Typed magnitude_squared yields Quantity<Prod<Meter, Meter>>
        let mag_sq_typed: qtty::Quantity<qtty::Prod<Meter, Meter>> = a.magnitude_squared();
        assert!((mag_sq_typed.value() - 25.0).abs() < f64::EPSILON);

        let raw = a.to_raw();
        assert!((raw.x() - 3.0).abs() < f64::EPSILON);
        let back = XYZ::<Quantity<Meter>>::from_raw(raw);
        assert!((back.y().value() - 4.0).abs() < f64::EPSILON);

        let neg = -b;
        assert!((neg.z().value() + 3.0).abs() < f64::EPSILON);
    }

    #[test]
    fn test_xyz_array_roundtrip() {
        let arr: [f64; 3] = [1.0, 2.0, 3.0];
        let xyz: XYZ<f64> = XYZ::from_array(arr);
        assert!((xyz.x() - 1.0).abs() < f64::EPSILON);

        let as_arr = xyz.as_array();
        assert!((as_arr[2] - 3.0).abs() < f64::EPSILON);

        let into_arr = xyz.into_array();
        assert!((into_arr[1] - 2.0).abs() < f64::EPSILON);
    }

    #[test]
    fn test_xyz_f64_helpers_and_traits() {
        let a = XYZ::<f64>::new(1.0, -2.0, 3.5);
        let b = XYZ::<f64>::new(-4.0, 5.0, 6.0);

        let mag_sq = a.magnitude_squared();
        assert!((mag_sq - (1.0 + 4.0 + 12.25)).abs() < f64::EPSILON);

        let sum = XYZ::<f64>::add(&a, &b);
        assert!((sum.x() + 3.0).abs() < f64::EPSILON);
        assert!((sum.y() - 3.0).abs() < f64::EPSILON);
        assert!((sum.z() - 9.5).abs() < f64::EPSILON);

        let diff = XYZ::<f64>::sub(&a, &b);
        assert!((diff.x() - 5.0).abs() < f64::EPSILON);
        assert!((diff.y() + 7.0).abs() < f64::EPSILON);
        assert!((diff.z() - -2.5).abs() < f64::EPSILON);

        let (x, y, z) = a.components();
        assert!((x - 1.0).abs() < f64::EPSILON);
        assert!((y + 2.0).abs() < f64::EPSILON);
        assert!((z - 3.5).abs() < f64::EPSILON);

        let default_xyz: XYZ<f64> = Default::default();
        assert!((default_xyz.x()).abs() < f64::EPSILON);
        assert!((default_xyz.y()).abs() < f64::EPSILON);
        assert!((default_xyz.z()).abs() < f64::EPSILON);

        let display = a.to_string();
        assert_eq!(display, "(1, -2, 3.5)");

        let display_prec = format!("{:.2}", a);
        assert_eq!(display_prec, "(1.00, -2.00, 3.50)");

        let display_exp = format!("{:.2e}", a);
        assert_eq!(display_exp, "(1.00e0, -2.00e0, 3.50e0)");

        let neg = -a;
        assert!((neg.x() + 1.0).abs() < f64::EPSILON);
        assert!((neg.y() - 2.0).abs() < f64::EPSILON);
        assert!((neg.z() + 3.5).abs() < f64::EPSILON);

        let scaled = a * 2.0;
        assert!((scaled.x() - 2.0).abs() < f64::EPSILON);
        let scaled2 = 2.0 * a;
        assert!((scaled2.y() + 4.0).abs() < f64::EPSILON);
    }

    #[test]
    fn test_xyz_quantity_helpers() {
        let a = XYZ::new(1.0 * M, 2.0 * M, 3.0 * M);
        let b = XYZ::new(-1.0 * M, 0.5 * M, 4.0 * M);

        let sum = XYZ::<Quantity<Meter>>::add(&a, &b);
        assert!((sum.x().value()).abs() < f64::EPSILON);
        assert!((sum.y().value() - 2.5).abs() < f64::EPSILON);

        let diff = XYZ::<Quantity<Meter>>::sub(&a, &b);
        assert!((diff.x().value() - 2.0).abs() < f64::EPSILON);
        assert!((diff.z().value() - -1.0).abs() < f64::EPSILON);
    }
}
