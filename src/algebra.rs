//! Dimensionality and affine kind are checked independently.
//!
//! ```compile_fail
//! use affn::algebra::{Point2, Vector3};
//! use qtty::unit::Meter;
//! let point = Point2::<(), Meter>::new(1.0, 2.0);
//! let offset = Vector3::<(), Meter>::new(3.0, 4.0, 5.0);
//! let _ = point + offset;
//! ```
//! Every qtty [`Scalar`] supports storage, access and same-kind affine
//! arithmetic. Negation additionally requires `S: Neg`, so unsigned storage
//! cannot be negated:
//!
//! ```compile_fail
//! use affn::algebra::Vector2;
//! use qtty::unit::Meter;
//! let offset = Vector2::<(), Meter, u32>::from_values([0, 1]);
//! let _ = -offset;
//! ```
//!
//! Integer addition and subtraction inherit qtty's `Quantity` semantics, which
//! are Rust's primitive integer semantics: overflow panics in debug builds and
//! wraps in release builds.
//!
//! ```compile_fail
//! use affn::algebra::Point2;
//! use qtty::unit::Meter;
//! let point = Point2::<(), Meter>::new(1.0, 2.0);
//! let _ = point + point;
//! ```
//!
//! Dimension-generic affine algebra primitives.
//!
//! This module contains the domain-neutral algebra underneath coordinate
//! systems and one-dimensional axes such as time. It deliberately has no
//! astronomy, frame, center, or civil-time vocabulary.
//!
//! ```compile_fail
//! use affn::algebra::{Point1, Space};
//! use qtty::unit::Meter;
//!
//! #[derive(Debug, Copy, Clone)]
//! struct Line;
//! impl Space for Line {}
//!
//! let a = Point1::<Line, Meter>::new(1.0);
//! let b = Point1::<Line, Meter>::new(2.0);
//! let _invalid = a + b;
//! ```

use core::fmt::Debug;
use core::marker::PhantomData;
use core::ops::{Add, Neg, Sub};

use qtty::convert::{ConversionError, ScalarUnitConvert};
use qtty::unit::UnitMul;
use qtty::{Exact, Quantity, Real, Scalar, Unit};

/// Marker trait for an affine space or coordinate axis.
///
/// Implement this for zero-sized domain marker types. The marker carries the
/// type-level identity of a space; it has no runtime state.
pub trait Space: Copy + Clone + Debug {}

impl Space for () {}

/// A free vector in an affine space.
///
/// Vectors carry displacement-like data: they have magnitude and direction,
/// but no absolute origin. They can be added to other vectors and used to
/// translate points.
#[repr(transparent)]
#[derive(Debug, Clone, Copy)]
pub struct Vector<Sp: Space, U: Unit, const N: usize, S: Scalar = f64> {
    components: [Quantity<U, S>; N],
    _space: PhantomData<Sp>,
}

/// An affine point in an affine space.
///
/// Points represent locations, not displacements. They can be translated by
/// vectors and subtracted from other points to produce vectors, but they do
/// not support point-plus-point arithmetic.
#[repr(transparent)]
#[derive(Debug, Clone, Copy)]
pub struct Point<Sp: Space, U: Unit, const N: usize, S: Scalar = f64> {
    coordinates: [Quantity<U, S>; N],
    _space: PhantomData<Sp>,
}

/// One-dimensional affine point.
pub type Point1<Sp, U, S = f64> = Point<Sp, U, 1, S>;
/// Two-dimensional affine point.
pub type Point2<Sp, U, S = f64> = Point<Sp, U, 2, S>;
/// Three-dimensional affine point.
pub type Point3<Sp, U, S = f64> = Point<Sp, U, 3, S>;

/// One-dimensional free vector.
pub type Vector1<Sp, U, S = f64> = Vector<Sp, U, 1, S>;
/// Two-dimensional free vector.
pub type Vector2<Sp, U, S = f64> = Vector<Sp, U, 2, S>;
/// Three-dimensional free vector.
pub type Vector3<Sp, U, S = f64> = Vector<Sp, U, 3, S>;

#[inline]
fn scaled<U: Unit>(value: Quantity<U>, factor: f64) -> Quantity<U> {
    value * factor
}

impl<Sp: Space, U: Unit, const N: usize, S: Scalar> Vector<Sp, U, N, S> {
    /// Creates a vector from typed components.
    #[inline]
    #[must_use]
    pub const fn from_components(components: [Quantity<U, S>; N]) -> Self {
        Self {
            components,
            _space: PhantomData,
        }
    }

    /// Creates a vector from raw scalar values in unit `U`.
    #[inline]
    #[must_use]
    pub fn from_values(values: [S; N]) -> Self {
        Self::from_components(values.map(Quantity::new))
    }

    /// Returns the typed components.
    #[inline]
    #[must_use]
    pub const fn components(self) -> [Quantity<U, S>; N] {
        self.components
    }

    /// Returns a reference to the typed components.
    #[inline]
    #[must_use]
    pub const fn as_components(&self) -> &[Quantity<U, S>; N] {
        &self.components
    }

    /// Returns one component by index.
    #[inline]
    #[must_use]
    pub fn component(&self, index: usize) -> Quantity<U, S> {
        self.components[index]
    }

    /// Scales this vector by a dimensionless scalar.
    ///
    /// Inherits qtty's `Quantity * S` contract for the scalar family.
    #[inline]
    #[must_use]
    pub fn scale(self, factor: S) -> Self {
        Self::from_components(crate::components::scale(self.components, factor))
    }

    /// Computes the inner product in the product unit chosen by qtty.
    ///
    /// Products follow qtty's quantity multiplication contract, including any
    /// scaling between the factor units and the product unit. Exact scalars
    /// panic if a product is not representable; use [`Self::try_dot`] to
    /// observe that failure.
    #[inline]
    #[must_use]
    pub fn dot<V>(self, rhs: Vector<Sp, V, N, S>) -> Quantity<<U as UnitMul<V>>::Output, S>
    where
        S: ScalarUnitConvert,
        V: Unit,
        U: UnitMul<V>,
    {
        crate::components::dot_quantities(self.components, rhs.components)
    }

    /// Computes the inner product, reporting unrepresentable results.
    ///
    /// Non-finite inputs return `NonFiniteInput`. Unrepresentable products
    /// and non-finite intermediate sums return `OutOfRange`.
    /// For Exact scalars use [`Self::try_dot_exact`].
    #[inline]
    pub fn try_dot<V>(
        self,
        rhs: Vector<Sp, V, N, S>,
    ) -> Result<Quantity<<U as UnitMul<V>>::Output, S>, crate::NumericalError>
    where
        S: Real + ScalarUnitConvert,
        V: Unit,
        U: UnitMul<V>,
    {
        crate::components::try_dot_quantities(self.components, rhs.components)
    }

    /// Computes the inner product with Exact multiplication and accumulation.
    ///
    /// Reports the first unrepresentable product or partial sum as a qtty
    /// conversion error. Each product keeps the unit chosen by qtty.
    #[inline]
    pub fn try_dot_exact<V>(
        self,
        rhs: Vector<Sp, V, N, S>,
    ) -> Result<Quantity<<U as UnitMul<V>>::Output, S>, ConversionError>
    where
        S: Exact + ScalarUnitConvert,
        V: Unit,
        U: UnitMul<V>,
    {
        crate::components::try_dot_exact(self.components, rhs.components)
    }

    /// Converts this vector to another unit of the same dimension.
    #[inline]
    #[must_use]
    pub fn to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(self) -> Vector<Sp, U2, N, S>
    where
        S: Real,
    {
        Vector::from_components(crate::components::to_unit(self.components))
    }

    /// Converts this vector to another unit under qtty's exact conversion policy.
    ///
    /// Available for every scalar with a qtty conversion kernel, including
    /// exact scalars. Fails with the [`ConversionError`] of the first
    /// component that cannot be represented exactly in `U2`.
    #[inline]
    pub fn try_to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(
        self,
    ) -> Result<Vector<Sp, U2, N, S>, ConversionError>
    where
        S: ScalarUnitConvert,
    {
        crate::components::try_to_unit(self.components).map(Vector::from_components)
    }
}

impl<Sp: Space, U: Unit, const N: usize, S: Scalar> PartialEq for Vector<Sp, U, N, S> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.components == other.components
    }
}

impl<Sp: Space, U: Unit, const N: usize, S: Scalar> Point<Sp, U, N, S> {
    /// Creates a point from typed coordinates.
    #[inline]
    #[must_use]
    pub const fn from_coordinates(coordinates: [Quantity<U, S>; N]) -> Self {
        Self {
            coordinates,
            _space: PhantomData,
        }
    }

    /// Creates a point from raw scalar values in unit `U`.
    #[inline]
    #[must_use]
    pub fn from_values(values: [S; N]) -> Self {
        Self::from_coordinates(values.map(Quantity::new))
    }

    /// Returns the typed coordinates.
    #[inline]
    #[must_use]
    pub const fn coordinates(self) -> [Quantity<U, S>; N] {
        self.coordinates
    }

    /// Returns a reference to the typed coordinates.
    #[inline]
    #[must_use]
    pub const fn as_coordinates(&self) -> &[Quantity<U, S>; N] {
        &self.coordinates
    }

    /// Returns one coordinate by index.
    #[inline]
    #[must_use]
    pub fn coordinate(&self, index: usize) -> Quantity<U, S> {
        self.coordinates[index]
    }

    /// Translates this point by an Exact vector, checking each sum.
    pub fn try_add_exact(self, rhs: Vector<Sp, U, N, S>) -> Result<Self, ConversionError>
    where
        S: Exact,
    {
        let coordinates =
            crate::components::try_zip_exact(self.coordinates, rhs.components, Quantity::try_add)?;
        Ok(Self::from_coordinates(coordinates))
    }

    /// Translates this point backwards by an Exact vector, checking each difference.
    pub fn try_sub_vector_exact(self, rhs: Vector<Sp, U, N, S>) -> Result<Self, ConversionError>
    where
        S: Exact,
    {
        let coordinates =
            crate::components::try_zip_exact(self.coordinates, rhs.components, Quantity::try_sub)?;
        Ok(Self::from_coordinates(coordinates))
    }

    /// Computes the Exact displacement from another point, checking each difference.
    pub fn try_sub_exact(self, rhs: Self) -> Result<Vector<Sp, U, N, S>, ConversionError>
    where
        S: Exact,
    {
        let components =
            crate::components::try_zip_exact(self.coordinates, rhs.coordinates, Quantity::try_sub)?;
        Ok(Vector::from_components(components))
    }

    /// Converts this point to another unit of the same dimension.
    #[inline]
    #[must_use]
    pub fn to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(self) -> Point<Sp, U2, N, S>
    where
        S: Real,
    {
        Point::from_coordinates(crate::components::to_unit(self.coordinates))
    }

    /// Converts this point to another unit under qtty's exact conversion policy.
    ///
    /// Fails with the [`ConversionError`] of the first coordinate that cannot
    /// be represented exactly in `U2`.
    #[inline]
    pub fn try_to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(
        self,
    ) -> Result<Point<Sp, U2, N, S>, ConversionError>
    where
        S: ScalarUnitConvert,
    {
        crate::components::try_to_unit(self.coordinates).map(Point::from_coordinates)
    }
}

impl<Sp: Space, U: Unit, const N: usize, S: Scalar> PartialEq for Point<Sp, U, N, S> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.coordinates == other.coordinates
    }
}

impl<Sp: Space, U: Unit, S: Scalar> Vector1<Sp, U, S> {
    /// Creates a one-dimensional vector.
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U, S>>>(x: T) -> Self {
        Self::from_components([x.into()])
    }

    /// Returns the x component.
    #[inline]
    #[must_use]
    pub fn x(&self) -> Quantity<U, S> {
        self.components[0]
    }
}

impl<Sp: Space, U: Unit, S: Scalar> Point1<Sp, U, S> {
    /// Creates a one-dimensional point.
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U, S>>>(x: T) -> Self {
        Self::from_coordinates([x.into()])
    }

    /// Returns the x coordinate.
    #[inline]
    #[must_use]
    pub fn x(&self) -> Quantity<U, S> {
        self.coordinates[0]
    }
}

impl<Sp: Space, U: Unit, S: Scalar> Vector2<Sp, U, S> {
    /// Creates a two-dimensional vector from `(x, y)`.
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U, S>>>(x: T, y: T) -> Self {
        Self::from_components([x.into(), y.into()])
    }

    /// Returns the x component.
    #[inline]
    #[must_use]
    pub fn x(&self) -> Quantity<U, S> {
        self.components[0]
    }

    /// Returns the y component.
    #[inline]
    #[must_use]
    pub fn y(&self) -> Quantity<U, S> {
        self.components[1]
    }
}

impl<Sp: Space, U: Unit, S: Scalar> Point2<Sp, U, S> {
    /// Creates a two-dimensional point from `(x, y)`.
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U, S>>>(x: T, y: T) -> Self {
        Self::from_coordinates([x.into(), y.into()])
    }

    /// Returns the x coordinate.
    #[inline]
    #[must_use]
    pub fn x(&self) -> Quantity<U, S> {
        self.coordinates[0]
    }

    /// Returns the y coordinate.
    #[inline]
    #[must_use]
    pub fn y(&self) -> Quantity<U, S> {
        self.coordinates[1]
    }
}

impl<Sp: Space, U: Unit, S: Scalar> Vector3<Sp, U, S> {
    /// Creates a three-dimensional vector from `(x, y, z)`.
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U, S>>>(x: T, y: T, z: T) -> Self {
        Self::from_components([x.into(), y.into(), z.into()])
    }

    /// Returns the x component.
    #[inline]
    #[must_use]
    pub fn x(&self) -> Quantity<U, S> {
        self.components[0]
    }

    /// Returns the y component.
    #[inline]
    #[must_use]
    pub fn y(&self) -> Quantity<U, S> {
        self.components[1]
    }

    /// Returns the z component.
    #[inline]
    #[must_use]
    pub fn z(&self) -> Quantity<U, S> {
        self.components[2]
    }
}

impl<Sp: Space, U: Unit, S: Scalar> Point3<Sp, U, S> {
    /// Creates a three-dimensional point from `(x, y, z)`.
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U, S>>>(x: T, y: T, z: T) -> Self {
        Self::from_coordinates([x.into(), y.into(), z.into()])
    }

    /// Returns the x coordinate.
    #[inline]
    #[must_use]
    pub fn x(&self) -> Quantity<U, S> {
        self.coordinates[0]
    }

    /// Returns the y coordinate.
    #[inline]
    #[must_use]
    pub fn y(&self) -> Quantity<U, S> {
        self.coordinates[1]
    }

    /// Returns the z coordinate.
    #[inline]
    #[must_use]
    pub fn z(&self) -> Quantity<U, S> {
        self.coordinates[2]
    }
}

impl<Sp: Space, U: Unit, const N: usize, S: Scalar> Add for Vector<Sp, U, N, S> {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self::Output {
        Self::from_components(crate::components::add(self.components, rhs.components))
    }
}

forward_ref_binop! {
    impl[Sp: Space, U: Unit, const N: usize, S: Scalar] Add, add for Vector<Sp, U, N, S>, Vector<Sp, U, N, S>
}

impl<Sp: Space, U: Unit, const N: usize, S: Scalar> Sub for Vector<Sp, U, N, S> {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self::Output {
        Self::from_components(crate::components::sub(self.components, rhs.components))
    }
}

forward_ref_binop! {
    impl[Sp: Space, U: Unit, const N: usize, S: Scalar] Sub, sub for Vector<Sp, U, N, S>, Vector<Sp, U, N, S>
}

impl<Sp: Space, U: Unit, const N: usize, S: Scalar + Neg<Output = S>> Neg for Vector<Sp, U, N, S> {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self::Output {
        Self::from_components(crate::components::neg(self.components))
    }
}

forward_ref_unop! {
    impl[Sp: Space, U: Unit, const N: usize, S: Scalar + Neg<Output = S>] Neg, neg for Vector<Sp, U, N, S>
}

impl<Sp: Space, U: Unit, const N: usize, S: Scalar> Sub for Point<Sp, U, N, S> {
    type Output = Vector<Sp, U, N, S>;

    #[inline]
    fn sub(self, rhs: Self) -> Self::Output {
        Vector::from_components(crate::components::sub(self.coordinates, rhs.coordinates))
    }
}

forward_ref_binop! {
    impl[Sp: Space, U: Unit, const N: usize, S: Scalar] Sub, sub for Point<Sp, U, N, S>, Point<Sp, U, N, S>
}

impl<Sp: Space, U: Unit, const N: usize, S: Scalar> Add<Vector<Sp, U, N, S>>
    for Point<Sp, U, N, S>
{
    type Output = Self;

    #[inline]
    fn add(self, rhs: Vector<Sp, U, N, S>) -> Self::Output {
        Self::from_coordinates(crate::components::add(self.coordinates, rhs.components))
    }
}

forward_ref_binop! {
    impl[Sp: Space, U: Unit, const N: usize, S: Scalar] Add, add for Point<Sp, U, N, S>, Vector<Sp, U, N, S>
}

impl<Sp: Space, U: Unit, const N: usize, S: Scalar> Sub<Vector<Sp, U, N, S>>
    for Point<Sp, U, N, S>
{
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Vector<Sp, U, N, S>) -> Self::Output {
        Self::from_coordinates(crate::components::sub(self.coordinates, rhs.components))
    }
}

forward_ref_binop! {
    impl[Sp: Space, U: Unit, const N: usize, S: Scalar] Sub, sub for Point<Sp, U, N, S>, Vector<Sp, U, N, S>
}

#[inline]
fn two_sum<T>(a: T, b: T) -> (T, T)
where
    T: Copy + core::ops::Add<Output = T> + core::ops::Sub<Output = T>,
{
    let s = a + b;
    let bb = s - a;
    let err = (a - (s - bb)) + (b - bb);
    (s, err)
}

#[inline]
fn normalize_pair<T>(hi: T, lo: T) -> (T, T)
where
    T: Copy + core::ops::Add<Output = T> + core::ops::Sub<Output = T>,
{
    let (sum, err) = two_sum(hi, lo);
    let (sum2, err2) = two_sum(sum, err);
    (sum2, err2)
}

/// A compensated quantity stored as `(hi, lo)`.
///
/// The pair is normalized so that `hi` carries the main magnitude and `lo`
/// carries the residual correction. This is useful when large values need to
/// preserve small increments through repeated arithmetic.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct SplitQuantity<U: Unit> {
    hi: Quantity<U>,
    lo: Quantity<U>,
}

impl<U: Unit> SplitQuantity<U> {
    /// Creates a split quantity from already-normalized storage parts.
    ///
    /// This is intended for constants and low-level storage adapters. Prefer
    /// [`SplitQuantity::new`] when the parts are not already normalized.
    #[inline]
    #[must_use]
    pub const fn from_normalized_parts(hi: Quantity<U>, lo: Quantity<U>) -> Self {
        Self { hi, lo }
    }

    /// Creates a normalized split quantity.
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U>>, R: Into<Quantity<U>>>(hi: T, lo: R) -> Self {
        let hi = hi.into();
        let lo = lo.into();
        let (hi, lo) = normalize_pair(hi, lo);
        Self { hi, lo }
    }

    /// Creates a split quantity from a single quantity.
    #[inline]
    #[must_use]
    pub fn from_quantity<T: Into<Quantity<U>>>(value: T) -> Self {
        Self::new(value, Quantity::<U>::new(0.0))
    }

    /// Returns the high component.
    #[inline]
    #[must_use]
    pub fn hi(self) -> Quantity<U> {
        self.hi
    }

    /// Returns the low component.
    #[inline]
    #[must_use]
    pub fn lo(self) -> Quantity<U> {
        self.lo
    }

    /// Returns the stored split pair.
    #[inline]
    #[must_use]
    pub fn pair(self) -> (Quantity<U>, Quantity<U>) {
        (self.hi, self.lo)
    }

    /// Returns `hi + lo`.
    #[inline]
    #[must_use]
    pub fn total(self) -> Quantity<U> {
        self.hi + self.lo
    }

    /// Converts to another unit of the same dimension.
    #[inline]
    #[must_use]
    pub fn to_unit<U2: Unit<Dim = U::Dim, Kind = U::Kind>>(self) -> SplitQuantity<U2> {
        SplitQuantity::new(self.hi.to::<U2>(), self.lo.to::<U2>())
    }

    /// Adds a quantity to the split value and renormalizes the `(hi, lo)` pair.
    ///
    /// The input is accumulated through the low component first so small
    /// adjustments can be preserved instead of being rounded away immediately.
    #[inline]
    #[must_use]
    pub fn add_quantity(self, rhs: Quantity<U>) -> Self {
        Self::new(self.hi, self.lo + rhs)
    }

    /// Subtracts a quantity from the split value and renormalizes the pair.
    #[inline]
    #[must_use]
    pub fn sub_quantity(self, rhs: Quantity<U>) -> Self {
        Self::new(self.hi, self.lo - rhs)
    }

    /// Scales both components by a dimensionless scalar and renormalizes.
    #[inline]
    #[must_use]
    pub fn scale(self, factor: f64) -> Self {
        Self::new(scaled(self.hi, factor), scaled(self.lo, factor))
    }

    /// Returns `self - rhs` collapsed to a single quantity.
    ///
    /// This is appropriate when the result is expected to be a displacement or
    /// difference, not another compensated coordinate.
    #[inline]
    #[must_use]
    pub fn difference(self, rhs: Self) -> Quantity<U> {
        (self.hi - rhs.hi) + (self.lo - rhs.lo)
    }
}

impl<U: Unit> Add<Quantity<U>> for SplitQuantity<U> {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Quantity<U>) -> Self::Output {
        self.add_quantity(rhs)
    }
}

forward_ref_binop! { impl[U: Unit] Add, add for SplitQuantity<U>, Quantity<U> }

impl<U: Unit> Sub<Quantity<U>> for SplitQuantity<U> {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Quantity<U>) -> Self::Output {
        self.sub_quantity(rhs)
    }
}

forward_ref_binop! { impl[U: Unit] Sub, sub for SplitQuantity<U>, Quantity<U> }

impl<U: Unit> Sub for SplitQuantity<U> {
    type Output = Quantity<U>;

    #[inline]
    fn sub(self, rhs: Self) -> Self::Output {
        self.difference(rhs)
    }
}

forward_ref_binop! { impl[U: Unit] Sub, sub for SplitQuantity<U>, SplitQuantity<U> }

/// A compensated one-dimensional point.
///
/// This is the affine-point analogue of [`SplitQuantity`]: it represents a
/// location on a one-dimensional axis while preserving high/low precision.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct SplitPoint1<Sp: Space, U: Unit> {
    coordinate: SplitQuantity<U>,
    _space: PhantomData<Sp>,
}

/// A compensated one-dimensional free vector.
///
/// This is useful when a one-dimensional displacement needs the same
/// compensated storage strategy as [`SplitPoint1`] or [`SplitQuantity`].
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct SplitVector1<Sp: Space, U: Unit> {
    component: SplitQuantity<U>,
    _space: PhantomData<Sp>,
}

impl<Sp: Space, U: Unit> SplitPoint1<Sp, U> {
    /// Creates a compensated point from raw high/low parts.
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U>>, R: Into<Quantity<U>>>(hi: T, lo: R) -> Self {
        Self::from_split(SplitQuantity::new(hi, lo))
    }

    /// Wraps an existing compensated quantity as a point.
    #[inline]
    #[must_use]
    pub const fn from_split(coordinate: SplitQuantity<U>) -> Self {
        Self {
            coordinate,
            _space: PhantomData,
        }
    }

    /// Returns the compensated coordinate storage.
    #[inline]
    #[must_use]
    pub fn coordinate(self) -> SplitQuantity<U> {
        self.coordinate
    }

    /// Returns the collapsed value `hi + lo`.
    #[inline]
    #[must_use]
    pub fn total(self) -> Quantity<U> {
        self.coordinate.total()
    }

    /// Returns the stored `(hi, lo)` pair.
    #[inline]
    #[must_use]
    pub fn pair(self) -> (Quantity<U>, Quantity<U>) {
        self.coordinate.pair()
    }
}

impl<Sp: Space, U: Unit> SplitVector1<Sp, U> {
    /// Creates a compensated vector from raw high/low parts.
    #[inline]
    #[must_use]
    pub fn new<T: Into<Quantity<U>>, R: Into<Quantity<U>>>(hi: T, lo: R) -> Self {
        Self::from_split(SplitQuantity::new(hi, lo))
    }

    /// Wraps an existing compensated quantity as a vector.
    #[inline]
    #[must_use]
    pub const fn from_split(component: SplitQuantity<U>) -> Self {
        Self {
            component,
            _space: PhantomData,
        }
    }

    /// Returns the compensated component storage.
    #[inline]
    #[must_use]
    pub fn component(self) -> SplitQuantity<U> {
        self.component
    }
}

impl<Sp: Space, U: Unit> Sub for SplitPoint1<Sp, U> {
    type Output = Quantity<U>;

    #[inline]
    fn sub(self, rhs: Self) -> Self::Output {
        self.coordinate - rhs.coordinate
    }
}

forward_ref_binop! { impl[Sp: Space, U: Unit] Sub, sub for SplitPoint1<Sp, U>, SplitPoint1<Sp, U> }

impl<Sp: Space, U: Unit> Add<Quantity<U>> for SplitPoint1<Sp, U> {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Quantity<U>) -> Self::Output {
        Self::from_split(self.coordinate + rhs)
    }
}

forward_ref_binop! { impl[Sp: Space, U: Unit] Add, add for SplitPoint1<Sp, U>, Quantity<U> }

impl<Sp: Space, U: Unit> Sub<Quantity<U>> for SplitPoint1<Sp, U> {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Quantity<U>) -> Self::Output {
        Self::from_split(self.coordinate - rhs)
    }
}

forward_ref_binop! { impl[Sp: Space, U: Unit] Sub, sub for SplitPoint1<Sp, U>, Quantity<U> }

/// One-dimensional affine map between axes with the same unit.
///
/// This encodes `target = target_origin + scale * (source - source_origin)`.
/// It is useful for axis changes such as epoch shifts, offset encodings, or
/// other linear reparameterizations on a shared unit system.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AffineMap1<From: Space, To: Space, U: Unit> {
    source_origin: Quantity<U>,
    target_origin: Quantity<U>,
    scale: f64,
    _spaces: PhantomData<(From, To)>,
}

impl<From: Space, To: Space, U: Unit> AffineMap1<From, To, U> {
    /// Creates `target = target_origin + scale * (source - source_origin)`.
    #[inline]
    #[must_use]
    pub const fn new(source_origin: Quantity<U>, target_origin: Quantity<U>, scale: f64) -> Self {
        Self {
            source_origin,
            target_origin,
            scale,
            _spaces: PhantomData,
        }
    }

    #[inline]
    #[must_use]
    pub fn source_origin(self) -> Quantity<U> {
        self.source_origin
    }

    #[inline]
    #[must_use]
    pub fn target_origin(self) -> Quantity<U> {
        self.target_origin
    }

    #[inline]
    #[must_use]
    pub fn scale_factor(self) -> f64 {
        self.scale
    }

    /// Applies this map to an ordinary 1D point.
    ///
    /// Any source offset from `source_origin` is scaled, then re-anchored at
    /// `target_origin`.
    #[inline]
    #[must_use]
    pub fn apply_point(self, source: Point1<From, U>) -> Point1<To, U> {
        let delta = source.x() - self.source_origin;
        Point1::new(self.target_origin + scaled(delta, self.scale))
    }

    /// Applies this map to a compensated 1D point.
    ///
    /// The high part is shifted and scaled relative to the source/target
    /// origins; the low part is scaled separately so the compensated remainder
    /// stays meaningful after the mapping.
    #[inline]
    #[must_use]
    pub fn apply_split_point(self, source: SplitPoint1<From, U>) -> SplitPoint1<To, U> {
        let (hi, lo) = source.pair();
        let shifted_hi = hi - self.source_origin;
        let mapped_hi = self.target_origin + scaled(shifted_hi, self.scale);
        let mapped_lo = scaled(lo, self.scale);
        SplitPoint1::from_split(SplitQuantity::new(mapped_hi, mapped_lo))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use qtty::unit::{Kilometer, Meter, Second};
    use qtty::Quantity;

    #[derive(Debug, Copy, Clone)]
    struct Axis;
    impl Space for Axis {}

    #[derive(Debug, Copy, Clone)]
    struct OtherAxis;
    impl Space for OtherAxis {}

    #[test]
    fn point_vector_affine_rules() {
        let a = Point2::<Axis, Meter>::new(1.0, 2.0);
        let b = Point2::<Axis, Meter>::new(4.0, 6.0);
        let d = b - a;
        assert_eq!(d.x(), Quantity::<Meter>::new(3.0));
        assert_eq!(d.y(), Quantity::<Meter>::new(4.0));
        let c = a + d;
        assert_eq!(c.x(), Quantity::<Meter>::new(4.0));
        assert_eq!(c.y(), Quantity::<Meter>::new(6.0));
    }

    #[test]
    fn unit_conversion_preserves_space_and_dimension() {
        let p = Point1::<Axis, Kilometer>::new(1.5);
        let meters = p.to_unit::<Meter>();
        assert_eq!(meters.x(), Quantity::<Meter>::new(1500.0));
    }

    #[test]
    fn split_quantity_keeps_compensated_pair_size() {
        assert_eq!(core::mem::size_of::<SplitQuantity<Second>>(), 16);
        assert_eq!(core::mem::size_of::<SplitPoint1<Axis, Second>>(), 16);

        let value = SplitQuantity::<Second>::new(1.0e9, Quantity::<Second>::new(0.25));
        let shifted = value + Quantity::<Second>::new(0.5);
        assert!(
            (shifted.total() - Quantity::<Second>::new(1.0e9 + 0.75)).abs()
                < Quantity::<Second>::new(1e-6)
        );
    }

    #[test]
    fn affine_map1_maps_points_between_axes() {
        let map = AffineMap1::<Axis, OtherAxis, Second>::new(
            Quantity::<Second>::new(10.0),
            Quantity::<Second>::new(100.0),
            2.0,
        );
        let source = Point1::<Axis, Second>::new(12.0);
        let target = map.apply_point(source);
        assert_eq!(target.x(), Quantity::<Second>::new(104.0));

        let split = SplitPoint1::<Axis, Second>::new(12.0, Quantity::<Second>::new(0.25));
        let split_target = map.apply_split_point(split);
        assert!(
            (split_target.total() - Quantity::<Second>::new(104.5)).abs()
                < Quantity::<Second>::new(1e-12)
        );
    }
}
