//! # Typed inter-reference-system transforms
//!
//! This module wraps the pure affine operators in [`crate::ops`] with
//! compile-time source and destination reference-system tags:
//!
//! ```text
//! Transform<FromCenter, FromFrame, ToCenter, ToFrame, Op>
//! ```
//!
//! where `Op` is typically [`Rotation3`], [`Translation3`], or [`Isometry3`].
//!
//! ## Why this exists
//!
//! Bare operators intentionally preserve `Position` center/frame tags; callers
//! re-tag after the fact. That is correct for low-level math, but it cannot
//! enforce that an `A → B` transform is only applied to an `A` source, nor that
//! `A → B` composes only with `B → C`.
//!
//! [`Transform`] encodes those relationships in the type system so that:
//!
//! - application requires a matching source center/frame;
//! - the result is tagged with the destination center/frame;
//! - compatible transforms compose (`A → B` then `B → C` ⇒ `A → C`);
//! - incompatible compositions fail to compile.
//!
//! The module is domain-agnostic. Downstream crates decide *which* rotation or
//! translation is required (epochs, models, ephemerides, …); `affn` only
//! represents and safely composes *how* two reference systems relate.
//!
//! ## Valid operator shapes
//!
//! | Operator | Meaning | Transform shape |
//! |----------|---------|-----------------|
//! | [`Rotation3`] | Frame-only (same center) | `Transform<C, F1, C, F2, Rotation3>` |
//! | [`Translation3`] | Center-only (same frame) | `Transform<C1, F, C2, F, Translation3<U>>` |
//! | [`Isometry3`] | Center and frame | `Transform<C1, F1, C2, F2, Isometry3<U>>` |
//!
//! Only these shapes can be constructed via [`Transform::new`]. Invalid
//! combinations (for example `Rotation3` with different source and destination
//! centers) are rejected at compile time.
//!
//! Center-changing transforms require [`AffineCenter`] on both endpoints
//! (centers marked `#[center(affine = false)]` cannot be used).
//!
//! ## Parameterized centers
//!
//! [`ReferenceCenter::Params`] may be non-trivial. Producing a
//! `Position<ToCenter, …>` requires knowing `ToCenter::Params`.
//!
//! Stateless center changes use [`CenterTransform`] or [`RigidTransform`].
//! A [`BoundRigidTransform`] binds runtime center parameters to both ends
//! and checks them when applying or composing the map. A [`FrameTransform`]
//! preserves the point's center parameters. Free vectors and directions can
//! use [`BasisChange`] directly without an origin.
//!
//! ## Example
//!
//! ```rust
//! use affn::cartesian::Position;
//! use affn::ops::{Rotation3, Translation3};
//! use affn::prelude::*;
//! use affn::transform::Transform;
//! use qtty::angular::Radians;
//! use qtty::unit::Meter;
//! use core::f64::consts::FRAC_PI_2;
//!
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct FrameA;
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct FrameB;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct CenterA;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct CenterB;
//!
//! // Frame-only: CenterA stays CenterA; FrameA → FrameB.
//! let frame_tf = Transform::<CenterA, FrameA, CenterA, FrameB, Rotation3>::new(
//!     Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap(),
//! );
//!
//! // Center-only: FrameA stays FrameA; CenterA → CenterB.
//! let center_tf =
//!     Transform::<CenterA, FrameA, CenterB, FrameA, Translation3<Meter>>::new(
//!         Translation3::new(1.0, 0.0, 0.0).unwrap(),
//!     );
//!
//! let pos = Position::<CenterA, FrameA, Meter>::new(1.0, 0.0, 0.0);
//! let after_frame: Position<CenterA, FrameB, Meter> = frame_tf.apply(pos).unwrap();
//! assert!((after_frame.x().value()).abs() < 1e-12);
//! assert!((after_frame.y().value() - 1.0).abs() < 1e-12);
//!
//! let after_center: Position<CenterB, FrameA, Meter> = center_tf.apply(pos).unwrap();
//! assert!((after_center.x().value() - 2.0).abs() < 1e-12);
//! ```
//!
//! Invalid source tags fail to compile:
//!
//! ```compile_fail
//! use affn::cartesian::Position;
//! use affn::ops::Rotation3;
//! use affn::prelude::*;
//! use affn::transform::Transform;
//! use qtty::unit::Meter;
//!
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct FrameA;
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct FrameB;
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct FrameC;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct Origin;
//!
//! let tf = Transform::<Origin, FrameA, Origin, FrameB, Rotation3>::new(
//!     Rotation3::IDENTITY,
//! );
//! let wrong = Position::<Origin, FrameC, Meter>::new(1.0, 0.0, 0.0);
//! // FrameC is not FrameA — this must not compile:
//! let _ = tf.apply(wrong);
//! ```
//!
//! `Rotation3` cannot be constructed with different source and destination centers:
//!
//! ```compile_fail
//! use affn::ops::Rotation3;
//! use affn::prelude::*;
//! use affn::transform::Transform;
//!
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct F1;
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct F2;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct A;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct B;
//!
//! let _ = Transform::<A, F1, B, F2, Rotation3>::new(Rotation3::IDENTITY);
//! ```
//!
//! `Translation3` cannot be constructed with different frames:
//!
//! ```compile_fail
//! use affn::ops::Translation3;
//! use affn::prelude::*;
//! use affn::transform::Transform;
//! use qtty::unit::Meter;
//!
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct F1;
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct F2;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct A;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct B;
//!
//! let _ = Transform::<A, F1, B, F2, Translation3<Meter>>::new(Translation3::new(
//!     0.0, 0.0, 0.0,
//! ).unwrap());
//! ```
//!
//! Non-[`AffineCenter`] types cannot be used in center-changing transforms:
//!
//! ```compile_fail
//! use affn::ops::Translation3;
//! use affn::prelude::*;
//! use affn::transform::Transform;
//! use qtty::unit::Meter;
//!
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct F;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct A;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! #[center(affine = false)]
//! struct NonAffine;
//!
//! let _ = Transform::<A, F, NonAffine, F, Translation3<Meter>>::new(Translation3::new(
//!     0.0, 0.0, 0.0,
//! ).unwrap());
//! ```
//!
//! Incompatible composition fails to compile:
//!
//! ```compile_fail
//! use affn::ops::Rotation3;
//! use affn::prelude::*;
//! use affn::transform::Transform;
//!
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct FA;
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct FB;
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct FC;
//! #[derive(Debug, Copy, Clone, ReferenceFrame)]
//! struct FD;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct A;
//! #[derive(Debug, Copy, Clone, ReferenceCenter)]
//! struct C;
//!
//! let ab = Transform::<A, FA, A, FB, Rotation3>::new(Rotation3::IDENTITY);
//! let cd = Transform::<C, FC, C, FD, Rotation3>::new(Rotation3::IDENTITY);
//! // A/FB does not match C/FC — this must not compile:
//! let _ = ab.then(cd);
//! ```

mod compose;

pub use compose::ComposeAfter;

use crate::cartesian::{CenterParamsMismatchError, Direction, Position, Vector};
use crate::centers::{AffineCenter, ReferenceCenter};
use crate::frames::ReferenceFrame;
use crate::ops::{Isometry3, Rotation3, Translation3};
use core::marker::PhantomData;
use core::ops::Mul;
use qtty::length::LengthUnit;
use qtty::{Real, Transcendental, Unit};

/// Phantom carrier for the four reference-system tags on [`Transform`].
///
/// Uses `fn() -> …` so the markers do not affect `Send`/`Sync` of the transform.
type SystemMarker<FromCenter, FromFrame, ToCenter, ToFrame> =
    PhantomData<fn() -> (FromCenter, FromFrame, ToCenter, ToFrame)>;

/// A typed transform between two reference systems.
///
/// The type parameters encode the source and destination systems; `Op` is the
/// underlying affine operator ([`Rotation3`], [`Translation3`], or
/// [`Isometry3`]).
///
/// Source/destination tags are zero-cost phantom data. See the [module-level
/// documentation](self) for application rules, composition, and the
/// runtime center bindings.
#[derive(Debug, Clone, Copy)]
pub struct Transform<FromCenter, FromFrame, ToCenter, ToFrame, Op> {
    op: Op,
    _marker: SystemMarker<FromCenter, FromFrame, ToCenter, ToFrame>,
}

impl<FromCenter, FromFrame, ToCenter, ToFrame, Op> PartialEq
    for Transform<FromCenter, FromFrame, ToCenter, ToFrame, Op>
where
    Op: PartialEq,
{
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.op == other.op
    }
}

/// Frame-only transform: same center, `FromFrame → ToFrame`, operator [`Rotation3`].
pub type FrameTransform<C, FromFrame, ToFrame, S = f64> =
    Transform<C, FromFrame, C, ToFrame, Rotation3<S>>;

/// A passive change of basis for free vectors and directions.
///
/// This carries frame tags and the coordinate matrix without storing an origin.
/// A moving-frame coordinate derivative also needs the time derivative of the
/// matrix and any origin motion.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BasisChange<From: ReferenceFrame, To: ReferenceFrame, S: Real = f64> {
    rotation: Rotation3<S>,
    frames: PhantomData<fn(From) -> To>,
}

impl<From: ReferenceFrame, To: ReferenceFrame, S: Real> BasisChange<From, To, S> {
    /// Binds a right-handed coordinate map to its source and destination bases.
    ///
    /// The columns are the source basis axes expressed in the destination
    /// basis. Supply bases of the same handedness.
    pub const fn new(rotation: Rotation3<S>) -> Self {
        Self {
            rotation,
            frames: PhantomData,
        }
    }

    /// Returns the coordinate matrix, whose columns are the source axes
    /// expressed in the destination basis. Conversion to another representation
    /// preserves these coefficients' mapping direction. Retain the frame tags
    /// by applying the [`BasisChange`] itself to typed vectors.
    #[must_use]
    pub const fn rotation(&self) -> Rotation3<S> {
        self.rotation
    }

    /// Changes the basis of a free vector, preserving its physical unit.
    /// Moving-frame coordinate derivatives require additional kinematic terms.
    ///
    /// ```compile_fail
    /// use affn::{cartesian::Vector, transform::BasisChange, DeriveReferenceFrame, Rotation3};
    /// use affn::qtty::length::Meter;
    /// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    /// struct Body;
    /// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    /// struct Inertial;
    /// let map = BasisChange::<Body, Inertial>::new(Rotation3::IDENTITY);
    /// let vector = Vector::<Inertial, Meter>::new(1.0, 0.0, 0.0);
    /// let _ = map.apply_vector(vector);
    /// ```
    pub fn apply_vector<U: Unit>(
        self,
        vector: Vector<From, U, S>,
    ) -> Result<Vector<To, U, S>, crate::NumericalError> {
        Ok(Vector::from_array(
            self.rotation.try_apply_components(*vector.as_array())?,
        ))
    }

    /// Changes the basis of a unit direction.
    #[must_use]
    pub fn apply_direction(self, direction: Direction<From, S>) -> Direction<To, S> {
        (self.rotation * direction).relabel_frame_unchecked()
    }

    /// Exchanges the source and destination bases.
    #[must_use]
    pub fn inverse(self) -> BasisChange<To, From, S> {
        BasisChange::new(self.rotation.inverse())
    }

    /// Applies this change of basis before the next change of basis.
    ///
    /// ```compile_fail
    /// use affn::{transform::BasisChange, DeriveReferenceFrame, Rotation3};
    /// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    /// struct Inertial;
    /// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    /// struct Local;
    /// let map = BasisChange::<Inertial, Local>::new(Rotation3::IDENTITY);
    /// let _ = map.then(map);
    /// ```
    #[must_use]
    pub fn then<Next: ReferenceFrame>(
        self,
        next: BasisChange<To, Next, S>,
    ) -> BasisChange<From, Next, S> {
        BasisChange::new(next.rotation * self.rotation)
    }
}

impl<From: ReferenceFrame, To: ReferenceFrame, S: Transcendental> BasisChange<From, To, S> {
    /// Shortest-path geodesic interpolation of two compatible basis changes.
    ///
    /// Delegates to [`UnitQuaternion::slerp`](crate::UnitQuaternion::slerp) on
    /// the underlying coordinate matrices and rebuilds a
    /// [`BasisChange<From, To>`] with the same source and destination frames.
    /// Incompatible frame tags cannot be interpolated: the endpoint must share
    /// both `From` and `To`.
    ///
    /// This interpolates the passive coordinate map. It is not an active body
    /// rotation, and it inherits the quaternion kernel's parameter, path and
    /// kinematic limitations.
    ///
    /// ```compile_fail
    /// use affn::{transform::BasisChange, DeriveReferenceFrame, Rotation3};
    /// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    /// struct Body;
    /// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    /// struct Inertial;
    /// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    /// struct Camera;
    /// let start = BasisChange::<Body, Inertial>::new(Rotation3::IDENTITY);
    /// let end = BasisChange::<Camera, Inertial>::new(Rotation3::IDENTITY);
    /// let _ = start.slerp(&end, 0.5);
    /// ```
    pub fn slerp(&self, end: &Self, t: S) -> Result<Self, crate::NumericalError> {
        let start = self.rotation.to_quaternion()?;
        let finish = end.rotation.to_quaternion()?;
        Ok(Self::new(start.slerp(&finish, t)?.to_rotation()))
    }
}

impl<From: ReferenceFrame, To: ReferenceFrame> BasisChange<From, To, f64> {
    /// Applies `R M Rᵀ` to a matrix expressed in the source basis.
    ///
    /// Frame-matrix congruence currently uses the `f64` matrix kernel; generic
    /// real-scalar congruence is deferred with the matrix module.
    #[inline]
    #[must_use]
    pub fn apply_matrix(
        &self,
        matrix: &crate::matrix3::FrameMatrix3<From>,
    ) -> crate::matrix3::FrameMatrix3<To> {
        matrix.congruence_in(self.rotation.as_matrix())
    }

    /// Applies covariance congruence and preserves symmetry.
    ///
    /// ```compile_fail
    /// use affn::{matrix3::SymmetricFrameMatrix3, transform::BasisChange, DeriveReferenceFrame, Rotation3};
    /// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    /// struct Source;
    /// #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    /// struct Destination;
    /// let basis = BasisChange::<Source, Destination>::new(Rotation3::IDENTITY);
    /// let covariance = SymmetricFrameMatrix3::<Destination>::from_diagonal([1.0; 3]);
    /// let _ = basis.apply_covariance(&covariance);
    /// ```
    #[inline]
    #[must_use]
    pub fn apply_covariance(
        &self,
        covariance: &crate::matrix3::SymmetricFrameMatrix3<From>,
    ) -> crate::matrix3::SymmetricFrameMatrix3<To> {
        covariance.congruence_in(self.rotation.as_matrix())
    }
}

/// Center-only transform: same frame, `FromCenter → ToCenter`, operator [`Translation3`].
pub type CenterTransform<FromCenter, ToCenter, F, U, S = f64> =
    Transform<FromCenter, F, ToCenter, F, Translation3<U, S>>;

/// Rigid (center + frame) transform with operator [`Isometry3`].
pub type RigidTransform<FromCenter, FromFrame, ToCenter, ToFrame, U, S = f64> =
    Transform<FromCenter, FromFrame, ToCenter, ToFrame, Isometry3<U, S>>;

/// Failure when evaluating or composing a reference transform with bound centers.
#[derive(Debug)]
pub enum TransformError {
    /// The point or intermediate transform uses a different center identity.
    CenterMismatch(CenterParamsMismatchError),
    /// The numeric input or result lies outside the supported domain.
    Numerical(crate::NumericalError),
}

impl core::fmt::Display for TransformError {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::CenterMismatch(error) => error.fmt(formatter),
            Self::Numerical(error) => error.fmt(formatter),
        }
    }
}

impl core::error::Error for TransformError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::CenterMismatch(error) => Some(error),
            Self::Numerical(error) => Some(error),
        }
    }
}

impl From<crate::NumericalError> for TransformError {
    fn from(error: crate::NumericalError) -> Self {
        Self::Numerical(error)
    }
}

/// A rigid reference map bound to specific runtime center identities.
#[derive(Debug, Clone)]
pub struct BoundRigidTransform<C1, F1, C2, F2, U, S: Real = f64>
where
    C1: AffineCenter,
    C2: AffineCenter,
    F1: ReferenceFrame,
    F2: ReferenceFrame,
    U: LengthUnit,
{
    source: C1::Params,
    destination: C2::Params,
    map: RigidTransform<C1, F1, C2, F2, U, S>,
}

impl<C1, F1, C2, F2, U, S: Real> BoundRigidTransform<C1, F1, C2, F2, U, S>
where
    C1: AffineCenter,
    C2: AffineCenter,
    F1: ReferenceFrame,
    F2: ReferenceFrame,
    U: LengthUnit,
{
    /// Binds a rigid coordinate map to explicit source and destination identities.
    /// The additive translation is expressed in the destination basis.
    /// Use an identity rotation for a pure change of origin.
    pub const fn new(source: C1::Params, destination: C2::Params, op: Isometry3<U, S>) -> Self {
        Self {
            source,
            destination,
            map: Transform::from_op_unchecked(op),
        }
    }

    /// Maps a point whose center parameters equal the bound source identity.
    pub fn apply(
        &self,
        pos: Position<C1, F1, U, S>,
    ) -> Result<Position<C2, F2, U, S>, TransformError> {
        if pos.center_params() != &self.source {
            return Err(TransformError::CenterMismatch(CenterParamsMismatchError {
                operation: "BoundRigidTransform::apply",
            }));
        }
        Ok(Position::from_array(
            self.destination.clone(),
            (self.map.op * *pos.as_array())?,
        ))
    }

    /// Composes two maps whose intermediate center identities agree.
    pub fn then<C3: AffineCenter, F3: ReferenceFrame>(
        self,
        next: BoundRigidTransform<C2, F2, C3, F3, U, S>,
    ) -> Result<BoundRigidTransform<C1, F1, C3, F3, U, S>, TransformError> {
        if self.destination != next.source {
            return Err(TransformError::CenterMismatch(CenterParamsMismatchError {
                operation: "BoundRigidTransform::then",
            }));
        }
        Ok(BoundRigidTransform::new(
            self.source,
            next.destination,
            (next.map.op * self.map.op)?,
        ))
    }

    /// Reverses the map and exchanges the bound center identities.
    pub fn inverse(
        self,
    ) -> Result<BoundRigidTransform<C2, F2, C1, F1, U, S>, crate::NumericalError> {
        Ok(BoundRigidTransform::new(
            self.destination,
            self.source,
            self.map.op.inverse()?,
        ))
    }

    /// Extracts the basis change for free vectors and directions.
    #[must_use]
    pub const fn basis_change(&self) -> BasisChange<F1, F2, S> {
        BasisChange::new(self.map.op.rotation())
    }
}

impl<FromCenter, FromFrame, ToCenter, ToFrame, Op>
    Transform<FromCenter, FromFrame, ToCenter, ToFrame, Op>
{
    /// Internal constructor for composition and other in-crate paths where the
    /// shape invariant is already established by the input transforms.
    #[inline]
    const fn from_op_unchecked(op: Op) -> Self {
        Self {
            op,
            _marker: PhantomData,
        }
    }

    /// Returns a reference to the underlying affine operator.
    #[inline]
    #[must_use]
    pub const fn op(&self) -> &Op {
        &self.op
    }

    /// Consumes the transform and returns the underlying affine operator.
    #[inline]
    #[must_use]
    pub fn into_op(self) -> Op {
        self.op
    }

    /// Composes `self` with `next`, applying `self` first, then `next`.
    ///
    /// Type-level requirement: `next`'s source system must equal `self`'s
    /// destination system. The resulting transform is `From → next.To` with an
    /// operator produced by composing the two `Op` values.
    ///
    /// Mathematically this follows the existing operator convention
    /// `result = next * previous` (apply previous, then next). Mixed
    /// rotation/translation pairs promote to [`Isometry3`].
    #[inline]
    pub fn then<NextCenter, NextFrame, NextOp>(
        self,
        next: Transform<ToCenter, ToFrame, NextCenter, NextFrame, NextOp>,
    ) -> Result<
        Transform<FromCenter, FromFrame, NextCenter, NextFrame, NextOp::Output>,
        crate::NumericalError,
    >
    where
        NextOp: ComposeAfter<Op>,
    {
        Ok(Transform::from_op_unchecked(next.op.after(self.op)?))
    }
}

// =============================================================================
// Public constructors (valid shapes only)
// =============================================================================

impl<C, F1, F2, S: Real> Transform<C, F1, C, F2, Rotation3<S>>
where
    C: ReferenceCenter,
    F1: ReferenceFrame,
    F2: ReferenceFrame,
{
    /// Passive column-coordinate map from basis `F1` to basis `F2`, at center `C`.
    ///
    /// The caller supplies the matrix whose columns are the source basis axes
    /// expressed in the destination basis. Both bases must have the same
    /// handedness. A rotation representing the opposite map must be inverted.
    ///
    /// Call as `Transform::<C, F1, C, F2, Rotation3>::new(op)` (or bind to a
    /// [`FrameTransform`] alias) so the compiler selects this constructor.
    #[inline]
    #[must_use]
    pub const fn new(op: Rotation3<S>) -> Self {
        Self::from_op_unchecked(op)
    }
}

impl<C1, C2, F, U, S: Real> Transform<C1, F, C2, F, Translation3<U, S>>
where
    C1: AffineCenter<Params = ()>,
    C2: AffineCenter<Params = ()>,
    F: ReferenceFrame,
    U: LengthUnit,
{
    /// Center-only transform: same frame `F`, translation `C1 → C2`.
    ///
    /// Requires [`AffineCenter`] on both centers. Use
    /// `Transform::<C1, F, C2, F, Translation3<U>>::new(op)`.
    #[inline]
    #[must_use]
    pub const fn new(op: Translation3<U, S>) -> Self {
        Self::from_op_unchecked(op)
    }
}

impl<C1, F1, C2, F2, U, S: Real> Transform<C1, F1, C2, F2, Isometry3<U, S>>
where
    C1: AffineCenter<Params = ()>,
    C2: AffineCenter<Params = ()>,
    F1: ReferenceFrame,
    F2: ReferenceFrame,
    U: LengthUnit,
{
    /// Rigid transform: rotation and translation `C1/F1 → C2/F2`.
    ///
    /// Requires [`AffineCenter`] on both centers. Use
    /// `Transform::<C1, F1, C2, F2, Isometry3<U>>::new(op)`.
    #[inline]
    #[must_use]
    pub const fn new(op: Isometry3<U, S>) -> Self {
        Self::from_op_unchecked(op)
    }
}

// =============================================================================
// Application: Rotation3 (frame-only; preserves center params)
// =============================================================================

impl<C, F1, F2, S: Real> Transform<C, F1, C, F2, Rotation3<S>>
where
    C: ReferenceCenter,
    F1: ReferenceFrame,
    F2: ReferenceFrame,
{
    /// Applies this frame transform to a position in the source system.
    ///
    /// Center parameters are preserved. The result is tagged with `F2`.
    #[inline]
    pub fn apply<U: LengthUnit>(
        self,
        pos: Position<C, F1, U, S>,
    ) -> Result<Position<C, F2, U, S>, crate::NumericalError>
    where
        C::Params: Clone,
    {
        let coordinates = self
            .basis_change()
            .rotation
            .try_apply_components(*pos.as_array())?;
        Ok(Position::from_array(
            pos.center_params().clone(),
            coordinates,
        ))
    }

    /// Extracts the typed linear map of this transform.
    #[must_use]
    pub const fn basis_change(&self) -> BasisChange<F1, F2, S> {
        BasisChange::new(self.op)
    }

    /// Changes the basis of a free vector.
    pub fn apply_vector<U: Unit>(
        self,
        vector: Vector<F1, U, S>,
    ) -> Result<Vector<F2, U, S>, crate::NumericalError> {
        self.basis_change().apply_vector(vector)
    }

    /// Changes the basis of a direction.
    #[must_use]
    pub fn apply_direction(self, direction: Direction<F1, S>) -> Direction<F2, S> {
        self.basis_change().apply_direction(direction)
    }

    /// Returns the inverse frame transform (`F2 → F1`, same center).
    #[inline]
    #[must_use]
    pub fn inverse(self) -> Transform<C, F2, C, F1, Rotation3<S>> {
        Transform::<C, F2, C, F1, Rotation3<S>>::from_op_unchecked(self.op.inverse())
    }
}

impl<C, F1, F2, U, S: Real> Mul<Position<C, F1, U, S>> for Transform<C, F1, C, F2, Rotation3<S>>
where
    C: ReferenceCenter,
    C::Params: Clone,
    F1: ReferenceFrame,
    F2: ReferenceFrame,
    U: LengthUnit,
{
    type Output = Result<Position<C, F2, U, S>, crate::NumericalError>;

    #[inline]
    fn mul(self, rhs: Position<C, F1, U, S>) -> Self::Output {
        self.apply(rhs)
    }
}

// =============================================================================
// Application: Translation3 (center-only; Params = () only)
// =============================================================================

impl<C1, C2, F, U, S: Real> Transform<C1, F, C2, F, Translation3<U, S>>
where
    C1: AffineCenter<Params = ()>,
    C2: AffineCenter<Params = ()>,
    F: ReferenceFrame,
    U: LengthUnit,
{
    /// Applies this center transform to a position in the source system.
    ///
    /// Restricted to centers with `Params = ()` so destination parameters are
    /// never manufactured or discarded. See the [module docs](self).
    #[inline]
    pub fn apply(
        self,
        pos: Position<C1, F, U, S>,
    ) -> Result<Position<C2, F, U, S>, crate::NumericalError> {
        Ok(Position::from_array((), (self.op * *pos.as_array())?))
    }

    /// Returns the inverse center transform (`C2 → C1`, same frame).
    #[inline]
    #[must_use]
    pub fn inverse(self) -> Transform<C2, F, C1, F, Translation3<U, S>> {
        Transform::<C2, F, C1, F, Translation3<U, S>>::from_op_unchecked(self.op.inverse())
    }
}

impl<C1, C2, F, U, S: Real> Mul<Position<C1, F, U, S>>
    for Transform<C1, F, C2, F, Translation3<U, S>>
where
    C1: AffineCenter<Params = ()>,
    C2: AffineCenter<Params = ()>,
    F: ReferenceFrame,
    U: LengthUnit,
{
    type Output = Result<Position<C2, F, U, S>, crate::NumericalError>;

    #[inline]
    fn mul(self, rhs: Position<C1, F, U, S>) -> Self::Output {
        self.apply(rhs)
    }
}

// =============================================================================
// Application: Isometry3 (center + frame; Params = () only)
// =============================================================================

impl<C1, F1, C2, F2, U, S: Real> Transform<C1, F1, C2, F2, Isometry3<U, S>>
where
    C1: AffineCenter<Params = ()>,
    C2: AffineCenter<Params = ()>,
    F1: ReferenceFrame,
    F2: ReferenceFrame,
    U: LengthUnit,
{
    /// Applies this rigid transform to a position in the source system.
    ///
    /// Restricted to centers with `Params = ()`. See the [module docs](self).
    #[inline]
    pub fn apply(
        self,
        pos: Position<C1, F1, U, S>,
    ) -> Result<Position<C2, F2, U, S>, crate::NumericalError> {
        Ok(Position::from_array((), (self.op * *pos.as_array())?))
    }

    /// Extracts the basis change independently of the origin shift.
    #[must_use]
    pub const fn basis_change(&self) -> BasisChange<F1, F2, S> {
        BasisChange::new(self.op.rotation())
    }

    /// Changes the basis of a free vector. The origin shift has no effect.
    pub fn apply_vector<V: Unit>(
        self,
        vector: Vector<F1, V, S>,
    ) -> Result<Vector<F2, V, S>, crate::NumericalError> {
        self.basis_change().apply_vector(vector)
    }

    /// Changes the basis of a unit direction. The origin shift has no effect.
    #[must_use]
    pub fn apply_direction(self, direction: Direction<F1, S>) -> Direction<F2, S> {
        self.basis_change().apply_direction(direction)
    }

    /// Returns the inverse rigid transform.
    #[inline]
    pub fn inverse(self) -> Result<RigidTransform<C2, F2, C1, F1, U, S>, crate::NumericalError> {
        Ok(Transform::from_op_unchecked(self.op.inverse()?))
    }
}

impl<C1, F1, C2, F2, U, S: Real> Mul<Position<C1, F1, U, S>>
    for Transform<C1, F1, C2, F2, Isometry3<U, S>>
where
    C1: AffineCenter<Params = ()>,
    C2: AffineCenter<Params = ()>,
    F1: ReferenceFrame,
    F2: ReferenceFrame,
    U: LengthUnit,
{
    type Output = Result<Position<C2, F2, U, S>, crate::NumericalError>;

    #[inline]
    fn mul(self, rhs: Position<C1, F1, U, S>) -> Self::Output {
        self.apply(rhs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};
    use core::f64::consts::FRAC_PI_2;
    use qtty::angular::Radians;
    use qtty::unit::{Kilometer, Meter};

    const EPSILON: f64 = 1e-12;

    fn make_rot<C, F1, F2>(op: Rotation3) -> Transform<C, F1, C, F2, Rotation3>
    where
        C: ReferenceCenter,
        F1: ReferenceFrame,
        F2: ReferenceFrame,
    {
        Transform::<C, F1, C, F2, Rotation3>::new(op)
    }

    fn make_trans<C1, C2, F, U>(op: Translation3<U>) -> Transform<C1, F, C2, F, Translation3<U>>
    where
        C1: AffineCenter<Params = ()>,
        C2: AffineCenter<Params = ()>,
        F: ReferenceFrame,
        U: LengthUnit,
    {
        Transform::<C1, F, C2, F, Translation3<U>>::new(op)
    }

    fn make_iso<C1, F1, C2, F2, U>(op: Isometry3<U>) -> Transform<C1, F1, C2, F2, Isometry3<U>>
    where
        C1: AffineCenter<Params = ()>,
        C2: AffineCenter<Params = ()>,
        F1: ReferenceFrame,
        F2: ReferenceFrame,
        U: LengthUnit,
    {
        Transform::<C1, F1, C2, F2, Isometry3<U>>::new(op)
    }

    #[derive(Debug, Copy, Clone, ReferenceFrame)]
    struct FrameA;
    #[derive(Debug, Copy, Clone, ReferenceFrame)]
    struct FrameB;
    #[derive(Debug, Copy, Clone, ReferenceFrame)]
    struct FrameC;

    #[derive(Debug, Copy, Clone, ReferenceCenter)]
    struct CenterA;
    #[derive(Debug, Copy, Clone, ReferenceCenter)]
    struct CenterB;
    #[derive(Debug, Copy, Clone, ReferenceCenter)]
    struct CenterC;

    #[derive(Clone, Debug, Default, PartialEq)]
    struct Site {
        id: i32,
    }

    #[derive(Debug, Copy, Clone, ReferenceCenter)]
    #[center(params = Site)]
    struct ParamCenter;

    fn assert_xyz_eq<C: crate::centers::ReferenceCenter, F: crate::frames::ReferenceFrame, U>(
        pos: &Position<C, F, U>,
        x: f64,
        y: f64,
        z: f64,
    ) where
        U: LengthUnit,
    {
        assert!(
            (pos.x().value() - x).abs() < EPSILON
                && (pos.y().value() - y).abs() < EPSILON
                && (pos.z().value() - z).abs() < EPSILON,
            "got ({}, {}, {}), expected ({x}, {y}, {z})",
            pos.x().value(),
            pos.y().value(),
            pos.z().value(),
        );
    }

    #[test]
    fn frame_only_transform() {
        let tf: FrameTransform<CenterA, FrameA, FrameB> =
            make_rot(Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap());
        let pos = Position::<CenterA, FrameA, Meter>::new(1.0, 0.0, 0.0);
        let out = tf.apply(pos).unwrap();
        assert_xyz_eq(&out, 0.0, 1.0, 0.0);
    }

    #[test]
    fn active_rotation_and_passive_basis_map() {
        let turn = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let vector = Vector::<FrameA, Meter>::new(1.0, 0.0, 0.0);
        let active: Vector<FrameA, Meter> = turn.apply_vec(vector);
        assert!(active.x().value().abs() < EPSILON);
        assert!((active.y().value() - 1.0).abs() < EPSILON);

        // Destination axes are actively turned +90 degrees. Their passive
        // coordinate map is the transpose of that rotation.
        let map = FrameTransform::<CenterA, FrameA, FrameB>::new(turn.inverse());
        let passive: Vector<FrameB, Meter> = map.apply_vector(vector).unwrap();
        assert!(passive.x().value().abs() < EPSILON);
        assert!((passive.y().value() + 1.0).abs() < EPSILON);
    }

    #[test]
    fn center_only_transform() {
        let tf: CenterTransform<CenterA, CenterB, FrameA, Meter> =
            make_trans(Translation3::new(1.0, 2.0, 3.0).unwrap());
        let pos = Position::<CenterA, FrameA, Meter>::new(10.0, 20.0, 30.0);
        let out = tf.apply(pos).unwrap();
        assert_xyz_eq(&out, 11.0, 22.0, 33.0);
    }

    #[test]
    fn combined_center_and_frame_transform() {
        let rot = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let trans = Translation3::<Meter>::new(10.0, 0.0, 0.0).unwrap();
        let tf: RigidTransform<CenterA, FrameA, CenterB, FrameB, Meter> =
            make_iso(Isometry3::new(rot, trans));
        let pos = Position::<CenterA, FrameA, Meter>::new(1.0, 0.0, 0.0);
        // R*(1,0,0)=(0,1,0), then +t → (10,1,0)
        let out = tf.apply(pos).unwrap();
        assert_xyz_eq(&out, 10.0, 1.0, 0.0);
    }

    #[test]
    fn rotation_composition() {
        let ab: FrameTransform<CenterA, FrameA, FrameB> =
            make_rot(Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap());
        let bc: FrameTransform<CenterA, FrameB, FrameC> =
            make_rot(Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap());
        let ac = ab.then(bc).unwrap();

        let pos = Position::<CenterA, FrameA, Meter>::new(1.0, 0.0, 0.0);
        let sequential = bc.apply(ab.apply(pos).unwrap()).unwrap();
        let composed = ac.apply(pos).unwrap();
        assert_xyz_eq(&sequential, -1.0, 0.0, 0.0);
        assert_xyz_eq(&composed, -1.0, 0.0, 0.0);
    }

    #[test]
    fn translation_composition() {
        let ab: CenterTransform<CenterA, CenterB, FrameA, Meter> =
            make_trans(Translation3::new(1.0, 0.0, 0.0).unwrap());
        let bc: CenterTransform<CenterB, CenterC, FrameA, Meter> =
            make_trans(Translation3::new(0.0, 2.0, 0.0).unwrap());
        let ac = ab.then(bc).unwrap();

        let pos = Position::<CenterA, FrameA, Meter>::new(0.0, 0.0, 0.0);
        let sequential = bc.apply(ab.apply(pos).unwrap()).unwrap();
        let composed = ac.apply(pos).unwrap();
        assert_xyz_eq(&sequential, 1.0, 2.0, 0.0);
        assert_xyz_eq(&composed, 1.0, 2.0, 0.0);
    }

    #[test]
    fn rotation_then_translation_composition() {
        // Apply rotation (frame A→B, same center), then translation (center A→B in frame B).
        let rot: FrameTransform<CenterA, FrameA, FrameB> =
            make_rot(Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap());
        let trans: CenterTransform<CenterA, CenterB, FrameB, Meter> =
            make_trans(Translation3::new(10.0, 0.0, 0.0).unwrap());
        let composed = rot.then(trans).unwrap();

        let pos = Position::<CenterA, FrameA, Meter>::new(1.0, 0.0, 0.0);
        let sequential = trans.apply(rot.apply(pos).unwrap()).unwrap();
        let via_composed = composed.apply(pos).unwrap();
        assert_xyz_eq(&sequential, 10.0, 1.0, 0.0);
        assert_xyz_eq(&via_composed, 10.0, 1.0, 0.0);
    }

    #[test]
    fn translation_then_rotation_composition() {
        // Apply translation (center A→B in frame A), then rotation (frame A→B).
        let trans: CenterTransform<CenterA, CenterB, FrameA, Meter> =
            make_trans(Translation3::new(1.0, 0.0, 0.0).unwrap());
        let rot: FrameTransform<CenterB, FrameA, FrameB> =
            make_rot(Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap());
        let composed = trans.then(rot).unwrap();

        let pos = Position::<CenterA, FrameA, Meter>::new(1.0, 0.0, 0.0);
        // sequential: translate (1,0,0)+(1,0,0)=(2,0,0), rotate → (0,2,0)
        let sequential = rot.apply(trans.apply(pos).unwrap()).unwrap();
        let via_composed = composed.apply(pos).unwrap();
        assert_xyz_eq(&sequential, 0.0, 2.0, 0.0);
        assert_xyz_eq(&via_composed, 0.0, 2.0, 0.0);
    }

    #[test]
    fn isometry_composition() {
        let ab: RigidTransform<CenterA, FrameA, CenterB, FrameB, Meter> = make_iso(Isometry3::new(
            Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap(),
            Translation3::new(1.0, 0.0, 0.0).unwrap(),
        ));
        let bc: RigidTransform<CenterB, FrameB, CenterC, FrameC, Meter> = make_iso(Isometry3::new(
            Rotation3::rx(Radians::new(FRAC_PI_2)).unwrap(),
            Translation3::new(0.0, 1.0, 0.0).unwrap(),
        ));
        let ac = ab.then(bc).unwrap();

        let pos = Position::<CenterA, FrameA, Meter>::new(1.0, 2.0, 3.0);
        let sequential = bc.apply(ab.apply(pos).unwrap()).unwrap();
        let composed = ac.apply(pos).unwrap();
        assert!((sequential.x().value() - composed.x().value()).abs() < EPSILON);
        assert!((sequential.y().value() - composed.y().value()).abs() < EPSILON);
        assert!((sequential.z().value() - composed.z().value()).abs() < EPSILON);
    }

    #[test]
    fn sequential_equals_composed_mixed_ops() {
        let r1: FrameTransform<CenterA, FrameA, FrameB> =
            make_rot(Rotation3::ry(Radians::new(0.3)).unwrap());
        let t: CenterTransform<CenterA, CenterB, FrameB, Meter> =
            make_trans(Translation3::new(0.5, -1.0, 2.0).unwrap());
        let r2: FrameTransform<CenterB, FrameB, FrameC> =
            make_rot(Rotation3::rx(Radians::new(-0.7)).unwrap());

        let composed = r1.then(t).unwrap().then(r2).unwrap();
        let pos = Position::<CenterA, FrameA, Meter>::new(1.25, -0.5, 3.0);
        let sequential = r2.apply(t.apply(r1.apply(pos).unwrap()).unwrap()).unwrap();
        let via_composed = composed.apply(pos).unwrap();
        assert!((sequential.x().value() - via_composed.x().value()).abs() < EPSILON);
        assert!((sequential.y().value() - via_composed.y().value()).abs() < EPSILON);
        assert!((sequential.z().value() - via_composed.z().value()).abs() < EPSILON);
    }

    #[test]
    fn frame_only_preserves_parameterized_center_params() {
        let site = Site { id: 42 };
        let pos =
            Position::<ParamCenter, FrameA, Meter>::new_with_params(site.clone(), 1.0, 0.0, 0.0);
        let tf: FrameTransform<ParamCenter, FrameA, FrameB> =
            make_rot(Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap());
        let out = tf.apply(pos).unwrap();
        assert_eq!(out.center_params(), &site);
        assert_xyz_eq(&out, 0.0, 1.0, 0.0);
    }

    #[test]
    fn units_are_compile_time_checked_and_preserved() {
        let tf: CenterTransform<CenterA, CenterB, FrameA, Kilometer> =
            make_trans(Translation3::new(1.5, 0.0, 0.0).unwrap());
        let pos = Position::<CenterA, FrameA, Kilometer>::new(2.0, 0.0, 0.0);
        let out = tf.apply(pos).unwrap();
        assert_xyz_eq(&out, 3.5, 0.0, 0.0);
        // to_unit still works on the result
        let meters: Position<CenterB, FrameA, Meter> = out.to_unit();
        assert!((meters.x().value() - 3500.0).abs() < EPSILON);
    }

    #[test]
    fn mul_operator_matches_apply() {
        let tf: FrameTransform<CenterA, FrameA, FrameB> =
            make_rot(Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap());
        let pos = Position::<CenterA, FrameA, Meter>::new(0.0, 1.0, 0.0);
        let via_apply = tf.apply(pos).unwrap();
        let via_mul = (tf * pos).unwrap();
        assert_xyz_eq(&via_apply, -1.0, 0.0, 0.0);
        assert_xyz_eq(&via_mul, -1.0, 0.0, 0.0);
    }

    #[test]
    fn inverse_roundtrip_frame() {
        let tf: FrameTransform<CenterA, FrameA, FrameB> =
            make_rot(Rotation3::rz(Radians::new(0.42)).unwrap());
        let pos = Position::<CenterA, FrameA, Meter>::new(1.0, 2.0, 3.0);
        let roundtrip = tf.inverse().apply(tf.apply(pos).unwrap()).unwrap();
        assert_xyz_eq(&roundtrip, 1.0, 2.0, 3.0);
    }

    #[test]
    fn inverse_roundtrip_center() {
        let tf: CenterTransform<CenterA, CenterB, FrameA, Meter> =
            make_trans(Translation3::new(1.0, 2.0, 3.0).unwrap());
        let pos = Position::<CenterA, FrameA, Meter>::new(4.0, 5.0, 6.0);
        let roundtrip = tf.inverse().apply(tf.apply(pos).unwrap()).unwrap();
        assert_xyz_eq(&roundtrip, 4.0, 5.0, 6.0);
    }

    #[test]
    fn inverse_roundtrip_rigid() {
        let tf: RigidTransform<CenterA, FrameA, CenterB, FrameB, Meter> = make_iso(Isometry3::new(
            Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap(),
            Translation3::new(0.0, 1.0, 0.0).unwrap(),
        ));
        let pos = Position::<CenterA, FrameA, Meter>::new(1.0, 0.0, 0.0);
        let roundtrip = tf.inverse().unwrap().apply(tf.apply(pos).unwrap()).unwrap();
        assert_xyz_eq(&roundtrip, 1.0, 0.0, 0.0);
    }

    #[test]
    fn into_op_and_op_accessors() {
        let rot = Rotation3::rz(Radians::new(FRAC_PI_2)).unwrap();
        let tf: FrameTransform<CenterA, FrameA, FrameB> = make_rot(rot);
        assert_eq!(tf.op(), &rot);
        assert_eq!(tf.into_op(), rot);
    }

    #[test]
    fn partial_eq_ignores_phantom_tags() {
        #[derive(Debug, Copy, Clone, ReferenceFrame)]
        struct NoPartialEqFrame;

        #[derive(Debug, Copy, Clone)]
        struct NoPartialEqCenter;

        impl ReferenceCenter for NoPartialEqCenter {
            type Params = ();

            fn center_name() -> &'static str {
                "NoPartialEqCenter"
            }
        }

        impl AffineCenter for NoPartialEqCenter {}

        let a: FrameTransform<NoPartialEqCenter, FrameA, NoPartialEqFrame> =
            make_rot(Rotation3::IDENTITY);
        let b: FrameTransform<NoPartialEqCenter, FrameA, NoPartialEqFrame> =
            make_rot(Rotation3::IDENTITY);

        assert_eq!(a, b);
    }

    #[test]
    fn wrong_center_application_is_type_error() {
        // Documented via rustdoc compile_fail; this test only checks the happy path
        // still distinguishes centers at the type level by requiring an explicit tag.
        let tf: CenterTransform<CenterA, CenterB, FrameA, Meter> =
            make_trans(Translation3::new(1.0, 0.0, 0.0).unwrap());
        let pos = Position::<CenterA, FrameA, Meter>::new(0.0, 0.0, 0.0);
        let _: Position<CenterB, FrameA, Meter> = tf.apply(pos).unwrap();
    }
}
