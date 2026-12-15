//! Traits for interpolating complete typed values.

use super::abscissa::InterpolationAbscissa;
use crate::cartesian::{Position, Vector};
use crate::centers::ReferenceCenter;
use crate::frames::ReferenceFrame;
use qtty::convert::ScalarUnitConvert;
use qtty::length::LengthUnit;
use qtty::unit::{UnitDiv, UnitMul};
use qtty::{Quantity, Real, Scalar, Unit};

/// Basis coefficients for one cubic Hermite segment.
#[derive(Debug, Clone, Copy)]
#[non_exhaustive]
pub struct HermiteBasis<A: InterpolationAbscissa> {
    h00: A::Coefficient,
    h10_dx: A::Delta,
    h01: A::Coefficient,
    h11_dx: A::Delta,
    dh00_dt: A::Coefficient,
    dh10_dt: A::Coefficient,
    dh01_dt: A::Coefficient,
    dh11_dt: A::Coefficient,
    dx: A::Delta,
}

impl<A: InterpolationAbscissa> HermiteBasis<A> {
    /// Constructs a basis from normalized `tau` and typed segment width.
    #[inline]
    pub(crate) fn new(tau: A::Coefficient, dx: A::Delta) -> Self {
        let tau2 = tau * tau;
        let tau3 = tau2 * tau;

        let one = A::Coefficient::ONE;
        let two = one + one;
        let three = two + one;
        let four = two + two;
        let six = three + three;

        Self {
            h00: two * tau3 - three * tau2 + one,
            h10_dx: A::scale_delta(dx, tau3 - two * tau2 + tau),
            h01: three * tau2 - two * tau3,
            h11_dx: A::scale_delta(dx, tau3 - tau2),
            dh00_dt: six * tau2 - six * tau,
            dh10_dt: three * tau2 - four * tau + one,
            dh01_dt: six * tau - six * tau2,
            dh11_dt: three * tau2 - two * tau,
            dx,
        }
    }

    /// Value basis for the first endpoint.
    #[inline]
    pub fn h00(&self) -> A::Coefficient {
        self.h00
    }

    /// Derivative basis for the first endpoint, scaled by segment width.
    #[inline]
    pub fn h10_dx(&self) -> A::Delta {
        self.h10_dx
    }

    /// Value basis for the second endpoint.
    #[inline]
    pub fn h01(&self) -> A::Coefficient {
        self.h01
    }

    /// Derivative basis for the second endpoint, scaled by segment width.
    #[inline]
    pub fn h11_dx(&self) -> A::Delta {
        self.h11_dx
    }

    /// Normalized derivative of `h00`.
    #[inline]
    pub fn dh00_dt(&self) -> A::Coefficient {
        self.dh00_dt
    }

    /// Normalized derivative of `h10`.
    #[inline]
    pub fn dh10_dt(&self) -> A::Coefficient {
        self.dh10_dt
    }

    /// Normalized derivative of `h01`.
    #[inline]
    pub fn dh01_dt(&self) -> A::Coefficient {
        self.dh01_dt
    }

    /// Normalized derivative of `h11`.
    #[inline]
    pub fn dh11_dt(&self) -> A::Coefficient {
        self.dh11_dt
    }

    /// Typed segment width.
    #[inline]
    pub fn dx(&self) -> A::Delta {
        self.dx
    }
}

/// A value that can be combined by cubic Hermite interpolation over abscissa
/// type `A`.
///
/// Implementations operate on complete typed values, preserving all frame,
/// center, and unit tags carried by the type.
pub trait HermiteInterpolable<A: InterpolationAbscissa>: Sized {
    /// Derivative type with respect to the interpolation abscissa.
    type Derivative;

    /// Combines endpoint values and derivatives into an interpolated value.
    fn hermite_value(
        basis: HermiteBasis<A>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self;

    /// Combines endpoint values and derivatives into an interpolated derivative.
    fn hermite_derivative(
        basis: HermiteBasis<A>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self::Derivative;

    /// Checks a sample or interpolated value. Override this for representations
    /// that can contain non-finite values.
    fn hermite_value_is_finite(&self) -> bool {
        true
    }

    /// Checks a sample or interpolated derivative. Override this for
    /// representations that can contain non-finite derivatives.
    fn hermite_derivative_is_finite(_derivative: &Self::Derivative) -> bool {
        true
    }
}

impl<S> HermiteInterpolable<S> for S
where
    S: Real + InterpolationAbscissa<Coefficient = S, Delta = S>,
{
    type Derivative = S;

    #[inline]
    fn hermite_value(
        basis: HermiteBasis<S>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self {
        basis.h00() * y0 + basis.h10_dx() * dy0 + basis.h01() * y1 + basis.h11_dx() * dy1
    }

    #[inline]
    fn hermite_derivative(
        basis: HermiteBasis<S>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self::Derivative {
        (basis.dh00_dt() * y0 + basis.dh01_dt() * y1) / basis.dx()
            + basis.dh10_dt() * dy0
            + basis.dh11_dt() * dy1
    }

    #[inline]
    fn hermite_value_is_finite(&self) -> bool {
        Real::is_finite(*self)
    }

    #[inline]
    fn hermite_derivative_is_finite(derivative: &Self::Derivative) -> bool {
        Real::is_finite(*derivative)
    }
}

impl<U, S> HermiteInterpolable<S> for Quantity<U, S>
where
    U: Unit,
    S: Real + InterpolationAbscissa<Coefficient = S, Delta = S>,
{
    type Derivative = Quantity<U, S>;

    #[inline]
    fn hermite_value(
        basis: HermiteBasis<S>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self {
        y0 * basis.h00() + dy0 * basis.h10_dx() + y1 * basis.h01() + dy1 * basis.h11_dx()
    }

    #[inline]
    fn hermite_derivative(
        basis: HermiteBasis<S>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self::Derivative {
        y0 * (basis.dh00_dt() / basis.dx())
            + dy0 * basis.dh10_dt()
            + y1 * (basis.dh01_dt() / basis.dx())
            + dy1 * basis.dh11_dt()
    }

    #[inline]
    fn hermite_value_is_finite(&self) -> bool {
        self.is_finite()
    }

    #[inline]
    fn hermite_derivative_is_finite(derivative: &Self::Derivative) -> bool {
        derivative.is_finite()
    }
}

impl<X, U, S> HermiteInterpolable<Quantity<X, S>> for Quantity<U, S>
where
    S: Real + ScalarUnitConvert,
    X: Unit,
    U: Unit + UnitDiv<X>,
    <U as UnitDiv<X>>::Output: Unit + UnitMul<X, Output = U>,
{
    type Derivative = Quantity<<U as UnitDiv<X>>::Output, S>;

    #[inline]
    fn hermite_value(
        basis: HermiteBasis<Quantity<X, S>>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self {
        y0 * basis.h00() + (dy0 * basis.h10_dx()) + y1 * basis.h01() + (dy1 * basis.h11_dx())
    }

    #[inline]
    fn hermite_derivative(
        basis: HermiteBasis<Quantity<X, S>>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self::Derivative {
        (y0 / basis.dx()) * basis.dh00_dt()
            + dy0 * basis.dh10_dt()
            + (y1 / basis.dx()) * basis.dh01_dt()
            + dy1 * basis.dh11_dt()
    }

    #[inline]
    fn hermite_value_is_finite(&self) -> bool {
        self.is_finite()
    }

    #[inline]
    fn hermite_derivative_is_finite(derivative: &Self::Derivative) -> bool {
        derivative.is_finite()
    }
}

impl<F, U, S> HermiteInterpolable<S> for Vector<F, U, S>
where
    S: Real + InterpolationAbscissa<Coefficient = S, Delta = S>,
    F: ReferenceFrame,
    U: Unit,
{
    type Derivative = Vector<F, U, S>;

    #[inline]
    fn hermite_value(
        basis: HermiteBasis<S>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self {
        y0.scale(basis.h00())
            + dy0.scale(basis.h10_dx())
            + y1.scale(basis.h01())
            + dy1.scale(basis.h11_dx())
    }

    #[inline]
    fn hermite_derivative(
        basis: HermiteBasis<S>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self::Derivative {
        y0.scale(basis.dh00_dt() / basis.dx())
            + dy0.scale(basis.dh10_dt())
            + y1.scale(basis.dh01_dt() / basis.dx())
            + dy1.scale(basis.dh11_dt())
    }

    #[inline]
    fn hermite_value_is_finite(&self) -> bool {
        self.is_finite()
    }

    #[inline]
    fn hermite_derivative_is_finite(derivative: &Self::Derivative) -> bool {
        derivative.is_finite()
    }
}

impl<X, F, U, S> HermiteInterpolable<Quantity<X, S>> for Vector<F, U, S>
where
    S: Real + ScalarUnitConvert,
    X: Unit,
    F: ReferenceFrame,
    U: Unit + UnitDiv<X>,
    <U as UnitDiv<X>>::Output: Unit + UnitMul<X, Output = U>,
{
    type Derivative = Vector<F, <U as UnitDiv<X>>::Output, S>;

    #[inline]
    fn hermite_value(
        basis: HermiteBasis<Quantity<X, S>>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self {
        y0.scale(basis.h00())
            + (dy0 * basis.h10_dx())
            + y1.scale(basis.h01())
            + (dy1 * basis.h11_dx())
    }

    #[inline]
    fn hermite_derivative(
        basis: HermiteBasis<Quantity<X, S>>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self::Derivative {
        y0.div_quantity(basis.dx()).scale(basis.dh00_dt())
            + dy0.scale(basis.dh10_dt())
            + y1.div_quantity(basis.dx()).scale(basis.dh01_dt())
            + dy1.scale(basis.dh11_dt())
    }

    #[inline]
    fn hermite_value_is_finite(&self) -> bool {
        self.is_finite()
    }

    #[inline]
    fn hermite_derivative_is_finite(derivative: &Self::Derivative) -> bool {
        derivative.is_finite()
    }
}

impl<C, F, U, S> HermiteInterpolable<S> for Position<C, F, U, S>
where
    S: Real + InterpolationAbscissa<Coefficient = S, Delta = S>,
    C: ReferenceCenter<Params = ()>,
    F: ReferenceFrame,
    U: LengthUnit,
{
    type Derivative = Vector<F, U, S>;

    #[inline]
    fn hermite_value(
        basis: HermiteBasis<S>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self {
        let chord = y1 - y0;
        y0 + chord.scale(basis.h01()) + dy0.scale(basis.h10_dx()) + dy1.scale(basis.h11_dx())
    }

    #[inline]
    fn hermite_derivative(
        basis: HermiteBasis<S>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self::Derivative {
        let chord = y1 - y0;
        chord.scale(basis.dh01_dt() / basis.dx())
            + dy0.scale(basis.dh10_dt())
            + dy1.scale(basis.dh11_dt())
    }

    #[inline]
    fn hermite_value_is_finite(&self) -> bool {
        self.is_finite()
    }

    #[inline]
    fn hermite_derivative_is_finite(derivative: &Self::Derivative) -> bool {
        derivative.is_finite()
    }
}

impl<X, C, F, L, S> HermiteInterpolable<Quantity<X, S>> for Position<C, F, L, S>
where
    S: Real + ScalarUnitConvert,
    X: Unit,
    C: ReferenceCenter<Params = ()>,
    F: ReferenceFrame,
    L: LengthUnit + UnitDiv<X>,
    <L as UnitDiv<X>>::Output: Unit + UnitMul<X, Output = L>,
{
    type Derivative = Vector<F, <L as UnitDiv<X>>::Output, S>;

    #[inline]
    fn hermite_value(
        basis: HermiteBasis<Quantity<X, S>>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self {
        let chord = y1 - y0;
        y0 + chord.scale(basis.h01()) + (dy0 * basis.h10_dx()) + (dy1 * basis.h11_dx())
    }

    #[inline]
    fn hermite_derivative(
        basis: HermiteBasis<Quantity<X, S>>,
        y0: Self,
        dy0: Self::Derivative,
        y1: Self,
        dy1: Self::Derivative,
    ) -> Self::Derivative {
        let chord = y1 - y0;
        chord.div_quantity(basis.dx()).scale(basis.dh01_dt())
            + dy0.scale(basis.dh10_dt())
            + dy1.scale(basis.dh11_dt())
    }

    #[inline]
    fn hermite_value_is_finite(&self) -> bool {
        self.is_finite()
    }

    #[inline]
    fn hermite_derivative_is_finite(derivative: &Self::Derivative) -> bool {
        derivative.is_finite()
    }
}
