//! Capability-constrained generic geometry helpers.
//!
//! Run with: `cargo run --example 10_scalar_capability_bounds`

use affn::cartesian::Displacement;
use affn::DeriveReferenceFrame as ReferenceFrame;
use qtty::{Quantity, Real, Scalar, Unit};

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct Body;

/// Any scalar can scale a free vector.
fn double<F, U, S>(v: Displacement<F, U, S>) -> Displacement<F, U, S>
where
    F: affn::frames::ReferenceFrame,
    U: Unit,
    S: Scalar,
{
    v.scale(S::ONE + S::ONE)
}

/// Magnitude requires a real scalar.
fn length<F, U, S>(v: Displacement<F, U, S>) -> Quantity<U, S>
where
    F: affn::frames::ReferenceFrame,
    U: Unit,
    S: Real,
{
    v.magnitude()
}

fn main() {
    use qtty::unit::Meter;

    let discrete = Displacement::<Body, Meter, i32>::new(3, 4, 0);
    let doubled = double(discrete);
    assert_eq!(doubled.x().value(), 6);

    let continuous = Displacement::<Body, Meter, f32>::new(3.0, 4.0, 0.0);
    println!("length = {}", length(continuous).value());
}
