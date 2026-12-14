//! Exact rational affine calculations.
//!
//! Run with: `cargo run --example 08_scalar_rational_affine --features scalar-rational`

use affn::cartesian::{Displacement, Position};
use affn::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};
use num_rational::Rational64;
use qtty::unit::Meter;

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct Plane;

#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct Origin;

fn main() {
    type R = Rational64;
    let a = Position::<Origin, Plane, Meter, R>::new(R::new(1, 3), R::new(1, 6), R::new(0, 1));
    let offset = Displacement::<Plane, Meter, R>::new(R::new(1, 3), R::new(1, 3), R::new(0, 1));
    let b = a + offset;
    println!("x = {}", b.x().value());
    println!("y = {}", b.y().value());
    assert_eq!(b.x().value(), R::new(2, 3));
    assert_eq!(b.y().value(), R::new(1, 2));
}
