//! Portable geometry without default features (core-only consumer shape).
//!
//! This example itself still builds under the host toolchain; it demonstrates
//! the public APIs available with `--no-default-features`.
//!
//! Run with: `cargo run --example 11_scalar_no_std_core --no-default-features`

use affn::cartesian::{Displacement, Position};
use affn::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};
use qtty::unit::Meter;

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct Body;

#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct Center;

fn main() {
    let a = Position::<Center, Body, Meter>::new(1.0, 0.0, 0.0);
    let b = Position::<Center, Body, Meter>::new(1.0, 1.0, 0.0);
    let delta: Displacement<Body, Meter> = b - a;
    let dir = delta.normalize().expect("non-zero");
    println!("unit y-component = {}", dir.y());
}
