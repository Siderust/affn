//! Explicit fallible unit conversions for exact scalars.
//!
//! Run with: `cargo run --example 09_scalar_fallible_units`

use affn::cartesian::Displacement;
use affn::DeriveReferenceFrame as ReferenceFrame;
use qtty::unit::{Kilometer, Meter};

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct Track;

fn main() {
    let meters = Displacement::<Track, Meter, i32>::new(1_500, 500, 0);
    match meters.try_to_unit::<Kilometer>() {
        Ok(km) => println!("unexpected success: {}", km.x().value()),
        Err(err) => println!("1_500 m is not an exact integer kilometre: {err:?}"),
    }

    let even = Displacement::<Track, Meter, i32>::new(3_000, 1_000, 0);
    let km = even.try_to_unit::<Kilometer>().expect("exact");
    println!(
        "exact conversion -> ({}, {}, {}) km",
        km.x().value(),
        km.y().value(),
        km.z().value()
    );
}
