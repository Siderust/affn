//! Memory-efficient Cartesian geometry with `f32` scalars.
//!
//! Run with: `cargo run --example 06_scalar_f32_geometry`

use affn::cartesian::{Displacement, Position};
use affn::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};
use qtty::unit::Meter;

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct Sensor;

#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct Mount;

fn main() {
    let start = Position::<Mount, Sensor, Meter, f32>::new(1.25, -0.5, 2.0);
    let step = Displacement::<Sensor, Meter, f32>::new(0.25, 0.5, -0.125);
    let end = start + step;

    println!("f32 position bytes: {}", core::mem::size_of_val(&end));
    println!(
        "moved to ({:.3}, {:.3}, {:.3}) m",
        end.x().value(),
        end.y().value(),
        end.z().value()
    );
    println!("range from mount: {:.3} m", end.distance().value());
}
