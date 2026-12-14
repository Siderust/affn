//! Integer Cartesian geometry for discrete grid work.
//!
//! Run with: `cargo run --example 07_scalar_integer_cartesian`

use affn::cartesian::{Displacement, Position};
use affn::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};
use qtty::unit::{Kilometer, Meter};

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct Grid;

#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct Origin;

fn main() {
    let a = Position::<Origin, Grid, Meter, i64>::new(1_500, 0, 0);
    let b = Position::<Origin, Grid, Meter, i64>::new(3_500, 2_000, -500);
    let delta: Displacement<Grid, Meter, i64> = b - a;
    println!(
        "integer displacement: {:?}",
        delta.as_array().map(|q| q.value())
    );

    // Exact kilometre conversion succeeds only when every component is an
    // integer number of kilometres under qtty's exact policy.
    match delta.try_to_unit::<Kilometer>() {
        Ok(km) => println!("exact km: {:?}", km.as_array().map(|q| q.value())),
        Err(err) => println!("conversion rejected: {err:?}"),
    }

    let exact = Displacement::<Grid, Meter, i64>::new(2_000, 0, 0)
        .try_to_unit::<Kilometer>()
        .expect("2 km is exact");
    println!("2_000 m -> {} km", exact.x().value());
}
