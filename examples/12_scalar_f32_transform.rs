//! Typed `f32` reference-frame and reference-center transformation.
//!
//! Demonstrates a complete active Z-quarter-turn frame change followed by a
//! center shift, preserving the compact scalar representation end-to-end.
//!
//! Run with: `cargo run --example 12_scalar_f32_transform`

use affn::cartesian::Position;
use affn::ops::{Isometry3, Rotation3, Translation3};
use affn::transform::{CenterTransform, FrameTransform, RigidTransform};
use affn::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};
use core::f32::consts::FRAC_PI_2;
use qtty::angular::Rad;
use qtty::unit::Meter;
use qtty::Quantity;

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct Sensor;

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct Body;

#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct Mount;

#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct Vehicle;

fn main() {
    let point = Position::<Mount, Sensor, Meter, f32>::new(1.0, 0.0, 0.25);

    let frame = FrameTransform::<Mount, Sensor, Body, f32>::new(
        Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(FRAC_PI_2)).unwrap(),
    );
    let in_body = frame.apply(point).unwrap();
    // Active +Z 90° maps sensor +X onto body +Y.
    println!(
        "after frame change: ({:.3}, {:.3}, {:.3}) m",
        in_body.x().value(),
        in_body.y().value(),
        in_body.z().value()
    );

    let center = CenterTransform::<Mount, Vehicle, Body, Meter, f32>::new(
        Translation3::<Meter, f32>::new(2.0, -0.5, 0.0).unwrap(),
    );
    let in_vehicle = center.apply(in_body).unwrap();
    println!(
        "after center shift: ({:.3}, {:.3}, {:.3}) m",
        in_vehicle.x().value(),
        in_vehicle.y().value(),
        in_vehicle.z().value()
    );

    let rigid = RigidTransform::<Mount, Sensor, Vehicle, Body, Meter, f32>::new(Isometry3::new(
        Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(FRAC_PI_2)).unwrap(),
        Translation3::<Meter, f32>::new(2.0, -0.5, 0.0).unwrap(),
    ));
    let composed = rigid.apply(point).unwrap();
    println!(
        "rigid composition:  ({:.3}, {:.3}, {:.3}) m (scalar bytes={})",
        composed.x().value(),
        composed.y().value(),
        composed.z().value(),
        core::mem::size_of_val(&composed)
    );

    let roundtrip = rigid.inverse().unwrap().apply(composed).unwrap();
    println!(
        "inverse round-trip: ({:.3}, {:.3}, {:.3}) m",
        roundtrip.x().value(),
        roundtrip.y().value(),
        roundtrip.z().value()
    );
}
