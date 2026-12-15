//! Represent a spacecraft slew and check where it points the instrument.
//!
//! The commanded active slew is +60° about spacecraft +Y. All vectors are
//! expressed in a fixed body reference basis. No orbital propagation is needed.

use affn::cartesian::Vector;
use affn::{AxisAngle, DeriveReferenceFrame, NumericalError, UnitQuaternion};
use qtty::{angular::Radians, length::Meter};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct BodyReference;

fn main() -> Result<(), NumericalError> {
    let slew = AxisAngle::try_new([0.0, 1.0, 0.0], Radians::new(core::f64::consts::FRAC_PI_3))?;
    let quaternion = slew.to_quaternion()?;
    let dcm = quaternion.to_rotation();

    // A one-metre line segment along the instrument's initial boresight.
    let boresight = Vector::<BodyReference, Meter>::new(0.0, 0.0, 1.0);
    let commanded = dcm.try_apply_vec(boresight)?;
    assert!((commanded.x().value() - 3.0_f64.sqrt() / 2.0).abs() < 1e-14);
    assert!((commanded.z().value() - 0.5).abs() < 1e-14);

    // Telemetry may report either quaternion sign for the same attitude.
    let telemetry = UnitQuaternion::try_from_components(quaternion.components().map(|v| -v))?;
    assert!(telemetry.rotation_eq(&dcm.to_quaternion()?, 1e-14));
    let recovered = telemetry.to_axis_angle();
    println!(
        "Slew axis {:?}, angle {} rad",
        recovered.axis(),
        recovered.angle().value()
    );
    Ok(())
}
