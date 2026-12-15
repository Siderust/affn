//! Express a camera boresight in inertial coordinates.
//!
//! The camera is mounted with its +Z aligned to spacecraft +X. Spacecraft +X
//! points toward inertial +Y in this attitude snapshot. Each coordinate map
//! describes its source axes in its destination basis.

use affn::cartesian::Vector;
use affn::transform::BasisChange;
use affn::{AxisAngle, DeriveReferenceFrame, NumericalError, UnitQuaternion};
use qtty::{angular::Radians, length::Meter};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Camera;
#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Body;
#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Inertial;

fn main() -> Result<(), NumericalError> {
    let mount = AxisAngle::try_new([0.0, 1.0, 0.0], Radians::new(core::f64::consts::FRAC_PI_2))?;
    let attitude = UnitQuaternion::try_from_components([1.0, 0.0, 0.0, 1.0])?;
    let camera_to_body = BasisChange::<Camera, Body>::new(mount.to_rotation());
    let body_to_inertial = BasisChange::<Body, Inertial>::new(attitude.to_rotation());
    let camera_to_inertial = camera_to_body.then(body_to_inertial);

    let camera_boresight = Vector::<Camera, Meter>::new(0.0, 0.0, 1.0);
    let inertial_boresight: Vector<Inertial, Meter> =
        camera_to_inertial.apply_vector(camera_boresight)?;
    assert!(inertial_boresight.x().value().abs() < 1e-14);
    assert!((inertial_boresight.y().value() - 1.0).abs() < 1e-14);
    assert!(inertial_boresight.z().value().abs() < 1e-14);
    println!("Inertial boresight {inertial_boresight:?}");
    Ok(())
}
