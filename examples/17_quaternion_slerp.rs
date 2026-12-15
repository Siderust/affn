//! Interpolate a spacecraft slew along the shortest rotational geodesic.
//!
//! Two validated body attitudes are blended with quaternion SLERP. The example
//! checks endpoint behaviour, sign-equivalent trajectories for a unique
//! shortest path (relative angle below π), typed vector application, and
//! proportional angular distance. At an exact half turn, opposite endpoint
//! signs can select different equally short geodesics; that case is covered by
//! the regression suite rather than this example. SLERP alone does not impose
//! physical rate or acceleration limits.

use affn::cartesian::Vector;
use affn::transform::BasisChange;
use affn::{AxisAngle, DeriveReferenceFrame, NumericalError, UnitQuaternion};
use qtty::{angular::Radians, length::Meter};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Body;
#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Inertial;

fn main() -> Result<(), NumericalError> {
    let start = UnitQuaternion::IDENTITY;
    let end = AxisAngle::try_new([0.0, 0.0, 1.0], Radians::new(core::f64::consts::FRAC_PI_2))?
        .to_quaternion()?;
    // Telemetry may report the opposite quaternion sign for the same attitude.
    let telemetry = UnitQuaternion::try_from_components(end.components().map(|v| -v))?;

    for &t in &[0.0_f64, 0.25, 0.5, 0.75, 1.0] {
        let attitude = start.slerp(&end, t)?;
        let via_telemetry = start.slerp(&telemetry, t)?;
        assert!(attitude.rotation_eq(&via_telemetry, 1e-14));

        let angle = start.angular_distance(&attitude).value();
        assert!((angle - t * core::f64::consts::FRAC_PI_2).abs() < 1e-14);

        let boresight = Vector::<Body, Meter>::new(1.0, 0.0, 0.0);
        let pointed = attitude.try_apply_vec(boresight)?;
        println!(
            "t={t:.2}: angle={angle:.6} rad, boresight=({:.6}, {:.6}, {:.6})",
            pointed.x().value(),
            pointed.y().value(),
            pointed.z().value()
        );
    }

    // The same geodesic interpolates a typed passive basis change.
    let map_start = BasisChange::<Body, Inertial>::new(start.to_rotation());
    let map_end = BasisChange::<Body, Inertial>::new(end.to_rotation());
    let map_mid = map_start.slerp(&map_end, 0.5)?;
    let inertial = map_mid.apply_vector(Vector::<Body, Meter>::new(1.0, 0.0, 0.0))?;
    assert!((inertial.x().value() - (0.5_f64).sqrt()).abs() < 1e-14);
    assert!((inertial.y().value() - (0.5_f64).sqrt()).abs() < 1e-14);
    Ok(())
}
