//! Reconstruct one segment of a stage trajectory from positions and velocities.
//!
//! The samples use a fixed laboratory frame, seconds from the start of the
//! segment, and metres. For constant acceleration of 2 m/s² along x, expect
//! x(t) = t² m and v(t) = 2t m/s inside the sample interval.

use affn::cartesian::{Position, Velocity};
use affn::interpolation::{CubicHermiteTable, HermiteNode, InterpolationError};
use affn::qtty::unit::{Meter, Second};
use affn::qtty::{Per, Quantity};
use affn::{DeriveReferenceCenter, DeriveReferenceFrame};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Lab;

#[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
struct StageOrigin;

fn main() -> Result<(), InterpolationError> {
    type StagePosition = Position<StageOrigin, Lab, Meter, f32>;
    type StageVelocity = Velocity<Lab, Per<Meter, Second>, f32>;

    let table = CubicHermiteTable::new(vec![
        HermiteNode {
            abscissa: Quantity::<Second, f32>::new(0.0),
            value: StagePosition::new(0.0, 0.0, 0.0),
            derivative: StageVelocity::new(0.0, 0.0, 0.0),
        },
        HermiteNode {
            abscissa: Quantity::new(2.0),
            value: StagePosition::new(4.0, 0.0, 0.0),
            derivative: StageVelocity::new(4.0, 0.0, 0.0),
        },
    ])?;

    let midpoint = table.evaluate(Quantity::new(1.0))?;
    assert_eq!(midpoint.value.x(), Quantity::<Meter, f32>::new(1.0));
    assert_eq!(
        midpoint.derivative.x(),
        Quantity::<Per<Meter, Second>, f32>::new(2.0)
    );
    println!(
        "Stage at 1 s: x = {}, vx = {}",
        midpoint.value.x(),
        midpoint.derivative.x()
    );
    Ok(())
}
