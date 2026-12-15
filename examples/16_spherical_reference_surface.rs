//! Project a Cartesian sample onto a sphere and measure the shortest surface
//! distance to a second sample. The fixed axes are shared by both positions
//! and the sphere, whose radius is 10 metres about the model origin.

use affn::qtty::{unit::Meter, Quantity};
use affn::spherical::Sphere;
use affn::{DeriveReferenceCenter, DeriveReferenceFrame, Position};

#[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
struct ModelOrigin;

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct ModelAxes;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let sphere = Sphere::<ModelOrigin, ModelAxes, Meter>::try_new((), Quantity::new(10.0))?;
    let sample = Position::new(0.0, 0.0, 18.0);
    let surface_point = sphere.project_radially(&sample)?;
    let normal = sphere.outward_normal(&surface_point)?;
    let nadir = sphere.nadir(&surface_point)?;
    let equator = Position::new(10.0, 0.0, 0.0);
    let distance = sphere.geodesic_distance(&surface_point, &equator)?;

    assert_eq!(surface_point.z(), sphere.radius());
    assert_eq!(normal.as_array(), [0.0, 0.0, 1.0]);
    assert_eq!(nadir.as_array(), [0.0, 0.0, -1.0]);
    println!("Pole to equator along a quarter great circle: {distance}");
    Ok(())
}
