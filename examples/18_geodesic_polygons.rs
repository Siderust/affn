//! Build geodesic polygons with holes and disconnected components, then
//! classify surface points as interior, boundary, or exterior.
//!
//! Requires the `alloc` feature (enabled by default).

use affn::qtty::{unit::Meter, Quantity};
use affn::spherical::region::{
    GeodesicMultiPolygon, GeodesicPolygon, GeodesicRing, InteriorSelection, PointClassification,
};
use affn::spherical::Sphere;
use affn::{DeriveReferenceFrame, Position};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct BodyAxes;

type Point = Position<(), BodyAxes, Meter>;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let sphere = Sphere::<(), BodyAxes, Meter>::try_new((), Quantity::new(1.0))?;

    // Northern hemisphere (CCW equator), Oriented interior = north.
    let northern = GeodesicRing::try_new(
        &sphere,
        [
            Point::new(1.0, 0.0, 0.0),
            Point::new(0.0, 1.0, 0.0),
            Point::new(-1.0, 0.0, 0.0),
            Point::new(0.0, -1.0, 0.0),
        ],
        InteriorSelection::Oriented,
    )?;

    // Small polar hole removed from the hemisphere.
    let hole = GeodesicRing::try_new(
        &sphere,
        [
            project(&sphere, 0.2, 0.0, 1.0)?,
            project(&sphere, 0.0, 0.2, 1.0)?,
            project(&sphere, -0.2, 0.0, 1.0)?,
            project(&sphere, 0.0, -0.2, 1.0)?,
        ],
        InteriorSelection::Oriented,
    )?;
    let with_hole = GeodesicPolygon::try_new(northern, [hole])?;

    // A disjoint southern island.
    let southern = GeodesicPolygon::try_new(
        GeodesicRing::try_new(
            &sphere,
            [
                project(&sphere, 0.3, 0.0, -1.0)?,
                project(&sphere, 0.0, -0.3, -1.0)?,
                project(&sphere, -0.3, 0.0, -1.0)?,
                project(&sphere, 0.0, 0.3, -1.0)?,
            ],
            InteriorSelection::Oriented,
        )?,
        [],
    )?;
    let multi = GeodesicMultiPolygon::try_new([with_hole, southern])?;

    let north_pole = Point::new(0.0, 0.0, 1.0);
    let mid_north = project(&sphere, 1.0, 1.0, 1.0)?;
    let south_pole = Point::new(0.0, 0.0, -1.0);
    let equator = Point::new(1.0, 0.0, 0.0);

    assert_eq!(
        multi.classify(&north_pole)?,
        PointClassification::Exterior,
        "north pole lies in the hole"
    );
    assert_eq!(multi.classify(&mid_north)?, PointClassification::Interior);
    assert_eq!(multi.classify(&south_pole)?, PointClassification::Interior);
    assert_eq!(multi.classify(&equator)?, PointClassification::Boundary);

    println!("hole + island multipolygon classifications ok");
    Ok(())
}

fn project(
    sphere: &Sphere<(), BodyAxes, Meter>,
    x: f64,
    y: f64,
    z: f64,
) -> Result<Point, affn::cartesian::PositionError> {
    sphere.project_radially(&Point::new(x, y, z))
}
