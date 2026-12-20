//! Build a geodesic multipolygon with a hole and a disconnected island.
//! Classify surface points, measure boundary distance, and test cap intersection.
//!
//! Requires the `alloc` feature (enabled by default).

use affn::qtty::{
    unit::{Meter, Radian},
    Quantity,
};
use affn::spherical::region::{
    GeodesicMultiPolygon, GeodesicPolygon, GeodesicRing, InteriorSelection, PointClassification,
    SphericalCap,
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

    // The pole is in the open hole, so its signed distance is positive.
    let hole_distance = multi.signed_distance(&north_pole)?;
    assert!(hole_distance.value() > 0.0);
    assert!(multi.signed_distance(&south_pole)?.value() < 0.0);

    // Both caps have the same angular radius. Only the southern cap meets
    // the multipolygon because the northern cap fits inside the hole.
    let angle = Quantity::<Radian>::new(0.1);
    let north_cap = SphericalCap::try_new(&sphere, &north_pole, angle)?;
    let south_cap = SphericalCap::try_new(&sphere, &south_pole, angle)?;
    assert!(!multi.intersects_cap(&north_cap)?);
    assert!(multi.intersects_cap(&south_cap)?);

    println!("Distance from the north pole to the hole edge: {hole_distance}");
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
