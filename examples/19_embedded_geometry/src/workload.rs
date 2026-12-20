//! Shared analytic workload for host and bare-metal consumers.

use affn::ops::{Isometry3, Rotation3, Translation3};
use affn::qtty::{unit::Meter, Quantity};
use affn::spherical::{self, Sphere};
use affn::transform::{BasisChange, RigidTransform};
use affn::{
    AxisAngle, DeriveReferenceCenter, DeriveReferenceFrame, NumericalError, Position,
    UnitQuaternion, Vector,
};
use core::f64::consts::{FRAC_1_SQRT_2, FRAC_PI_2};
use core::hint::black_box;

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Sensor;
#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Body;
#[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
struct Mount;
#[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
struct Origin;

type BodyPoint = Position<Origin, Body, Meter>;

// Absolute tolerance in the units of the asserted components (metres, radians,
// square metres). All f64 fixtures are small and away from singular thresholds.
fn near(actual: f64, expected: f64) {
    assert!((actual - expected).abs() <= 1e-12, "{actual} != {expected}");
}

pub fn run() {
    coordinates_and_transform();
    rotation_and_slerp();
    sphere();
    #[cfg(feature = "alloc")]
    {
        hermite();
        geodesic_region();
    }
    #[cfg(feature = "serde")]
    {
        let point = BodyPoint::new(black_box(1.25), -2.0, 0.5);
        let encoded = serde_json::to_vec(&point).unwrap();
        assert_eq!(
            serde_json::from_slice::<BodyPoint>(&encoded).unwrap(),
            point
        );
    }
    #[cfg(feature = "scalar-rational")]
    {
        use num_rational::Rational32;
        let half = Rational32::new(black_box(1), 2);
        let shift = Vector::<Body, Meter, Rational32>::new(half, half, half);
        assert_eq!((shift + shift).x().value(), Rational32::new(1, 1));
    }
    #[cfg(feature = "astro")]
    {
        use affn::frames::ICRS;
        let point = Position::<Origin, ICRS, Meter>::new(black_box(1.0), 0.0, 0.0);
        assert_eq!(point.x(), Quantity::<Meter>::new(1.0));
    }
}

fn coordinates_and_transform() {
    let point = Position::<Mount, Sensor, Meter, f32>::new(black_box(1.0), 0.0, 0.25);
    // Active +90° about Z maps +X to +Y. Translation is in the destination frame.
    let rotation = Rotation3::rz(Quantity::new(black_box(core::f32::consts::FRAC_PI_2))).unwrap();
    let translation = Translation3::new(2.0, -0.5, 0.0).unwrap();
    let map = RigidTransform::<Mount, Sensor, Origin, Body, Meter, f32>::new(Isometry3::new(
        rotation,
        translation,
    ));
    let mapped = map.apply(point).unwrap();
    let spherical = spherical::Position::from_cartesian(&mapped).unwrap();
    let cartesian = spherical.to_cartesian().unwrap();
    let original = map.inverse().unwrap().apply(cartesian).unwrap();

    // A few rounding steps in f32 trig and the inverse map at metre scale.
    for (actual, expected) in mapped.as_array().iter().zip([2.0, 0.5, 0.25]) {
        assert!((actual.value() - expected).abs() <= 2e-6);
    }
    for (actual, expected) in original.as_array().iter().zip(point.as_array()) {
        assert!((actual.value() - expected.value()).abs() <= 2e-6);
    }

    let invalid = Position::new(f32::NAN, 0.0, 0.0);
    assert!(matches!(
        map.apply(invalid),
        Err(NumericalError::NonFiniteInput)
    ));
}

fn rotation_and_slerp() {
    let axis = black_box([0.0, 0.0, 1.0]);
    let rotation = AxisAngle::try_new(axis, Quantity::new(black_box(FRAC_PI_2))).unwrap();
    let quaternion = rotation.to_quaternion().unwrap();
    let matrix = quaternion.to_rotation();
    assert!(matrix
        .to_quaternion()
        .unwrap()
        .rotation_eq(&quaternion, 1e-12));

    let start = BasisChange::<Sensor, Body>::new(UnitQuaternion::IDENTITY.to_rotation());
    let end = BasisChange::new(matrix);
    let midpoint = start.slerp(&end, black_box(0.5)).unwrap();
    let axis = midpoint
        .apply_vector(Vector::<Sensor, Meter>::new(1.0, 0.0, 0.0))
        .unwrap();
    near(axis.x().value(), FRAC_1_SQRT_2);
    near(axis.y().value(), FRAC_1_SQRT_2);
    near(axis.z().value(), 0.0);
    assert!(start.slerp(&end, black_box(1.25)).is_err());
}

fn sphere() {
    let sphere =
        Sphere::<Origin, Body, Meter>::try_new((), Quantity::new(black_box(10.0))).unwrap();
    let pole = sphere
        .project_radially(&BodyPoint::new(0.0, 0.0, black_box(18.0)))
        .unwrap();
    near(pole.z().value(), 10.0);
    let equator = BodyPoint::new(10.0, 0.0, 0.0);
    near(
        sphere.geodesic_distance(&pole, &equator).unwrap().value(),
        10.0 * FRAC_PI_2,
    );
}

#[cfg(feature = "alloc")]
fn hermite() {
    use affn::interpolation::{CubicHermiteTable, HermiteNode, InterpolationError};
    use affn::qtty::{unit::Second, Per};

    // Constant acceleration, with x(t) = t² metres and v(t) = 2t metres/second.
    let node = |t: f64| HermiteNode {
        abscissa: Quantity::<Second>::new(t),
        value: BodyPoint::new(t * t, 0.0, 0.0),
        derivative: Vector::<Body, Per<Meter, Second>>::new(2.0 * t, 0.0, 0.0),
    };
    let table =
        CubicHermiteTable::new([node(black_box(0.0)), node(black_box(2.0))].into()).unwrap();
    let midpoint = table.evaluate(Quantity::new(black_box(1.0))).unwrap();
    near(midpoint.value.x().value(), 1.0);
    near(midpoint.derivative.x().value(), 2.0);
    assert!(matches!(
        table.evaluate(Quantity::new(3.0)),
        Err(InterpolationError::OutOfRange { .. })
    ));
}

#[cfg(feature = "alloc")]
fn geodesic_region() {
    use affn::spherical::region::{
        GeodesicMultiPolygon, GeodesicPolygon, GeodesicRing, InteriorSelection, PointClassification,
    };

    let sphere = Sphere::<Origin, Body, Meter>::try_new((), Quantity::new(1.0)).unwrap();
    let vertices = black_box([
        BodyPoint::new(1.0, 0.0, 0.0),
        BodyPoint::new(0.0, 1.0, 0.0),
        BodyPoint::new(0.0, 0.0, 1.0),
    ]);
    let ring = GeodesicRing::try_new(&sphere, vertices, InteriorSelection::Oriented).unwrap();
    let polygon = GeodesicPolygon::try_new(ring, []).unwrap();
    let region = GeodesicMultiPolygon::try_new([polygon]).unwrap();

    // Three right angles enclose one octant of the unit sphere.
    near(region.surface_area().value(), FRAC_PI_2);
    let interior = sphere
        .project_radially(&BodyPoint::new(1.0, 1.0, 1.0))
        .unwrap();
    assert_eq!(
        region.classify(&interior).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        region.classify(&vertices[0]).unwrap(),
        PointClassification::Boundary
    );
    let exterior = BodyPoint::new(0.0, 0.0, -1.0);
    assert_eq!(
        region.classify(&exterior).unwrap(),
        PointClassification::Exterior
    );
}
