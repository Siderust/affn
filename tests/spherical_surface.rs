use affn::cartesian::{Position, PositionError};
use affn::qtty::{
    unit::{Kilometer, Meter},
    Quantity,
};
use affn::spherical::Sphere;
use affn::{DeriveReferenceFrame, NumericalError, ReferenceCenter};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Axes;

type Point = Position<(), Axes, Meter>;
type Surface = Sphere<(), Axes, Meter>;

fn sphere(radius: f64) -> Surface {
    Surface::try_new((), Quantity::new(radius)).unwrap()
}

// A small allowance for normalized directions, atan2, and the final product.
// Scale by the expected radius or angle, as appropriate to the tested identity.
const ROUNDING: f64 = 16.0 * f64::EPSILON;

fn close(actual: f64, expected: f64, scale: f64) {
    assert!(
        (actual - expected).abs() <= ROUNDING * scale,
        "{actual:e} versus {expected:e}, scale {scale:e}"
    );
}

#[test]
fn projects_inside_outside_and_on_surface_with_correct_normal_and_nadir() {
    let surface = sphere(10.0);
    // The 3-4-5 triangle yields the analytical unit radial (3/5, -4/5, 0).
    for factor in [0.25, 2.0, 3.0] {
        let point = Point::new(3.0 * factor, -4.0 * factor, 0.0);
        let projected = surface.project_radially(&point).unwrap();
        let repeated = surface.project_radially(&projected).unwrap();
        close(projected.x().value(), 6.0, 10.0);
        close(projected.y().value(), -8.0, 10.0);
        assert_eq!(projected.z().value(), 0.0);
        close(projected.distance().value(), 10.0, 10.0);
        for (first, second) in projected.as_array().iter().zip(repeated.as_array()) {
            close(first.value(), second.value(), 10.0);
        }

        let normal = surface.outward_normal(&projected).unwrap();
        let nadir = surface.nadir(&projected).unwrap();
        close(normal.x(), 0.6, 1.0);
        close(normal.y(), -0.8, 1.0);
        assert_eq!(normal.z(), 0.0);
        close(normal.dot(&normal), 1.0, 1.0);
        close(normal.dot(&nadir), -1.0, 1.0);
    }
}

#[test]
fn distances_at_coincident_orthogonal_and_antipodal_points() {
    let surface = sphere(2.0);
    let from = Point::new(2.0, 0.0, 0.0);
    assert_eq!(
        surface.geodesic_distance(&from, &from).unwrap().value(),
        0.0
    );
    let north = Point::new(0.0, 0.0, 2.0);
    let opposite = Point::new(-2.0, 0.0, 0.0);
    close(
        surface.geodesic_distance(&from, &north).unwrap().value(),
        core::f64::consts::PI,
        2.0,
    );
    close(
        surface.geodesic_distance(&from, &opposite).unwrap().value(),
        core::f64::consts::TAU,
        2.0,
    );
}

#[test]
fn near_coincident_and_antipodal_separations_keep_small_angle_information() {
    let surface = sphere(1.0);
    let reference = Point::new(1.0, 0.0, 0.0);
    // For these separations cos(δ) rounds to 1 and sin(δ) rounds to δ.
    // The 1e-200 case also detects a norm that loses the squared cross product.
    for delta in [1e-10, 1e-200] {
        let nearby = Point::new(1.0, delta, 0.0);
        let distance = surface.geodesic_distance(&reference, &nearby).unwrap();
        close(distance.value(), delta, delta);
    }
    let delta = 1e-10;
    let nearly_opposite = Point::new(-1.0, delta, 0.0);
    let distance = surface
        .geodesic_distance(&reference, &nearly_opposite)
        .unwrap();
    close(distance.value(), core::f64::consts::PI - delta, 1.0);
}

#[test]
fn great_circle_metric_and_rotation_invariance() {
    let surface = sphere(7.0);
    // Uniform angular samples on a known great circle, with R·min(δ, 2π−δ)
    // as an independent distance oracle. Rotate 90° about x, then use a
    // 3-4-5 rotation around z to take the samples off the coordinate axes.
    let points: Vec<_> = (0..24)
        .map(|index| {
            let angle = f64::from(index) * core::f64::consts::TAU / 24.0;
            let (sin, cos) = angle.sin_cos();
            (
                Point::new(7.0 * cos, 7.0 * sin, 0.0),
                Point::new(4.2 * cos, 5.6 * cos, 7.0 * sin),
            )
        })
        .collect();
    let distance = |a, b| surface.geodesic_distance(a, b).unwrap().value();
    for (i, (a, rotated_a)) in points.iter().enumerate() {
        for (j, (b, rotated_b)) in points.iter().enumerate() {
            let steps = i.abs_diff(j);
            let expected = 7.0 * core::f64::consts::TAU * steps.min(24 - steps) as f64 / 24.0;
            let ab = distance(a, b);
            assert_eq!(ab == 0.0, i == j);
            assert!(ab >= 0.0);
            close(ab, expected, 7.0);
            close(ab, distance(b, a), 7.0);
            close(ab, distance(rotated_a, rotated_b), 7.0);
            for (c, _) in &points {
                assert!(ab <= distance(a, c) + distance(c, b) + 7.0 * ROUNDING);
            }
        }
    }
}

#[test]
fn equivalent_units_give_equivalent_projection_and_distance() {
    let kilometers = Sphere::<(), Axes, Kilometer>::try_new((), Quantity::new(2.0)).unwrap();
    let meters = sphere(kilometers.radius().try_to::<Meter>().unwrap().value());
    let a_m = Point::new(0.0, 0.0, 1000.0);
    let b_m = Point::new(3000.0, 0.0, 0.0);
    let a_km = kilometers
        .project_radially(&a_m.try_to_unit().unwrap())
        .unwrap();
    let b_km = kilometers
        .project_radially(&b_m.try_to_unit().unwrap())
        .unwrap();
    let a_m = meters.project_radially(&a_m).unwrap();
    let b_m = meters.project_radially(&b_m).unwrap();
    assert_eq!(a_km.try_to_unit::<Meter>().unwrap(), a_m);
    assert_eq!(b_km.try_to_unit::<Meter>().unwrap(), b_m);
    let arc_km = kilometers.geodesic_distance(&a_km, &b_km).unwrap();
    let arc_m = meters.geodesic_distance(&a_m, &b_m).unwrap();
    close(
        arc_km.try_to::<Meter>().unwrap().value(),
        arc_m.value(),
        2000.0,
    );
}

#[test]
fn f32_projection_normal_and_distance_keep_their_scalar() {
    let surface = Sphere::<(), Axes, Meter, f32>::try_new((), Quantity::new(2.0)).unwrap();
    let inside = Position::new(0.0_f32, 0.3, 0.4);
    let from = surface.project_radially(&inside).unwrap();
    let to = Position::new(2.0_f32, 0.0, 0.0);
    let normal = surface.outward_normal(&from).unwrap();
    let length: Quantity<Meter, f32> = surface.geodesic_distance(&from, &to).unwrap();
    let allowance = 16.0 * f32::EPSILON;
    assert!((from.distance().value() - 2.0).abs() <= 2.0 * allowance);
    assert!((normal.y() - 0.6).abs() <= allowance);
    assert!((normal.z() - 0.8).abs() <= allowance);
    assert!((length.value() - core::f32::consts::PI).abs() <= 2.0 * allowance);
    let near = Position::new(2.0_f32, 2.0e-5, 0.0);
    let small: Quantity<Meter, f32> = surface.geodesic_distance(&to, &near).unwrap();
    assert!((small.value() - 2.0e-5).abs() <= 2.0e-5 * allowance);
}

#[test]
fn invalid_radius_center_nonfinite_and_off_surface_contracts() {
    use NumericalError::{InvalidCoordinates, NonFiniteInput, ZeroVector};
    for radius in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(matches!(
            Surface::try_new((), Quantity::new(radius)),
            Err(NonFiniteInput)
        ));
    }
    for radius in [-1.0, -0.0, 0.0] {
        assert!(matches!(
            Surface::try_new((), Quantity::new(radius)),
            Err(InvalidCoordinates)
        ));
    }
    let surface = sphere(1.0);
    let on = Point::new(1.0, 0.0, 0.0);
    for (point, expected) in [
        (Point::new(-0.0, 0.0, -0.0), ZeroVector),
        (Point::new(0.0, f64::NAN, 1.0), NonFiniteInput),
        (Point::new(f64::INFINITY, 0.0, 0.0), NonFiniteInput),
        (Point::new(1.0, 0.0, f64::NEG_INFINITY), NonFiniteInput),
    ] {
        assert!(
            matches!(surface.project_radially(&point), Err(PositionError::Numerical(e)) if e == expected)
        );
        assert!(
            matches!(surface.outward_normal(&point), Err(PositionError::Numerical(e)) if e == expected)
        );
        assert!(
            matches!(surface.geodesic_distance(&on, &point), Err(PositionError::Numerical(e)) if e == expected)
        );
    }
    for off in [Point::new(0.9, 0.0, 0.0), Point::new(1.1, 0.0, 0.0)] {
        assert!(matches!(
            surface.outward_normal(&off),
            Err(PositionError::Numerical(InvalidCoordinates))
        ));
        assert!(matches!(
            surface.nadir(&off),
            Err(PositionError::Numerical(InvalidCoordinates))
        ));
        assert!(matches!(
            surface.geodesic_distance(&off, &on),
            Err(PositionError::Numerical(InvalidCoordinates))
        ));
    }
    let roundoff = Point::new(1.0 + f64::EPSILON, 0.0, 0.0);
    assert!(surface.outward_normal(&roundoff).is_ok());
    let beyond = Point::new(1.0 + 9.0 * f64::EPSILON, 0.0, 0.0);
    assert!(matches!(
        surface.outward_normal(&beyond),
        Err(PositionError::Numerical(InvalidCoordinates))
    ));
}

#[derive(Debug, Copy, Clone)]
struct Site;

impl ReferenceCenter for Site {
    type Params = u32;

    fn center_name() -> &'static str {
        "site"
    }
}

#[test]
fn runtime_center_is_checked_even_when_distance_operands_share_a_wrong_center() {
    let surface = Sphere::<Site, Axes, Meter>::try_new(42, Quantity::new(1.0)).unwrap();
    let correct = Position::new_with_params(42, 2.0, 0.0, 0.0);
    let projected = surface.project_radially(&correct).unwrap();
    assert_eq!(projected.center_params(), surface.center_params());
    let wrong = Position::new_with_params(43, 1.0, 0.0, 0.0);
    assert!(matches!(
        surface.project_radially(&wrong),
        Err(PositionError::CenterMismatch(_))
    ));
    assert!(matches!(
        surface.outward_normal(&wrong),
        Err(PositionError::CenterMismatch(_))
    ));
    assert!(matches!(
        surface.nadir(&wrong),
        Err(PositionError::CenterMismatch(_))
    ));
    assert!(matches!(
        surface.geodesic_distance(&projected, &wrong),
        Err(PositionError::CenterMismatch(_))
    ));
    assert!(matches!(
        surface.geodesic_distance(&wrong, &wrong),
        Err(PositionError::CenterMismatch(_))
    ));
}

#[test]
fn extreme_scales_keep_representable_results_and_reject_unrepresentable_ones() {
    let tiny = f64::from_bits(1);
    let ordinary = sphere(1.0);
    let diagonal = core::f64::consts::FRAC_1_SQRT_2;
    for component in [tiny, f64::MAX] {
        let point = Point::new(component, component, 0.0);
        let projected = ordinary.project_radially(&point).unwrap();
        close(projected.x().value(), diagonal, 1.0);
        close(projected.y().value(), diagonal, 1.0);
    }

    let min_sphere = sphere(tiny);
    let x = min_sphere
        .project_radially(&Point::new(f64::MAX, 0.0, 0.0))
        .unwrap();
    assert_eq!(x.x().value(), tiny);
    assert_eq!(
        min_sphere.outward_normal(&x).unwrap().as_array(),
        [1.0, 0.0, 0.0]
    );
    for point in [Point::new(1.0, 1.0, 1.0), Point::new(1.0, 0.4, 0.0)] {
        assert!(matches!(
            min_sphere.project_radially(&point),
            Err(PositionError::Numerical(NumericalError::OutOfRange))
        ));
    }

    let max_sphere = sphere(f64::MAX);
    let big = max_sphere
        .project_radially(&Point::new(tiny, tiny, 0.0))
        .unwrap();
    close(big.x().value() / f64::MAX, diagonal, 1.0);
    assert!(max_sphere.outward_normal(&big).is_ok());
    let x = Point::new(f64::MAX, 0.0, 0.0);
    let opposite = Point::new(-f64::MAX, 0.0, 0.0);
    assert!(matches!(
        max_sphere.geodesic_distance(&x, &opposite),
        Err(PositionError::Numerical(NumericalError::OutOfRange))
    ));
    let near = Point::new(f64::MAX, f64::MAX * 1.0e-6, 0.0);
    let near = max_sphere.project_radially(&near).unwrap();
    let arc = max_sphere.geodesic_distance(&x, &near).unwrap();
    // atan(δ) differs from δ by less than δ³/3.
    assert!((arc.value() / f64::MAX - 1.0e-6).abs() <= 4.0e-19);
}
