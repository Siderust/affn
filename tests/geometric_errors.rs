use affn::cartesian::{self, line_of_sight_with_distance};
use affn::ellipsoid::{Ellipsoid, HasEllipsoid, Wgs84};
use affn::ellipsoidal::{self, GeodeticError};
use affn::ops::{Rotation2, Rotation3};
use affn::{planar, DeriveReferenceCenter, DeriveReferenceFrame, NumericalError};
use qtty::{angular::Radians, units::Meter};

#[derive(Debug, Copy, Clone, PartialEq, DeriveReferenceFrame)]
struct Frame;

impl HasEllipsoid for Frame {
    type Ellipsoid = Wgs84;
}

#[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
struct Center;

#[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
#[center(params = u32)]
struct Site;

type Point = cartesian::Position<Center, Frame, Meter>;
type Geodetic = ellipsoidal::Position<Center, Frame, Meter>;

#[test]
fn normalization_validates_and_accepts_finite_extremes() {
    type Direction = cartesian::Direction<Frame>;
    assert!(matches!(
        Direction::new(0.0, -0.0, 0.0),
        Err(NumericalError::ZeroVector)
    ));
    assert!(matches!(
        Direction::new(1.0, f64::NAN, 0.0),
        Err(NumericalError::NonFiniteInput)
    ));
    assert!(matches!(
        Direction::new(0.0, 1.0, f64::INFINITY),
        Err(NumericalError::NonFiniteInput)
    ));
    for scale in [f64::from_bits(1), f64::MIN_POSITIVE, 1.0, f64::MAX] {
        let v = Direction::new(scale, scale, 0.0).unwrap();
        let p = planar::Direction::<Frame>::new(scale, scale).unwrap();
        assert!((v.dot(&v) - 1.0).abs() <= 4.0 * f64::EPSILON);
        assert!((p.x() - core::f64::consts::FRAC_1_SQRT_2).abs() <= f64::EPSILON);
        assert_eq!(v.x(), p.x());
    }
    assert!(matches!(
        planar::Direction::<Frame>::new_unit(0.0, 0.0),
        Err(NumericalError::InvalidCoordinates)
    ));
}

#[test]
fn planar_and_cartesian_positions_check_runtime_center() {
    let a = planar::Position::<Site, Frame, Meter>::new_with_params(1, 0.0, 0.0);
    let b = planar::Position::<Site, Frame, Meter>::new_with_params(2, 1.0, 0.0);
    assert!(a.checked_sub(&b).is_err());
    let c = planar::Position::<Site, Frame, Meter>::new_with_params(1, 1.0, 0.0);
    assert_eq!(c.checked_sub(&a).unwrap().x().value(), 1.0);
    let a = cartesian::Position::<Site, Frame, Meter>::new_with_params(1, 0.0, 0.0, 0.0);
    let b = cartesian::Position::<Site, Frame, Meter>::new_with_params(2, 1.0, 0.0, 0.0);
    assert!(a.checked_sub(&b).is_err());
}

#[test]
fn invalid_rotation_parameters_report_the_cause() {
    let quarter_turn = Radians::new(core::f64::consts::FRAC_PI_2);
    assert_eq!(
        Rotation3::from_axis_angle([0.0; 3], quarter_turn),
        Err(NumericalError::ZeroVector)
    );
    assert_eq!(
        Rotation3::from_axis_angle([f64::INFINITY, 0.0, 0.0], quarter_turn),
        Err(NumericalError::NonFiniteInput)
    );
    assert_eq!(
        Rotation3::rx(Radians::new(f64::NAN)),
        Err(NumericalError::NonFiniteInput)
    );
    assert_eq!(
        Rotation2::new(Radians::new(f64::INFINITY)),
        Err(NumericalError::NonFiniteInput)
    );
    assert_eq!(
        Rotation2::from_matrix([[1.0, 0.0], [0.0, -1.0]]),
        Err(NumericalError::InvalidRotation)
    );
    let rotated = Rotation3::from_axis_angle([0.0, 0.0, f64::MAX], quarter_turn)
        .unwrap()
        .apply_array([1.0, 0.0, 0.0]);
    assert!(rotated[0].abs() < f64::EPSILON);
    assert_eq!(rotated[1], 1.0);
}

#[test]
fn spherical_and_line_of_sight_handle_singularities_and_overflow() {
    let origin = Point::new(0.0, 0.0, 0.0);
    assert!(matches!(
        cartesian::line_of_sight(&origin, &origin),
        Err(NumericalError::ZeroVector)
    ));
    let position = Point::new(f64::MAX, f64::MAX, 0.0);
    assert!(matches!(
        position.to_spherical(),
        Err(NumericalError::OutOfRange)
    ));
    assert!(matches!(
        line_of_sight_with_distance(&origin, &position),
        Err(NumericalError::OutOfRange)
    ));
    let position = Point::new(-0.0, -0.0, f64::MIN_POSITIVE);
    let spherical = position.to_spherical().unwrap();
    assert_eq!(spherical.azimuth_angle().value(), 0.0);
    assert_eq!(spherical.polar_angle().value(), 90.0);
    assert_eq!(spherical.radial_distance().value(), f64::MIN_POSITIVE);
    assert!(matches!(
        Point::new(f64::NAN, 0.0, 0.0).to_spherical(),
        Err(NumericalError::NonFiniteInput)
    ));
}

#[test]
fn geodetic_inverse_rejects_nonconvergence_and_ambiguous_context() {
    assert!(matches!(
        Geodetic::from_cartesian(&Point::new(0.0, 0.0, 0.0)),
        Err(GeodeticError::AmbiguousInterior)
    ));
    assert!(matches!(
        Geodetic::from_cartesian(&Point::new(1.0, f64::NAN, 0.0)),
        Err(GeodeticError::Numerical(NumericalError::NonFiniteInput))
    ));
    let point = Point::new(50_000.0, 0.0, 50_000.0);
    match Geodetic::from_cartesian(&point) {
        Err(GeodeticError::Convergence(error)) => {
            assert_eq!(error.iterations, 5);
            assert!(error.last_residual >= 1e-14);
        }
        other => panic!("expected convergence error, got {other:?}"),
    }
}

#[test]
fn geodetic_inverse_matches_analytical_equator_and_pole() {
    let equator = Geodetic::from_cartesian(&Point::new(0.0, Wgs84::A + 10.0, 0.0)).unwrap();
    assert_eq!(equator.longitude().value(), 90.0);
    assert_eq!(equator.latitude().value(), 0.0);
    assert!((equator.ellipsoidal_height().value() - 10.0).abs() < 1e-8);
    let pole = Geodetic::from_cartesian(&Point::new(-0.0, -0.0, Wgs84::b() + 10.0)).unwrap();
    assert_eq!(pole.longitude().value(), 0.0);
    assert_eq!(pole.latitude().value(), 90.0);
    assert!((pole.ellipsoidal_height().value() - 10.0).abs() < 1e-8);
}

#[test]
fn rotations_preserve_proper_orthogonality_in_long_chains() {
    let almost_identity =
        Rotation3::try_from_matrix([[1.0 + 2.0e-8, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]])
            .unwrap();
    assert_eq!(
        almost_identity * almost_identity * almost_identity,
        Rotation3::IDENTITY
    );
    let angle = 0.001;
    let step = Rotation3::rz(Radians::new(angle)).unwrap();
    let step2 = Rotation2::new(Radians::new(angle)).unwrap();
    let (mut r, mut r2) = (Rotation3::IDENTITY, Rotation2::IDENTITY);
    let count = 20_000;
    for _ in 0..count {
        r = step * r;
        r2 = step2 * r2;
    }
    let (sin, cos) = (f64::from(count) * angle).sin_cos();
    let [x, y, z] = r.apply_array([1.0, 0.0, 0.0]);
    assert!((x - cos).abs() < 1e-12 && (y - sin).abs() < 1e-12 && z.abs() < 1e-12);
    let [x, y] = r2.apply_array([1.0, 0.0]);
    assert!((x - cos).abs() < 1e-12 && (y - sin).abs() < 1e-12);
    let [x, y, z] = r.inverse().apply_array([1.0, 0.0, 0.0]);
    assert!((x - cos).abs() < 1e-12 && (y + sin).abs() < 1e-12 && z.abs() < 1e-12);

    let m = r.as_matrix();
    for i in 0..3 {
        for j in 0..3 {
            let dot: f64 = m.iter().map(|row| row[i] * row[j]).sum();
            assert!((dot - f64::from(i == j)).abs() < 1e-12);
        }
    }
    let [[a, b, c], [d, e, f], [g, h, i]] = *m;
    let det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g);
    assert!((det - 1.0).abs() < 1e-12);
}

#[test]
fn angular_construction_preserves_units_and_rejects_invalid_coordinates() {
    use affn::spherical;
    use qtty::{DEG, M};

    type Direction = spherical::Direction<Frame>;
    type RadialPoint = spherical::Position<Center, Frame, Meter>;
    let direction = Direction::try_new(100.0 * DEG, 30.0 * DEG).unwrap();
    assert_eq!(direction.polar_angle(), 80.0 * DEG);
    assert_eq!(direction.azimuth_angle(), 210.0 * DEG);
    assert!(matches!(
        Direction::try_new(f64::NAN * DEG, 0.0 * DEG),
        Err(NumericalError::NonFiniteInput)
    ));
    assert!(matches!(
        Direction::from_canonical(91.0 * DEG, 0.0 * DEG),
        Err(NumericalError::InvalidCoordinates)
    ));
    assert!(direction.position::<Center, Meter>(-1.0 * M).is_err());
    let point = RadialPoint::new_with_params((), 0.0 * DEG, 0.0 * DEG, -2.0 * M).unwrap();
    assert_eq!(point.radial_distance(), 2.0 * M);
    assert_eq!(point.azimuth_angle(), 180.0 * DEG);
    assert!(RadialPoint::from_canonical(0.0 * DEG, 0.0 * DEG, -2.0 * M).is_err());
    assert!(Geodetic::new(0.0 * DEG, 0.0 * DEG, f64::INFINITY * M).is_err());
    assert_eq!(
        Geodetic::from_canonical(15.0 * DEG, 30.0 * DEG, -2.0 * M)
            .unwrap()
            .ellipsoidal_height(),
        -2.0 * M
    );
}

#[test]
fn rigid_maps_check_center_identity_and_translate_only_points() {
    use affn::ops::{Isometry3, Translation3};
    use affn::transform::{BasisChange, BoundRigidTransform};

    #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    struct Destination;

    type Map = BoundRigidTransform<Site, Frame, Site, Destination, Meter>;
    let rotation = Rotation3::rz(Radians::new(core::f64::consts::FRAC_PI_2)).unwrap();
    let map = Map::new(
        1,
        2,
        Isometry3::new(rotation, Translation3::new(10.0, 0.0, 0.0)),
    );
    let point = cartesian::Position::<Site, Frame, Meter>::new_with_params(1, 2.0, 0.0, 0.0);
    let out = map.apply(point).unwrap();
    assert_eq!(out.center_params(), &2);
    assert!((out.x().value() - 10.0).abs() < 1e-12 && (out.y().value() - 2.0).abs() < 1e-12);
    let wrong = cartesian::Position::<Site, Frame, Meter>::new_with_params(9, 2.0, 0.0, 0.0);
    assert!(map.apply(wrong).is_err());

    let basis = map.basis_change();
    assert_eq!(
        size_of::<BasisChange<Frame, Destination>>(),
        size_of::<Rotation3>()
    );
    let v = basis.apply_vector(cartesian::Vector::<Frame, Meter>::new(2.0, 0.0, 0.0));
    assert!(v.x().value().abs() < 1e-12 && (v.y().value() - 2.0).abs() < 1e-12);
    let d = basis.apply_direction(cartesian::Direction::<Frame>::new(1.0, 0.0, 0.0).unwrap());
    assert!(d.x().abs() < 1e-12 && (d.y() - 1.0).abs() < 1e-12);

    let incompatible = BoundRigidTransform::<Site, Destination, Site, Frame, Meter>::new(
        9,
        1,
        Isometry3::from_rotation(Rotation3::IDENTITY),
    );
    assert!(map.clone().then(incompatible).is_err());
    let inverse = map.clone().inverse();
    let original = inverse.apply(out).unwrap();
    assert_eq!(original.center_params(), &1);
    assert!((original.x().value() - 2.0).abs() < 1e-12);
    assert_eq!(
        map.then(inverse)
            .unwrap()
            .apply(point)
            .unwrap()
            .center_params(),
        &1
    );
}
