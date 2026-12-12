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
    assert_eq!(spherical.azimuth.value(), 0.0);
    assert_eq!(spherical.polar.value(), 90.0);
    assert_eq!(spherical.distance.value(), f64::MIN_POSITIVE);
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
    assert_eq!(equator.lon.value(), 90.0);
    assert_eq!(equator.lat.value(), 0.0);
    assert!((equator.height.value() - 10.0).abs() < 1e-8);
    let pole = Geodetic::from_cartesian(&Point::new(-0.0, -0.0, Wgs84::b() + 10.0)).unwrap();
    assert_eq!(pole.lon.value(), 0.0);
    assert_eq!(pole.lat.value(), 90.0);
    assert!((pole.height.value() - 10.0).abs() < 1e-8);
}
