use affn::cartesian::{self, line_of_sight_with_distance, PositionError};
use affn::ellipsoid::{Ellipsoid, HasEllipsoid, Wgs84};
use affn::ellipsoidal::{self, GeodeticError};
use affn::ops::{Rotation2, Rotation3};
use affn::{planar, DeriveReferenceCenter, DeriveReferenceFrame, NumericalError};
use qtty::{angular::Radians, unit::Meter};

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
        Rotation2::from_angle(Radians::new(f64::INFINITY)),
        Err(NumericalError::NonFiniteInput)
    );
    assert_eq!(
        Rotation2::try_from_matrix([[1.0, 0.0], [0.0, -1.0]]),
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
        Err(PositionError::Numerical(NumericalError::ZeroVector))
    ));
    let position = Point::new(f64::MAX, f64::MAX, 0.0);
    assert!(matches!(
        position.to_spherical(),
        Err(NumericalError::OutOfRange)
    ));
    assert!(matches!(
        line_of_sight_with_distance(&origin, &position),
        Err(PositionError::Numerical(NumericalError::OutOfRange))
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
    let step2 = Rotation2::from_angle(Radians::new(angle)).unwrap();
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
        Isometry3::new(rotation, Translation3::new(10.0, 0.0, 0.0).unwrap()),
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
    let v = basis
        .apply_vector(cartesian::Vector::<Frame, Meter>::new(2.0, 0.0, 0.0))
        .unwrap();
    assert!(v.x().value().abs() < 1e-12 && (v.y().value() - 2.0).abs() < 1e-12);
    let d = basis.apply_direction(cartesian::Direction::<Frame>::new(1.0, 0.0, 0.0).unwrap());
    assert!(d.x().abs() < 1e-12 && (d.y() - 1.0).abs() < 1e-12);

    let incompatible = BoundRigidTransform::<Site, Destination, Site, Frame, Meter>::new(
        9,
        1,
        Isometry3::from_rotation(Rotation3::IDENTITY),
    );
    assert!(map.clone().then(incompatible).is_err());
    let inverse = map.clone().inverse().unwrap();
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

#[test]
fn translation_components_and_arithmetic_are_checked_in_both_dimensions() {
    use affn::ops::{Isometry2, Isometry3, Translation2, Translation3};
    use qtty::unit::Kilometer;

    for nonfinite in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        for axis in 0..3 {
            let mut xyz = [0.0; 3];
            xyz[axis] = nonfinite;
            assert_eq!(
                Translation3::<Meter>::from_array(xyz),
                Err(NumericalError::NonFiniteInput)
            );
        }
        for axis in 0..2 {
            let mut xy = [0.0; 2];
            xy[axis] = nonfinite;
            assert_eq!(
                Translation2::<Meter>::from_array(xy),
                Err(NumericalError::NonFiniteInput)
            );
        }
    }

    let max = f64::MAX;
    let offset3 = Translation3::<Meter>::new(max, max, 0.0).unwrap();
    let offset2 = Translation2::<Meter>::new(max, max).unwrap();
    assert_eq!(offset3.inverse().as_array(), &[-max, -max, 0.0]);
    assert_eq!((offset3 + offset3.inverse()).unwrap(), Translation3::ZERO);
    assert_eq!((offset2 + offset2.inverse()).unwrap(), Translation2::ZERO);
    assert_eq!(offset3 + offset3, Err(NumericalError::OutOfRange));
    assert_eq!(offset2 + offset2, Err(NumericalError::OutOfRange));

    let angle = Radians::new(core::f64::consts::FRAC_PI_4);
    let rigid3 = Isometry3::new(Rotation3::rz(angle).unwrap(), offset3);
    let rigid2 = Isometry2::new(Rotation2::from_angle(angle).unwrap(), offset2);
    assert_eq!(rigid3.inverse(), Err(NumericalError::OutOfRange));
    assert_eq!(rigid2.inverse(), Err(NumericalError::OutOfRange));
    assert_eq!(
        rigid3.apply_point([f64::NAN, 0.0, 0.0]),
        Err(NumericalError::NonFiniteInput)
    );
    assert_eq!(
        rigid2.apply_point([0.0, f64::INFINITY]),
        Err(NumericalError::NonFiniteInput)
    );
    assert_eq!(
        rigid3.apply_point([max, max, 0.0]),
        Err(NumericalError::OutOfRange)
    );
    assert_eq!(
        rigid2.apply_point([max, max]),
        Err(NumericalError::OutOfRange)
    );
    let identity_translation3 = Isometry3::from_translation(offset3);
    let identity_translation2 = Isometry2::from_translation(offset2);
    assert_eq!(
        identity_translation3.compose(&identity_translation3),
        Err(NumericalError::OutOfRange)
    );
    assert_eq!(
        identity_translation2.compose(&identity_translation2),
        Err(NumericalError::OutOfRange)
    );

    let large = Translation3::<Kilometer>::new(max, 0.0, 0.0).unwrap();
    assert_eq!(large.to_unit::<Meter>(), Err(NumericalError::OutOfRange));
    let tiny = Translation2::<Meter>::new(f64::from_bits(1), 0.0).unwrap();
    assert_eq!(tiny.to_unit::<Kilometer>(), Err(NumericalError::OutOfRange));
}

#[test]
fn bound_application_reports_context_and_numerical_failures_separately() {
    use affn::ops::{Isometry3, Translation3};
    use affn::transform::{BoundRigidTransform, TransformError};

    let transform = BoundRigidTransform::<Site, Frame, Site, Frame, Meter>::new(
        12,
        14,
        Isometry3::from_translation(Translation3::new(f64::MAX, 0.0, 0.0).unwrap()),
    );
    let point =
        |site, x| cartesian::Position::<Site, Frame, Meter>::new_with_params(site, x, 0.0, 0.0);
    assert!(matches!(
        transform.apply(point(13, 0.0)),
        Err(TransformError::CenterMismatch(_))
    ));
    assert!(matches!(
        transform.apply(point(12, f64::NEG_INFINITY)),
        Err(TransformError::Numerical(NumericalError::NonFiniteInput))
    ));
    assert!(matches!(
        transform.apply(point(12, f64::MAX)),
        Err(TransformError::Numerical(NumericalError::OutOfRange))
    ));
    let mapped = transform.apply(point(12, 0.0)).unwrap();
    assert_eq!(mapped.center_params(), &14);
    assert_eq!(mapped.x().value(), f64::MAX);
}

#[test]
fn directions_share_radial_position_semantics_and_keep_signed_scaling() {
    use affn::spherical;
    use qtty::{unit::Kilometer, Quantity, KM};

    let cartesian = cartesian::Direction::<Frame>::new(1.0, 1.0, 0.0).unwrap();
    let spherical: spherical::Direction<Frame> = cartesian.to_spherical();
    let planar = planar::Direction::<Frame>::new(1.0, 1.0).unwrap();
    for radius in [0.0 * KM, 2.0 * KM] {
        let c = cartesian
            .position_with_params::<Site, Kilometer>(3, radius)
            .unwrap();
        let s = spherical
            .position_with_params::<Site, Kilometer>(3, radius)
            .unwrap()
            .to_cartesian()
            .unwrap();
        let p = planar
            .position_with_params::<Site, Kilometer>(3, radius)
            .unwrap();
        assert_eq!(c.center_params(), &3);
        assert_eq!(s.center_params(), &3);
        assert_eq!(p.center_params(), &3);
        for (lhs, rhs) in c.as_array().iter().zip(s.as_array()) {
            assert!((*lhs - *rhs).value().abs() < 1e-14);
        }
        assert_eq!(p.x(), c.x());
        assert_eq!(p.y(), c.y());
    }

    for (radius, error) in [
        (-1.0, NumericalError::InvalidCoordinates),
        (f64::NAN, NumericalError::NonFiniteInput),
        (f64::INFINITY, NumericalError::NonFiniteInput),
        (f64::NEG_INFINITY, NumericalError::NonFiniteInput),
    ] {
        let radius = Quantity::<Kilometer>::new(radius);
        assert_eq!(
            cartesian.position::<Center, Kilometer>(radius).unwrap_err(),
            error
        );
        assert_eq!(
            spherical.position::<Center, Kilometer>(radius).unwrap_err(),
            error
        );
        assert_eq!(
            planar.position::<Center, Kilometer>(radius).unwrap_err(),
            error
        );
    }
    assert!(cartesian.scale(-1.0 * KM).x().value() < 0.0);
    assert!(planar.scale(-1.0 * KM).x().value() < 0.0);
}

#[test]
fn spherical_angles_retain_offsets_near_both_poles() {
    for sign in [-1.0, 1.0] {
        for offset in [1e-6_f64, 1e-9, 1e-12] {
            let horizontal = offset.sin();
            let z = sign * offset.cos();
            let direction = cartesian::Direction::<Frame>::new(horizontal, 0.0, z).unwrap();
            let spherical = direction.to_spherical();
            let expected = sign * (90.0 - offset.to_degrees());
            assert!((spherical.polar_angle().value() - expected).abs() <= 3e-14);
            assert!(spherical.polar_angle().value().abs() < 90.0);
            let back = spherical.to_cartesian().unwrap();
            assert!((back.x() - horizontal).abs() <= 4e-16);
            let point = Point::new(horizontal, 0.0, z).to_spherical().unwrap();
            assert!((point.polar_angle().value() - spherical.polar_angle().value()).abs() <= 3e-14);
        }

        let pole = cartesian::Direction::<Frame>::new(-0.0, -0.0, sign)
            .unwrap()
            .to_spherical();
        assert_eq!(pole.polar_angle().value(), sign * 90.0);
        assert_eq!(pole.azimuth_angle().value(), 0.0);
    }
    for (x, y, expected) in [
        (1.0, 1.0, 45.0),
        (-1.0, 1.0, 135.0),
        (-1.0, -1.0, 225.0),
        (1.0, -1.0, 315.0),
        (1.0, 0.0, 0.0),
    ] {
        let angles = cartesian::Direction::<Frame>::new(x, y, 0.0)
            .unwrap()
            .to_spherical();
        assert_eq!(angles.polar_angle().value(), 0.0);
        assert!((angles.azimuth_angle().value() - expected).abs() <= 6e-14);
    }
}

#[test]
fn checked_distances_share_context_and_numerical_contracts() {
    use affn::qtty::{unit::Degree, Quantity};
    use affn::spherical;

    type Cartesian = cartesian::Position<Site, Frame, Meter, f32>;
    type Planar = planar::Position<Site, Frame, Meter, f32>;
    type Spherical = spherical::Position<Site, Frame, Meter, f32>;

    let origin = Cartesian::new_with_params(1, 0.0, 0.0, 0.0);
    let target = Cartesian::new_with_params(1, 3.0, 4.0, 0.0);
    let (direction, distance) = line_of_sight_with_distance(&origin, &target).unwrap();
    let distance: Quantity<Meter, f32> = distance;
    assert_eq!(distance.value(), 5.0);
    assert!((direction.x() - 0.6).abs() <= f32::EPSILON);
    assert!((direction.y() - 0.8).abs() <= f32::EPSILON);

    let wrong_center = Cartesian::new_with_params(2, 3.0, 4.0, 0.0);
    assert!(matches!(
        cartesian::line_of_sight(&origin, &wrong_center),
        Err(PositionError::CenterMismatch(_))
    ));
    let invalid = Cartesian::new_with_params(1, f32::NAN, 0.0, 0.0);
    assert!(matches!(
        origin.try_distance_to(&invalid),
        Err(PositionError::Numerical(NumericalError::NonFiniteInput))
    ));
    let left = Cartesian::new_with_params(1, -f32::MAX, 0.0, 0.0);
    let right = Cartesian::new_with_params(1, f32::MAX, 0.0, 0.0);
    assert!(matches!(
        left.try_distance_to(&right),
        Err(PositionError::Numerical(NumericalError::OutOfRange))
    ));

    let planar_origin = Planar::new_with_params(1, 0.0, 0.0);
    let planar_target = Planar::new_with_params(1, 3.0, 4.0);
    assert_eq!(
        planar_origin.try_distance_to(&planar_target).unwrap(),
        distance
    );
    assert!(matches!(
        planar_origin.try_distance_to(&Planar::new_with_params(2, 0.0, 0.0)),
        Err(PositionError::CenterMismatch(_))
    ));
    assert!(matches!(
        planar_origin.try_distance_to(&Planar::new_with_params(1, f32::MAX, f32::MAX)),
        Err(PositionError::Numerical(NumericalError::OutOfRange))
    ));

    let point_at_pole = |center, latitude, longitude| {
        Spherical::from_canonical_with_params(
            center,
            Quantity::<Degree, f32>::new(latitude),
            Quantity::new(longitude),
            Quantity::new(1.0),
        )
        .unwrap()
    };
    let north = point_at_pole(1, 90.0, 41.0);
    let south = point_at_pole(1, -90.0, 101.0);
    assert_eq!(
        north
            .to_cartesian()
            .unwrap()
            .as_array()
            .map(Quantity::value),
        [0.0, 0.0, 1.0]
    );
    assert_eq!(north.try_distance_to(&south).unwrap().value(), 2.0);
    assert!(matches!(
        north.try_distance_to(&point_at_pole(2, 90.0, 41.0)),
        Err(PositionError::CenterMismatch(_))
    ));
}

#[test]
fn direction_separation_resolves_small_angles_in_radians() {
    use affn::qtty::{unit::Radian, Quantity};
    use affn::spherical;

    let theta = 1e-5_f32;
    let x = cartesian::Direction::<Frame, f32>::new(1.0, 0.0, 0.0).unwrap();
    let nearby = cartesian::Direction::new(theta.cos(), theta.sin(), 0.0).unwrap();
    let cartesian_angle: Quantity<Radian, f32> = x.angular_separation(&nearby);
    assert!((cartesian_angle.value() - theta).abs() <= 2.0 * f32::EPSILON * theta);
    assert_eq!(x.angular_separation(&(-x)).value(), core::f32::consts::PI);

    let equator =
        spherical::Direction::<Frame, f32>::try_from_canonical(Quantity::zero(), Quantity::zero())
            .unwrap();
    let east =
        spherical::Direction::try_from_canonical(Quantity::zero(), Quantity::new(90.0)).unwrap();
    let spherical_angle: Quantity<Radian, f32> = equator.angular_separation(&east);
    assert!((spherical_angle.value() - core::f32::consts::FRAC_PI_2).abs() <= f32::EPSILON);
}

#[test]
fn static_distances_agree_with_displacements_across_scalar_ranges() {
    type Cartesian32 = cartesian::Position<Center, Frame, Meter, f32>;
    type Planar64 = planar::Position<Center, Frame, Meter, f64>;

    let origin = Cartesian32::new(0.0, 0.0, 0.0);
    assert_eq!(origin.distance_to(&origin).value(), 0.0);
    for scale in [f32::MIN_POSITIVE, 1.0, f32::MAX / 16.0] {
        let target = Cartesian32::new(2.0 * scale, 3.0 * scale, 6.0 * scale);
        let distance = origin.distance_to(&target);
        assert_eq!(distance, (origin - target).magnitude());
        // The 2-3-6 right-angled components have norm 7, independently of scale.
        assert!((distance.value() / scale - 7.0).abs() <= 8.0 * f32::EPSILON);
    }

    let origin = Planar64::new(0.0, 0.0);
    assert_eq!(origin.distance_to(&origin).value(), 0.0);
    for scale in [f64::MIN_POSITIVE, 1.0, f64::MAX / 16.0] {
        let target = Planar64::new(3.0 * scale, 4.0 * scale);
        let distance = origin.distance_to(&target);
        assert_eq!(distance, (origin - target).magnitude());
        assert!((distance.value() / scale - 5.0).abs() <= 8.0 * f64::EPSILON);
    }
}

#[test]
fn ordinary_distance_and_center_checked_sub_use_scalar_arithmetic() {
    let a = Point::new(-f64::MAX, 0.0, 0.0);
    let b = Point::new(f64::MAX, 0.0, 0.0);

    assert_eq!(a.distance_to(&b).value(), f64::INFINITY);
    assert_eq!(a.checked_sub(&b).unwrap().x().value(), f64::NEG_INFINITY);
    assert!(matches!(
        a.try_distance_to(&b),
        Err(PositionError::Numerical(NumericalError::OutOfRange))
    ));
}
