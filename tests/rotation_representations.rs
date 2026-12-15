use affn::cartesian::Vector;
use affn::transform::BasisChange;
use affn::{
    AxisAngle, DeriveReferenceFrame, Isometry3, NumericalError, Rotation3, Translation3,
    UnitQuaternion,
};
use qtty::{length::Meter, Quantity, Transcendental};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Body;
#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Inertial;
#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Camera;

fn near<S: Transcendental>(actual: [S; 3], expected: [S; 3], tolerance: S) {
    for (a, b) in actual.into_iter().zip(expected) {
        assert!((a - b).abs() <= tolerance, "{actual:?} != {expected:?}");
    }
}

fn round_trips<S: Transcendental>(epsilon: S) {
    let cast = S::from_f64;
    let tol = cast(24.0) * epsilon;
    let pi = cast(core::f64::consts::PI);
    let half_pi = pi / cast(2.0);
    let vector = [cast(0.3), cast(-0.2), cast(0.7)];
    let typed = Vector::<Body, Meter, S>::from_array(vector.map(Quantity::new));
    let identity = AxisAngle::try_new([S::ZERO; 3], Quantity::new(S::ZERO)).unwrap();
    assert_eq!(identity.axis(), AxisAngle::<S>::IDENTITY.axis());

    for axis in [
        [S::ONE, S::ZERO, S::ZERO],
        [S::ZERO, S::ONE, S::ZERO],
        [S::ZERO, S::ZERO, S::ONE],
        [cast(2.0), cast(-3.0), cast(5.0)],
        [cast(-3.0), cast(5.0), cast(2.0)],
        [cast(5.0), cast(2.0), cast(-3.0)],
    ] {
        for angle in [
            S::ZERO,
            epsilon * epsilon,
            half_pi,
            pi - epsilon * cast(4.0),
            pi,
            pi + epsilon * cast(4.0),
            cast(-1.0) * half_pi,
            cast(-8.1),
        ] {
            let axis_angle = AxisAngle::try_new(axis, Quantity::new(angle)).unwrap();
            let dcm = axis_angle.to_rotation();
            let q = axis_angle.to_quaternion().unwrap();
            let minus_q =
                UnitQuaternion::try_from_components(q.components().map(|value| S::ZERO - value))
                    .unwrap();
            assert!(q.rotation_eq(&minus_q, tol));
            assert!(q.rotation_eq(&dcm.to_quaternion().unwrap(), tol));
            let recovered = q.to_axis_angle();
            let recovered_angle = recovered.angle().value();
            assert!(recovered_angle >= S::ZERO && recovered_angle <= pi);
            assert!(q.rotation_eq(&recovered.to_quaternion().unwrap(), tol));
            assert_eq!(recovered.axis(), minus_q.to_axis_angle().axis());

            let expected = dcm.apply_array(vector);
            near(
                q.try_apply_vec(typed)
                    .unwrap()
                    .as_array()
                    .map(Quantity::value),
                expected,
                tol,
            );
            near(
                axis_angle
                    .try_apply_vec(typed)
                    .unwrap()
                    .as_array()
                    .map(Quantity::value),
                expected,
                tol,
            );
            near(
                dcm.to_axis_angle()
                    .unwrap()
                    .to_rotation()
                    .apply_array(vector),
                expected,
                tol,
            );
            near(q.inverse().to_rotation().apply_array(expected), vector, tol);
            near(
                axis_angle.inverse().to_rotation().apply_array(expected),
                vector,
                tol,
            );
            near(dcm.inverse().apply_array(expected), vector, tol);
            let norm_squared = |v: [S; 3]| v.into_iter().fold(S::ZERO, |sum, x| sum + x * x);
            assert!((norm_squared(expected) - norm_squared(vector)).abs() <= tol);

            if angle == epsilon * epsilon {
                // Absolute round-trip tolerances could otherwise hide a lost rotation.
                assert!((recovered_angle / angle - S::ONE).abs() <= tol);
            }
        }
    }

    // Independent right-hand quarter-turn fixtures for the convention and order.
    let x = Rotation3::rx(Quantity::new(half_pi)).unwrap();
    let y = Rotation3::ry(Quantity::new(half_pi)).unwrap();
    let z = Rotation3::rz(Quantity::new(half_pi)).unwrap();
    let x_axis = [S::ONE, S::ZERO, S::ZERO];
    let y_axis = [S::ZERO, S::ONE, S::ZERO];
    let z_axis = [S::ZERO, S::ZERO, S::ONE];
    let qx = x.to_quaternion().unwrap();
    let qy = y.to_quaternion().unwrap();
    let qz = z.to_quaternion().unwrap();
    near(qz.to_rotation().apply_array(x_axis), y_axis, tol);
    near(
        qx.compose(&qz).to_rotation().apply_array(x_axis),
        z_axis,
        tol,
    );
    near(x.compose(&z).apply_array(x_axis), z_axis, tol);
    assert!(qx
        .compose(&qy)
        .compose(&qz)
        .rotation_eq(&qx.compose(&qy.compose(&qz)), tol));
    let ax = x.to_axis_angle().unwrap();
    let az = z.to_axis_angle().unwrap();
    near(
        ax.compose(&az).unwrap().to_rotation().apply_array(x_axis),
        z_axis,
        tol,
    );

    let mut accumulated = UnitQuaternion::<S>::IDENTITY;
    for _ in 0..2048 {
        accumulated = accumulated.compose(&qz);
        let norm = accumulated
            .components()
            .into_iter()
            .fold(S::ZERO, |sum, v| sum + v * v);
        assert!((norm - S::ONE).abs() <= cast(4.0) * epsilon);
    }
}

#[test]
fn round_trips_and_algebra_f64() {
    round_trips(f64::EPSILON);
}

#[test]
fn round_trips_and_algebra_f32() {
    round_trips(f32::EPSILON);
}

#[test]
fn validation_and_extreme_scales() {
    assert_eq!(
        UnitQuaternion::<f64>::try_from_components([0.0; 4]).unwrap_err(),
        NumericalError::ZeroVector
    );
    assert_eq!(
        AxisAngle::try_new([0.0; 3], Quantity::new(1.0)).unwrap_err(),
        NumericalError::ZeroVector
    );
    for invalid in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            UnitQuaternion::try_from_components([invalid, 0.0, 0.0, 0.0]).unwrap_err(),
            NumericalError::NonFiniteInput
        );
        assert_eq!(
            AxisAngle::try_new([invalid, 0.0, 0.0], Quantity::new(0.0)).unwrap_err(),
            NumericalError::NonFiniteInput
        );
        assert_eq!(
            AxisAngle::try_new([1.0, 0.0, 0.0], Quantity::new(invalid)).unwrap_err(),
            NumericalError::NonFiniteInput
        );
        let mut matrix = *Rotation3::IDENTITY.as_matrix();
        matrix[0][1] = invalid;
        assert_eq!(
            Rotation3::try_from_matrix(matrix),
            Err(NumericalError::NonFiniteInput)
        );
    }

    for matrix in [
        [[-1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
        [[1.0, 0.01, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
        [[0.0; 3]; 3],
        [[f64::MAX; 3]; 3],
    ] {
        assert_eq!(
            Rotation3::try_from_matrix(matrix),
            Err(NumericalError::InvalidRotation)
        );
    }
    let quarter_turn =
        Rotation3::try_from_matrix([[0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 1.0]]).unwrap();
    let half_turn = UnitQuaternion::try_from_components([-0.0, -1.0, 0.0, 0.0]).unwrap();
    assert_eq!(half_turn.to_axis_angle().axis(), [1.0, 0.0, 0.0]);
    assert_eq!(
        half_turn.to_axis_angle().angle().value(),
        core::f64::consts::PI
    );
    let min = f64::from_bits(1);
    for scale in [min, f64::MAX] {
        let q = UnitQuaternion::try_from_components([scale, 0.0, 0.0, scale]).unwrap();
        assert!(q.rotation_eq(&quarter_turn.to_quaternion().unwrap(), 2.0 * f64::EPSILON));
        let z = AxisAngle::try_new(
            [0.0, 0.0, scale],
            Quantity::new(core::f64::consts::FRAC_PI_2),
        )
        .unwrap();
        near(
            z.to_rotation().apply_array([1.0, 0.0, 0.0]),
            [0.0, 1.0, 0.0],
            f64::EPSILON,
        );
    }
    let tiny = AxisAngle::try_new([1.0, 0.0, 0.0], Quantity::new(min)).unwrap();
    assert_eq!(
        tiny.to_quaternion().unwrap_err(),
        NumericalError::OutOfRange
    );
    assert_eq!(tiny.to_rotation().as_matrix()[2][1], min);
    assert_eq!(
        tiny.to_rotation().to_quaternion().unwrap_err(),
        NumericalError::OutOfRange
    );

    assert_eq!(
        tiny.to_rotation().to_axis_angle().unwrap().angle().value(),
        min
    );
    assert_eq!(
        UnitQuaternion::try_from_components([f64::MAX, min, 0.0, 0.0]).unwrap_err(),
        NumericalError::OutOfRange,
    );

    let q = quarter_turn.to_quaternion().unwrap();
    assert!(!q.rotation_eq(&q, f64::INFINITY));
    assert!(!q.rotation_eq(&q, -1.0));
    assert_eq!(
        q.try_apply_vec(Vector::<Body, Meter>::new(f64::NAN, 1.0, 0.0))
            .unwrap_err(),
        NumericalError::NonFiniteInput
    );
    let diagonal = Rotation3::rz(Quantity::new(core::f64::consts::FRAC_PI_4))
        .unwrap()
        .to_quaternion()
        .unwrap();
    assert_eq!(
        diagonal
            .try_apply_vec(Vector::<Body, Meter>::new(f64::MAX, f64::MAX, 0.0))
            .unwrap_err(),
        NumericalError::OutOfRange
    );
}

#[test]
fn typed_basis_change_and_isometry() {
    let q = UnitQuaternion::try_from_components([1.0, 0.0, 0.0, 1.0]).unwrap();
    let map = BasisChange::<Body, Inertial>::new(q.to_rotation());
    let camera_map = BasisChange::<Inertial, Camera>::new(Rotation3::IDENTITY);
    let input = Vector::<Body, Meter>::new(2.0, 0.0, 0.0);
    let camera: Vector<Camera, Meter> = map.then(camera_map).apply_vector(input).unwrap();
    near(
        camera.as_array().map(Quantity::value),
        [0.0, 2.0, 0.0],
        1e-14,
    );

    assert!(q.rotation_eq(&map.rotation().to_quaternion().unwrap(), 1e-14));
    let round_trip = map
        .inverse()
        .apply_vector(map.apply_vector(input).unwrap())
        .unwrap();
    near(
        round_trip.as_array().map(Quantity::value),
        [2.0, 0.0, 0.0],
        1e-14,
    );

    let rigid = Isometry3::<Meter>::new(map.rotation(), Translation3::new(3.0, 4.0, 5.0).unwrap());
    near(
        rigid.apply_vector([2.0, 0.0, 0.0]).unwrap(),
        [0.0, 2.0, 0.0],
        1e-14,
    );
    near(
        rigid.apply_point([2.0, 0.0, 0.0]).unwrap(),
        [3.0, 6.0, 5.0],
        1e-14,
    );
}

#[test]
fn independent_hamilton_matrix_fixture() {
    // Exact rational coefficients for the Hamilton quaternion (1, 2, 3, 4)/√30.
    let expected = [[-20.0, 4.0, 22.0], [20.0, -10.0, 20.0], [10.0, 28.0, 4.0]]
        .map(|row| row.map(|v| v / 30.0));
    let q = UnitQuaternion::try_from_components([1.0, 2.0, 3.0, 4.0]).unwrap();
    let dcm = Rotation3::try_from_matrix(expected).unwrap();
    for (&actual, expected) in q.to_rotation().as_matrix().iter().zip(expected) {
        near(actual, expected, 4.0 * f64::EPSILON);
    }
    assert!(q.rotation_eq(&dcm.to_quaternion().unwrap(), 4.0 * f64::EPSILON));
}

#[test]
fn deterministic_orientation_sweep() {
    // Sweep changing axes with distinct angular frequencies across multiple turns.
    for index in 1..=256 {
        let t = f64::from(index) / 17.0;
        let axis = [(2.0 * t).cos(), (3.0 * t).sin(), (5.0 * t).cos()];
        let rotation = AxisAngle::try_new(axis, Quantity::new(t - 7.5)).unwrap();
        let dcm = rotation.to_rotation();
        let q = rotation.to_quaternion().unwrap();
        assert!(q.rotation_eq(&dcm.to_quaternion().unwrap(), 16.0 * f64::EPSILON));
        let recovered = dcm.to_axis_angle().unwrap().to_rotation();
        for (&actual, &expected) in recovered.as_matrix().iter().zip(dcm.as_matrix()) {
            near(actual, expected, 24.0 * f64::EPSILON);
        }
    }
}

fn subnormal_conversions<S: Transcendental>(quantum: S, min_normal: S) {
    let cast = S::from_f64;
    let pi = cast(core::f64::consts::PI);
    let principal = AxisAngle::try_new(
        [S::ONE, S::ZERO, S::ZERO],
        Quantity::new(cast(3.0) * quantum),
    )
    .unwrap();
    assert_eq!(
        principal
            .to_rotation()
            .to_axis_angle()
            .unwrap()
            .angle()
            .value(),
        cast(3.0) * quantum
    );
    let tiny_quaternion =
        UnitQuaternion::try_from_components([S::ONE, quantum, quantum, S::ZERO]).unwrap();
    assert_eq!(
        tiny_quaternion.to_axis_angle().angle().value(),
        cast(3.0) * quantum
    );
    for axis in [
        [S::ONE, S::ZERO, S::ZERO],
        [cast(1.0), cast(1.0), cast(1.0)],
        [cast(1.0), cast(-2.0), cast(1024.0)],
    ] {
        for sign in [S::ONE, cast(-1.0)] {
            for magnitude in [
                quantum,
                cast(2.0) * quantum,
                cast(3.0) * quantum,
                cast(17.0) * quantum,
                min_normal - quantum,
                min_normal,
                min_normal + quantum,
            ] {
                let angle = magnitude * sign;
                let input = AxisAngle::try_new(axis, Quantity::new(angle)).unwrap();
                let [x, y, z] = input.axis();
                let dcm = input.to_rotation();
                let [[_, _, _], [d, _, _], [g, h, _]] = *dcm.as_matrix();
                let encoded = [h, S::ZERO - g, d];
                near(encoded, [x * angle, y * angle, z * angle], S::ZERO);
                let recovered = dcm.to_axis_angle().unwrap();
                assert!(recovered.angle().value() > S::ZERO);
                let restored = recovered.to_rotation();
                for (&actual, &expected) in restored.as_matrix().iter().zip(dcm.as_matrix()) {
                    near(actual, expected, quantum);
                }
                let half = input.axis().map(|v| (v / cast(2.0)) * angle);
                match input.to_quaternion() {
                    Ok(q) => {
                        assert_ne!(half, [S::ZERO; 3]);
                        assert_eq!(q.components()[1..], half);
                        assert!(q.to_axis_angle().angle().value() > S::ZERO);
                    }
                    Err(error) => {
                        assert_eq!(error, NumericalError::OutOfRange);
                        assert_eq!(half, [S::ZERO; 3]);
                    }
                }
                let dcm_half = encoded.map(|v| v / cast(2.0));
                match dcm.to_quaternion() {
                    Ok(q) => assert_eq!(q.components()[1..], dcm_half),
                    Err(error) => {
                        assert_eq!(error, NumericalError::OutOfRange);
                        assert_eq!(dcm_half, [S::ZERO; 3]);
                    }
                }
            }
        }
        for angle in [pi - cast(1e-6), pi, pi + cast(1e-6)] {
            let rotation = AxisAngle::try_new(axis, Quantity::new(angle))
                .unwrap()
                .to_rotation();
            assert!(rotation.to_axis_angle().unwrap().angle().value() > cast(3.0));
            assert!(rotation.to_quaternion().is_ok());
        }
    }
}

#[test]
fn subnormal_rotations_f32_and_f64() {
    subnormal_conversions(f32::from_bits(1), f32::MIN_POSITIVE);
    subnormal_conversions(f64::from_bits(1), f64::MIN_POSITIVE);
}

fn long_composition<S: Transcendental>(epsilon: S) {
    let cast = S::from_f64;
    let angle = cast(0.001);
    let step =
        AxisAngle::try_new([cast(1.0), cast(-2.0), cast(3.0)], Quantity::new(angle)).unwrap();
    let q = step.to_quaternion().unwrap();
    let mut accumulated = UnitQuaternion::IDENTITY;
    for _ in 0..4096 {
        accumulated = q.compose(&accumulated);
        let norm = accumulated
            .components()
            .into_iter()
            .fold(S::ZERO, |sum, v| sum + v * v);
        assert!((norm - S::ONE).abs() <= cast(4.0) * epsilon);
    }
    let expected = AxisAngle::try_new(step.axis(), Quantity::new(angle * cast(4096.0)))
        .unwrap()
        .to_quaternion()
        .unwrap();
    assert!(accumulated.rotation_eq(&expected, cast(4096.0) * epsilon));
    assert!(accumulated
        .compose(&accumulated.inverse())
        .rotation_eq(&UnitQuaternion::IDENTITY, cast(4.0) * epsilon,));
}

#[test]
fn long_composition_f32_and_f64() {
    long_composition(f32::EPSILON);
    long_composition(f64::EPSILON);
}
