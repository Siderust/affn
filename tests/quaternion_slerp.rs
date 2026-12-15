//! Independent verification of shortest-path quaternion SLERP.

use affn::cartesian::Vector;
use affn::transform::BasisChange;
use affn::{AxisAngle, DeriveReferenceFrame, NumericalError, Rotation3, UnitQuaternion};
use qtty::{angular::Radians, length::Meter, Quantity, Transcendental};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Body;
#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Inertial;
#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Camera;

fn cast<S: Transcendental>(value: f64) -> S {
    S::from_f64(value)
}

fn axis_angle_quat<S: Transcendental>(axis: [f64; 3], angle: f64) -> UnitQuaternion<S> {
    AxisAngle::try_new(axis.map(cast::<S>), Quantity::new(cast(angle)))
        .unwrap()
        .to_quaternion()
        .unwrap()
}

fn quat_norm<S: Transcendental>(q: &UnitQuaternion<S>) -> S {
    q.components()
        .into_iter()
        .fold(S::ZERO, |sum, v| sum + v * v)
        .sqrt()
}

fn assert_unit<S: Transcendental>(q: &UnitQuaternion<S>, tol: S) {
    assert!(
        (quat_norm(q) - S::ONE).abs() <= tol,
        "norm={}",
        quat_norm(q)
    );
}

fn slerp_suite<S: Transcendental>(epsilon: S) {
    let cast = cast::<S>;
    let component_tol = cast(48.0) * epsilon;
    let angle_tol = cast(64.0) * epsilon;
    let pi = cast(core::f64::consts::PI);
    let half_pi = pi / cast(2.0);

    // Exact endpoints preserve caller signs.
    let start = axis_angle_quat::<S>([0.0, 0.0, 1.0], 0.0);
    let end = axis_angle_quat::<S>([0.0, 0.0, 1.0], core::f64::consts::FRAC_PI_2);
    let minus_end =
        UnitQuaternion::try_from_components(end.components().map(|v| cast(0.0) - v)).unwrap();
    assert_eq!(
        start.slerp(&end, S::ZERO).unwrap().components(),
        start.components()
    );
    assert_eq!(
        start.slerp(&end, S::ONE).unwrap().components(),
        end.components()
    );
    assert_eq!(
        start.slerp(&minus_end, S::ONE).unwrap().components(),
        minus_end.components()
    );

    // Analytic identity → known Z rotation: mid-point is half the angle.
    let mid = start.slerp(&end, cast(0.5)).unwrap();
    let expected_mid = axis_angle_quat::<S>([0.0, 0.0, 1.0], core::f64::consts::FRAC_PI_4);
    assert!(mid.rotation_eq(&expected_mid, component_tol));
    assert_unit(&mid, component_tol);

    // Fixed-axis proportional progress against independent axis-angle construction.
    let full = axis_angle_quat::<S>([1.0, 2.0, -3.0], 1.2);
    for &frac in &[0.0_f64, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0] {
        let t = cast(frac);
        let interpolated = UnitQuaternion::IDENTITY.slerp(&full, t).unwrap();
        let reference = axis_angle_quat::<S>([1.0, 2.0, -3.0], 1.2 * frac);
        assert!(
            interpolated.rotation_eq(&reference, component_tol),
            "t={frac}"
        );
        let distance = UnitQuaternion::IDENTITY
            .angular_distance(&interpolated)
            .value();
        assert!((distance - cast(1.2) * t).abs() <= angle_tol, "t={frac}");
    }

    // Sign equivalence: interpolating to -q follows the same SO(3) path.
    let via_minus = UnitQuaternion::IDENTITY
        .slerp(&minus_end, cast(0.5))
        .unwrap();
    assert!(via_minus.rotation_eq(&expected_mid, component_tol));

    // Identical and nearly identical orientations.
    assert!(start
        .slerp(&start, cast(0.37))
        .unwrap()
        .rotation_eq(&start, component_tol));
    let eps = if core::mem::size_of::<S>() == core::mem::size_of::<f32>() {
        f32::EPSILON as f64
    } else {
        f64::EPSILON
    };
    let near = axis_angle_quat::<S>([0.0, 1.0, 0.0], 8.0 * eps);
    let near_mid = start.slerp(&near, cast(0.5)).unwrap();
    assert_unit(&near_mid, component_tol);
    assert!(
        UnitQuaternion::IDENTITY.angular_distance(&near_mid).value()
            <= UnitQuaternion::IDENTITY.angular_distance(&near).value() + angle_tol
    );

    // Relative rotations near and exactly π.
    let half_turn = axis_angle_quat::<S>([0.0, 0.0, 1.0], core::f64::consts::PI);
    let near_half = axis_angle_quat::<S>([0.0, 0.0, 1.0], core::f64::consts::PI - 1e-6);
    let half_mid = UnitQuaternion::IDENTITY
        .slerp(&half_turn, cast(0.5))
        .unwrap();
    assert_unit(&half_mid, component_tol);
    assert!(
        (UnitQuaternion::IDENTITY.angular_distance(&half_mid).value() - half_pi).abs() <= angle_tol
    );
    // Deterministic π tie-break: equal endpoints under opposite half-turn signs.
    let flipped_half =
        UnitQuaternion::try_from_components(half_turn.components().map(|v| cast(0.0) - v)).unwrap();
    let a = UnitQuaternion::IDENTITY
        .slerp(&half_turn, cast(0.25))
        .unwrap();
    let b = UnitQuaternion::IDENTITY
        .slerp(&flipped_half, cast(0.25))
        .unwrap();
    assert!(a.rotation_eq(&b, component_tol));
    let near_half_mid = UnitQuaternion::IDENTITY
        .slerp(&near_half, cast(0.5))
        .unwrap();
    assert_unit(&near_half_mid, component_tol);

    // Monotonic angular progress on a unique shortest path.
    let mut previous = S::ZERO;
    for k in 0..=20 {
        let t = cast(k as f64) / cast(20.0);
        let q = UnitQuaternion::IDENTITY.slerp(&full, t).unwrap();
        let distance = UnitQuaternion::IDENTITY.angular_distance(&q).value();
        assert!(distance + angle_tol >= previous);
        previous = distance;
    }

    // Symmetry of the unique shortest path: slerp(a,b,t) ≡ slerp(b,a,1-t).
    let left = start.slerp(&end, cast(0.3)).unwrap();
    let right = end.slerp(&start, cast(0.7)).unwrap();
    assert!(left.rotation_eq(&right, component_tol));

    // Invalid parameters.
    assert_eq!(
        start.slerp(&end, cast(f64::NAN)).unwrap_err(),
        NumericalError::NonFiniteInput
    );
    assert_eq!(
        start.slerp(&end, cast(f64::INFINITY)).unwrap_err(),
        NumericalError::NonFiniteInput
    );
    assert_eq!(
        start.slerp(&end, cast(-0.1)).unwrap_err(),
        NumericalError::OutOfRange
    );
    assert_eq!(
        start.slerp(&end, cast(1.1)).unwrap_err(),
        NumericalError::OutOfRange
    );

    // DCM / axis-angle compatibility of an interpolated orientation.
    let q = UnitQuaternion::IDENTITY.slerp(&full, cast(0.4)).unwrap();
    let dcm = q.to_rotation();
    assert!(q.rotation_eq(&dcm.to_quaternion().unwrap(), component_tol));
    assert!(q.rotation_eq(&q.to_axis_angle().to_quaternion().unwrap(), component_tol));

    // Typed frame preservation through BasisChange::slerp.
    let map_start = BasisChange::<Body, Inertial, S>::new(Rotation3::IDENTITY);
    let map_end = BasisChange::<Body, Inertial, S>::new(full.to_rotation());
    let map_mid = map_start.slerp(&map_end, cast(0.5)).unwrap();
    let vector = Vector::<Body, Meter, S>::new(cast(1.0), S::ZERO, S::ZERO);
    let rotated = map_mid.apply_vector(vector).unwrap();
    let expected = map_mid.rotation().try_apply_vec(vector).unwrap();
    for (a, b) in rotated
        .as_array()
        .map(Quantity::value)
        .into_iter()
        .zip(expected.as_array().map(Quantity::value))
    {
        assert!((a - b).abs() <= component_tol);
    }
}

#[test]
fn slerp_f64() {
    slerp_suite::<f64>(f64::EPSILON);
}

#[test]
fn slerp_f32() {
    slerp_suite::<f32>(f32::EPSILON);
}

#[test]
fn antipodal_quaternion_representations_are_constant() {
    let q = axis_angle_quat::<f64>([0.0, 1.0, 0.0], 0.8);
    let minus_q = UnitQuaternion::try_from_components(q.components().map(|v| -v)).unwrap();
    let mid = q.slerp(&minus_q, 0.5).unwrap();
    assert!(mid.rotation_eq(&q, 1e-14));
    assert!(q.angular_distance(&minus_q).value() <= 1e-14);
}

#[test]
fn half_turn_tie_is_deterministic() {
    // Relative quaternion inner product is zero: both arcs have equal length.
    let start = UnitQuaternion::IDENTITY;
    let end = UnitQuaternion::try_from_components([0.0, 1.0, 0.0, 0.0]).unwrap();
    let first = start.slerp(&end, 0.5).unwrap();
    let second = start.slerp(&end, 0.5).unwrap();
    assert_eq!(first.components(), second.components());
    // Keeping the supplied endpoint selects +X half-way through the S³ arc.
    let expected =
        UnitQuaternion::try_from_components([(0.5_f64).sqrt(), (0.5_f64).sqrt(), 0.0, 0.0])
            .unwrap();
    assert!(first.rotation_eq(&expected, 1e-14));
}

#[test]
fn active_slerp_rotates_typed_vector() {
    let start = UnitQuaternion::IDENTITY;
    let end = AxisAngle::try_new([0.0, 0.0, 1.0], Radians::new(core::f64::consts::FRAC_PI_2))
        .unwrap()
        .to_quaternion()
        .unwrap();
    let mid = start.slerp(&end, 0.5).unwrap();
    let v = Vector::<Body, Meter>::new(1.0, 0.0, 0.0);
    let rotated = mid.try_apply_vec(v).unwrap();
    let expected = (0.5_f64).sqrt();
    assert!((rotated.x().value() - expected).abs() < 1e-14);
    assert!((rotated.y().value() - expected).abs() < 1e-14);
}

#[test]
fn basis_change_slerp_keeps_frames() {
    let start = BasisChange::<Body, Inertial>::new(Rotation3::IDENTITY);
    let end = BasisChange::<Body, Inertial>::new(
        AxisAngle::try_new([0.0, 1.0, 0.0], Radians::new(1.0))
            .unwrap()
            .to_rotation(),
    );
    let mid = start.slerp(&end, 0.25).unwrap();
    let _: BasisChange<Body, Inertial> = mid;
    // Camera is intentionally unused: compile-fail coverage lives in rustdoc.
    let _ = core::mem::size_of::<Camera>();
}
