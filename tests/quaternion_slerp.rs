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

fn epsilon_f64<S: Transcendental>() -> f64 {
    if core::mem::size_of::<S>() == core::mem::size_of::<f32>() {
        f32::EPSILON as f64
    } else {
        f64::EPSILON
    }
}

/// Matches `numerical::tolerance(1e-14, 32.0)` used by the SLERP NLERP gate.
fn nlerp_gate_f64<S: Transcendental>() -> f64 {
    1e-14_f64.max(32.0 * epsilon_f64::<S>())
}

fn axis_angle_quat<S: Transcendental>(axis: [f64; 3], angle: f64) -> UnitQuaternion<S> {
    AxisAngle::try_new(axis.map(cast::<S>), Quantity::new(cast(angle)))
        .unwrap()
        .to_quaternion()
        .unwrap()
}

fn quat_from<S: Transcendental>(components: [f64; 4]) -> UnitQuaternion<S> {
    UnitQuaternion::try_from_components(components.map(cast::<S>)).unwrap()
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

fn component_tol<S: Transcendental>() -> S {
    cast::<S>(48.0) * cast::<S>(epsilon_f64::<S>())
}

fn angle_tol<S: Transcendental>() -> S {
    cast::<S>(64.0) * cast::<S>(epsilon_f64::<S>())
}

/// Independent SO(3) geodesic via relative axis-angle scaling (unique paths).
fn geodesic_via_axis_angle<S: Transcendental>(
    start: &UnitQuaternion<S>,
    end: &UnitQuaternion<S>,
    t: S,
) -> UnitQuaternion<S> {
    let relative = end.compose(&start.inverse());
    let axis_angle = relative.to_axis_angle();
    let scaled = AxisAngle::try_new(
        axis_angle.axis(),
        Quantity::new(axis_angle.angle().value() * t),
    )
    .unwrap()
    .to_quaternion()
    .unwrap();
    scaled.compose(start)
}

/// Classical SLERP weights on the supplied (already hemisphere-aligned) pair.
fn classical_slerp_components<S: Transcendental>(start: [S; 4], end: [S; 4], t: S) -> [S; 4] {
    let cos_omega = start
        .into_iter()
        .zip(end)
        .fold(S::ZERO, |sum, (a, b)| sum + a * b)
        .min(S::ONE);
    let one_minus_cos = S::ONE - cos_omega;
    if one_minus_cos <= cast(nlerp_gate_f64::<S>()) {
        return [
            start[0] + t * (end[0] - start[0]),
            start[1] + t * (end[1] - start[1]),
            start[2] + t * (end[2] - start[2]),
            start[3] + t * (end[3] - start[3]),
        ];
    }
    let sin_omega = ((S::ONE - cos_omega) * (S::ONE + cos_omega)).sqrt();
    let omega = sin_omega.atan2(cos_omega);
    let inv_sin = S::ONE / sin_omega;
    let w0 = ((S::ONE - t) * omega).sin() * inv_sin;
    let w1 = (t * omega).sin() * inv_sin;
    [
        w0 * start[0] + w1 * end[0],
        w0 * start[1] + w1 * end[1],
        w0 * start[2] + w1 * end[2],
        w0 * start[3] + w1 * end[3],
    ]
}

fn slerp_suite<S: Transcendental>() {
    let cast = cast::<S>;
    let component_tol = component_tol::<S>();
    let angle_tol = angle_tol::<S>();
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

    // Sign equivalence of trajectories for a unique shortest path.
    let via_minus = UnitQuaternion::IDENTITY
        .slerp(&minus_end, cast(0.5))
        .unwrap();
    assert!(via_minus.rotation_eq(&expected_mid, component_tol));

    // Identical and nearly identical orientations.
    assert!(start
        .slerp(&start, cast(0.37))
        .unwrap()
        .rotation_eq(&start, component_tol));
    let near = axis_angle_quat::<S>([0.0, 1.0, 0.0], 8.0 * epsilon_f64::<S>());
    let near_mid = start.slerp(&near, cast(0.5)).unwrap();
    assert_unit(&near_mid, component_tol);
    assert!(
        UnitQuaternion::IDENTITY.angular_distance(&near_mid).value()
            <= UnitQuaternion::IDENTITY.angular_distance(&near).value() + angle_tol
    );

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

    let _ = half_pi; // used by dedicated half-turn tests
}

#[test]
fn slerp_f64() {
    slerp_suite::<f64>();
}

#[test]
fn slerp_f32() {
    slerp_suite::<f32>();
}

#[test]
fn antipodal_quaternion_representations_are_constant() {
    let q = axis_angle_quat::<f64>([0.0, 1.0, 0.0], 0.8);
    let minus_q = UnitQuaternion::try_from_components(q.components().map(|v| -v)).unwrap();
    let mid = q.slerp(&minus_q, 0.5).unwrap();
    assert!(mid.rotation_eq(&q, 1e-14));
    assert!(q.angular_distance(&minus_q).value() <= 1e-14);
}

fn exact_half_turn_suite<S: Transcendental>() {
    let cast = cast::<S>;
    let tol = component_tol::<S>();
    let angle_tol = angle_tol::<S>();
    let half_pi = cast(core::f64::consts::FRAC_PI_2);

    // Exact orthogonal quaternions: cos ω = 0 without trigonometric π rounding.
    let start = UnitQuaternion::<S>::IDENTITY;
    let end = quat_from::<S>([0.0, 1.0, 0.0, 0.0]);
    let other = quat_from::<S>([0.0, -1.0, 0.0, 0.0]);
    assert!(end.rotation_eq(&other, tol));
    assert!(
        (start.angular_distance(&end).value() - cast(core::f64::consts::PI)).abs() <= angle_tol
    );

    let mid_a = start.slerp(&end, cast(0.5)).unwrap();
    let mid_b = start.slerp(&other, cast(0.5)).unwrap();
    assert_eq!(
        start.slerp(&end, cast(0.5)).unwrap().components(),
        mid_a.components()
    );
    // Two equally short geodesics: +X versus -X quarter turns.
    let expected_a = quat_from::<S>([(0.5_f64).sqrt(), (0.5_f64).sqrt(), 0.0, 0.0]);
    let expected_b = quat_from::<S>([(0.5_f64).sqrt(), -(0.5_f64).sqrt(), 0.0, 0.0]);
    assert!(mid_a.rotation_eq(&expected_a, tol));
    assert!(mid_b.rotation_eq(&expected_b, tol));
    assert!(!mid_a.rotation_eq(&mid_b, tol));
    assert_unit(&mid_a, tol);
    assert_unit(&mid_b, tol);
    assert!((start.angular_distance(&mid_a).value() - half_pi).abs() <= angle_tol);
    assert!((start.angular_distance(&mid_b).value() - half_pi).abs() <= angle_tol);
    assert!((mid_a.angular_distance(&end).value() - half_pi).abs() <= angle_tol);
    assert!((mid_b.angular_distance(&other).value() - half_pi).abs() <= angle_tol);

    // Proportional progress along each selected geodesic.
    for &frac in &[0.0_f64, 0.25, 0.5, 0.75, 1.0] {
        let t = cast(frac);
        let along_a = start.slerp(&end, t).unwrap();
        let along_b = start.slerp(&other, t).unwrap();
        assert_unit(&along_a, tol);
        assert_unit(&along_b, tol);
        assert!(
            (start.angular_distance(&along_a).value() - half_pi * cast(2.0) * t).abs() <= angle_tol
        );
        assert!(
            (start.angular_distance(&along_b).value() - half_pi * cast(2.0) * t).abs() <= angle_tol
        );
        if frac != 0.0 && frac != 1.0 {
            assert!(!along_a.rotation_eq(&along_b, tol), "t={frac}");
        }
    }

    // Endpoints remain the caller-facing orientations.
    assert_eq!(
        start.slerp(&end, S::ONE).unwrap().components(),
        end.components()
    );
    assert_eq!(
        start.slerp(&other, S::ONE).unwrap().components(),
        other.components()
    );
}

#[test]
fn exact_half_turn_f64() {
    exact_half_turn_suite::<f64>();
}

#[test]
fn exact_half_turn_f32() {
    exact_half_turn_suite::<f32>();
}

#[test]
fn half_turn_neighborhood_unique_paths() {
    // Immediately on either side of π the shortest path is unique again.
    let start = UnitQuaternion::<f64>::IDENTITY;
    let below = axis_angle_quat::<f64>([0.0, 0.0, 1.0], core::f64::consts::PI - 1e-5);
    let above = axis_angle_quat::<f64>([0.0, 0.0, 1.0], core::f64::consts::PI + 1e-5);
    let mid_below = start.slerp(&below, 0.5).unwrap();
    let mid_above = start.slerp(&above, 0.5).unwrap();
    // Shortest extraction of above is a half turn the other way of nearly π.
    assert!(
        (start.angular_distance(&mid_below).value() - mid_below.angular_distance(&below).value())
            .abs()
            < 1e-12
    );
    assert!(
        (start.angular_distance(&mid_above).value() - mid_above.angular_distance(&above).value())
            .abs()
            < 1e-12
    );
    let flipped_below =
        UnitQuaternion::try_from_components(below.components().map(|v| -v)).unwrap();
    assert!(start
        .slerp(&below, 0.3)
        .unwrap()
        .rotation_eq(&start.slerp(&flipped_below, 0.3).unwrap(), 1e-12));
}

fn nlerp_threshold_suite<S: Transcendental>() {
    let cast = cast::<S>;
    let gate = nlerp_gate_f64::<S>();
    let tol = component_tol::<S>();
    // 1 - cos ω = gate  ⇒  ω = acos(1 - gate). Build relative angles around it.
    let factors = [0.5_f64, 1.0, 2.0];
    let ts = [0.1_f64, 0.3, 0.5, 0.7, 0.9];
    for &factor in &factors {
        let one_minus_cos = gate * factor;
        let cos_omega = (1.0 - one_minus_cos).clamp(-1.0, 1.0);
        let omega = cos_omega.acos();
        // Pure S³ pair in the (w, x) plane: q0 = I, q1 = (cos ω, sin ω, 0, 0).
        let end = quat_from::<S>([cos_omega, omega.sin(), 0.0, 0.0]);
        let start = UnitQuaternion::<S>::IDENTITY;
        for &frac in &ts {
            let t = cast(frac);
            let got = start.slerp(&end, t).unwrap();
            assert_unit(&got, tol);
            let reference = geodesic_via_axis_angle(&start, &end, t);
            assert!(
                got.rotation_eq(&reference, tol),
                "factor={factor} t={frac} gate={gate}"
            );
            // Explicit classical formula with the same gate agrees with the API.
            let classical = UnitQuaternion::try_from_components(classical_slerp_components(
                start.components(),
                end.components(),
                t,
            ))
            .unwrap();
            assert!(got.rotation_eq(&classical, tol));
        }
        // Branch continuity: neighbours of the gate stay close for fixed t.
        if factor == 1.0 {
            let below = quat_from::<S>({
                let c = (1.0 - 0.5 * gate).clamp(-1.0, 1.0);
                [c, (1.0 - c * c).sqrt(), 0.0, 0.0]
            });
            let above = quat_from::<S>({
                let c = (1.0 - 2.0 * gate).clamp(-1.0, 1.0);
                [c, (1.0 - c * c).sqrt(), 0.0, 0.0]
            });
            for &frac in &ts {
                let t = cast(frac);
                let qb = start.slerp(&below, t).unwrap();
                let qg = start.slerp(&end, t).unwrap();
                let qa = start.slerp(&above, t).unwrap();
                // Angular spacing of the endpoints is O(sqrt(gate)); midpoints must track.
                let sep_bg = qb.angular_distance(&qg).value();
                let sep_ga = qg.angular_distance(&qa).value();
                let end_span = below.angular_distance(&above).value();
                assert!(sep_bg <= end_span + angle_tol::<S>());
                assert!(sep_ga <= end_span + angle_tol::<S>());
            }
        }
    }
}

#[test]
fn nlerp_threshold_f64() {
    nlerp_threshold_suite::<f64>();
}

#[test]
fn nlerp_threshold_f32() {
    nlerp_threshold_suite::<f32>();
}

fn general_orientation_suite<S: Transcendental>() {
    let cast = cast::<S>;
    let tol = component_tol::<S>();
    let angle_tol = angle_tol::<S>();

    // Non-identity endpoints about non-collinear axes.
    let start = axis_angle_quat::<S>([1.0, 0.0, 0.0], 0.4);
    let end = axis_angle_quat::<S>([0.0, 1.0, 0.0], 0.9);
    let total = start.angular_distance(&end).value();
    assert!(total > cast(0.5) && total < cast(core::f64::consts::PI) - cast(0.1));

    for &frac in &[0.0_f64, 0.15, 0.4, 0.5, 0.65, 0.85, 1.0] {
        let t = cast(frac);
        let got = start.slerp(&end, t).unwrap();
        let reference = geodesic_via_axis_angle(&start, &end, t);
        assert!(got.rotation_eq(&reference, tol), "t={frac}");
        assert_unit(&got, tol);
        let distance = start.angular_distance(&got).value();
        assert!((distance - total * t).abs() <= angle_tol, "t={frac}");
    }

    // Angular-distance symmetry and sign invariance of the metric.
    let minus_end =
        UnitQuaternion::try_from_components(end.components().map(|v| cast(0.0) - v)).unwrap();
    assert!(
        (start.angular_distance(&end).value() - end.angular_distance(&start).value()).abs()
            <= angle_tol
    );
    assert!(
        (start.angular_distance(&end).value() - start.angular_distance(&minus_end).value()).abs()
            <= angle_tol
    );

    // Reversal symmetry on the unique shortest path.
    assert!(start
        .slerp(&end, cast(0.35))
        .unwrap()
        .rotation_eq(&end.slerp(&start, cast(0.65)).unwrap(), tol));
    // Sign-equivalent trajectory for unique path.
    assert!(start
        .slerp(&end, cast(0.35))
        .unwrap()
        .rotation_eq(&start.slerp(&minus_end, cast(0.35)).unwrap(), tol));

    // Near-identical non-identity orientations.
    let base = axis_angle_quat::<S>([2.0, -1.0, 4.0], 1.1);
    let nudge = axis_angle_quat::<S>([2.0, -1.0, 4.0], 1.1 + 16.0 * epsilon_f64::<S>());
    let near_mid = base.slerp(&nudge, cast(0.5)).unwrap();
    assert_unit(&near_mid, tol);
    assert!(near_mid.rotation_eq(&geodesic_via_axis_angle(&base, &nudge, cast(0.5)), tol));
    assert!(
        base.angular_distance(&near_mid).value()
            <= base.angular_distance(&nudge).value() + angle_tol
    );
}

#[test]
fn general_orientations_f64() {
    general_orientation_suite::<f64>();
}

#[test]
fn general_orientations_f32() {
    general_orientation_suite::<f32>();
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
fn basis_change_slerp_matches_independent_vector_map() {
    // Independent expectation: Body→Inertial is a Z rotation by t·π/2.
    let map_start = BasisChange::<Body, Inertial>::new(Rotation3::IDENTITY);
    let map_end = BasisChange::<Body, Inertial>::new(
        AxisAngle::try_new([0.0, 0.0, 1.0], Radians::new(core::f64::consts::FRAC_PI_2))
            .unwrap()
            .to_rotation(),
    );
    let vector = Vector::<Body, Meter>::new(1.0, 0.0, 0.0);
    for &frac in &[0.0_f64, 0.25, 0.5, 0.75, 1.0] {
        let map = map_start.slerp(&map_end, frac).unwrap();
        let _: BasisChange<Body, Inertial> = map;
        let mapped = map.apply_vector(vector).unwrap();
        let angle = frac * core::f64::consts::FRAC_PI_2;
        assert!((mapped.x().value() - angle.cos()).abs() < 1e-12, "t={frac}");
        assert!((mapped.y().value() - angle.sin()).abs() < 1e-12, "t={frac}");
        assert!(mapped.z().value().abs() < 1e-12, "t={frac}");
    }
    let _ = core::mem::size_of::<Camera>();
}
