//! Non-trivial scalar-generic rotation, isometry and typed transform coverage.
//!
//! Analytical expectations prefer active right-handed conventions already
//! documented on [`Rotation3`]: `y = R * x` with column vectors.

use affn::cartesian::{Direction, Position, Vector};
use affn::ops::{Isometry3, Rotation3, Translation3};
use affn::transform::{
    BasisChange, BoundRigidTransform, CenterTransform, FrameTransform, RigidTransform,
};
use affn::{
    DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame,
    NumericalError,
};
use core::f32::consts::{FRAC_PI_2 as FRAC_PI_2_F32, PI as PI_F32};
use core::f64::consts::{FRAC_PI_2, PI};
use qtty::angular::Rad;
use qtty::unit::Meter;
use qtty::Quantity;

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct FrameA;
#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct FrameB;
#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct CenterA;
#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct CenterB;

#[derive(Clone, Debug, Default, PartialEq)]
struct Site {
    id: i32,
}

#[derive(Debug, Copy, Clone, ReferenceCenter)]
#[center(params = Site)]
struct ParamCenter;

fn assert_close_f32(got: f32, expected: f32, tol: f32) {
    assert!(
        (got - expected).abs() <= tol,
        "got {got}, expected {expected} (tol {tol})"
    );
}

fn assert_close_f64(got: f64, expected: f64, tol: f64) {
    assert!(
        (got - expected).abs() <= tol,
        "got {got}, expected {expected} (tol {tol})"
    );
}

fn assert_unit_f32(v: [f32; 3], tol: f32) {
    let n2 = v[0] * v[0] + v[1] * v[1] + v[2] * v[2];
    assert_close_f32(n2, 1.0, tol);
}

fn det3(m: &[[f32; 3]; 3]) -> f32 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}

#[test]
fn rotation3_f32_principal_axes_map_analytically() {
    let tol = 32.0 * f32::EPSILON;
    let rz = Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(FRAC_PI_2_F32)).unwrap();
    let ry = Rotation3::<f32>::ry(Quantity::<Rad, f32>::new(FRAC_PI_2_F32)).unwrap();
    let rx = Rotation3::<f32>::rx(Quantity::<Rad, f32>::new(FRAC_PI_2_F32)).unwrap();

    let x = [1.0_f32, 0.0, 0.0];
    let y = [0.0_f32, 1.0, 0.0];
    let z = [0.0_f32, 0.0, 1.0];

    // Active +Z 90°: X → Y, Y → −X, Z fixed.
    let zx = rz.apply_array(x);
    assert_close_f32(zx[0], 0.0, tol);
    assert_close_f32(zx[1], 1.0, tol);
    assert_close_f32(zx[2], 0.0, tol);
    let zy = rz.apply_array(y);
    assert_close_f32(zy[0], -1.0, tol);
    assert_close_f32(zy[1], 0.0, tol);
    assert_close_f32(zy[2], 0.0, tol);
    assert_eq!(rz.apply_array(z), z);

    // Active +Y 90°: Z → X, X → −Z, Y fixed.
    let yz = ry.apply_array(z);
    assert_close_f32(yz[0], 1.0, tol);
    assert_close_f32(yz[1], 0.0, tol);
    assert_close_f32(yz[2], 0.0, tol);
    let yx = ry.apply_array(x);
    assert_close_f32(yx[0], 0.0, tol);
    assert_close_f32(yx[1], 0.0, tol);
    assert_close_f32(yx[2], -1.0, tol);
    assert_eq!(ry.apply_array(y), y);

    // Active +X 90°: Y → Z, Z → −Y, X fixed.
    let xy = rx.apply_array(y);
    assert_close_f32(xy[0], 0.0, tol);
    assert_close_f32(xy[1], 0.0, tol);
    assert_close_f32(xy[2], 1.0, tol);
    let xz = rx.apply_array(z);
    assert_close_f32(xz[0], 0.0, tol);
    assert_close_f32(xz[1], -1.0, tol);
    assert_close_f32(xz[2], 0.0, tol);
    assert_eq!(rx.apply_array(x), x);
}

#[test]
fn rotation3_f32_axis_angle_euler_composition_and_inverse() {
    let tol = 64.0 * f32::EPSILON;
    let axis = Rotation3::<f32>::from_axis_angle(
        [0.0, 0.0, 1.0],
        Quantity::<Rad, f32>::new(FRAC_PI_2_F32),
    )
    .unwrap();
    let euler = Rotation3::<f32>::from_euler_xyz(
        Quantity::<Rad, f32>::new(0.0),
        Quantity::<Rad, f32>::new(0.0),
        Quantity::<Rad, f32>::new(FRAC_PI_2_F32),
    )
    .unwrap();
    let rz = Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(FRAC_PI_2_F32)).unwrap();

    for r in [axis, euler, rz] {
        let mapped = r.apply_array([1.0, 0.0, 0.0]);
        assert_close_f32(mapped[0], 0.0, tol);
        assert_close_f32(mapped[1], 1.0, tol);
        assert_close_f32(mapped[2], 0.0, tol);
        let back = (r.inverse() * r).apply_array([1.0, 2.0, 3.0]);
        assert_close_f32(back[0], 1.0, tol);
        assert_close_f32(back[1], 2.0, tol);
        assert_close_f32(back[2], 3.0, tol);
        assert_close_f32(det3(r.as_matrix()), 1.0, tol);
    }

    let composed = rz * rz; // 180° about Z
    let half_turn = composed.apply_array([1.0, 0.0, 0.0]);
    assert_close_f32(half_turn[0], -1.0, tol);
    assert_close_f32(half_turn[1], 0.0, tol);
    assert_close_f32(half_turn[2], 0.0, tol);
}

#[test]
fn rotation3_f32_preserves_norms_directions_and_rejects_invalid() {
    let tol = 64.0 * f32::EPSILON;
    let r = Rotation3::<f32>::from_euler_zxz(
        Quantity::<Rad, f32>::new(0.3),
        Quantity::<Rad, f32>::new(1.1),
        Quantity::<Rad, f32>::new(-0.7),
    )
    .unwrap();

    let v = Vector::<FrameA, Meter, f32>::new(3.0, -4.0, 12.0);
    let rotated = r * v;
    assert_close_f32(rotated.magnitude().value(), 13.0, tol);

    let dir = Direction::<FrameA, f32>::new(0.0, 0.0, 1.0).unwrap();
    let rdir = r * dir;
    assert_unit_f32([rdir.x(), rdir.y(), rdir.z()], tol);

    assert_eq!(
        Rotation3::<f32>::try_from_matrix([
            [1.0, 0.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, 0.0, -1.0], // reflection
        ])
        .err(),
        Some(NumericalError::InvalidRotation)
    );
    assert_eq!(
        Rotation3::<f32>::try_from_matrix([[1.0, 0.0, 0.0], [0.0, 2.0, 0.0], [0.0, 0.0, 1.0],])
            .err(),
        Some(NumericalError::InvalidRotation)
    );
    assert_eq!(
        Rotation3::<f32>::try_from_matrix(
            [[f32::NAN, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0],]
        )
        .err(),
        Some(NumericalError::NonFiniteInput)
    );
}

#[test]
fn rotation3_near_zero_near_pi_and_drift_f32_f64() {
    let tiny_f32 = Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(1e-6)).unwrap();
    let near = tiny_f32.apply_array([1.0, 0.0, 0.0]);
    assert_close_f32(near[0], 1.0, 1e-5);
    assert!((near[1]).abs() < 1e-5);

    let pi_f32 = Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(PI_F32)).unwrap();
    let flipped = pi_f32.apply_array([1.0, 0.0, 0.0]);
    assert_close_f32(flipped[0], -1.0, 32.0 * f32::EPSILON);
    assert_close_f32(flipped[1], 0.0, 32.0 * f32::EPSILON);

    let step = Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(0.01)).unwrap();
    let mut acc = Rotation3::<f32>::IDENTITY;
    for _ in 0..100 {
        acc = step * acc;
    }
    let expected = Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(1.0)).unwrap();
    let a = acc.apply_array([1.0, 0.0, 0.0]);
    let e = expected.apply_array([1.0, 0.0, 0.0]);
    assert_close_f32(a[0], e[0], 1e-4);
    assert_close_f32(a[1], e[1], 1e-4);

    let tiny_f64 = Rotation3::rz(Quantity::<Rad>::new(1e-12)).unwrap();
    let near64 = tiny_f64.apply_array([1.0, 0.0, 0.0]);
    assert_close_f64(near64[0], 1.0, 1e-12);
    assert!(near64[1].abs() <= 1e-12 + f64::EPSILON);

    let pi_f64 = Rotation3::rz(Quantity::<Rad>::new(PI)).unwrap();
    let flipped64 = pi_f64.apply_array([1.0, 0.0, 0.0]);
    assert_close_f64(flipped64[0], -1.0, 1e-12);
    assert_close_f64(flipped64[1], 0.0, 1e-12);
}

#[test]
fn translation_isometry_f32_application_composition_and_units() {
    let tol = 32.0 * f32::EPSILON;
    let t = Translation3::<Meter, f32>::new(1.0, -2.0, 0.5).unwrap();
    let p = Position::<CenterA, FrameA, Meter, f32>::new(3.0, 4.0, 5.0);
    let shifted = (t * p).unwrap();
    assert_close_f32(shifted.x().value(), 4.0, tol);
    assert_close_f32(shifted.y().value(), 2.0, tol);
    assert_close_f32(shifted.z().value(), 5.5, tol);

    // Raw translation application shifts affine points by the stored offset.
    assert_eq!(t.apply_array([3.0_f32, 4.0, 5.0]).unwrap(), [4.0, 2.0, 5.5]);
    // Isometries rotate free vectors without applying the translation.
    let pure_shift = Isometry3::new(Rotation3::<f32>::IDENTITY, t);
    assert_eq!(
        pure_shift.apply_vector([3.0, 4.0, 5.0]).unwrap(),
        [3.0, 4.0, 5.0]
    );

    let r = Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(FRAC_PI_2_F32)).unwrap();
    let iso = Isometry3::new(r, t);
    let mapped = (iso * p).unwrap();
    // Rotate then translate: R*[3,4,5] = [-4,3,5], then +[1,-2,0.5] → [-3,1,5.5]
    assert_close_f32(mapped.x().value(), -3.0, tol);
    assert_close_f32(mapped.y().value(), 1.0, tol);
    assert_close_f32(mapped.z().value(), 5.5, tol);

    let round = (iso.inverse().unwrap() * mapped).unwrap();
    assert_close_f32(round.x().value(), 3.0, tol);
    assert_close_f32(round.y().value(), 4.0, tol);
    assert_close_f32(round.z().value(), 5.0, tol);

    assert_eq!(
        Translation3::<Meter, f32>::new(f32::INFINITY, 0.0, 0.0).err(),
        Some(NumericalError::NonFiniteInput)
    );
    assert_eq!(
        Translation3::<Meter, f32>::new(0.0, f32::NAN, 0.0).err(),
        Some(NumericalError::NonFiniteInput)
    );
}

#[test]
fn typed_frame_and_center_transforms_preserve_f32() {
    let tol = 32.0 * f32::EPSILON;
    let frame_tf = FrameTransform::<CenterA, FrameA, FrameB, f32>::new(
        Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(FRAC_PI_2_F32)).unwrap(),
    );
    let pos = Position::<CenterA, FrameA, Meter, f32>::new(1.0, 0.0, 0.0);
    let after_frame = frame_tf.apply(pos).unwrap();
    assert_close_f32(after_frame.x().value(), 0.0, tol);
    assert_close_f32(after_frame.y().value(), 1.0, tol);
    assert_close_f32(after_frame.z().value(), 0.0, tol);

    let center_tf = CenterTransform::<CenterA, CenterB, FrameA, Meter, f32>::new(
        Translation3::<Meter, f32>::new(2.0, 0.0, 0.0).unwrap(),
    );
    let after_center = center_tf.apply(pos).unwrap();
    assert_close_f32(after_center.x().value(), 3.0, tol);

    let rigid =
        RigidTransform::<CenterA, FrameA, CenterB, FrameB, Meter, f32>::new(Isometry3::new(
            Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(FRAC_PI_2_F32)).unwrap(),
            Translation3::<Meter, f32>::new(1.0, 0.0, 0.0).unwrap(),
        ));
    let after_rigid = rigid.apply(pos).unwrap();
    // R*[1,0,0]=[0,1,0] then +[1,0,0] → [1,1,0]
    assert_close_f32(after_rigid.x().value(), 1.0, tol);
    assert_close_f32(after_rigid.y().value(), 1.0, tol);
    let back = rigid.inverse().unwrap().apply(after_rigid).unwrap();
    assert_close_f32(back.x().value(), 1.0, tol);
    assert_close_f32(back.y().value(), 0.0, tol);
    assert_close_f32(back.z().value(), 0.0, tol);
}

#[test]
fn bound_and_basis_change_preserve_params_and_scalar_f32() {
    let tol = 32.0 * f32::EPSILON;
    let source = Site { id: 7 };
    let destination = Site { id: 9 };
    let bound = BoundRigidTransform::<ParamCenter, FrameA, ParamCenter, FrameB, Meter, f32>::new(
        source.clone(),
        destination.clone(),
        Isometry3::new(
            Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(FRAC_PI_2_F32)).unwrap(),
            Translation3::<Meter, f32>::new(0.5, 0.0, 0.0).unwrap(),
        ),
    );

    let good =
        Position::<ParamCenter, FrameA, Meter, f32>::new_with_params(source.clone(), 1.0, 0.0, 0.0);
    let mapped = bound.apply(good).unwrap();
    assert_eq!(mapped.center_params(), &destination);
    assert_close_f32(mapped.x().value(), 0.5, tol);
    assert_close_f32(mapped.y().value(), 1.0, tol);

    let wrong =
        Position::<ParamCenter, FrameA, Meter, f32>::new_with_params(Site { id: 1 }, 1.0, 0.0, 0.0);
    assert!(bound.apply(wrong).is_err());

    let basis = BasisChange::<FrameA, FrameB, f32>::new(
        Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(FRAC_PI_2_F32)).unwrap(),
    );
    let v = Vector::<FrameA, Meter, f32>::new(1.0, 0.0, 0.0);
    let vb = basis.apply_vector(v).unwrap();
    assert_close_f32(vb.x().value(), 0.0, tol);
    assert_close_f32(vb.y().value(), 1.0, tol);

    // Frame-only transform keeps parameterized center params.
    let frame_only =
        FrameTransform::<ParamCenter, FrameA, FrameB, f32>::new(Rotation3::<f32>::IDENTITY);
    let kept = frame_only
        .apply(Position::<ParamCenter, FrameA, Meter, f32>::new_with_params(source, 2.0, 3.0, 4.0))
        .unwrap();
    assert_eq!(kept.center_params().id, 7);
    assert_eq!(kept.x().value(), 2.0);
}

#[test]
fn operator_mul_preserves_f32_on_typed_geometry() {
    let tol = 32.0 * f32::EPSILON;
    let rotation = Rotation3::<f32>::IDENTITY;
    let position = Position::<CenterA, FrameA, Meter, f32>::new(1.0, 2.0, 3.0);
    let rotated = rotation * position;
    assert_eq!(rotated.x().value(), 1.0);
    assert_eq!(rotated.y().value(), 2.0);
    assert_eq!(rotated.z().value(), 3.0);

    let rz = Rotation3::<f32>::rz(Quantity::<Rad, f32>::new(FRAC_PI_2_F32)).unwrap();
    let rotated = rz * position;
    assert_close_f32(rotated.x().value(), -2.0, tol);
    assert_close_f32(rotated.y().value(), 1.0, tol);
    assert_close_f32(rotated.z().value(), 3.0, tol);
}

#[test]
fn f64_regression_active_z_quarter_turn() {
    let r = Rotation3::rz(Quantity::<Rad>::new(FRAC_PI_2)).unwrap();
    let mapped = r.apply_array([1.0, 0.0, 0.0]);
    assert_close_f64(mapped[0], 0.0, 1e-12);
    assert_close_f64(mapped[1], 1.0, 1e-12);
    assert_close_f64(mapped[2], 0.0, 1e-12);
}

#[test]
fn translation_rejects_nonfinite_and_exact_scalar_is_unavailable() {
    assert!(Translation3::<Meter>::new(f64::NAN, 0.0, 0.0).is_err());
    assert!(Translation3::<Meter>::from_quantities([
        Quantity::new(f64::INFINITY),
        Quantity::new(0.0),
        Quantity::new(0.0),
    ])
    .is_err());
}

#[test]
fn typed_transform_composition_preserves_f32_and_operator_order() {
    type Shift = CenterTransform<CenterA, CenterB, FrameA, Meter, f32>;
    type Rotate = FrameTransform<CenterB, FrameA, FrameB, f32>;
    type Composed = RigidTransform<CenterA, FrameA, CenterB, FrameB, Meter, f32>;

    let shift = Shift::new(Translation3::new(2.0, 0.0, 0.0).unwrap());
    let rotate = Rotate::new(Rotation3::rz(Quantity::new(FRAC_PI_2_F32)).unwrap());
    let composed: Composed = shift.then(rotate).unwrap();
    // Translate (1, 0, 3) to (3, 0, 3), then rotate +90° about Z.
    let point = Position::<CenterA, FrameA, Meter, f32>::new(1.0, 0.0, 3.0);
    let output: Position<CenterB, FrameB, Meter, f32> = composed.apply(point).unwrap();
    let tol = 8.0 * f32::EPSILON;
    assert_close_f32(output.x().value(), 0.0, tol);
    assert_close_f32(output.y().value(), 3.0, tol);
    assert_eq!(output.z().value(), 3.0);
}
