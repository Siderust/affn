// Microbenchmarks for Rotation3 operations.
//
// Run with:
//   cargo bench -p affn --bench rotation

use criterion::{criterion_group, criterion_main, Criterion};
use std::hint::black_box;
use std::time::Duration;

use affn::{AxisAngle, Rotation3, UnitQuaternion};
use qtty::angular::Radians;

fn bench_rotation_ops(c: &mut Criterion) {
    let mut group = c.benchmark_group("rotation3");
    group
        .sample_size(5_000)
        .measurement_time(Duration::from_secs(3))
        .warm_up_time(Duration::from_millis(500));

    // Prepare test data
    let angle_a = Radians::new(0.409_092_804); // ~23.4° obliquity
    let angle_b = Radians::new(0.001_234_567); // small precession angle
    let angle_c = Radians::new(-0.000_012_345); // small nutation angle
    let angle_d = Radians::new(1.234_567_890); // arbitrary angle

    let rot_a = Rotation3::rx(angle_a).unwrap();
    let rot_b = Rotation3::rz(angle_b).unwrap();
    let rot_c = Rotation3::rx(angle_c).unwrap();
    let rot_d = Rotation3::rz(angle_d).unwrap();

    let v = [0.123_456_789, 0.987_654_321, 0.456_789_012];

    // ── Single operations ──

    group.bench_function("apply_array", |b| {
        b.iter(|| black_box(rot_a).apply_array(black_box(v)))
    });

    group.bench_function("compose (Mul)", |b| {
        b.iter(|| black_box(rot_a) * black_box(rot_b))
    });

    group.bench_function("transpose", |b| b.iter(|| black_box(rot_a).transpose()));

    // ── Axis constructors ──

    group.bench_function("rx (from angle)", |b| {
        b.iter(|| Rotation3::rx(black_box(angle_a)).unwrap())
    });

    group.bench_function("rz (from angle)", |b| {
        b.iter(|| Rotation3::rz(black_box(angle_b)).unwrap())
    });

    // ── Euler constructors ──

    group.bench_function("from_euler_zxz", |b| {
        b.iter(|| {
            Rotation3::from_euler_zxz(black_box(angle_a), black_box(angle_b), black_box(angle_c))
                .unwrap()
        })
    });

    // ── Composition chains (the real hot path in astronomy) ──

    // 3-rotation chain: Rz * Ry * Rz (Meeus precession)
    group.bench_function("chain_3rot (Rz*Ry*Rz)", |b| {
        b.iter(|| {
            let z = Rotation3::rz(black_box(angle_a)).unwrap();
            let y = Rotation3::ry(black_box(-angle_b)).unwrap();
            let z2 = Rotation3::rz(black_box(angle_c)).unwrap();
            z2 * y * z
        })
    });

    // 4-rotation chain: Rx * Rz * Rx * Rz (Fukushima-Williams precession)
    group.bench_function("chain_4rot (Rx*Rz*Rx*Rz, FW)", |b| {
        b.iter(|| {
            let r1 = Rotation3::rx(black_box(angle_a)).unwrap();
            let r2 = Rotation3::rz(black_box(angle_b)).unwrap();
            let r3 = Rotation3::rx(black_box(-angle_c)).unwrap();
            let r4 = Rotation3::rz(black_box(-angle_d)).unwrap();
            r1 * r2 * r3 * r4
        })
    });

    // 4-rotation chain + apply (full precession + nutation pipeline)
    group.bench_function("chain_4rot + apply", |b| {
        b.iter(|| {
            let r1 = Rotation3::rx(black_box(angle_a)).unwrap();
            let r2 = Rotation3::rz(black_box(angle_b)).unwrap();
            let r3 = Rotation3::rx(black_box(-angle_c)).unwrap();
            let r4 = Rotation3::rz(black_box(-angle_d)).unwrap();
            let composed = r1 * r2 * r3 * r4;
            composed.apply_array(black_box(v))
        })
    });

    // Pre-composed rotation + apply (amortized)
    let precomposed = rot_a * rot_b * rot_c * rot_d;
    group.bench_function("precomposed apply_array", |b| {
        b.iter(|| black_box(precomposed).apply_array(black_box(v)))
    });

    // ── Nutation: 3-rotation chain (Rx * Rz * Rx) ──

    group.bench_function("chain_3rot (nutation Rx*Rz*Rx)", |b| {
        b.iter(|| {
            let r_eps = Rotation3::rx(black_box(-angle_a)).unwrap();
            let r_dpsi = Rotation3::rz(black_box(angle_c)).unwrap();
            let r_eps_true = Rotation3::rx(black_box(angle_a + angle_c)).unwrap();
            r_eps_true * r_dpsi * r_eps
        })
    });

    // ── Combined precession + nutation (7 rotations total in current code) ──

    group.bench_function("full_prec_nut_chain (7 rot)", |b| {
        b.iter(|| {
            // FW precession: 4 rotations
            let fw = Rotation3::rx(black_box(angle_a)).unwrap()
                * Rotation3::rz(black_box(angle_b)).unwrap()
                * Rotation3::rx(black_box(-angle_c)).unwrap()
                * Rotation3::rz(black_box(-angle_d)).unwrap();
            // Nutation: 3 rotations
            let nut = Rotation3::rx(black_box(angle_a + angle_c)).unwrap()
                * Rotation3::rz(black_box(angle_c)).unwrap()
                * Rotation3::rx(black_box(-angle_a)).unwrap();
            // Compose and apply
            let total = nut * fw;
            total.apply_array(black_box(v))
        })
    });

    // ── Fused constructors ──

    group.bench_function("fused_rx_rz", |b| {
        b.iter(|| Rotation3::fused_rx_rz(black_box(angle_a), black_box(angle_b)).unwrap())
    });

    group.bench_function("fused_rz_rx", |b| {
        b.iter(|| Rotation3::fused_rz_rx(black_box(angle_a), black_box(angle_b)).unwrap())
    });

    group.bench_function("fused_rx_rz_rx (nutation)", |b| {
        b.iter(|| {
            Rotation3::fused_rx_rz_rx(
                black_box(angle_a + angle_c),
                black_box(angle_c),
                black_box(-angle_a),
            )
            .unwrap()
        })
    });

    group.bench_function("fused_rz_ry_rz (Meeus prec)", |b| {
        b.iter(|| {
            Rotation3::fused_rz_ry_rz(black_box(angle_a), black_box(-angle_b), black_box(angle_c))
                .unwrap()
        })
    });

    group.bench_function("fused_rx_rz_rx_rz (FW prec)", |b| {
        b.iter(|| {
            Rotation3::fused_rx_rz_rx_rz(
                black_box(angle_a),
                black_box(angle_b),
                black_box(-angle_c),
                black_box(-angle_d),
            )
            .unwrap()
        })
    });

    // Fused FW + apply (the complete optimized path for a single vector)
    group.bench_function("fused_rx_rz_rx_rz + apply", |b| {
        b.iter(|| {
            let rot = Rotation3::fused_rx_rz_rx_rz(
                black_box(angle_a),
                black_box(angle_b),
                black_box(-angle_c),
                black_box(-angle_d),
            )
            .unwrap();
            rot.apply_array(black_box(v))
        })
    });

    // Full pipeline: fused FW precession-nutation + apply
    group.bench_function("fused_full_pn + apply", |b| {
        b.iter(|| {
            // FW precession-nutation: single fused constructor with nutation folded into angles
            let rot = Rotation3::fused_rx_rz_rx_rz(
                black_box(angle_a + angle_c), // epsa + deps
                black_box(angle_b + angle_c), // psib + dpsi
                black_box(-angle_c),          // -phib
                black_box(-angle_d),          // -gamb
            )
            .unwrap();
            rot.apply_array(black_box(v))
        })
    });

    group.finish();
}

fn bench_typed_rotation(c: &mut Criterion) {
    use affn::cartesian::{Direction, Position, Vector};
    use affn::transform::{BasisChange, FrameTransform};
    use affn::{DeriveReferenceCenter, DeriveReferenceFrame};
    use qtty::unit::Meter;

    #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    struct From;
    #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    struct To;
    #[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
    struct Origin;

    let rotation = Rotation3::rz(Radians::new(0.35)).unwrap();
    let coefficients = *rotation.as_matrix();
    let basis = BasisChange::<From, To>::new(rotation);
    let frame = FrameTransform::<Origin, From, To>::new(rotation);
    let dir = Direction::<From>::new(1.0, 2.0, 3.0).unwrap();
    let vector = Vector::<From, Meter>::new(1.0, 2.0, 3.0);
    let point = Position::<Origin, From, Meter>::new(1.0, 2.0, 3.0);

    let mut group = c.benchmark_group("typed_rotation");
    group.bench_function("from_matrix", |b| {
        b.iter(|| Rotation3::try_from_matrix(black_box(coefficients)).unwrap())
    });
    group.bench_function("active_direction", |b| {
        b.iter(|| black_box(rotation) * black_box(dir))
    });
    group.bench_function("passive_direction", |b| {
        b.iter(|| black_box(basis).apply_direction(black_box(dir)))
    });
    group.bench_function("passive_vector", |b| {
        b.iter(|| black_box(frame).apply_vector(black_box(vector)).unwrap())
    });
    group.bench_function("passive_point", |b| {
        b.iter(|| black_box(frame).apply(black_box(point)).unwrap())
    });
    group.finish();
}

fn bench_checked_geometry(c: &mut Criterion) {
    use affn::cartesian::{Direction, Position};
    use affn::matrix3::{FrameMatrix3, SymmetricFrameMatrix3};
    use affn::ops::{Isometry3, Translation3};
    use affn::transform::{BasisChange, RigidTransform};
    use affn::{DeriveReferenceCenter, DeriveReferenceFrame};
    use qtty::{unit::Meter, M};

    #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    struct From;
    #[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
    struct To;
    #[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
    struct Origin;
    #[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
    struct Target;

    let rotation = Rotation3::rz(Radians::new(0.35)).unwrap();
    let translation = Translation3::<Meter>::new(10.0, -20.0, 3.0).unwrap();
    let rigid = Isometry3::new(rotation, translation);
    let inverse = rigid.inverse().unwrap();
    let transform = RigidTransform::<Origin, From, Target, To, Meter>::new(rigid);
    let basis = BasisChange::<From, To>::new(rotation);
    let direction = Direction::<From>::new(1e-9, -1e-9, 1.0).unwrap();
    let point = Position::<Origin, From, Meter>::new(1.0, 2.0, 3.0);
    let covariance = SymmetricFrameMatrix3::<From>::from_upper([
        [4.0, 1.0, 0.2],
        [0.0, 9.0, 0.4],
        [0.0, 0.0, 16.0],
    ]);
    let matrix = FrameMatrix3::<From>::from_array(*covariance.as_array());

    let mut group = c.benchmark_group("checked_geometry");
    group.bench_function("translation", |b| {
        b.iter(|| {
            Translation3::<Meter>::new(black_box(10.0), black_box(-20.0), black_box(3.0)).unwrap()
        })
    });
    group.bench_function("rigid_compose", |b| {
        b.iter(|| black_box(rigid).compose(&black_box(inverse)).unwrap())
    });
    group.bench_function("rigid_inverse", |b| {
        b.iter(|| black_box(rigid).inverse().unwrap())
    });
    group.bench_function("rigid_point", |b| {
        b.iter(|| black_box(transform).apply(black_box(point)).unwrap())
    });
    group.bench_function("matrix", |b| {
        b.iter(|| black_box(&basis).apply_matrix(black_box(&matrix)))
    });
    group.bench_function("covariance", |b| {
        b.iter(|| black_box(&basis).apply_covariance(black_box(&covariance)))
    });
    group.bench_function("radial_point", |b| {
        b.iter(|| {
            black_box(direction)
                .position::<Origin, Meter>(black_box(10.0 * M))
                .unwrap()
        })
    });
    group.bench_function("near_pole_direction", |b| {
        b.iter(|| black_box(direction).to_spherical())
    });
    group.finish();
}

fn bench_rotation_representations(c: &mut Criterion) {
    let mut group = c.benchmark_group("rotation_representations");
    let axis = [1.0, -2.0, 3.0];
    let angle = Radians::new(0.409_092_804);
    let axis_angle = AxisAngle::try_new(axis, angle).unwrap();
    let first = axis_angle.to_quaternion().unwrap();
    let second = Rotation3::rz(Radians::new(1.234_567_890))
        .unwrap()
        .to_quaternion()
        .unwrap();
    let dcm = axis_angle.to_rotation();
    let vector = [0.123_456_789, 0.987_654_321, 0.456_789_012];

    group.bench_function("normalize_quaternion", |b| {
        b.iter(|| UnitQuaternion::try_from_components(black_box([1.0, 2.0, -3.0, 4.0])).unwrap())
    });
    group.bench_function("axis_angle_to_quaternion", |b| {
        b.iter(|| black_box(axis_angle).to_quaternion().unwrap())
    });
    group.bench_function("dcm_to_quaternion", |b| {
        b.iter(|| black_box(dcm).to_quaternion().unwrap())
    });
    group.bench_function("quaternion_to_dcm", |b| {
        b.iter(|| black_box(first).to_rotation())
    });
    group.bench_function("quaternion_compose", |b| {
        b.iter(|| black_box(first).compose(&black_box(second)))
    });
    let step = AxisAngle::try_new([1.0, -2.0, 3.0], Radians::new(0.001))
        .unwrap()
        .to_quaternion()
        .unwrap();
    group.bench_function("quaternion_compose_chain_4096", |b| {
        b.iter(|| {
            let step = black_box(step);
            let mut attitude = UnitQuaternion::IDENTITY;
            for _ in 0..4096 {
                attitude = step.compose(&attitude);
            }
            black_box(attitude)
        })
    });
    group.bench_function("quaternion_convert_and_apply", |b| {
        b.iter(|| {
            black_box(first)
                .to_rotation()
                .apply_array(black_box(vector))
        })
    });
    group.bench_function("quaternion_slerp", |b| {
        b.iter(|| {
            black_box(first)
                .slerp(&black_box(second), black_box(0.37))
                .unwrap()
        })
    });
    let near_identical = AxisAngle::try_new([1.0, -2.0, 3.0], Radians::new(1e-9))
        .unwrap()
        .to_quaternion()
        .unwrap();
    group.bench_function("quaternion_slerp_near_identical", |b| {
        b.iter(|| {
            black_box(UnitQuaternion::IDENTITY)
                .slerp(&black_box(near_identical), black_box(0.5))
                .unwrap()
        })
    });
    group.finish();
}

criterion_group!(
    benches,
    bench_rotation_ops,
    bench_typed_rotation,
    bench_checked_geometry,
    bench_rotation_representations
);
criterion_main!(benches);
