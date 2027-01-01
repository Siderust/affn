#![cfg(feature = "faer")]

use affn::cartesian::{Direction, Displacement, Position};
use affn::centers::ReferenceCenter;
use affn::faer_interop::{
    direction_from_col, direction_to_col, frame_matrix3_from_mat, frame_matrix3_to_mat,
    frame_matrix6_from_mat, frame_matrix6_to_mat, isometry_from_faer, isometry_to_faer,
    position_from_col, position_to_col, rotation_from_mat, rotation_to_mat,
    symmetric_matrix3_from_mat, symmetric_matrix3_to_mat, translation_from_col, translation_to_col,
    vector_from_col, vector_to_col, FaerInteropError,
};
use affn::frames::ReferenceFrame;
use affn::matrix3::{FrameMatrix3, SymmetricFrameMatrix3};
use affn::matrix6::FrameMatrix6;
use affn::ops::{Isometry3, Rotation3, Translation3};
use affn::qtty::unit::Meter;
use faer::{Col, Mat};

#[derive(Debug, Copy, Clone)]
struct World;
impl ReferenceFrame for World {
    fn frame_name() -> &'static str {
        "World"
    }
}

#[derive(Debug, Copy, Clone)]
struct Origin;
impl ReferenceCenter for Origin {
    type Params = ();
    fn center_name() -> &'static str {
        "Origin"
    }
}

#[test]
fn vector_round_trip_preserves_components() {
    let displacement = Displacement::<World, Meter>::new(1.5, -2.0, 4.25);
    let column = vector_to_col(&displacement);
    assert_eq!(column.nrows(), 3);
    let recovered = vector_from_col::<World, Meter, f64>(column.as_ref()).unwrap();
    assert_eq!(recovered, displacement);
}

#[test]
fn position_round_trip_requires_caller_center() {
    let position = Position::<Origin, World, Meter>::new(10.0, 20.0, 30.0);
    let column = position_to_col(&position);
    let recovered = position_from_col::<Origin, World, Meter, f64>((), column.as_ref()).unwrap();
    assert_eq!(recovered.x().value(), 10.0);
    assert_eq!(recovered.y().value(), 20.0);
    assert_eq!(recovered.z().value(), 30.0);
}

#[test]
fn direction_round_trip_normalizes() {
    let direction = Direction::<World>::from_array([0.0, 3.0, 4.0]).unwrap();
    let column = direction_to_col(&direction);
    let recovered = direction_from_col::<World, f64>(column.as_ref()).unwrap();
    assert!((recovered.y() - 0.6).abs() < 1e-15);
    assert!((recovered.z() - 0.8).abs() < 1e-15);
}

#[test]
fn rotation_round_trip_and_rejects_reflection() {
    let rotation = Rotation3::<f64>::rz(affn::qtty::angular::Radians::new(
        core::f64::consts::FRAC_PI_2,
    ))
    .unwrap();
    let matrix = rotation_to_mat(&rotation);
    let recovered = rotation_from_mat(matrix.as_ref()).unwrap();
    let rotated = recovered.apply_array([1.0, 0.0, 0.0]);
    assert!(rotated[0].abs() < 1e-12);
    assert!((rotated[1] - 1.0).abs() < 1e-12);

    let reflection = Mat::from_fn(3, 3, |i, j| {
        if i == j {
            if i == 0 {
                -1.0
            } else {
                1.0
            }
        } else {
            0.0
        }
    });
    assert_eq!(
        rotation_from_mat::<f64>(reflection.as_ref()).unwrap_err(),
        FaerInteropError::InvalidRotation
    );
}

#[test]
fn isometry_round_trip_keeps_rotation_and_translation_apart() {
    let rotation = Rotation3::<f64>::rx(affn::qtty::angular::Radians::new(
        core::f64::consts::FRAC_PI_2,
    ))
    .unwrap();
    let translation = Translation3::<Meter>::new(1.0, 2.0, 3.0).unwrap();
    let isometry = Isometry3::new(rotation, translation);
    let (matrix, column) = isometry_to_faer(&isometry);
    let recovered = isometry_from_faer::<Meter, f64>(matrix.as_ref(), column.as_ref()).unwrap();
    assert_eq!(recovered.translation().as_array(), &[1.0, 2.0, 3.0]);
    let moved = recovered.apply_point([0.0, 1.0, 0.0]).unwrap();
    assert!((moved[0] - 1.0).abs() < 1e-12);
    assert!((moved[1] - 2.0).abs() < 1e-12);
    assert!((moved[2] - 4.0).abs() < 1e-12);
}

#[test]
fn frame_matrices_round_trip() {
    let matrix =
        FrameMatrix3::<World>::from_array([[1.0, 2.0, 3.0], [4.0, 5.0, 6.0], [7.0, 8.0, 9.0]]);
    let recovered =
        frame_matrix3_from_mat::<World>(frame_matrix3_to_mat(&matrix).as_ref()).unwrap();
    assert_eq!(recovered.as_array(), matrix.as_array());

    let covariance = SymmetricFrameMatrix3::<World>::from_diagonal([1.0, 4.0, 9.0]);
    let recovered =
        symmetric_matrix3_from_mat::<World>(symmetric_matrix3_to_mat(&covariance).as_ref())
            .unwrap();
    assert_eq!(recovered.diagonal(), [1.0, 4.0, 9.0]);

    let state = FrameMatrix6::<World>::identity();
    let recovered = frame_matrix6_from_mat::<World>(frame_matrix6_to_mat(&state).as_ref()).unwrap();
    assert_eq!(recovered.as_array(), state.as_array());
}

#[test]
fn rejects_wrong_shape_non_finite_and_asymmetric_input() {
    let short = Col::<f64>::from_fn(2, |i| i as f64);
    assert_eq!(
        vector_from_col::<World, Meter, f64>(short.as_ref()).unwrap_err(),
        FaerInteropError::Shape {
            rows: 2,
            cols: 1,
            expected_rows: 3,
            expected_cols: 1,
        }
    );

    let infinite = Col::<f64>::from_fn(3, |i| if i == 1 { f64::INFINITY } else { 0.0 });
    assert_eq!(
        translation_from_col::<Meter, f64>(infinite.as_ref()).unwrap_err(),
        FaerInteropError::NonFinite
    );

    let zero = Col::<f64>::zeros(3);
    assert_eq!(
        direction_from_col::<World, f64>(zero.as_ref()).unwrap_err(),
        FaerInteropError::ZeroDirection
    );

    let asymmetric = Mat::from_fn(3, 3, |i, j| if i == 0 && j == 1 { 1.0 } else { 0.0 });
    assert_eq!(
        symmetric_matrix3_from_mat::<World>(asymmetric.as_ref()).unwrap_err(),
        FaerInteropError::NotSymmetric
    );

    let tall = Mat::<f64>::zeros(6, 5);
    assert_eq!(
        frame_matrix6_from_mat::<World>(tall.as_ref()).unwrap_err(),
        FaerInteropError::Shape {
            rows: 6,
            cols: 5,
            expected_rows: 6,
            expected_cols: 6,
        }
    );
}

#[test]
fn error_display_names_the_rejected_contract() {
    assert!(FaerInteropError::NonFinite
        .to_string()
        .contains("non-finite"));
    assert!(FaerInteropError::ZeroDirection
        .to_string()
        .contains("direction"));
    assert!(FaerInteropError::InvalidRotation
        .to_string()
        .contains("rotation"));
    assert!(FaerInteropError::NotSymmetric
        .to_string()
        .contains("symmetric"));
    assert!(FaerInteropError::Shape {
        rows: 2,
        cols: 1,
        expected_rows: 3,
        expected_cols: 1,
    }
    .to_string()
    .contains("2×1"));
}

#[test]
fn translation_round_trip() {
    let translation = Translation3::<Meter>::new(-1.0, 0.5, 8.0).unwrap();
    let recovered =
        translation_from_col::<Meter, f64>(translation_to_col(&translation).as_ref()).unwrap();
    assert_eq!(recovered.as_array(), translation.as_array());
}
