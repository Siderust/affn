//! Serde serialization/deserialization tests for affn types.
//!
//! These tests verify that all core coordinate types can be round-tripped
//! through JSON serialization without losing data.

#![cfg(feature = "serde")]

use affn::cartesian::{Direction as CartesianDirection, Displacement, Position, Vector};
use affn::centers::ReferenceCenter;
#[cfg(feature = "astro")]
use affn::conic::{ConicOrientation, OrientedConic};
use affn::conic::{PeriapsisParam, SemiMajorAxisParam};
#[cfg(feature = "astro")]
use affn::frames::EclipticMeanJ2000;
use affn::frames::{ReferenceFrame, SphericalNaming};
use affn::spherical::{Direction as SphericalDirection, Position as SphericalPosition};
#[cfg(feature = "astro")]
use qtty::unit::AstronomicalUnit;
use qtty::unit::{Kilometer, Meter, Second};
#[cfg(feature = "astro")]
use qtty::AU;
use qtty::{Per, DEG, KM, M};
use serde::{Deserialize, Serialize};

// =============================================================================
// Test Frame and Center Definitions
// =============================================================================

#[derive(Debug, Copy, Clone, PartialEq)]
struct TestFrame;

impl ReferenceFrame for TestFrame {
    fn frame_name() -> &'static str {
        "TestFrame"
    }
}

// Use default naming (polar/azimuth) for test frame
impl SphericalNaming for TestFrame {
    fn polar_name() -> &'static str {
        "polar"
    }
    fn azimuth_name() -> &'static str {
        "azimuth"
    }
}

#[derive(Debug, Copy, Clone, PartialEq)]
struct TestCenter;

impl ReferenceCenter for TestCenter {
    type Params = ();
    fn center_name() -> &'static str {
        "TestCenter"
    }
}

/// A center with runtime parameters for testing serde bounds.
#[derive(Debug, Copy, Clone, PartialEq)]
struct ParameterizedCenter;

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
struct CenterParams {
    x: f64,
    y: f64,
    z: f64,
}

impl ReferenceCenter for ParameterizedCenter {
    type Params = CenterParams;
    fn center_name() -> &'static str {
        "ParameterizedCenter"
    }
}

// =============================================================================
// Cartesian Vector Tests
// =============================================================================

#[test]
fn test_vector_serde_roundtrip() {
    let vec = Vector::<TestFrame, Meter>::new(1.0, 2.0, 3.0);

    let json = serde_json::to_string(&vec).expect("serialize Vector");
    let deserialized: Vector<TestFrame, Meter> =
        serde_json::from_str(&json).expect("deserialize Vector");

    assert_eq!(vec.x(), deserialized.x());
    assert_eq!(vec.y(), deserialized.y());
    assert_eq!(vec.z(), deserialized.z());
}

#[test]
fn test_displacement_serde_roundtrip() {
    let disp = Displacement::<TestFrame, Kilometer>::new(100.0, 200.0, 300.0);

    let json = serde_json::to_string(&disp).expect("serialize Displacement");
    let deserialized: Displacement<TestFrame, Kilometer> =
        serde_json::from_str(&json).expect("deserialize Displacement");

    assert_eq!(disp.x(), deserialized.x());
    assert_eq!(disp.y(), deserialized.y());
    assert_eq!(disp.z(), deserialized.z());
}

#[test]
fn test_vector_with_compound_unit_serde_roundtrip() {
    type MeterPerSecond = Per<Meter, Second>;
    let vel = Vector::<TestFrame, MeterPerSecond>::new(10.0, 20.0, 30.0);

    let json = serde_json::to_string(&vel).expect("serialize velocity Vector");
    let deserialized: Vector<TestFrame, MeterPerSecond> =
        serde_json::from_str(&json).expect("deserialize velocity Vector");

    assert_eq!(vel.x(), deserialized.x());
    assert_eq!(vel.y(), deserialized.y());
    assert_eq!(vel.z(), deserialized.z());
}

// =============================================================================
// Cartesian Direction Tests
// =============================================================================

#[test]
fn test_cartesian_direction_serde_roundtrip() {
    let dir = CartesianDirection::<TestFrame>::new(1.0, 2.0, 2.0).unwrap();

    let json = serde_json::to_string(&dir).expect("serialize CartesianDirection");
    let deserialized: CartesianDirection<TestFrame> =
        serde_json::from_str(&json).expect("deserialize CartesianDirection");

    // Directions are normalized, so compare with tolerance
    assert!((dir.x() - deserialized.x()).abs() < 1e-12);
    assert!((dir.y() - deserialized.y()).abs() < 1e-12);
    assert!((dir.z() - deserialized.z()).abs() < 1e-12);
}

#[test]
fn test_cartesian_direction_unit_axes_serde() {
    let x_axis = CartesianDirection::<TestFrame>::new(1.0, 0.0, 0.0).unwrap();
    let y_axis = CartesianDirection::<TestFrame>::new(0.0, 1.0, 0.0).unwrap();
    let z_axis = CartesianDirection::<TestFrame>::new(0.0, 0.0, 1.0).unwrap();

    for dir in [x_axis, y_axis, z_axis] {
        let json = serde_json::to_string(&dir).expect("serialize axis");
        let deserialized: CartesianDirection<TestFrame> =
            serde_json::from_str(&json).expect("deserialize axis");

        assert!((dir.x() - deserialized.x()).abs() < 1e-12);
        assert!((dir.y() - deserialized.y()).abs() < 1e-12);
        assert!((dir.z() - deserialized.z()).abs() < 1e-12);
    }
}

// =============================================================================
// Cartesian Position Tests
// =============================================================================

#[test]
fn test_cartesian_position_serde_roundtrip() {
    let pos = Position::<TestCenter, TestFrame, Kilometer>::new(1.0, 2.0, 3.0);

    let json = serde_json::to_string(&pos).expect("serialize Position");
    let deserialized: Position<TestCenter, TestFrame, Kilometer> =
        serde_json::from_str(&json).expect("deserialize Position");

    assert_eq!(pos.x(), deserialized.x());
    assert_eq!(pos.y(), deserialized.y());
    assert_eq!(pos.z(), deserialized.z());
}

#[test]
fn test_cartesian_position_with_params_serde_roundtrip() {
    let params = CenterParams {
        x: 10.0,
        y: 20.0,
        z: 30.0,
    };
    let pos = Position::<ParameterizedCenter, TestFrame, Kilometer>::new_with_params(
        params.clone(),
        100.0,
        200.0,
        300.0,
    );

    let json = serde_json::to_string(&pos).expect("serialize Position with params");
    let deserialized: Position<ParameterizedCenter, TestFrame, Kilometer> =
        serde_json::from_str(&json).expect("deserialize Position with params");

    assert_eq!(pos.x(), deserialized.x());
    assert_eq!(pos.y(), deserialized.y());
    assert_eq!(pos.z(), deserialized.z());
    assert_eq!(pos.center_params(), deserialized.center_params());
}

#[test]
fn test_cartesian_position_origin_serde() {
    let origin = Position::<TestCenter, TestFrame, Meter>::new(0.0, 0.0, 0.0);

    let json = serde_json::to_string(&origin).expect("serialize origin");
    let deserialized: Position<TestCenter, TestFrame, Meter> =
        serde_json::from_str(&json).expect("deserialize origin");

    assert_eq!(origin.x().value(), deserialized.x().value());
    assert_eq!(origin.y().value(), deserialized.y().value());
    assert_eq!(origin.z().value(), deserialized.z().value());
}

// =============================================================================
// Spherical Direction Tests
// =============================================================================

#[test]
fn test_spherical_direction_serde_roundtrip() {
    let dir = SphericalDirection::<TestFrame>::from_canonical(45.0 * DEG, 90.0 * DEG).unwrap();

    let json = serde_json::to_string(&dir).expect("serialize SphericalDirection");
    let deserialized: SphericalDirection<TestFrame> =
        serde_json::from_str(&json).expect("deserialize SphericalDirection");

    assert!((dir.polar_angle().value() - deserialized.polar_angle().value()).abs() < 1e-12);
    assert!((dir.azimuth_angle().value() - deserialized.azimuth_angle().value()).abs() < 1e-12);
}

#[test]
fn test_spherical_direction_poles_serde() {
    let north_pole =
        SphericalDirection::<TestFrame>::from_canonical(90.0 * DEG, 0.0 * DEG).unwrap();
    let south_pole =
        SphericalDirection::<TestFrame>::from_canonical(-90.0 * DEG, 0.0 * DEG).unwrap();

    for dir in [north_pole, south_pole] {
        let json = serde_json::to_string(&dir).expect("serialize pole");
        let deserialized: SphericalDirection<TestFrame> =
            serde_json::from_str(&json).expect("deserialize pole");

        assert!((dir.polar_angle().value() - deserialized.polar_angle().value()).abs() < 1e-12);
        assert!((dir.azimuth_angle().value() - deserialized.azimuth_angle().value()).abs() < 1e-12);
    }
}

#[test]
fn test_spherical_direction_equator_serde() {
    // Test points on the equator at various azimuths
    for azimuth in [0.0, 90.0, 180.0, 270.0, 359.9] {
        let dir =
            SphericalDirection::<TestFrame>::from_canonical(0.0 * DEG, azimuth * DEG).unwrap();

        let json = serde_json::to_string(&dir).expect("serialize equator point");
        let deserialized: SphericalDirection<TestFrame> =
            serde_json::from_str(&json).expect("deserialize equator point");

        assert!((dir.polar_angle().value() - deserialized.polar_angle().value()).abs() < 1e-12);
        assert!((dir.azimuth_angle().value() - deserialized.azimuth_angle().value()).abs() < 1e-12);
    }
}

// =============================================================================
// Spherical Position Tests
// =============================================================================

#[test]
fn test_spherical_position_serde_roundtrip() {
    let pos = SphericalPosition::<TestCenter, TestFrame, Kilometer>::from_canonical(
        45.0 * DEG,
        90.0 * DEG,
        1000.0 * KM,
    )
    .unwrap();

    let json = serde_json::to_string(&pos).expect("serialize SphericalPosition");
    let deserialized: SphericalPosition<TestCenter, TestFrame, Kilometer> =
        serde_json::from_str(&json).expect("deserialize SphericalPosition");

    assert!((pos.polar_angle().value() - deserialized.polar_angle().value()).abs() < 1e-12);
    assert!((pos.azimuth_angle().value() - deserialized.azimuth_angle().value()).abs() < 1e-12);
    assert_eq!(pos.radial_distance(), deserialized.radial_distance());
}

#[test]
fn test_spherical_position_with_params_serde_roundtrip() {
    let params = CenterParams {
        x: 1.0,
        y: 2.0,
        z: 3.0,
    };
    let pos =
        SphericalPosition::<ParameterizedCenter, TestFrame, Kilometer>::from_canonical_with_params(
            params.clone(),
            30.0 * DEG,
            60.0 * DEG,
            1.5 * KM,
        )
        .unwrap();

    let json = serde_json::to_string(&pos).expect("serialize SphericalPosition with params");
    let deserialized: SphericalPosition<ParameterizedCenter, TestFrame, Kilometer> =
        serde_json::from_str(&json).expect("deserialize SphericalPosition with params");

    assert!((pos.polar_angle().value() - deserialized.polar_angle().value()).abs() < 1e-12);
    assert!((pos.azimuth_angle().value() - deserialized.azimuth_angle().value()).abs() < 1e-12);
    assert_eq!(pos.radial_distance(), deserialized.radial_distance());
    assert_eq!(pos.center_params(), deserialized.center_params());
}

// =============================================================================
// JSON Structure Tests
// =============================================================================

#[test]
fn test_vector_json_structure() {
    let vec = Vector::<TestFrame, Meter>::new(1.0, 2.0, 3.0);
    let json = serde_json::to_string_pretty(&vec).expect("serialize Vector");

    // Verify JSON is valid and can be parsed
    let value: serde_json::Value = serde_json::from_str(&json).expect("parse JSON");
    assert!(value.is_object());
}

#[test]
fn test_position_json_structure() {
    let pos = Position::<TestCenter, TestFrame, Meter>::new(1.0, 2.0, 3.0);
    let json = serde_json::to_string_pretty(&pos).expect("serialize Position");

    // Verify JSON is valid and can be parsed
    let value: serde_json::Value = serde_json::from_str(&json).expect("parse JSON");
    assert!(value.is_object());
}

// =============================================================================
// Edge Cases
// =============================================================================

#[test]
fn test_vector_with_special_values_serde() {
    // Test with very small values
    let small = Vector::<TestFrame, Meter>::new(1e-300, 1e-300, 1e-300);
    let json = serde_json::to_string(&small).expect("serialize small vector");
    let deserialized: Vector<TestFrame, Meter> =
        serde_json::from_str(&json).expect("deserialize small vector");
    assert_eq!(small.x(), deserialized.x());

    // Test with very large values
    let large = Vector::<TestFrame, Meter>::new(1e300, 1e300, 1e300);
    let json = serde_json::to_string(&large).expect("serialize large vector");
    let deserialized: Vector<TestFrame, Meter> =
        serde_json::from_str(&json).expect("deserialize large vector");
    assert_eq!(large.x(), deserialized.x());
}

#[test]
fn test_zero_vector_serde() {
    let zero = Vector::<TestFrame, Meter>::new(0.0, 0.0, 0.0);

    let json = serde_json::to_string(&zero).expect("serialize zero vector");
    let deserialized: Vector<TestFrame, Meter> =
        serde_json::from_str(&json).expect("deserialize zero vector");

    assert_eq!(zero.x().value(), deserialized.x().value());
    assert_eq!(zero.y().value(), deserialized.y().value());
    assert_eq!(zero.z().value(), deserialized.z().value());
}

#[test]
fn test_negative_values_serde() {
    let neg = Vector::<TestFrame, Meter>::new(-1.0, -2.0, -3.0);

    let json = serde_json::to_string(&neg).expect("serialize negative vector");
    let deserialized: Vector<TestFrame, Meter> =
        serde_json::from_str(&json).expect("deserialize negative vector");

    assert_eq!(neg.x(), deserialized.x());
    assert_eq!(neg.y(), deserialized.y());
    assert_eq!(neg.z(), deserialized.z());
}

// =============================================================================
// Conic Geometry Tests
// =============================================================================

#[test]
fn test_periapsis_param_serde_roundtrip() {
    let conic = PeriapsisParam::try_new(1.25 * KM, 0.42).unwrap();

    let json = serde_json::to_string(&conic).expect("serialize PeriapsisParam");
    let deserialized: PeriapsisParam<Kilometer> =
        serde_json::from_str(&json).expect("deserialize PeriapsisParam");

    assert_eq!(conic, deserialized);
}

#[test]
fn test_semi_major_axis_param_serde_roundtrip() {
    let conic = SemiMajorAxisParam::try_new(2.5 * KM, 0.2).unwrap();

    let json = serde_json::to_string(&conic).expect("serialize SemiMajorAxisParam");
    let deserialized: SemiMajorAxisParam<Kilometer> =
        serde_json::from_str(&json).expect("deserialize SemiMajorAxisParam");

    assert_eq!(conic, deserialized);
}

#[test]
#[cfg(feature = "astro")]
fn test_oriented_conic_serde_roundtrip() {
    let orientation =
        ConicOrientation::<EclipticMeanJ2000>::try_new(12.0 * DEG, 34.0 * DEG, 56.0 * DEG).unwrap();
    let periapsis: OrientedConic<PeriapsisParam<AstronomicalUnit>, EclipticMeanJ2000> =
        OrientedConic::new(PeriapsisParam::try_new(0.5 * AU, 1.4).unwrap(), orientation);
    let semi_major: OrientedConic<SemiMajorAxisParam<Meter>, EclipticMeanJ2000> =
        OrientedConic::new(
            SemiMajorAxisParam::try_new(5.0 * M, 0.1).unwrap(),
            orientation,
        );

    let periapsis_json =
        serde_json::to_string(&periapsis).expect("serialize OrientedConic<PeriapsisParam, _>");
    let periapsis_deserialized: OrientedConic<PeriapsisParam<AstronomicalUnit>, EclipticMeanJ2000> =
        serde_json::from_str(&periapsis_json).expect("deserialize OrientedConic<PeriapsisParam, _>");
    assert_eq!(periapsis, periapsis_deserialized);

    let semi_major_json =
        serde_json::to_string(&semi_major).expect("serialize OrientedConic<SemiMajorAxisParam, _>");
    let semi_major_deserialized: OrientedConic<SemiMajorAxisParam<Meter>, EclipticMeanJ2000> =
        serde_json::from_str(&semi_major_json)
            .expect("deserialize OrientedConic<SemiMajorAxisParam, _>");
    assert_eq!(semi_major, semi_major_deserialized);
}

// =============================================================================
// Ellipsoidal Position Serde Tests
// =============================================================================

#[test]
fn test_ellipsoidal_position_serde_roundtrip() {
    use affn::ellipsoidal::Position as EllipsoidalPosition;
    use qtty::angular::Degrees;
    use qtty::unit::Meter;

    let pos = EllipsoidalPosition::<TestCenter, TestFrame, Meter>::new(
        Degrees::new(10.5),
        Degrees::new(48.2),
        qtty::Quantity::<Meter>::new(350.0),
    )
    .unwrap();

    let json = serde_json::to_string(&pos).expect("serialize ellipsoidal Position");
    let deserialized: EllipsoidalPosition<TestCenter, TestFrame, Meter> =
        serde_json::from_str(&json).expect("deserialize ellipsoidal Position");

    assert_eq!(pos.longitude(), deserialized.longitude());
    assert_eq!(pos.latitude(), deserialized.latitude());
    assert_eq!(pos.ellipsoidal_height(), deserialized.ellipsoidal_height());
}

#[test]
fn test_ellipsoidal_position_serde_with_center_params() {
    use affn::ellipsoidal::Position as EllipsoidalPosition;
    use qtty::angular::Degrees;
    use qtty::unit::Meter;

    let params = CenterParams {
        x: 1.0,
        y: 2.0,
        z: 3.0,
    };
    let pos = EllipsoidalPosition::<ParameterizedCenter, TestFrame, Meter>::new_with_params(
        params.clone(),
        Degrees::new(-74.0),
        Degrees::new(40.7),
        qtty::Quantity::<Meter>::new(10.0),
    )
    .unwrap();

    let json = serde_json::to_string(&pos).expect("serialize ellipsoidal Position with params");
    assert!(json.contains("center_params"));
    let deserialized: EllipsoidalPosition<ParameterizedCenter, TestFrame, Meter> =
        serde_json::from_str(&json).expect("deserialize ellipsoidal Position with params");

    assert_eq!(pos.center_params(), deserialized.center_params());
    assert_eq!(pos.longitude(), deserialized.longitude());
    assert_eq!(pos.latitude(), deserialized.latitude());
    assert_eq!(pos.ellipsoidal_height(), deserialized.ellipsoidal_height());
}

#[test]
fn test_ellipsoidal_position_serde_missing_field_error() {
    use affn::ellipsoidal::Position as EllipsoidalPosition;
    use qtty::unit::Meter;

    let bad_json = r#"{"lon_deg": 10.0, "lat_deg": 20.0}"#;
    let result =
        serde_json::from_str::<EllipsoidalPosition<TestCenter, TestFrame, Meter>>(bad_json);
    assert!(result.is_err());
}

#[test]
fn test_ellipsoidal_position_serde_duplicate_field_error() {
    use affn::ellipsoidal::Position as EllipsoidalPosition;
    use qtty::unit::Meter;

    let bad_json = r#"{"lon_deg": 10.0, "lon_deg": 11.0, "lat_deg": 20.0, "height": 0.0}"#;
    let result =
        serde_json::from_str::<EllipsoidalPosition<TestCenter, TestFrame, Meter>>(bad_json);
    assert!(result.is_err());
}

#[test]
fn test_ellipsoidal_position_serde_unknown_field_ignored() {
    use affn::ellipsoidal::Position as EllipsoidalPosition;
    use qtty::unit::Meter;

    let json_with_extra =
        r#"{"lon_deg": 5.0, "lat_deg": 10.0, "height": 100.0, "unknown": "ignored"}"#;
    let result =
        serde_json::from_str::<EllipsoidalPosition<TestCenter, TestFrame, Meter>>(json_with_extra);
    assert!(result.is_ok());
}

// =============================================================================
// Conic serde error path tests
// =============================================================================

#[test]
fn test_periapsis_param_serde_rejects_invalid() {
    // eccentricity = -1 is invalid; deserialization should fail
    let bad_json = r#"{"periapsis_distance": 1000.0, "eccentricity": -1.0}"#;
    let result = serde_json::from_str::<PeriapsisParam<Meter>>(bad_json);
    assert!(result.is_err());
}

#[test]
fn test_semi_major_axis_param_serde_rejects_parabolic() {
    let bad_json = r#"{"semi_major_axis": 1000.0, "eccentricity": 1.0}"#;
    let result = serde_json::from_str::<SemiMajorAxisParam<Meter>>(bad_json);
    assert!(result.is_err());
}

#[test]
#[cfg(feature = "astro")]
fn test_conic_orientation_serde_roundtrip() {
    let ori =
        ConicOrientation::<EclipticMeanJ2000>::try_new(30.0 * DEG, 60.0 * DEG, 90.0 * DEG).unwrap();
    let json = serde_json::to_string(&ori).expect("serialize ConicOrientation");
    let deserialized: ConicOrientation<EclipticMeanJ2000> =
        serde_json::from_str(&json).expect("deserialize ConicOrientation");
    assert_eq!(ori.inclination(), deserialized.inclination());
    assert_eq!(
        ori.longitude_of_ascending_node(),
        deserialized.longitude_of_ascending_node()
    );
    assert_eq!(
        ori.argument_of_periapsis(),
        deserialized.argument_of_periapsis()
    );
}

#[test]
#[cfg(feature = "astro")]
fn test_conic_orientation_serde_rejects_non_finite() {
    let bad_json = r#"{"inclination": 0.0, "longitude_of_ascending_node": 0.0, "argument_of_periapsis": "inf"}"#;
    let result = serde_json::from_str::<ConicOrientation<EclipticMeanJ2000>>(bad_json);
    assert!(result.is_err());
}

#[test]
fn missing_runtime_center_context_is_rejected_in_all_position_schemas() {
    use affn::ellipsoidal;

    let cartesian = Position::<TestCenter, TestFrame, Meter>::new(1.0, 2.0, 3.0);
    let spherical = SphericalPosition::<TestCenter, TestFrame, Meter>::new_with_params(
        (),
        10.0 * DEG,
        20.0 * DEG,
        3.0 * M,
    )
    .unwrap();
    let ellipsoidal =
        ellipsoidal::Position::<TestCenter, TestFrame, Meter>::new(10.0 * DEG, 20.0 * DEG, 3.0 * M)
            .unwrap();
    let cartesian_json = serde_json::to_string(&cartesian).unwrap();
    let spherical_json = serde_json::to_string(&spherical).unwrap();
    let ellipsoidal_json = serde_json::to_string(&ellipsoidal).unwrap();

    let errors = [
        serde_json::from_str::<Position<ParameterizedCenter, TestFrame, Meter>>(&cartesian_json)
            .unwrap_err(),
        serde_json::from_str::<SphericalPosition<ParameterizedCenter, TestFrame, Meter>>(
            &spherical_json,
        )
        .unwrap_err(),
        serde_json::from_str::<ellipsoidal::Position<ParameterizedCenter, TestFrame, Meter>>(
            &ellipsoidal_json,
        )
        .unwrap_err(),
    ];
    for error in errors {
        assert!(error.to_string().contains("missing field `center_params`"));
    }

    assert!(
        serde_json::from_str::<Position<TestCenter, TestFrame, Meter>>(&cartesian_json).is_ok()
    );
    assert!(
        serde_json::from_str::<SphericalPosition<TestCenter, TestFrame, Meter>>(&spherical_json)
            .is_ok()
    );
    assert!(
        serde_json::from_str::<ellipsoidal::Position<TestCenter, TestFrame, Meter>>(
            &ellipsoidal_json
        )
        .is_ok()
    );

    let mut invalid = serde_json::to_value(spherical).unwrap();
    invalid[TestFrame::distance_name()] = serde_json::to_value(-3.0 * M).unwrap();
    assert!(
        serde_json::from_value::<SphericalPosition<TestCenter, TestFrame, Meter>>(invalid).is_err()
    );
}

#[test]
fn zero_sized_runtime_context_is_explicit() {
    #[derive(Debug, Copy, Clone)]
    struct ContextCenter;

    #[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
    struct ExplicitIdentity;

    impl ReferenceCenter for ContextCenter {
        type Params = ExplicitIdentity;

        fn center_name() -> &'static str {
            "ContextCenter"
        }
    }

    type ContextPoint = Position<ContextCenter, TestFrame, Meter>;
    let point = ContextPoint::new_with_params(ExplicitIdentity, 1.0, 2.0, 3.0);
    let mut json = serde_json::to_value(point).unwrap();
    assert!(json.get("center_params").is_some());
    assert!(serde_json::from_value::<ContextPoint>(json.clone()).is_ok());

    json.as_object_mut().unwrap().remove("center_params");
    let error = serde_json::from_value::<ContextPoint>(json).unwrap_err();
    assert!(error.to_string().contains("missing field `center_params`"));
}

#[test]
fn coordinate_schemas_reject_noncanonical_angles_and_incompatible_fields() {
    type Geodetic = affn::ellipsoidal::Position<TestCenter, TestFrame, Meter>;
    type Spherical = SphericalPosition<TestCenter, TestFrame, Meter>;

    assert!(serde_json::from_str::<Geodetic>(r#"{"lon_deg":180,"lat_deg":0,"height":3}"#).is_err());
    assert!(serde_json::from_str::<Geodetic>(r#"{"lon_deg":0,"lat_deg":91,"height":3}"#).is_err());
    assert!(serde_json::from_str::<Spherical>(r#"{"polar":91,"azimuth":0,"distance":3}"#).is_err());
    assert!(
        serde_json::from_str::<SphericalDirection<TestFrame>>(r#"{"polar":0,"azimuth":360}"#)
            .is_err()
    );

    let cartesian = Position::<TestCenter, TestFrame, Meter>::new(1.0, 2.0, 3.0);
    let cartesian_json = serde_json::to_value(cartesian).unwrap();
    assert!(serde_json::from_value::<Spherical>(cartesian_json.clone()).is_err());
    assert!(serde_json::from_value::<Geodetic>(cartesian_json).is_err());
}

#[test]
fn geodetic_wire_roundtrip_preserves_small_canonical_angles() {
    type Geodetic = affn::ellipsoidal::Position<TestCenter, TestFrame, Meter>;
    let position = Geodetic::from_canonical(1e-18 * DEG, 2e-18 * DEG, -3.0 * M).unwrap();
    let restored: Geodetic =
        serde_json::from_value(serde_json::to_value(position).unwrap()).unwrap();
    assert_eq!(restored.longitude(), position.longitude());
    assert_eq!(restored.latitude(), position.latitude());
    assert_eq!(restored.ellipsoidal_height(), position.ellipsoidal_height());
}

#[test]
fn cartesian_vector_and_direction_decode_from_a_reader() {
    type LengthVector = Vector<TestFrame, Meter>;
    type Direction = CartesianDirection<TestFrame>;
    let vector: LengthVector =
        serde_json::from_reader(r#"{"xyz":[1,2,3],"extension":true}"#.as_bytes()).unwrap();
    assert_eq!(vector, LengthVector::new(1.0, 2.0, 3.0));
    let direction: Direction = serde_json::from_reader(r#"{"xyz":[1,0,0]}"#.as_bytes()).unwrap();
    assert_eq!(direction.as_array(), [1.0, 0.0, 0.0]);
    assert!(serde_json::from_reader::<_, Direction>(r#"{"xyz":[2,0,0]}"#.as_bytes()).is_err());
    assert!(serde_json::from_reader::<_, LengthVector>(
        r#"{"xyz":[1,2,3],"xyz":[4,5,6]}"#.as_bytes()
    )
    .is_err());
}

#[test]
fn cartesian_vector_i64_round_trip_preserves_exact_bits() {
    let exact = (1_i64 << 53) + 3;
    let v = Vector::<TestFrame, Meter, i64>::new(exact, -7, 11);
    let json = serde_json::to_string(&v).unwrap();
    let back: Vector<TestFrame, Meter, i64> = serde_json::from_str(&json).unwrap();
    assert_eq!(back.x().value(), exact);
    assert_eq!(back.y().value(), -7);
    assert_eq!(back.z().value(), 11);
}

#[test]
fn cartesian_direction_f32_round_trip_and_rejects_non_unit() {
    let dir = CartesianDirection::<TestFrame, f32>::new(0.0, 1.0, 0.0).unwrap();
    let json = serde_json::to_string(&dir).unwrap();
    let back: CartesianDirection<TestFrame, f32> = serde_json::from_str(&json).unwrap();
    assert!((back.y() - 1.0).abs() < 1e-6);

    let bad = r#"{"xyz":[2.0,0.0,0.0]}"#;
    assert!(serde_json::from_str::<CartesianDirection<TestFrame, f32>>(bad).is_err());
}

#[test]
fn f64_vector_wire_format_compatibility() {
    let v = Vector::<TestFrame, Meter>::new(1.5, -2.25, 3.0);
    let json = serde_json::to_string(&v).unwrap();
    assert_eq!(json, r#"{"xyz":[1.5,-2.25,3.0]}"#);
    let back: Vector<TestFrame, Meter> = serde_json::from_str(&json).unwrap();
    assert_eq!(back.x().value(), 1.5);
    assert_eq!(back.y().value(), -2.25);
    assert_eq!(back.z().value(), 3.0);

    // Historical bare schema without unknown fields.
    let legacy = r#"{"xyz":[0.0,1.0,0.0]}"#;
    let unit: Vector<TestFrame, Meter> = serde_json::from_str(legacy).unwrap();
    assert_eq!(unit.y().value(), 1.0);
}

#[test]
fn f64_position_wire_format_with_and_without_params() {
    let plain = Position::<TestCenter, TestFrame, Meter>::new(1.0, 2.0, 3.0);
    assert_eq!(
        serde_json::to_string(&plain).unwrap(),
        r#"{"xyz":[1.0,2.0,3.0]}"#
    );

    let params = CenterParams {
        x: 10.0,
        y: 20.0,
        z: 30.0,
    };
    let with_params = Position::<ParameterizedCenter, TestFrame, Meter>::new_with_params(
        params.clone(),
        4.0,
        5.0,
        6.0,
    );
    let json = serde_json::to_string(&with_params).unwrap();
    assert_eq!(
        json,
        r#"{"xyz":[4.0,5.0,6.0],"center_params":{"x":10.0,"y":20.0,"z":30.0}}"#
    );
    let back: Position<ParameterizedCenter, TestFrame, Meter> =
        serde_json::from_str(&json).unwrap();
    assert_eq!(back.center_params(), &params);
}

#[test]
fn f32_position_with_params_round_trip() {
    #[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
    struct F32Params {
        offset: f32,
    }

    #[derive(Debug, Copy, Clone)]
    struct F32Center;

    impl ReferenceCenter for F32Center {
        type Params = F32Params;
        fn center_name() -> &'static str {
            "F32Center"
        }
    }

    let pos = Position::<F32Center, TestFrame, Meter, f32>::new_with_params(
        F32Params { offset: 1.25 },
        0.5,
        -1.0,
        2.0,
    );
    let json = serde_json::to_string(&pos).unwrap();
    assert_eq!(
        json,
        r#"{"xyz":[0.5,-1.0,2.0],"center_params":{"offset":1.25}}"#
    );
    let back: Position<F32Center, TestFrame, Meter, f32> = serde_json::from_str(&json).unwrap();
    assert_eq!(back.x().value(), 0.5);
    assert_eq!(back.center_params().offset, 1.25);
}

#[cfg(feature = "scalar-rational")]
#[test]
fn rational_cartesian_round_trips_with_forwarded_serde() {
    use num_rational::Rational64;

    type RationalVector = Vector<TestFrame, Meter, Rational64>;
    let vector = RationalVector::new(
        Rational64::new(1, 3),
        Rational64::new(-2, 7),
        Rational64::new(0, 1),
    );
    let json = serde_json::to_string(&vector).unwrap();
    let result: RationalVector = serde_json::from_str(&json).unwrap();
    assert_eq!(result, vector);
}

#[test]
fn curvilinear_and_conic_f32_round_trip_with_existing_field_names() {
    use affn::conic::{ConicOrientation, OrientedConic};
    use affn::ellipsoidal;
    use qtty::Quantity;

    type Spherical = SphericalPosition<TestCenter, TestFrame, Meter, f32>;
    let position = Spherical::new_with_params(
        (),
        Quantity::new(20.0),
        Quantity::new(30.0),
        Quantity::new(2.0),
    )
    .unwrap();
    let json = serde_json::to_value(position).unwrap();
    assert_eq!(json["polar"], 20.0);
    let loaded: Spherical = serde_json::from_value(json).unwrap();
    assert_eq!(loaded.polar_angle(), position.polar_angle());
    assert_eq!(loaded.radial_distance(), position.radial_distance());

    let direction = position.direction();
    let loaded: SphericalDirection<TestFrame, f32> =
        serde_json::from_value(serde_json::to_value(direction).unwrap()).unwrap();
    assert_eq!(loaded.azimuth_angle(), direction.azimuth_angle());

    type Geodetic = ellipsoidal::Position<TestCenter, TestFrame, Meter, f32>;
    let geodetic = Geodetic::new(
        Quantity::new(-20.0),
        Quantity::new(30.0),
        Quantity::new(-2.0),
    )
    .unwrap();
    let json = serde_json::to_value(geodetic).unwrap();
    assert_eq!(json["lon_deg"], -20.0);
    assert_eq!(serde_json::from_value::<Geodetic>(json).unwrap(), geodetic);

    type Conic = OrientedConic<PeriapsisParam<Meter, f32>, TestFrame>;
    let conic = Conic::new(
        PeriapsisParam::try_new(Quantity::new(2.0), 0.5).unwrap(),
        ConicOrientation::try_new(Quantity::new(15.0), Quantity::new(90.0), Quantity::zero())
            .unwrap(),
    );
    let loaded: Conic = serde_json::from_value(serde_json::to_value(conic).unwrap()).unwrap();
    assert_eq!(loaded, conic);
}

#[test]
fn scalar_schema_rejects_incompatible_values() {
    type IntegerVector = Vector<TestFrame, Meter, i32>;
    for invalid in [
        r#"{"xyz":[1,2.5,3]}"#,
        r#"{"xyz":[1,2147483648,3]}"#,
        r#"{"xyz":[1,null,3]}"#,
        r#"{"xyz":[1,{"value":2,"unit":"km"},3]}"#,
    ] {
        assert!(
            serde_json::from_str::<IntegerVector>(invalid).is_err(),
            "{invalid}"
        );
    }
}

#[test]
fn invariant_schemas_reject_nonfinite_and_noncanonical_angles() {
    use affn::conic::ConicOrientation;
    use serde::de::value::{Error, MapDeserializer};

    let invalid = [("polar", 0.0), ("azimuth", f64::INFINITY)];
    let result = SphericalDirection::<TestFrame>::deserialize(MapDeserializer::<_, Error>::new(
        invalid.into_iter(),
    ));
    assert!(result.unwrap_err().to_string().contains("non-finite"));
    let invalid = [
        ("inclination", 20.0),
        ("longitude_of_ascending_node", 360.0),
        ("argument_of_periapsis", 30.0),
    ];
    let result = ConicOrientation::<TestFrame>::deserialize(MapDeserializer::<_, Error>::new(
        invalid.into_iter(),
    ));
    assert!(result
        .unwrap_err()
        .to_string()
        .contains("longitude_of_ascending_node"));
}

#[test]
fn spherical_schema_rejects_ambiguous_names() {
    #[derive(Debug, Copy, Clone)]
    struct AmbiguousFrame;
    impl ReferenceFrame for AmbiguousFrame {
        fn frame_name() -> &'static str {
            "ambiguous"
        }
    }
    impl SphericalNaming for AmbiguousFrame {
        fn polar_name() -> &'static str {
            "angle"
        }
        fn azimuth_name() -> &'static str {
            "angle"
        }
    }

    type Direction = SphericalDirection<AmbiguousFrame>;
    let direction = Direction::try_from_canonical(0.0 * DEG, 30.0 * DEG).unwrap();
    assert!(serde_json::to_string(&direction).is_err());
    assert!(serde_json::from_str::<Direction>(r#"{"angle":0}"#).is_err());
}
