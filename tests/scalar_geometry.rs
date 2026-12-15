//! Scalar-family coverage for affine and curvilinear geometry.

use core::mem::size_of;

use affn::cartesian::{Direction, Displacement, Position, Vector};
use affn::planar;
use affn::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};
use qtty::convert::ConversionError;
use qtty::unit::{Kilometer, Meter};
use qtty::Quantity;

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct Lab;

impl affn::ellipsoid::HasEllipsoid for Lab {
    type Ellipsoid = affn::ellipsoid::Wgs84;
}

#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct Origin;

#[test]
fn cartesian_f32_preserves_scalar_through_affine_ops() {
    let a = Position::<Origin, Lab, Meter, f32>::new(1.0, 2.0, 3.0);
    let d = Displacement::<Lab, Meter, f32>::new(0.5, -1.0, 0.25);
    let b = a + d;
    let back: Displacement<Lab, Meter, f32> = b - a;
    assert_eq!(back, d);
    assert!((b.x().value() - 1.5).abs() < 1e-6);
    assert!((b.y().value() - 1.0).abs() < 1e-6);
    assert!((b.z().value() - 3.25).abs() < 1e-6);
}

#[test]
fn cartesian_integer_storage_and_affine_arithmetic() {
    let a = Position::<Origin, Lab, Meter, i64>::new(1_000, -2, 3);
    let d = Displacement::<Lab, Meter, i64>::new(4, 5, -6);
    let b = a + d;
    assert_eq!(b.x().value(), 1_004);
    assert_eq!(b.y().value(), 3);
    assert_eq!(b.z().value(), -3);
    let delta: Displacement<Lab, Meter, i64> = b - a;
    assert_eq!(delta, d);
    assert_eq!(
        size_of::<Position<Origin, Lab, Meter, i64>>(),
        size_of::<[i64; 3]>()
    );
}

#[test]
fn integer_beyond_f64_mantissa_is_preserved() {
    // 2^53 + 3 is not exactly representable as f64.
    let exact = (1_i64 << 53) + 3;
    let point = Position::<Origin, Lab, Meter, i64>::new(exact, 0, 0);
    assert_eq!(point.x().value(), exact);
    assert_ne!(exact as f64 as i64, exact);
}

#[test]
fn unsigned_vectors_add_but_cannot_negate() {
    let a = Vector::<Lab, Meter, u32>::new(1, 2, 3);
    let b = Vector::<Lab, Meter, u32>::new(4, 5, 6);
    let sum = a + b;
    assert_eq!(sum.x().value(), 5);
    assert_eq!(sum.as_array().map(Quantity::value), [5, 7, 9]);
}

#[test]
fn exact_unit_conversion_reports_precision_loss() {
    let meters = Displacement::<Lab, Meter, i32>::new(1500, 0, 0);
    assert!(matches!(
        meters.try_to_unit::<Kilometer>(),
        Err(ConversionError::PrecisionLoss)
    ));
    let exact = Displacement::<Lab, Meter, i32>::new(2000, 0, 0);
    let km = exact.try_to_unit::<Kilometer>().unwrap();
    assert_eq!(km.x().value(), 2);
}

#[test]
fn normalize_requires_real_scalar() {
    let v = Displacement::<Lab, Meter, f32>::new(3.0, 4.0, 0.0);
    let dir = v.normalize().unwrap();
    assert!((dir.x() - 0.6).abs() < 1e-6);
    assert!((dir.y() - 0.8).abs() < 1e-6);
    let rebuilt = dir.scale(Quantity::<Meter, f32>::new(5.0));
    assert!((rebuilt.x().value() - 3.0).abs() < 1e-5);
}

#[test]
fn zero_direction_is_a_domain_error() {
    assert_eq!(
        Direction::<Lab, f64>::new(0.0, 0.0, 0.0).err(),
        Some(affn::NumericalError::ZeroVector)
    );
}

#[test]
fn planar_f32_and_integer_geometry() {
    let p = planar::Position::<Origin, Lab, Meter, f32>::new(3.0, 4.0);
    assert!((p.distance().value() - 5.0).abs() < 1e-6);
    let offset = planar::Displacement::<Lab, Meter, f32>::new(1.0, -1.0);
    let moved = p + offset;
    assert!((moved.x().value() - 4.0).abs() < 1e-6);

    let discrete = planar::Position::<Origin, Lab, Meter, i32>::new(10, -20);
    let step = planar::Displacement::<Lab, Meter, i32>::new(1, 2);
    let next = discrete + step;
    assert_eq!(next.x().value(), 11);
    assert_eq!(next.y().value(), -18);
}

#[test]
fn layout_matches_raw_scalar_arrays() {
    assert_eq!(
        size_of::<Displacement<Lab, Meter, f32>>(),
        size_of::<[f32; 3]>()
    );
    assert_eq!(size_of::<Direction<Lab, f32>>(), size_of::<[f32; 3]>());
    assert_eq!(
        size_of::<planar::Direction<Lab, f32>>(),
        size_of::<[f32; 2]>()
    );
}

#[cfg(feature = "scalar-rational")]
mod rational {
    use super::*;
    use num_rational::Rational64;

    #[test]
    fn rational_affine_arithmetic_is_exact() {
        type R = Rational64;
        let a = Position::<Origin, Lab, Meter, R>::new(R::new(1, 3), R::new(1, 6), R::new(0, 1));
        let d = Displacement::<Lab, Meter, R>::new(R::new(1, 3), R::new(1, 3), R::new(0, 1));
        let b = a.try_add_exact(&d).unwrap();
        assert_eq!(b.x().value(), R::new(2, 3));
        assert_eq!(b.y().value(), R::new(1, 2));
        let back: Displacement<Lab, Meter, R> = b.try_sub_exact(&a).unwrap();
        assert_eq!(back, d);
        assert_eq!(back.try_dot_exact(&d).unwrap().value(), R::new(2, 9));
    }
}

#[test]
fn try_dot_reports_product_overflow_for_f32() {
    let a = Vector::<Lab, Meter, f32>::new(f32::MAX, 0.0, 0.0);
    let b = Vector::<Lab, Meter, f32>::new(f32::MAX, 0.0, 0.0);
    // Single product overflows before accumulation.
    assert_eq!(a.try_dot(&b).err(), Some(affn::NumericalError::OutOfRange));
}

#[test]
fn try_dot_reports_accumulation_overflow_for_f32() {
    let a = Vector::<Lab, Meter, f32>::new(f32::MAX, f32::MAX, 0.0);
    let b = Vector::<Lab, Meter, f32>::new(1.0, 1.0, 0.0);
    // Each product is representable; the sum overflows.
    let p0 = (a.x() * b.x()).value();
    let p1 = (a.y() * b.y()).value();
    assert!(p0.is_finite() && p1.is_finite());
    assert_eq!(a.try_dot(&b).err(), Some(affn::NumericalError::OutOfRange));
}

#[test]
fn try_dot_rejects_nonfinite_inputs() {
    let a = Vector::<Lab, Meter, f64>::new(f64::NAN, 0.0, 0.0);
    let b = Vector::<Lab, Meter, f64>::new(1.0, 0.0, 0.0);
    assert_eq!(
        a.try_dot(&b).err(),
        Some(affn::NumericalError::NonFiniteInput)
    );
}

#[test]
fn try_dot_succeeds_for_ordinary_f64() {
    let a = Vector::<Lab, Meter>::new(1.0, 2.0, 3.0);
    let b = Vector::<Lab, Meter>::new(4.0, 5.0, 6.0);
    assert!((a.try_dot(&b).unwrap().value() - 32.0).abs() < 1e-12);
}

#[test]
fn exact_dot_preserves_product_units_and_checks_intermediates() {
    let a = Vector::<Lab, Meter, i64>::new(1, 2, 3);
    let b = Vector::<Lab, Meter, i64>::new(4, 5, 6);
    let product: Quantity<<Meter as qtty::unit::UnitMul<Meter>>::Output, i64> =
        a.try_dot_exact(&b).unwrap();
    assert_eq!(product.value(), 32);

    let a = Vector::<Lab, Meter, i64>::new(i64::MAX, i64::MAX, 0);
    let b = Vector::<Lab, Meter, i64>::new(2, 0, 0);
    assert_eq!(a.try_dot_exact(&b), Err(ConversionError::Overflow));
    let b = Vector::<Lab, Meter, i64>::new(1, 1, 0);
    assert_eq!(a.try_dot_exact(&b), Err(ConversionError::Overflow));

    let a = planar::Vector::<Lab, Meter, u32>::new(3, 4);
    let b = planar::Vector::<Lab, Meter, u32>::new(1, 2);
    assert_eq!(a.try_dot_exact(&b).unwrap().value(), 11);
}

#[test]
fn magnitude_avoids_intermediate_overflow_f32() {
    let v = Vector::<Lab, Meter, f32>::new(1e30, 0.0, 0.0);
    let mag = v.magnitude().value();
    assert!(
        mag.is_finite(),
        "hypot fold must keep 1e30 finite, got {mag}"
    );
    assert!((mag - 1e30).abs() / 1e30 < 1e-5);
}

#[test]
fn magnitude_avoids_intermediate_underflow_f32() {
    let v = Vector::<Lab, Meter, f32>::new(1e-30, 0.0, 0.0);
    let mag = v.magnitude().value();
    assert!(mag.is_finite());
    assert!(mag > 0.0);
    assert!((mag - 1e-30).abs() / 1e-30 < 1e-5);
}

#[test]
fn magnitude_zero_is_zero_and_normalize_fails() {
    let v = Displacement::<Lab, Meter, f64>::new(0.0, 0.0, 0.0);
    assert_eq!(v.magnitude().value(), 0.0);
    assert_eq!(v.normalize().err(), Some(affn::NumericalError::ZeroVector));
}

#[test]
fn magnitude_mixed_scale_and_nonfinite() {
    let mixed = Vector::<Lab, Meter, f32>::new(1e20, 1.0, 1e-20);
    let mag = mixed.magnitude().value();
    assert!(mag.is_finite());
    assert!((mag - 1e20).abs() / 1e20 < 1e-5);

    let inf = Vector::<Lab, Meter, f64>::new(f64::INFINITY, 0.0, 0.0);
    assert!(inf.magnitude().value().is_infinite());
}

#[test]
fn planar_dot_try_dot_and_try_to_unit() {
    let a = planar::Vector::<Lab, Meter, f32>::new(3.0, 4.0);
    let b = planar::Vector::<Lab, Meter, f32>::new(1.0, 0.0);
    assert!((a.dot(&b).value() - 3.0).abs() < 1e-6);
    assert!((a.try_dot(&b).unwrap().value() - 3.0).abs() < 1e-6);
    assert!((a.magnitude_squared().value() - 25.0).abs() < 1e-5);

    let exact = planar::Vector::<Lab, Meter, i32>::new(2000, 0);
    let km = exact.try_to_unit::<Kilometer>().unwrap();
    assert_eq!(km.x().value(), 2);

    let pos = planar::Position::<Origin, Lab, Meter, i32>::new(2000, 0);
    let pos_km = pos.try_to_unit::<Kilometer>().unwrap();
    assert_eq!(pos_km.x().value(), 2);
}

#[test]
fn planar_magnitude_uses_hypot_for_large_f32() {
    let v = planar::Vector::<Lab, Meter, f32>::new(1e30, 0.0);
    let mag = v.magnitude().value();
    assert!(mag.is_finite());
    assert!((mag - 1e30).abs() / 1e30 < 1e-5);
}

#[test]
fn translation_and_rotation2_preserve_f32() {
    use affn::ops::{Rotation2, Translation3};
    use qtty::Quantity;

    let t = Translation3::<Meter, f32>::new(1.0, 2.0, 3.0).unwrap();
    assert_eq!(t.apply_array([0.0, 0.0, 0.0]).unwrap(), [1.0, 2.0, 3.0]);

    let r = Rotation2::<f32>::from_angle(Quantity::new(0.0)).unwrap();
    assert_eq!(r.apply_array([1.0_f32, 2.0]), [1.0, 2.0]);
}

#[test]
fn exact_affine_operations_check_overflow_without_losing_metadata() {
    let point = Position::<Origin, Lab, Meter, i32>::new(i32::MAX, 1, 0);
    let step = Displacement::<Lab, Meter, i32>::new(1, 0, 0);
    assert!(matches!(
        point.try_add_exact(&step),
        Err(ConversionError::Overflow)
    ));
    let previous = point.try_sub_vector_exact(&step).unwrap();
    assert_eq!(point.try_sub_exact(&previous).unwrap(), step);

    let origin = planar::Position::<Origin, Lab, Meter, u32>::new(0, 0);
    let step = planar::Displacement::<Lab, Meter, u32>::new(1, 2);
    let point = origin.try_add_exact(&step).unwrap();
    let delta = point.try_sub_exact(&origin).unwrap();
    assert_eq!([delta.x(), delta.y()], [step.x(), step.y()]);
    assert!(matches!(
        origin.try_sub_vector_exact(&step),
        Err(ConversionError::Overflow)
    ));
}

#[test]
fn exact_position_difference_checks_runtime_center_before_arithmetic() {
    use affn::cartesian::ExactPositionDifferenceError;

    #[derive(Debug, Copy, Clone)]
    struct Site;
    impl affn::centers::ReferenceCenter for Site {
        type Params = u8;
        fn center_name() -> &'static str {
            "site"
        }
    }

    type Point = Position<Site, Lab, Meter, i32>;
    let a = Point::new_with_params(1, i32::MAX, 0, 0);
    let b = Point::new_with_params(2, -1, 0, 0);
    let c = Point::new_with_params(1, -1, 0, 0);
    assert!(matches!(
        a.try_sub_exact(&b),
        Err(ExactPositionDifferenceError::CenterMismatch(_))
    ));
    assert!(matches!(
        a.try_sub_exact(&c),
        Err(ExactPositionDifferenceError::Arithmetic(
            ConversionError::Overflow
        ))
    ));

    let shifted = c.try_add_exact(&Displacement::new(1, 0, 0)).unwrap();
    assert_eq!(*shifted.center_params(), 1);
    assert_eq!(shifted.try_sub_exact(&c).unwrap().x().value(), 1);
}

#[test]
fn signed_exact_translation_checks_inverse_application_and_composition() {
    use affn::ops::{Translation2, Translation3};

    let min = Translation3::<Meter, i32>::from_exact([i32::MIN, 2, 0].map(Quantity::new));
    assert_eq!(min.try_inverse(), Err(ConversionError::Overflow));
    assert_eq!(
        min.try_apply_array([-1, 0, 0]),
        Err(ConversionError::Overflow)
    );
    assert_eq!(min.try_compose(&min), Err(ConversionError::Overflow));

    let shift = Translation2::<Meter, i32>::from_exact([3, -4].map(Quantity::new));
    assert_eq!(
        shift.try_to_unit::<Kilometer>(),
        Err(ConversionError::PrecisionLoss)
    );
    let metric = Translation2::<Meter, i32>::from_exact([2000, -3000].map(Quantity::new));
    assert_eq!(
        *metric.try_to_unit::<Kilometer>().unwrap().as_array(),
        [2, -3]
    );
    let inverse = shift.try_inverse().unwrap();
    assert_eq!(shift.try_compose(&inverse).unwrap(), Translation2::ZERO);
    let point = [10, 20].map(Quantity::new);
    assert_eq!(
        shift
            .try_apply_quantities(point)
            .unwrap()
            .map(Quantity::value),
        [13, 16]
    );
}

#[test]
fn spherical_f32_preserves_coordinates_through_pole_folding_and_cartesian_conversion() {
    use affn::spherical;
    use qtty::unit::{Degree, Radian};

    let position = spherical::Position::<Origin, Lab, Kilometer, f32>::new_with_params(
        (),
        Quantity::new(135.0),
        Quantity::new(0.0),
        Quantity::new(2.0),
    )
    .unwrap();
    assert_eq!(position.polar_angle().value(), 45.0);
    assert_eq!(position.azimuth_angle().value(), 180.0);

    let cartesian: Position<Origin, Lab, Kilometer, f32> = position.to_cartesian().unwrap();
    let expected = 2.0_f32.sqrt();
    assert!((cartesian.x().value() + expected).abs() < 5e-7);
    assert!(cartesian.y().value().abs() < 5e-7);
    assert!((cartesian.z().value() - expected).abs() < 5e-7);
    let round_trip = cartesian.to_spherical().unwrap();
    assert!((round_trip.radial_distance().value() - 2.0).abs() < 5e-7);
    assert!(
        position
            .direction()
            .angular_separation(&round_trip.direction())
            .to::<Degree>()
            .value()
            < 2e-5
    );

    let start = spherical::Direction::<Lab, f32>::try_from_canonical(
        Quantity::<Degree, f32>::zero(),
        Quantity::new(350.0),
    )
    .unwrap();
    let east =
        spherical::Direction::<Lab, f32>::try_new(Quantity::zero(), Quantity::new(370.0)).unwrap();
    let bearing: Quantity<Radian, f32> = start.position_angle_to(&east).unwrap();
    assert!((bearing.value() - core::f32::consts::FRAC_PI_2).abs() < 1e-6);
    let pole = Direction::<Lab, f32>::new(0.0, 0.0, 1.0)
        .unwrap()
        .to_spherical();
    assert_eq!(pole.polar_angle().value(), 90.0);
    assert_eq!(pole.azimuth_angle().value(), 0.0);
    assert!(
        spherical::Direction::<Lab, f32>::try_new(Quantity::new(f32::NAN), Quantity::zero())
            .is_err()
    );
}

#[test]
fn ellipsoidal_f32_cartesian_conversion_matches_equator_and_checks_ambiguous_interior() {
    use affn::ellipsoidal::{GeodeticError, Position as GeodeticPosition};

    let point = GeodeticPosition::<Origin, Lab, Meter, f32>::new(
        Quantity::new(0.0),
        Quantity::new(0.0),
        Quantity::new(100.0),
    )
    .unwrap();
    let cart: Position<Origin, Lab, Meter, f32> = point.to_cartesian().unwrap();
    assert_eq!(
        cart.as_array().map(Quantity::value),
        [6_378_237.0, 0.0, 0.0]
    );
    assert_eq!(GeodeticPosition::from_cartesian(&cart).unwrap(), point);

    let outside = GeodeticPosition::<Origin, Lab, Meter, f32>::new(
        Quantity::new(-17.89),
        Quantity::new(28.76),
        Quantity::new(2200.0),
    )
    .unwrap();
    let cart: Position<Origin, Lab, Meter, f32> = outside.to_cartesian().unwrap();
    let recovered: GeodeticPosition<Origin, Lab, Meter, f32> =
        GeodeticPosition::from_cartesian(&cart).unwrap();
    assert!((recovered.latitude().value() - 28.76).abs() < 1e-5);
    assert!((recovered.longitude().value() + 17.89).abs() < 1e-5);
    assert!((recovered.ellipsoidal_height().value() - 2200.0).abs() <= 2.0);

    assert_eq!(
        GeodeticPosition::<Origin, Lab, Meter, f32>::from_cartesian(
            &Position::<Origin, Lab, Meter, f32>::CENTER
        ),
        Err(GeodeticError::AmbiguousInterior),
    );
}

#[test]
fn conic_f32_classification_and_conversion_preserve_the_scalar_and_orientation() {
    use affn::conic::{ClassifiedPeriapsisParam, ConicOrientation, OrientedConic, PeriapsisParam};
    use qtty::unit::Degree;

    let shape = PeriapsisParam::<Kilometer, f32>::try_new(Quantity::new(2.0), 0.5).unwrap();
    let ClassifiedPeriapsisParam::Elliptic(shape) = shape.classify() else {
        panic!("e = 0.5 is elliptic");
    };
    let orientation = ConicOrientation::<Lab, f32>::try_new(
        Quantity::new(30.0),
        Quantity::new(365.0),
        Quantity::new(-90.0),
    )
    .unwrap();
    let conic = OrientedConic::new(shape, orientation)
        .to_semi_major_axis()
        .unwrap();
    let axis: Quantity<Kilometer, f32> = conic.shape().semi_major_axis();
    let longitude: Quantity<Degree, f32> = conic.orientation().longitude_of_ascending_node();
    assert_eq!(axis.value(), 4.0);
    assert_eq!(longitude.value(), 5.0);
    assert_eq!(conic.orientation().argument_of_periapsis().value(), 270.0);
    let near_parabolic =
        PeriapsisParam::<Kilometer, f32>::try_new(Quantity::new(2.0), 1.0 + f32::EPSILON).unwrap();
    assert!(matches!(
        near_parabolic.classify(),
        ClassifiedPeriapsisParam::Hyperbolic(_)
    ));
}
