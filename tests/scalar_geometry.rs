//! Scalar-family coverage for Cartesian and planar geometry.

use core::mem::size_of;

use affn::cartesian::{Direction, Displacement, Position, Vector};
use affn::planar;
use affn::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};
use qtty::convert::ConversionError;
use qtty::unit::{Kilometer, Meter};
use qtty::Quantity;

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct Lab;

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
        let b = a + d;
        assert_eq!(b.x().value(), R::new(2, 3));
        assert_eq!(b.y().value(), R::new(1, 2));
        let back: Displacement<Lab, Meter, R> = b - a;
        assert_eq!(back, d);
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
fn try_dot_exact_keeps_ordinary_dot_only() {
    let a = Vector::<Lab, Meter, i64>::new(1, 2, 3);
    let b = Vector::<Lab, Meter, i64>::new(4, 5, 6);
    assert_eq!(a.dot(&b).value(), 32);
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

    let r = Rotation2::<f32>::new(Quantity::new(0.0)).unwrap();
    assert_eq!(r.apply_array([1.0_f32, 2.0]), [1.0, 2.0]);
}
