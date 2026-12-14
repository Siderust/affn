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
