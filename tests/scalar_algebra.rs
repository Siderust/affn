use affn::algebra::{Point2, Vector2};
use qtty::{
    unit::{Kilometer, Meter},
    Quantity,
};

#[test]
fn float_operations_preserve_scalar_and_units() {
    let point = Point2::<(), Kilometer, f32>::new(1.0, 2.0);
    let offset = Vector2::<(), Meter, f32>::new(250.0, -500.0);
    let moved: Point2<(), Kilometer, f32> = point + offset.to_unit();
    let delta: Vector2<(), Meter, f32> = (moved - point).to_unit();
    assert_eq!(delta, offset);
    assert_eq!(delta.scale(2.0).x(), Quantity::<Meter, f32>::new(500.0));
}

#[test]
fn integer_components_preserve_full_range_and_layout() {
    macro_rules! check {
        ($($scalar:ty),+) => {$(
            let point = Point2::<(), Meter, $scalar>::from_values([
                <$scalar>::MIN,
                <$scalar>::MAX,
            ]);
            assert_eq!(point.x().value(), <$scalar>::MIN);
            assert_eq!(point.y().value(), <$scalar>::MAX);
            assert_eq!(size_of::<Point2<(), Meter, $scalar>>(), size_of::<[$scalar; 2]>());
            let vector = Vector2::<(), Meter, $scalar>::from_components(point.coordinates());
            assert_eq!(vector.components(), point.coordinates());
            assert_eq!(size_of::<Vector2<(), Meter, $scalar>>(), size_of::<[$scalar; 2]>());
        )+};
    }
    check!(i8, i16, i32, i64, i128, u32);
}

#[test]
fn inner_product_uses_qtty_product_unit_and_reports_overflow() {
    type Product = <Meter as qtty::unit::UnitMul<Kilometer>>::Output;
    let left = Vector2::<(), Meter, f32>::new(2.0, -3.0);
    let right = Vector2::<(), Kilometer, f32>::new(4.0, 5.0);
    let result: Quantity<Product, f32> = left.try_dot(right).unwrap();
    assert_eq!(result, left.x() * right.x() + left.y() * right.y());

    let huge = Vector2::<(), Meter, f32>::new(f32::MAX, f32::MAX);
    assert_eq!(
        huge.try_dot(Vector2::<(), Meter, f32>::new(2.0, -2.0)),
        Err(affn::NumericalError::OutOfRange)
    );
    let invalid = Vector2::<(), Meter, f32>::new(f32::NAN, 1.0);
    assert_eq!(
        left.try_dot(invalid),
        Err(affn::NumericalError::NonFiniteInput)
    );
}

#[test]
fn integer_affine_add_sub_preserves_values() {
    let a = Point2::<(), Meter, i32>::from_values([10, -20]);
    let d = Vector2::<(), Meter, i32>::from_values([3, 4]);
    let b = a + d;
    assert_eq!(b.x().value(), 13);
    assert_eq!(b.y().value(), -16);
    let back: Vector2<(), Meter, i32> = b - a;
    assert_eq!(back, d);
}

#[test]
fn try_to_unit_rejects_inexact_integer_conversion() {
    let meters = Vector2::<(), Meter, i32>::from_values([1500, 0]);
    assert!(meters.try_to_unit::<Kilometer>().is_err());
    let exact = Vector2::<(), Meter, i32>::from_values([2000, 1000]);
    let km = exact.try_to_unit::<Kilometer>().unwrap();
    assert_eq!(km.x().value(), 2);
    assert_eq!(km.y().value(), 1);
}
