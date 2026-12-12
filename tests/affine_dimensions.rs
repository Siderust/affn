use affn::algebra::{Point, Vector};
use affn::{cartesian, planar, DeriveReferenceCenter, DeriveReferenceFrame};
use qtty::{
    units::{Kilometer, Meter},
    Quantity,
};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Frame;

#[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
#[center(params = u32)]
struct Site;

fn assert_affine<const N: usize>() {
    let point = Point::<(), Meter, N>::from_values([1000.0; N]);
    let offset = Vector::<(), Meter, N>::from_values([250.0; N]);
    assert_eq!((point + offset) - point, offset);
    assert_eq!((point - offset) + offset, point);
    assert_eq!(
        offset.to_unit::<Kilometer>().components(),
        [Quantity::<Kilometer>::new(0.25); N]
    );
}

#[test]
fn shared_affine_identities() {
    assert_affine::<1>();
    assert_affine::<2>();
    assert_affine::<3>();
    assert_affine::<6>();
}

#[test]
fn typed_positions_keep_center_parameters_through_translation_and_conversion() {
    let planar = planar::Position::<Site, Frame, Meter>::new_with_params(7, 1000.0, 0.0)
        + planar::Displacement::new(2000.0, 1000.0);
    let cartesian = cartesian::Position::<Site, Frame, Meter>::new_with_params(7, 1000.0, 0.0, 0.0)
        + cartesian::Displacement::new(2000.0, 1000.0, 0.0);
    let planar = planar.to_unit::<Kilometer>();
    let cartesian = cartesian.to_unit::<Kilometer>();
    assert_eq!(planar.center_params(), cartesian.center_params());
    assert_eq!(*cartesian.center_params(), 7);
    assert_eq!(planar.x(), Quantity::<Kilometer>::new(3.0));
    assert_eq!(planar.y(), Quantity::<Kilometer>::new(1.0));
    assert_eq!(cartesian.x(), planar.x());
    assert_eq!(cartesian.y(), planar.y());
}
