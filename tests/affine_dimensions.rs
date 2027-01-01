use affn::algebra::{Point, Vector};
use affn::{cartesian, planar, DeriveReferenceCenter, DeriveReferenceFrame};
use qtty::{
    unit::{Kilometer, Meter},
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

#[test]
fn seeded_affine_identities_and_dot_products_match_raw_integer_arithmetic() {
    // xorshift32 with a fixed, nonzero seed. Restrict coordinates to [-512, 511]
    // so sums, differences and six-term dot products are exact in i32.
    let mut state = 0x6a09_e667_u32;
    let mut component = || {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        (state & 1023) as i32 - 512
    };

    fn check<const N: usize>(component: &mut impl FnMut() -> i32) {
        for _ in 0..128 {
            let origin = core::array::from_fn(|_| component());
            let first = core::array::from_fn(|_| component());
            let second = core::array::from_fn(|_| component());
            let origin = Point::<(), Meter, N, i32>::from_values(origin);
            let u = Vector::<(), Meter, N, i32>::from_values(first);
            let v = Vector::<(), Meter, N, i32>::from_values(second);

            assert_eq!(((origin + u) + v) - origin, u + v);
            assert_eq!((origin + u) - u, origin);
            let dot: i32 = first.into_iter().zip(second).map(|(a, b)| a * b).sum();
            assert_eq!(u.try_dot_exact(v).unwrap().value(), dot);
        }
    }

    check::<1>(&mut component);
    check::<2>(&mut component);
    check::<3>(&mut component);
    check::<6>(&mut component);
}
