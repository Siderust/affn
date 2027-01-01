use affn::cartesian::{Displacement, Position};
use affn::{DeriveReferenceCenter, DeriveReferenceFrame};
use core::mem::{align_of, size_of};
use qtty::{unit::Meter, Quantity};
use std::hint::black_box;

#[derive(Debug, Copy, Clone, DeriveReferenceCenter)]
struct Origin;

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Frame;

type Point<S> = Position<Origin, Frame, Meter, S>;
type Offset<S> = Displacement<Frame, Meter, S>;

// Keep both kernels visible in optimized LLVM IR. The array inputs and output
// give the two functions the same ABI and leave only geometry to compare.
#[inline(never)]
fn typed_translate(point: &[f64; 3], offset: &[f64; 3]) -> [f64; 3] {
    let point = Point::from_array_origin(point.map(Quantity::new));
    let offset = Offset::from_array(offset.map(Quantity::new));
    (point + offset).as_array().map(Quantity::value)
}

#[inline(never)]
fn raw_translate(point: &[f64; 3], offset: &[f64; 3]) -> [f64; 3] {
    core::array::from_fn(|i| point[i] + offset[i])
}

#[test]
fn static_tags_match_raw_size_and_alignment() {
    fn check<T, Raw>() {
        assert_eq!(size_of::<T>(), size_of::<Raw>());
        assert_eq!(align_of::<T>(), align_of::<Raw>());
    }

    check::<Point<f32>, [f32; 3]>();
    check::<Offset<f32>, [f32; 3]>();
    check::<Point<f64>, [f64; 3]>();
    check::<Offset<f64>, [f64; 3]>();
    check::<Point<i64>, [i64; 3]>();
    check::<Offset<i64>, [i64; 3]>();
}

#[test]
fn typed_translation_and_raw_kernel_have_equivalent_results() {
    let point = black_box([1024.0, -8192.0, 0.25]);
    let offset = black_box([3.5, 0.125, -0.75]);
    let expected = [1027.5, -8191.875, -0.5];
    assert_eq!(typed_translate(&point, &offset), expected);
    assert_eq!(raw_translate(&point, &offset), expected);
}
