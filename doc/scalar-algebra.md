# Scalar representations in affine algebra

The dimension-generic `algebra::Point` and `algebra::Vector` primitives and
their 1D, 2D and 3D aliases accept a trailing qtty scalar type. Aliases
such as `Point2::<Space, Meter>` default to `f64`. To store a different
representation, use e.g. `Point2::<Space, Meter, f32>::from_values([1.0, 2.0])`.

The selected scalar determines the stored `Quantity<U, S>` representation.
The space marker adds no storage. Real-scalar arithmetic uses the shared
component kernel in the selected precision with native floating-point rounding
and range. Use `to_unit` explicitly before combining different units. qtty
computes unit ratios in `f64` and applies the ratio in the selected precision.

The arithmetic operators require qtty's `Real` capability. Exact scalars can
store and retrieve components, including unsigned values and integers beyond
the precision of `f64`. The `Scalar` trait is sealed by qtty.

The scalar parameter applies to the shared affine primitives. Cartesian and
planar coordinates, directions, rotations, and split quantities use `f64`.
