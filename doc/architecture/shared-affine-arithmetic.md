# Shared affine arithmetic

The coordinate types in `algebra`, `planar`, and `cartesian` use the
same dimension-independent component arithmetic in `src/components.rs`.
That module operates on fixed-size arrays. Component addition, subtraction,
negation, and scaling use Rust's operator traits. Unit conversion uses
`qtty::Quantity::to`. No backend dispatch, temporary heap storage, or scalar
conversion is involved in typed coordinate arithmetic.

The original kernel RFC described nalgebra storage. The starting revision
already uses arrays, so extending the storage backend or adding a public
storage trait would add a layer over the same representation. The typed
public wrappers remain the enforcement boundary. A point difference yields
a displacement, translation yields a point, and vector addition yields a
vector. A normalized direction has its own type. Runtime center parameters
remain stored inline on points. Frame tags and static centers require zero
storage. The wrappers also retain representation-specific constructors,
serialization, formatting and operation traits.

These primitives support the same componentwise operations for every
dimension accepted by `algebra::Point` and `algebra::Vector`, including 1,
2, 3 and 6. The 2-D and 3-D types expose their dimension-specific APIs.
The 3-D cross product and the 2-D and 3-D rotation operators retain their
dedicated implementations. Planar norm calculation retains `hypot`, and
Cartesian calculation retains its sum-of-products norm. This preserves
their respective performance and floating-point behavior. The error and
degeneracy policies remain at the typed boundary. Split-coordinate summation
and affine maps retain the compensated arithmetic used by tempoch.

There is no required downstream migration. For unconstrained raw numeric
literals used with generic `XYZ` arithmetic, specify the component type if
the compiler cannot infer it, for example `XYZ::<f64>::new(1.0, 0.0, 0.0)`.
The public geometry types still use qtty's default scalar. The component
operations already accept other scalar types through their ordinary Rust
operator implementations.
