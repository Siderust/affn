# Scalar representations in affine geometry

Scalar representation is an independent type parameter on affine geometry,
orthogonal to units, frames, centers, coordinate systems and geometric kind.
qtty owns the sealed scalar hierarchy; `affn` does not introduce a parallel
numerical trait stack.

## Public parameter

The geometry types accept a trailing qtty scalar `S` that defaults to `f64`:

| Type | Signature |
| --- | --- |
| Algebra point / vector | `Point<Sp, U, N, S = f64>`, `Vector<Sp, U, N, S = f64>` |
| Cartesian position | `Position<C, F, U, S = f64>` |
| Cartesian free vector | `Vector<F, U, S = f64>` (aliases `Displacement`, `Velocity`, …) |
| Cartesian direction | `Direction<F, S = f64>` with `S: Real` |
| Planar position / vector / direction | trailing `S` with the same defaults |
| `Rotation2` / `Rotation3` | `Rotation2<S = f64>`, `Rotation3<S = f64>` with `S: Real` |
| `Translation2` / `Translation3` | trailing `S: Scalar = f64`, with constructors and operations for `Real` and `Exact` |
| `Isometry2` / `Isometry3` | trailing `S: Real` matching the rotation/translation scalar |
| `FrameTransform` / `CenterTransform` / `RigidTransform` / `BasisChange` | trailing `S: Real = f64` |
| Spherical direction / position | `Direction<F, S = f64>`, `Position<C, F, U, S = f64>` with `S: Real` |
| Ellipsoidal position | `Position<C, F, U, S = f64>` with `S: Real` |
| Conic shape / orientation | trailing `S: Real = f64`. The shape determines the scalar of an `OrientedConic` |

Existing call sites that omit `S` keep the historical `f64` spelling.

## Capability matrix

| Operation | Integer / rational (`Exact`) | Floating point (`Real` / `Transcendental`) |
| --- | --- | --- |
| Typed storage and access | Yes | Yes |
| Addition and subtraction | Yes (inherits qtty `Quantity` overflow) | Yes (IEEE) |
| Negation | Signed only (`S: Neg`) | Yes |
| Scalar multiplication | Yes | Yes |
| Dot / cross / squared magnitude | Yes via `ScalarUnitConvert` (ordinary ops) | Yes |
| Fallible dot product | `try_dot_exact` (checked products and partial sums) | `try_dot` (checked products and finite partial sums) |
| Unit conversion | `try_to_unit` (exact by default) | `to_unit` / `try_to_unit` |
| Magnitude (hypot fold) | No | Yes |
| Squared magnitude | Yes | Yes |
| Normalization / `Direction` | No | Yes |
| Translation | `from_exact`, `try_apply_quantities`, `try_apply_array`, `try_compose`, signed `try_inverse` | Finite real offsets and checked application/composition |
| Rotation and isometry | — | Yes (`Real`) |
| Angle-constructed rotations | No | `Transcendental` |
| Trigonometric curvilinear conversions | — | `Transcendental` |
| Serde (optional) | Yes when `S: Serialize` | Yes; directions require `Real` |

Unsupported combinations fail at compile time wherever the bound can express
them. Representation changes never silently promote to `f64`.

## Numerical contracts

- Ordinary Exact addition and subtraction inherit qtty's unchecked scalar
  arithmetic. For integers this panics on overflow with overflow checks enabled
  and wraps when they are disabled. `try_dot_exact` uses qtty's checked
  multiplication and addition, returning the first conversion or overflow
  error. A partial sum can overflow even when later cancellation would make the
  final sum representable. Neither the product unit nor the scalar changes.
- Exact point/displacement arithmetic has checked methods `try_add_exact`,
  `try_sub_vector_exact` and `try_sub_exact` on the algebra and coordinate
  facades. On the facades, `try_sub_exact` checks matching runtime center
  parameters before computing the displacement. Translating one point
  preserves its runtime center parameters.
- Exact translations check every component during application and composition.
  For signed offsets, `try_inverse` returns the qtty overflow error for
  unrepresentable negation such as `i32::MIN`. Real translations retain their
  finite invariant and infallible inversion.
- Floating-point `try_dot` checks inputs, products and partial sums for
  finiteness.
- Floating-point magnitude uses a [`Real::hypot`] fold so that large finite
  components (for example `f32` `[1e30, 0, 0]`) stay representable instead of
  overflowing through squared norms. Squared magnitude remains the raw inner
  product and may overflow even when the Euclidean norm would not.
- Normalization rejects non-finite inputs (`NumericalError::NonFiniteInput`)
  and the zero vector (`NumericalError::ZeroVector`). The magnitude of a zero
  vector is zero. Intermediate overflow that leaves a non-finite magnitude
  maps to `NumericalError::OutOfRange` on fallible paths; ordinary floating-
  point magnitude follows IEEE (including returning infinity).
- qtty `ConversionError` values map into `NumericalError` at geometry
  boundaries: `NonFinite` → `NonFiniteInput`; every other conversion
  failure → `OutOfRange`.
- Compensated (`SplitQuantity`) storage remains a floating-point technique
  and is not generalized to exact scalars.
- Cross products and unsigned subtraction inherit the same primitive overflow
  contract as ordinary arithmetic; availability of a Rust operator does not
  imply the mathematical result is representable.

## Serialization

With the `serde` feature, Cartesian `Vector`, `Position` and `Direction` are
scalar-generic:

- Default `f64` wire format is a struct with field `xyz` (array of three
  numbers) and, when `C::Params` is not `()`, field `center_params`.
- Integers and other `Serialize` scalars round-trip without conversion through
  `f64`.
- `Direction` deserialization validates unit length with a scalar-appropriate
  tolerance (`max(1e-10, 16 ε)`) and rejects non-finite components.
- Spherical and ellipsoidal coordinates and conics preserve their existing
  field names and use the selected real scalar for their numeric fields.
- Enable `serde` and `scalar-rational` together for Cartesian rational
  round-trips. qtty 0.10 forwards Serde to `num-rational`, which supplies
  the rational encoding.

## Intentional restrictions

- Angles in curvilinear coordinates are `Quantity<Degree, S>`. Bearing
  returns `Quantity<Radian, S>`. Wrapping uses qtty's `Real` methods and
  trigonometric conversions use `Transcendental`.
- Geodetic conversions round the frame's ellipsoid constants to the selected
  scalar. Inverse latitude iteration and Cartesian reconstruction have
  scalar-dependent tolerances documented on
  [`ellipsoidal::Position::from_cartesian`](https://docs.rs/affn/latest/affn/ellipsoidal/struct.Position.html#method.from_cartesian).
- Cubic Hermite abscissae use `f32` or `f64`, either bare or as
  `Quantity<U, S>`. The built-in interpolants preserve the same scalar across
  samples, derivatives, basis coefficients and results. Diagnostic abscissae
  in `InterpolationError::OutOfRange` alone are reported as `f64`.
- qtty's `Scalar` trait is sealed. Supported families today are `f32`,
  `f64`, signed integers, `u32`, and optional `Rational32` / `Rational64`
  behind `scalar-rational`.

## Numerical tolerances

Geometric predicates that historically used fixed `f64` thresholds (for
example `1e-7` on rotation acceptance and `1e-10` on direction unit checks)
are evaluated through `numerical::tolerance(f64_threshold, ulps)`, which takes
the larger of the historical threshold and `ulps · ε(S)`. Restoration of
near-orthonormal matrices and direction renormalization use a few tens of
units in the last place of the active scalar. Documentation that quotes a
literal such as `1e-12` refers to the default `f64` surface unless a scalar
parameter is stated.

## Feature flags

| Feature | Effect |
| --- | --- |
| `std` (default) | Standard library; implies `alloc` and `qtty/std` |
| `alloc` | Heap-backed APIs such as interpolation |
| `serde` | Optional fixed typed geometry schemas with qtty scalar encoding |
| `astro` | Astronomical frame markers via `qtty/astro` |
| `scalar-rational` | Forwards `qtty/scalar-rational` |

Minimal builds:

```sh
cargo add affn --no-default-features
cargo add affn --no-default-features --features alloc
cargo add affn --features scalar-rational
```

## Migration

1. Use qtty 0.10 through `affn::qtty`, or update any direct qtty dependency
   whose types cross the `affn` boundary to `qtty = "0.10"`. Cargo treats qtty
   0.8, 0.9 and 0.10 quantities as distinct types, so update shared dependencies
   together in downstream workspaces.
2. Replace `qtty::units::…` with `qtty::unit::…` (or `affn::qtty::unit::…`).
3. Import `UnitMul` / `UnitDiv` from `qtty::unit`.
4. Same-unit division now yields `Quantity<Ratio, S>`; call `.value()` when a
   bare scalar is required.
5. Select a non-default scalar with an explicit trailing parameter, for
   example `Position::<C, F, Meter, f32>` or `Point2::<Sp, Meter, i64>`.
6. Prefer `try_to_unit` for exact scalars; keep `to_unit` for `Real`.
7. Use `try_dot` with floating-point scalars and `try_dot_exact` with Exact
   scalars. Use the Exact methods on points and translations to report overflow.
8. For non-default real scalars, construct angles as `Quantity::<Degree, S>`
   or `Quantity::<Radian, S>`. The `Degrees` and `Radians` aliases remain
   `f64`. Use `try_from_canonical` for explicitly selected scalars.
   The original `from_canonical` constructors retain their `f64` const API.
