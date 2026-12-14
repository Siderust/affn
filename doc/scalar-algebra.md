# Scalar representations in affine geometry

Scalar representation is an independent type parameter on affine geometry,
orthogonal to units, frames, centers, coordinate systems and geometric kind.
qtty owns the sealed scalar hierarchy; `affn` does not introduce a parallel
numerical trait stack.

## Public parameter

Shared algebra and the typed Cartesian / planar facades accept a trailing
qtty scalar `S` that defaults to `f64`:

| Type | Signature |
| --- | --- |
| Algebra point / vector | `Point<Sp, U, N, S = f64>`, `Vector<Sp, U, N, S = f64>` |
| Cartesian position | `Position<C, F, U, S = f64>` |
| Cartesian free vector | `Vector<F, U, S = f64>` (aliases `Displacement`, `Velocity`, …) |
| Cartesian direction | `Direction<F, S = f64>` with `S: Real` |
| Planar position / vector / direction | trailing `S` with the same defaults |
| `Rotation2` / `Rotation3` | `Rotation2<S = f64>`, `Rotation3<S = f64>` with `S: Real` |
| `Translation2` / `Translation3` | trailing `S: Real = f64` (finite invariant; Exact excluded) |
| `Isometry2` / `Isometry3` | trailing `S: Real` matching the rotation/translation scalar |
| `FrameTransform` / `CenterTransform` / `RigidTransform` / `BasisChange` | trailing `S: Real = f64` |

Existing call sites that omit `S` keep the historical `f64` spelling.

## Capability matrix

| Operation | Integer / rational (`Exact`) | Floating point (`Real` / `Transcendental`) |
| --- | --- | --- |
| Typed storage and access | Yes | Yes |
| Addition and subtraction | Yes (inherits qtty `Quantity` overflow) | Yes (IEEE) |
| Negation | Signed only (`S: Neg`) | Yes |
| Scalar multiplication | Yes | Yes |
| Dot / cross / squared magnitude | Yes via `ScalarUnitConvert` (ordinary ops) | Yes |
| Fallible `try_dot` | No (qtty has no checked add) | Yes (`Real` + finite accumulation) |
| Unit conversion | `try_to_unit` (exact by default) | `to_unit` / `try_to_unit` |
| Magnitude (hypot fold) | No | Yes |
| Squared magnitude | Yes | Yes |
| Normalization / `Direction` | No | Yes |
| Algebraic rotations / translations | No | Yes (`Real`) |
| Angle-constructed rotations | No | `Transcendental` |
| Trigonometric curvilinear transforms | No | Blocked by qtty `f64` angle helpers (see below) |
| Serde (optional) | Yes when `S: Serialize` | Yes; directions require `Real` |

Unsupported combinations fail at compile time wherever the bound can express
them. Representation changes never silently promote to `f64`.

## Numerical contracts

- Ordinary `+` / `-` / `*` on exact scalars inherit qtty's `Quantity`
  semantics: debug builds panic on integer overflow; release builds wrap.
  qtty 0.9 provides checked multiply and unit conversion (`try_mul`,
  `try_to`) but not checked add/sub/neg. Affn therefore exposes
  `try_dot` only for `Real` scalars, where each product uses `try_mul` and
  the running sum is rejected when it becomes non-finite. Exact scalars keep
  ordinary `dot`, which inherits unchecked accumulation. Affn does **not**
  expose a partially checked operation under a fully checked contract.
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
- Spherical / ellipsoidal Serde remains on the `f64` coordinate surface that
  those representations still use.
- **Rational Serde is blocked upstream** for ordinary consumers: qtty-core
  0.9.0 enables `num-rational` behind `scalar-rational` but does not forward
  `num-rational/serde` when qtty's `serde` feature is on
  ([qtty#81](https://github.com/Siderust/qtty/issues/81)). Enabling
  `num-rational` with `features = ["serde"]` in the *consumer* crate can make
  round-trips work via feature unification; that is not part of affn's
  supported surface and is not treated as proof of qtty forwarding. Affn does
  not add a mandatory rational dependency or a second encoding.

## Intentional restrictions

- **Spherical, ellipsoidal and conic orientation** still rely on qtty's
  angle helpers implemented only for `Quantity<U>` (i.e. `f64`):
  `normalize`, `wrap_*`, `FULL_TURN`, and `AngularUnit::FULL_TURN: f64`.
  Distinguishing layers:
  - Scalar-generic storage of radial/`Quantity` components is not blocked by
    transcendental math itself.
  - Angular canonicalization and the public `Degrees` / `Radians` aliases are
    `f64`-only in qtty 0.9.0.
  - Trigonometric conversions (`sin`/`cos`/`atan2`) exist for
    `Transcendental` scalars on quantities, but feeding them through
    `canonicalize_*` still requires the `f64` helpers.
  Affn therefore keeps the curvilinear public API on `f64` rather than offering
  a half-generic surface that cannot canonicalize. Upstream:
  [qtty#83](https://github.com/Siderust/qtty/issues/83)
  (`Quantity::<Degree, f32>::new(370.0).normalize()`).
- **Checked Exact arithmetic** for `try_add` / `try_sub` / `try_neg` is absent
  in qtty 0.9.0 ([qtty#82](https://github.com/Siderust/qtty/issues/82)); affn
  therefore keeps fallible accumulation (`try_dot`) and finite translations on
  `Real` only.
- **Interpolation abscissae** that need total ordering remain on the
  established `f64` / `Quantity<U>` surface.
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
| `serde` | Serde derives; wire format remains the bare scalar |
| `astro` | Astronomical frame markers via `qtty/astro` |
| `scalar-rational` | Forwards `qtty/scalar-rational` |

Minimal builds:

```sh
cargo add affn --no-default-features
cargo add affn --no-default-features --features alloc
cargo add affn --features scalar-rational
```

## Migration

1. Depend on qtty 0.9 through `affn` (or a compatible direct `qtty = "0.9"`).
2. Replace `qtty::units::…` with `qtty::unit::…` (or `affn::qtty::unit::…`).
3. Import `UnitMul` / `UnitDiv` from `qtty::unit`.
4. Same-unit division now yields `Quantity<Ratio, S>`; call `.value()` when a
   bare scalar is required.
5. Select a non-default scalar with an explicit trailing parameter, for
   example `Position::<C, F, Meter, f32>` or `Point2::<Sp, Meter, i64>`.
6. Prefer `try_to_unit` for exact scalars; keep `to_unit` for `Real`.
7. Use `try_dot` only with floating-point scalars; exact overflow remains on
   the ordinary `dot` path.
