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

Existing call sites that omit `S` keep the historical `f64` spelling.

## Capability matrix

| Operation | Integer / rational (`Exact`) | Floating point (`Real` / `Transcendental`) |
| --- | --- | --- |
| Typed storage and access | Yes | Yes |
| Addition and subtraction | Yes (inherits qtty `Quantity` overflow) | Yes (IEEE) |
| Negation | Signed only (`S: Neg`) | Yes |
| Scalar multiplication | Yes | Yes |
| Dot / cross / squared magnitude | Yes via `ScalarUnitConvert` | Yes |
| Unit conversion | `try_to_unit` (exact by default) | `to_unit` / `try_to_unit` |
| Magnitude | No | Yes |
| Normalization / `Direction` | No | Yes |
| Trigonometric transforms | No | `Transcendental` |

Unsupported combinations fail at compile time wherever the bound can express
them. Representation changes never silently promote to `f64`.

## Numerical contracts

- Ordinary `+` / `-` / `*` on exact scalars inherit qtty's `Quantity`
  semantics: debug builds panic on integer overflow; release builds wrap.
  qtty 0.9 provides checked multiply and unit conversion (`try_mul`,
  `try_to`) but not checked add/sub/neg. Affn therefore exposes
  `try_dot` / `try_to_unit` where qtty supplies a fallible contract, and
  documents the remaining gap instead of inventing a parallel checked
  arithmetic trait.
- Floating-point magnitude and normalization reject non-finite inputs
  (`NumericalError::NonFiniteInput`) and the zero vector
  (`NumericalError::ZeroVector`). Intermediate overflow that leaves a
  non-finite result maps to `NumericalError::OutOfRange`.
- qtty `ConversionError` values map into `NumericalError` at geometry
  boundaries: `NonFinite` → `NonFiniteInput`; every other conversion
  failure → `OutOfRange`.
- Compensated (`SplitQuantity`) storage remains a floating-point technique
  and is not generalized to exact scalars.

## Intentional restrictions

- **Spherical, ellipsoidal and conic orientation** still rely on qtty's
  `f64`-only angle helpers (`normalize`, `wrap_*`, `FULL_TURN`). Cartesian
  conversions that feed those helpers stay on `f64` until qtty generalizes
  them.
- **`Rotation3` / `Rotation2` / translations / isometries** remain `f64`
  operators in this release. They continue to apply to the default scalar
  geometry; generic operator storage is the next propagation step.
- **Interpolation abscissae** that need total ordering remain on the
  established `f64` / `Quantity<U>` surface.
- qtty's `Scalar` trait is sealed. Supported families today are `f32`,
  `f64`, signed integers, `u32`, and optional `Rational32` / `Rational64`
  behind `scalar-rational`.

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
