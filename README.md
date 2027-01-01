# affn

[![Crates.io](https://img.shields.io/crates/v/affn.svg)](https://crates.io/crates/affn)
[![Docs](https://docs.rs/affn/badge.svg)](https://docs.rs/affn)
[![Code Quality](https://github.com/Siderust/affn/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/Siderust/affn/actions/workflows/ci.yml)


Affine geometry primitives for strongly-typed coordinate systems.

`affn` is a domain-agnostic geometry **core** with an optional, feature-gated catalogue of astronomical reference frames (`astro` feature, opt-in). The core provides:

- **Reference centers** (`C`): the origin of a coordinate system (optionally parameterized via `C::Params`)
- **Reference frames** (`F`): the orientation of axes
- **Typed coordinates**: Cartesian, spherical, and ellipsoidal positions plus directions/vectors
- **Conic geometry**: domain-agnostic conic-family classification plus shape/orientation containers
- **Affine operators**: `Rotation3`, `Translation3`, and `Isometry3`
- **Units**: distances/lengths are carried via `qtty` units at the type level (re-exported as `affn::qtty`)

The goal is to make invalid operations (like adding two positions) fail at compile time.

## Public `qtty` dependency

`affn` uses [`qtty`](https://crates.io/crates/qtty) types in its public API. The crate re-exports that dependency as `affn::qtty` so consumers can construct compatible quantities without adding a separate direct `qtty` dependency:

```rust
use affn::qtty::unit::Meter;
use affn::qtty::{Quantity, M};
```

Use `affn::qtty` when exchanging values with `affn` APIs. If a direct
dependency also supplies quantities to those APIs, use `qtty = "0.10"` for
both paths so Cargo resolves them to the same types.

## `no_std` support

`affn` builds without the Rust standard library. Feature flags:

| Features | What you get |
|----------|--------------|
| default (`std`) | Standard library support, including `alloc` |
| `alloc` only | Heap-backed interpolation and geodesic regions without `std` |
| neither | Pure `core` geometry (no heap) |
| `scalar-rational` | Exact `Rational32` / `Rational64` scalars via qtty |
| `serde` | Serde support (implies `alloc`) |
| `astro` | Optional astronomical frame catalogue |
| `faer` | Optional explicit conversions to `faer` matrices (implies `alloc`) |

Choose the command for your target:

```sh
# Default (std)
cargo add affn

# no_std with heap (interpolation)
cargo add affn --no-default-features --features alloc

# pure no_std (core only)
cargo add affn --no-default-features

# rational scalars
cargo add affn --features scalar-rational
```

The [embedded geometry example](examples/19_embedded_geometry/README.md)
lists the tested feature and target combinations and shows how to build, link,
and run an isolated consumer on Cortex-M and RISC-V.

## Scope

`affn` is split into a domain-agnostic kernel and an optional astronomical catalogue:

- **Kernel (always available, domain-agnostic).** The `algebra`, `cartesian`, `spherical`, `ellipsoidal`, `conic`, `planar`, `ops`, `frames`, `centers`, and `ellipsoid` modules form the geometry core. They define the affine machinery, typed coordinate containers, conic shapes, and the `ReferenceFrame` / `ReferenceCenter` traits, without committing to any particular application domain.
- **Astronomical catalogue (`astro` feature, opt-in).** The `frames` module exports ready-made marker frames such as `ICRS`, `ICRF`, `EME2000`, `GCRS`, `CIRS`, `Galactic`, `EclipticMeanJ2000`, `Horizontal`, `ECEF`, `ITRF`, and the planetary body-fixed frames. These are convenience definitions layered on top of the kernel.
- **Lean default.** The default build contains only the domain-agnostic geometry kernel. Enable `astro` when you want the astronomy/geodesy marker catalogue; otherwise define your own frames using the derive macros.
- **Why ship them in-crate?** Rust's orphan rules require the derive-generated inherent impls (e.g. `Direction::<ICRS>::new(ra, dec)`, frame-specific spherical constructors via `#[frame(inherent)]`) to live in the same crate as the types they extend (`Direction`, `Position`, …). Splitting the astro frames into a separate downstream crate would lose these ergonomic constructors, so they live behind a feature flag inside `affn` instead.

## Geometry API

| Module | Public role |
| --- | --- |
| `algebra` | Dimension-generic affine points and free vectors in a shared space. |
| `planar`, `cartesian` | Positions carry a center and frame, vectors carry a frame and unit, and unit directions carry a frame. Positions and vectors expose typed component arrays. |
| `spherical`, `ellipsoidal` | Curvilinear positions validate angular domains. Spherical coordinates use latitude-like polar angles, azimuth and radius. Ellipsoidal positions use geodetic longitude, latitude and signed height on the frame's ellipsoid. |
| `ops`, `transform` | Operators implement active geometry. Typed transforms map between reference contexts. Application of a translation changes points while free vectors and directions depend only on the rotational part of the map. |
| `interpolation` | Piecewise cubic Hermite values and derivatives in one reference context. |
| `conic` | Validated conic shapes and oriented geometry with no propagation or epoch semantics. |
| `faer_interop` | Optional explicit conversions between typed geometry and `faer` matrices. Frame, center and unit tags are caller-retained. |

Planar and Cartesian coordinates share component arithmetic and use qtty for
dimensional and scalar operations. Ordinary exact arithmetic inherits qtty's
overflow behavior. Use the checked exact variants for recoverable overflow.
Angles stored in curvilinear coordinates use degrees. Angular separation of
directions returns radians. Positions and vectors retain their unit and scalar
through geometry operations. Ellipsoidal conversion takes an explicit
destination length unit because the frame's ellipsoid fixes the physical scale.
See the [scalar contract](doc/scalar-algebra.md).

For Cartesian and planar positions with a static center (`C::Params = ()`),
`a.distance_to(&b)` gives the displacement magnitude with the same unit and
scalar. It follows the scalar's arithmetic semantics. Use `try_distance_to`
to check for non-finite inputs, out-of-range results, or mismatched runtime
centers. `checked_sub` checks center compatibility and otherwise uses ordinary
subtraction. Spherical chord distance uses `try_distance_to` because converting
spherical coordinates to Cartesian can fail.

## Quick Start

Add the dependency:

```sh
cargo add affn
```

Define a center + frame and do basic affine algebra:

```rust
use affn::cartesian::{Displacement, Position};
use affn::centers::ReferenceCenter;
use affn::frames::ReferenceFrame;
use affn::qtty::unit::Meter;

#[derive(Debug, Copy, Clone)]
struct World;
impl ReferenceFrame for World {
    fn frame_name() -> &'static str { "World" }
}

#[derive(Debug, Copy, Clone)]
struct Origin;
impl ReferenceCenter for Origin {
    type Params = ();
    fn center_name() -> &'static str { "Origin" }
}

let a = Position::<Origin, World, Meter>::new(0.0, 0.0, 0.0);
let b = Position::<Origin, World, Meter>::new(3.0, 4.0, 0.0);

// Position - Position -> Displacement
let d: Displacement<World, Meter> = b - a;
assert!((d.magnitude().value() - 5.0).abs() < 1e-12);
assert_eq!(a.distance_to(&b), d.magnitude());

// Position + Displacement -> Position
let c = a + d;
assert!((c.y().value() - 4.0).abs() < 1e-12);
```

## Scalar representations

Affine algebra, Cartesian, planar and curvilinear geometry accept a trailing qtty
scalar parameter that defaults to `f64`. Affine point and vector arithmetic
works with qtty's [`Scalar`](https://docs.rs/qtty) types. Magnitude and
normalization require [`Real`](https://docs.rs/qtty), and trigonometric
constructions require [`Transcendental`](https://docs.rs/qtty). For Exact
scalars, `try_to_unit` checks unit conversions and `try_dot_exact` checks dot
products. See [doc/scalar-algebra.md](doc/scalar-algebra.md) for the capability
matrix, error contracts and migration notes.

```rust
use affn::cartesian::{Displacement, Position};
use affn::qtty::unit::Meter;
use affn::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct World;
#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct Origin;

let _p = Position::<Origin, World, Meter, f32>::new(1.0, 2.0, 3.0);
let _d = Displacement::<World, Meter, i64>::new(1, -2, 0);
```

Examples:

- `examples/01_basic_cartesian.rs` — default `f64`
- `examples/06_scalar_f32_geometry.rs` — compact `f32` storage
- `examples/07_scalar_integer_cartesian.rs` — integer grids and exact conversions
- `examples/08_scalar_rational_affine.rs` — rational arithmetic (`scalar-rational`)
- `examples/09_scalar_fallible_units.rs` — `try_to_unit` contracts
- `examples/10_scalar_capability_bounds.rs` — generic helpers bounded by capability
- `examples/11_scalar_no_std_core.rs` — core-only public API shape
- `examples/12_scalar_f32_transform.rs` — typed `f32` frame/center transforms

## Core Concepts

- `Position<C, F, U, S = f64>`: an affine point (depends on both center and frame)
- `Direction<F, S = f64>`: a unit vector (frame-only, translation-invariant; `S: Real`)
- `Vector<F, U, S = f64>` / `Displacement` / `Velocity`: free vectors (frame-only)
- `EllipsoidalPosition<C, F, U>`: geodetic longitude/latitude/height on an ellipsoid-aware frame
- `PeriapsisParam<U>` / `SemiMajorAxisParam<U>`: conic shapes classified by eccentricity
- `OrientedConic<S, F>`: oriented conic section generic over shape and reference frame

The type system enforces the usual affine rules:

- ✅ `Position - Position -> Displacement`
- ✅ `Position + Displacement -> Position`
- ❌ `Position + Position` (does not compile)

## Conic Geometry

`affn::conic` is the geometry-only conic layer. It models shape and orientation
without introducing body, epoch, or propagation semantics.

- `PeriapsisParam<U>` is the erased shape form that works for elliptic,
  parabolic, and hyperbolic conics.
- `SemiMajorAxisParam<U>` is the erased non-parabolic form, so `e == 1` is
  rejected at construction.
- `classify()` turns erased shapes into typed wrappers such as
  `TypedPeriapsisParam<U, Elliptic>`.
- `ConicOrientation<F>` and `OrientedConic<S, F>` keep the orientation tagged
  with the reference frame.

```rust
use affn::conic::{
    ClassifiedPeriapsisParam, ConicKind, ConicOrientation, ConicShape, OrientedConic,
    PeriapsisParam,
};
use affn::frames::ReferenceFrame;
use affn::qtty::{DEG, M};

#[derive(Debug, Copy, Clone, PartialEq)]
struct Inertial;

impl ReferenceFrame for Inertial {
    fn frame_name() -> &'static str { "Inertial" }
}

let shape = PeriapsisParam::try_new(7000.0 * M, 0.42).expect("valid elliptic periapsis shape");
assert_eq!(shape.kind(), ConicKind::Elliptic);

let ClassifiedPeriapsisParam::Elliptic(typed) = shape.classify() else {
    unreachable!("0.42 is elliptic")
};
let orientation = ConicOrientation::<Inertial>::try_new(28.5 * DEG, 40.0 * DEG, 15.0 * DEG)
    .expect("valid conic orientation");
let conic = OrientedConic::new(typed, orientation);
let sma = conic.to_semi_major_axis().expect("elliptic conics convert to SMA");

assert_eq!(sma.kind(), ConicKind::Elliptic);
assert_eq!(sma.orientation(), conic.orientation());
```

For a fuller walkthrough, see the `04_conic_showcase` example:

- `cargo run --example 04_conic_showcase`

## Feature Flags

- `astro`: astronomy and geodesy marker frames, plus the corresponding `qtty/astro` units
- `serde`: serialization support for public coordinate and conic types; also enables `qtty/serde`

Thin wrapper types that have one real storage field plus marker `PhantomData` use transparent layouts directly; no extra feature flag is required.

## Affine Operators

`affn` includes typed affine operators for pure geometric transforms:

- `Rotation3`
- `Translation3`
- `Isometry3`

These operators preserve the existing frame tag. For a passive change of basis, bind the supplied coordinate map to its source and destination with `FrameTransform`.

```rust
use affn::cartesian::Position;
use affn::ops::Rotation3;
use affn::transform::FrameTransform;
use affn::prelude::*;
use affn::qtty::unit::Meter;
use affn::qtty::{DEG, M};

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct FrameA;

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct FrameB;

#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct Center;

let pos_a = Position::<Center, FrameA, Meter>::new(1.0 * M, 0.0 * M, 0.0 * M);
let rot = Rotation3::rz((90.0 * DEG).to()).unwrap();
let map = FrameTransform::<Center, FrameA, FrameB>::new(rot);
let pos_b = map.apply(pos_a).unwrap();

assert!(pos_b.y().value() > 0.999);
```

`Translation3<U>` and `Isometry3<U>` carry the offset unit in the type.
`Translation3::new` and `Translation3::from_quantities` reject non-finite offsets.
Composition, isometry inversion, point application, and offset unit conversion
return a numerical error when their arithmetic exceeds the representable range.

Use `Rotation3::try_from_matrix` for external coefficients. A
`BasisChange<From, To>` binds the coordinate map used for free vectors,
directions, and rotational matrix or covariance congruence.

### Rotation representations

`Rotation3<S>` stores a direction cosine matrix (DCM) in row-major order.
It acts on column vectors as `R v`. The external matrix constructor checks
orthogonality and determinant +1 using `max(1e-7, 32 ε)`, where ε is the
scalar's machine epsilon. It rejects reflections and corrects accepted
matrices when their orthogonality residual exceeds `16 ε`.

`UnitQuaternion<S>` stores finite unit components in scalar-first Hamilton
order `[w, x, y, z]`. Its constructor scales and normalizes nonzero inputs.
Both quaternion signs represent the same rotation. Use `rotation_eq` with
a dimensionless component tolerance. Matrix extraction selects the largest
quaternion component before normalization, which also conditions half turns.
See [NASA's spacecraft attitude reference](https://ntrs.nasa.gov/api/citations/20250002787/downloads/20250002787.pdf#page=115).

`UnitQuaternion::slerp` performs shortest-path geodesic interpolation on
SO(3) for a dimensionless parameter `t ∈ [0, 1]`. It rejects non-finite and
out-of-range parameters (no clamping or extrapolation). For unique shortest
paths (relative angle strictly below π) it selects the endpoint sign so that
`q` and `-q` follow the same geodesic. At an exact half turn the two equal
shortest geodesics are disambiguated by keeping the supplied endpoint, so the
trajectory is not unconditionally sign-invariant. Near-identical orientations
use normalized linear interpolation when `1 − cos ω ≤ max(1e-14, 32 ε)`; the
absolute SO(3) discrepancy versus SLERP is about `0.034 ω³` there. The kernel
is allocation-free and available in core-only builds; `BasisChange::slerp`
delegates to it while preserving source and destination frames. SLERP is a
geometric primitive and does not by itself enforce angular-rate limits or
inter-segment continuity. See `examples/17_quaternion_slerp.rs`.

`AxisAngle<S>` normalizes a finite axis and accepts signed radians. Rotations
obey the right-hand rule. An exactly zero angle uses +X. Extraction uses
`atan2` and returns a shortest angle in `[0, π]`. Near identity, the axis
depends on the accuracy of the small rotation components. At a half turn,
either axis sign describes the same rotation, and the shortest-angle axis
can flip across that boundary. Quaternion conversion can report a range
error if the rotation is too small to encode in its vector part.

Use `to_rotation`, `to_quaternion`, and `to_axis_angle` to convert between
the supported forms. For active rotations, composition applies the right
operand first and vector application preserves frame and unit. For passive
coordinate maps, give `BasisChange<From, To>` a DCM whose columns are the
source basis axes expressed in the destination basis. `map.then(next)`
applies `map` first and checks the intermediate frame at compile time.

All three forms support `f32` and `f64` in core-only builds and use no
heap storage. Use `Rotation3::try_apply_vec` for checked DCM application.
All three forms expose `try_apply_vec` and share the checked kernel. The
existing `Rotation3::apply_vec` retains ordinary floating-point arithmetic.


## Defining Custom Systems (Derive Macros)

For zero-sized marker types, use the derive macros re-exported by the crate:

```rust
use affn::prelude::*;

#[derive(Debug, Copy, Clone, ReferenceFrame)]
struct MyFrame;

#[derive(Debug, Copy, Clone, ReferenceCenter)]
struct MyCenter;
```

Some centers need runtime parameters (e.g. “topocentric” depends on an observer):

```rust
use affn::prelude::*;

#[derive(Clone, Debug, Default, PartialEq)]
struct Observer {
    lat_deg: f64,
    lon_deg: f64,
}

#[derive(Debug, Copy, Clone, ReferenceCenter)]
#[center(params = Observer)]
struct Topocentric;
```

## Spherical ↔ Cartesian

Cartesian and spherical positions can be converted losslessly (up to floating point error):

```rust
use affn::cartesian::Position as CPos;
use affn::spherical::Position as SPos;
use affn::centers::ReferenceCenter;
use affn::frames::ReferenceFrame;
use affn::qtty::unit::Meter;

#[derive(Debug, Copy, Clone)]
struct Frame;
impl ReferenceFrame for Frame { fn frame_name() -> &'static str { "Frame" } }

#[derive(Debug, Copy, Clone)]
struct Center;
impl ReferenceCenter for Center { type Params = (); fn center_name() -> &'static str { "Center" } }

let cart = CPos::<Center, Frame, Meter>::new(1.0, 1.0, 1.0);
let sph: SPos<Center, Frame, Meter> = cart.to_spherical();
let back: CPos<Center, Frame, Meter> = CPos::from_spherical(&sph);
assert!((back.z().value() - 1.0).abs() < 1e-10);
```

Frame-specific spherical constructors generated with `#[frame(inherent)]` canonicalize pole crossings without changing the represented direction. Raw constructors (`new_raw` / `new_unchecked`) are kept for compatibility and trusted data; they store angles exactly as supplied.

## Ellipsoidal Coordinates

`affn::ellipsoidal::Position<C, F, U>` models geodetic longitude, latitude, and height above an ellipsoid. Conversions to and from Cartesian coordinates are available when the frame implements `HasEllipsoid`.

Built-in terrestrial frames under the `astro` feature already carry ellipsoids:

- `ECEF` uses `Wgs84`
- `ITRF` uses `Grs80`

Example:

```rust
use affn::centers::ReferenceCenter;
use affn::ellipsoidal::Position;
use affn::qtty::unit::Meter;
use affn::qtty::{DEG, M};

#[derive(Debug, Copy, Clone)]
struct Geocentric;
impl ReferenceCenter for Geocentric {
    type Params = ();
    fn center_name() -> &'static str { "Geocentric" }
}

# #[cfg(feature = "astro")]
# {
let geodetic = Position::<Geocentric, affn::frames::ECEF, Meter>::new(
    -17.89 * DEG,
    28.76 * DEG,
    2200.0 * M,
).unwrap();
let cart = geodetic.to_cartesian::<Meter>().unwrap();
let roundtrip = Position::<Geocentric, affn::frames::ECEF, Meter>::from_cartesian(&cart).unwrap();
assert!((roundtrip.ellipsoidal_height().value() - geodetic.ellipsoidal_height().value()).abs() < 1e-6);
# }
```

## Spherical Position Angles

`Direction<F, S>::position_angle_to(&other)` returns `Option<Quantity<Radian, S>>`:
the great-circle bearing measured from increasing polar coordinate (north)
towards increasing azimuth (east), normalized to `[0, 2π)`. The unsigned
`angular_separation()` on Cartesian and spherical directions measures the
angle between them in `[0, π]` radians. Coincident and antipodal
directions, starting poles, non-finite inputs, and numerically unresolved
bearings return `None`. Both directions share a frame at compile time; callers
ensure a common observation origin when needed. See the method documentation
for a runnable example and the numerical policy.

## Spherical reference surfaces

Use [`spherical::Sphere`](https://docs.rs/affn/latest/affn/spherical/struct.Sphere.html)
with an explicit typed radius and center parameters. It accepts Cartesian
positions in the same center, frame, length unit, and scalar. Project an
off-surface position radially, then use surface positions to compute unit
normals, inward nadir, and shortest great-circle distances. The sphere works
with `f32` and `f64` in core-only builds. For ellipsoids, the existing
`ellipsoidal::Position` provides geodetic coordinates and Cartesian conversion.

## Geodesic polygons (`alloc`)

With the `alloc` feature, [`spherical::region`](https://docs.rs/affn/latest/affn/spherical/region/index.html)
provides validated geodesic rings, polygons with holes, and multipolygons on a
[`Sphere`](https://docs.rs/affn/latest/affn/spherical/struct.Sphere.html). Edges
are minor great-circle arcs on unit radial directions, so poles and antimeridian
crossings need no longitude chart. Point membership uses geodesic crossing
parity from a cached interior witness whose offset is bounded by the local
edge clearance, including vertex crossings and antipodal query paths.
Constructors reject non-finite inputs, edges within `16ε` radians of
antipodality (where `ε` is scalar machine epsilon), self-intersections,
holes whose selected interior is not contained in the outer region, and
overlapping multipolygon components. Boundary contact between distinct rings is permitted subject to containment
and disjoint-interior constraints. Non-adjacent edges of a single ring must
be disjoint. Multipolygon components may occupy cavities of other components.
[`InteriorSelection`](https://docs.rs/affn/latest/affn/spherical/region/enum.InteriorSelection.html)
chooses which complementary spherical region is filled; regions larger than a
hemisphere are supported. Geometric surface area uses non-negative solid-angle
magnitudes (`R² Σ |Ω_i|` for multipolygons).

Polygons and multipolygons support point classification, shortest boundary
distance, signed distance, and intersection queries. Distances use the
sphere's length unit and are negative inside for signed queries. The boundary
of a multipolygon excludes shared edges wherever both sides are filled.
Region relations distinguish contact from interior overlap, including
containment. A closed `SphericalCap` takes an angular radius in radians and
includes tangency. See example `18_geodesic_polygons`.

## Built-In Astro Frames (optional)

Enable the `astro` feature to use the built-in astronomy and geodesy marker frames:

```sh
cargo add affn --features astro
```

Available built-ins include:

- Equatorial: `ICRS`, `ICRF`, `EquatorialMeanJ2000`, `EME2000`, `EquatorialMeanOfDate`, `EquatorialTrueOfDate`, `GCRS`, `CIRS`, `TIRS`, `FK4B1950`, `TEME`
- Ecliptic and galactic: `EclipticMeanJ2000`, `EclipticOfDate`, `EclipticTrueOfDate`, `Galactic`
- Terrestrial and horizontal: `Horizontal`, `ECEF`, `ITRF`
- Planetary body-fixed: `MercuryFixed`, `VenusFixed`, `MarsFixed`, `MoonPrincipalAxes`, `JupiterSystemIII`, `SaturnFixed`, `UranusFixed`, `NeptuneFixed`, `PlutoFixed`

## Examples

Run the included examples:

- `cargo run --example 01_basic_cartesian`
- `cargo run --example 02_parameterized_center`
- `cargo run --example 03_spherical_roundtrip`
- `cargo run --example 04_conic_showcase`
- `cargo run --example 05_serde_roundtrip --features serde`
- `cargo run --example 13_typed_trajectory_interpolation`
- `cargo run --example 14_rotation_representations`
- `cargo run --example 15_typed_frame_rotations`
- `cargo run --example 16_spherical_reference_surface`
- `cargo run --example 17_quaternion_slerp`
- `cargo run --example 18_geodesic_polygons`
- [19_embedded_geometry](examples/19_embedded_geometry/README.md) runs typed geometry in an isolated host or bare-metal consumer.

Examples 06–12 cover scalar capabilities, exact arithmetic and reference
transforms. Enable `scalar-rational` for example 08.

## Interpolation

The `alloc` feature provides piecewise cubic Hermite tables. Samples carry
values and first derivatives in one fixed reference context. Use qtty quantity
abscissae for physical domains so derivative units follow from the value and
abscissa units. Both `f32` and `f64` are supported, and evaluation uses the sample's
scalar for basis coefficients and results. The table returns stored samples
and derivatives at knots and rejects extrapolation. See the [interpolation module](https://docs.rs/affn/latest/affn/interpolation/cubic_hermite/)
for the supported types, closed domain and failure conditions.

## Serde (optional)

Enable with `cargo add affn --features serde`. AFFN's geometry payloads use
**fixed typed schemas**. The enclosing application or protocol must agree on
the concrete AFFN type, including geometric kind, coordinate convention,
frame, center, unit and numerical representation. A bare payload is
insufficient to infer these. In particular, qtty's default representation
encodes the scalar alone, and Cartesian positions and vectors can share
an identical payload shape.

| Type | Payload and validation |
| --- | --- |
| Cartesian position, vector | `xyz` in the declared unit. Positions additionally carry runtime center parameters when applicable. Components use the format's scalar semantics. |
| Cartesian direction | Dimensionless `xyz`, with finite squared norm within `max(1e-10, 16 ε(S))` of one. |
| Spherical direction, position | Frame-defined angle field names with canonical angles in degrees. Positions additionally carry a finite nonnegative radius in the declared unit and runtime center parameters when applicable. |
| Ellipsoidal position | Canonical `lon_deg` and `lat_deg`, signed finite `height` in the declared unit, and runtime center parameters when applicable. The declared frame supplies the ellipsoid for conversions. |
| Conic parameters, orientation and oriented conics | Shape parameters and canonical orientation angles in degrees. Constructors validate the domain and any declared conic-kind constraint. Frame and length unit come from the declared type. |
| Standalone `XYZ<T>` | Three components of the declared type. The caller supplies geometric interpretation. |

A position with center parameters other than `()` requires
`center_params`, including for zero-sized parameter types. Geometry map
readers reject missing or duplicate required fields and accept unknown
fields as extensions. Spherical field names must be distinct, nonempty and
reserve `center_params` for the center context. Canonical angular schemas
reject angles outside the documented intervals. Unrestricted Cartesian points
and vectors follow the format's scalar semantics, including how it handles
non-finite floating-point numbers. Rational Cartesian components use the
`num-rational` numerator/denominator representation with a nonzero denominator.

The coordinate schemas are map-based and the round-trip contract is verified
with JSON. Applications using another format must establish its support for
those maps and the chosen scalar. For external interchange where the receiver
does not already know the concrete Rust type, supply a protocol discriminator
that establishes the coordinate system, frame, center, unit and scalar.
Validate it before interpreting the payload. Bare coordinate payloads can
coincide across distinct types, and unknown fields do not establish metadata.

Conic kind and error enums use their Serde variant representations.
Standalone unit frame, ellipsoid and conic-kind markers use Serde unit
representations. Planar coordinates, operators, transforms and interpolation
tables have no built-in Serde schema. To exchange a rotation matrix in a
caller-defined schema, decode the coefficients and use
`Rotation2::try_from_matrix` or `Rotation3::try_from_matrix`.

Run the example with `cargo run --example 05_serde_roundtrip --features serde`.

## License

Licensed under `AGPL-3.0-only`. See `LICENSE`.

See [state and kinematics ownership](doc/state-kinematics.md) for coordinate-velocity
and covariance conventions, and why no additional state wrapper is needed.
