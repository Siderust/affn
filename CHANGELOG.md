# Changelog
All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.14.0] - 2027-01-01
### Feat
- **geometry**: restore static-center position distance (#76)
- **geometry**: restore static-center position distance
- **faer**: add optional typed geometry conversions (#74)
- **faer**: add optional typed geometry conversions

### Fix
- **embedded**: resolve optional faer in the consumer lockfile

## [0.13.0] - 2026-12-20
### BREAKING CHANGE
- Multipolygon classification treats shared segments
with filled regions on both sides as interior. Use component
classification when working with individual polygon boundaries.
- use PositionError for checked distances and line of sight,
radians for spherical angular separation, and checked conic constructors.
Replace removed scalar aliases, raw wrappers, and planar and rotation
entry points with the typed methods.
- public quantities now use qtty 0.10. Downstream crates
that pass quantities across the affn boundary must align their qtty
versions. Generic conic callers use the shape's associated Scalar type
for eccentricity and orientation.
- Cartesian Position/Vector/Direction and planar types gain an
optional trailing scalar parameter. Default remains f64. Affine operators on
exact scalars inherit qtty Quantity overflow semantics. Unsigned negation is
unavailable at compile time.
- affn now re-exports qtty 0.9. Downstream code must
import unit markers from `affn::qtty::unit` instead of
`affn::qtty::units`, and generic `to_unit::<U2>()` callers must name a
unit whose quantity kind matches the source unit.
- Use new for planar and Cartesian direction construction
and ellipsoidal position construction, from_cartesian for geodetic inverse
conversion, line_of_sight for sight lines, and unary negation for Cartesian
vectors. Angular Serde payloads require canonical coordinates. Hermite
interpolation reports invalid segment widths and non-finite evaluations.
- Translation construction, checked transformation
operations, and radial position construction return Result. Use a typed
BasisChange for rotational matrix and covariance transforms.
- Specify the destination frame on BlockDiagRotation6
and use try_from_matrix for externally supplied coefficients.
- Spherical and ellipsoidal coordinates expose typed
accessors instead of mutable fields. Angular constructors can return
numerical errors, and parameterized position payloads must supply the
center parameters.
- Use FrameTransform for passive vector mapping,
relabel_frame_unchecked for metadata-only operations, and checked
constructors for rotation matrices and Cartesian unit directions.

### Feat
- **geometry**: add spherical region predicates and distances (#72)
- **geometry**: add spherical region predicates and distances
- **geometry**: add typed geodesic polygons and multipolygons (#70)
- **geometry**: add typed geodesic polygons and multipolygons
- **geometry**: add quaternion SLERP and typed rotation interpolation (#69)
- **geometry**: add quaternion SLERP and typed rotation interpolation
- **geometry**: add typed generic reference surfaces (#68)
- **geometry**: add typed generic reference surfaces
- **geometry**: consolidate typed 3D rotation representations (#67)
- **geometry**: consolidate typed 3D rotation representations
- **geometry**: complete scalar geometry with qtty 0.10 (#65)
- **geometry**: complete scalar geometry with qtty 0.10
- **geometry**: generalize affine geometry over qtty scalar representations (#63)
- **geometry**: generalize Cartesian and planar types over qtty scalars
- **algebra**: carry qtty scalars in affine primitives (#55)
- **algebra**: carry qtty scalars in affine primitives

### Fix
- **release**: synchronize the embedded consumer lockfile
- **geometry**: resolve overlaps after indeterminate subarcs
- **geometry**: stabilize nearly antipodal geodesic edges
- **geometry**: harden geodesic topology and numerical predicates
- **geometry**: correct geodesic region topology and area
- **geometry**: harden quaternion SLERP numerical evidence
- **ci**: restore changelog for governance checks
- **geometry**: preserve subnormal rotation conversions
- **geometry**: finalize scalar-generic transform integration
- **governance**: support trusted PR status reporting (#64)
- **governance**: support trusted PR status reporting
- **ci**: restore changelog owned by Commitizen releases
- **geometry**: harden scalar contracts and generalize transforms
- **geometry**: distinguish active rotation from basis changes (#54)
- **geometry**: enforce finite offsets and typed covariance maps
- **matrix**: validate and type block-diagonal rotations
- **geometry**: preserve rotation and reference invariants
- **geometry**: distinguish active rotation from basis changes
- **geometry**: return recoverable numerical errors (#52)
- **geometry**: reconcile numerical error handling with shared arithmetic
- **geometry**: return recoverable numerical errors

### Refactor
- **api**: simplify and harmonize public geometry and interoperability contracts (#66)
- **api**: harmonize geometry and interpolation contracts
- **api**: consolidate public geometry and interoperability contracts (#56)
- **interpolation**: locate a knot or segment in one search
- **api**: consolidate public geometry and interoperability contracts
- **geometry**: share dimension-generic affine arithmetic (#51)
- **geometry**: share dimension-generic affine arithmetic

### Perf
- **matrix**: reuse the multiplication kernel for congruence

## [0.12.2] - 2026-12-12
### Fix
- **release**: transition synchronized versions to native Commitizen updates

## [0.12.1] - 2026-10-21

### Fixed
- Clarify the distinction between one-epoch covariance and two-epoch STM
  transformations, and that a full kinematic Jacobian is represented by
  `FrameMatrix6`, not `BlockDiagRotation6`.
- Document moving-origin kinematics and add independent rotating-frame,
  covariance, inverse, and composition regression tests. No public API or
  Serde changes.

## [0.12.0 - 2026-10-18]

### Added
- `spherical::Direction<F>::position_angle_to()` returns a typed `Option<Radians>`
  bearing from locally increasing polar coordinate towards increasing azimuth,
  normalized to `[0, 2π)`. Coincident/antipodal directions and starting poles
  return `None`, as do non-finite inputs and numerically unresolved bearings.

### Changed
- Bump `affn` and `affn-derive` together to `0.12.0` and update dependency examples.

## [0.11.0 - 2026-10-11]

### Changed
- **BREAKING:** `Direction::angle_to` now returns a typed `qtty::angular::Radians`
  quantity instead of a raw `f64`. Call `.value()` on the result to obtain the
  numeric angle in radians, or use quantity conversions for other angular units.
- Bump `affn` and `affn-derive` to version `0.11.0` and update dependency examples.

## [0.10.0 - 2026-09-29]

### Added
- First-class `no_std` support with an explicit feature matrix ([#30](https://github.com/Siderust/affn/issues/30)):
  - `std` (default) enables the standard library and implies `alloc`
  - `alloc` enables heap-backed APIs (interpolation and `serde` helpers that need `String`)
  - pure `core`-only builds with `--no-default-features`
- CI checks for `--no-default-features`, `--features alloc`, and `--features std`

### Changed
- `qtty` is now depended on with `default-features = false` and features forwarded via
  `std` / `alloc` (plus always-on `cross-unit-ops` for dimensional arithmetic)
- Library code uses `core::*` (and `alloc::*` where needed) instead of `std::*`
- `std::error::Error` impls are gated behind the `std` feature
- The `interpolation` module and `Direction::display` require the `alloc` feature
- The `serde` feature now implies `alloc`

## [0.9.0 - 2026-09-29]

### Added
- New `affn::transform` module with typed inter-reference-system transforms
  `Transform<FromCenter, FromFrame, ToCenter, ToFrame, Op>` wrapping existing
  affine operators (`Rotation3`, `Translation3`, `Isometry3`).
- Shape-specialized `Transform::new` on valid operator/tag combinations only
  (frame-only `Rotation3`, center-only `Translation3`, rigid `Isometry3`).
- `op`, `into_op`, `apply`, `Mul<Position>`, `then`, and `inverse` for applying
  and composing typed transforms.
- Operator composition via `ComposeAfter` (`then` applies `self` first, then
  `next`; mixed rotation/translation pairs promote to `Isometry3`).
- Convenience aliases `FrameTransform`, `CenterTransform`, and `RigidTransform`.
- Compile-fail rustdoc examples for invalid shapes, non-`AffineCenter` usage,
  mismatched application, and incompatible composition.

### Notes
- `Transform` lives at `affn::transform::Transform` (not re-exported from the
  crate root or prelude).
- Center-changing transforms require `AffineCenter` with `Params = ()`.
  Frame-only `Rotation3` transforms accept any `ReferenceCenter` and preserve
  parameterized `center_params`.
- Use fully-qualified `Transform::<…>::new(op)` when the compiler cannot infer
  the transform shape from context.

- Re-export `qtty` as `affn::qtty` so consumers can use the exact quantity types from `affn`'s public API without a separate direct `qtty` dependency ([#27](https://github.com/Siderust/affn/issues/27)).

## [0.8.0 - 2026-06-16]

### Added
- New `affn::interpolation` module providing domain-agnostic interpolation primitives for typed affine geometry.
- `CubicHermiteTable<T>` for cubic Hermite interpolation over any `HermiteInterpolable` type (including `Position`, `Vector`, `Direction`, and `XYZ`).
- `ScalarCubicHermiteTable` for efficient scalar-only interpolation.
- `HermiteNode<T>` and `HermiteTableEvaluation<T>` for representing nodes and evaluation results in Hermite interpolation.
- `InterpolationAbscissa` and `AbscissaDelta` for typed abscissa (e.g., time) with unit support via `qtty`.
- `InterpolationError` for comprehensive error handling during interpolation operations (out-of-bounds, insufficient nodes, etc.).
- Trait-based interpolation support via `HermiteInterpolable` (types that can be interpolated) and `HermiteBasis` (basis function implementations).
- `HermiteTableEvaluation::try_value()` for fallible evaluation with proper error propagation.

### Changed
- Interpolation module is now domain-agnostic and focuses on scalar abscissae with strongly-typed values, enabling downstream crates to implement astronomy-specific epoch handling.

## [0.7.3 - 2026-05-25]

### Changed

- update qtty to v0.8.3

## [0.7.2 - 2026-05-22]

### Changed

- update deps


## [0.7.1 - 2026-05-14]

### Added
- New frame-tagged 3×3 matrix primitives in `affn::matrix3`: `FrameMatrix3<F, T>` for general matrices and `SymmetricFrameMatrix3<F, T>` for symmetry-preserving covariance-style blocks.
- Rotation similarity helpers on the new matrix types: `rotated_by::<G>(&Rotation3)` for frame-changing `R · M · Rᵀ` transforms, with numerical re-symmetrization for `SymmetricFrameMatrix3`.
- `Rotation3::apply_vec<F1, F2, U>` for rotating typed `Vector`/`Displacement` values while preserving units and retagging the output frame.
- New frame-tagged 6×6 matrix primitives in `affn::matrix6`: `FrameMatrix6<F>` for general 6×6 matrices and `BlockDiagRotation6<F>` for block-diagonal `blockdiag(R, R)` frame-change transforms on `[position; velocity]` state vectors. Uses the instantaneous-rotation convention (time-derivative `Ṙ` ignored), which is correct for covariance transport and fixed-epoch STM frame changes.
- Additional helpers on `FrameMatrix3<F>`: `from_diagonal`, matrix–matrix product `mat_mul`, transpose `transpose`, and frame-retag `retag`.
- `Acceleration<F, U>` semantic type alias for `Vector<F, U>` where `U` is an acceleration unit, representing the second time-derivative of position. Available from `affn::cartesian`, the crate root, and `affn::prelude`.
- `Force<F, U>` semantic type alias for `Vector<F, U>` where `U` is a force unit (e.g. `Newton`, `Kilonewton`), representing the physical cause of acceleration via Newton's second law. Available from `affn::cartesian`, the crate root, and `affn::prelude`.

### Changed
- `Position<C, F, U>` now implements `PartialEq`, comparing both Cartesian coordinates and `center_params` so affine points only compare equal when they represent the same location relative to the same parameterized center state.

## [0.7.0 - 2026-05-09]

### Removed
- **BREAKING:** Removed deprecated `Rotation3::from_matrix` (use `from_matrix_unchecked` or `try_from_matrix`).
- **BREAKING:** Removed deprecated `SphericalPosition::new_raw` and `new_raw_with_params` (use `new_unchecked` or `new_unchecked_with_params`).
- **BREAKING:** Removed deprecated `SphericalDirection::new_raw` (use `new_unchecked`).
- **BREAKING:** Removed deprecated `Vector::magnitude_squared_raw`, `dot_raw`, `cross_raw` (use typed `magnitude_squared`, `dot`, `cross`).
- **BREAKING:** Removed deprecated `XYZ::magnitude_squared_raw` (use typed `magnitude_squared`).

## [0.6.2 - 2026-05-04]

### Changed
- `Position::Sub`, `&Position - &Position`, and `Position::distance_to` now emit a structured panic message including the center type name (`std::any::type_name::<C>()`) and a debug print of both `center_params` values, and explicitly point users to the fallible `Position::checked_sub` / `Position::try_distance_to` alternatives. The panicking variant is scheduled to require `C::Params = ()` in affn 0.7; this 0.6 release only improves diagnostics and does not change any signatures or trait bounds.
- Updated the public `qtty` dependency to `0.7.0`.


## [0.6.1 - 2026-04-25]

### Fixed
- Restored API-compatible `new_raw` / `new_raw_with_params` aliases for spherical positions and directions while keeping the clearer `new_unchecked` names available.
- Restored `Rotation3::from_matrix` as an unchecked compatibility constructor and added finite-input rejection to `Rotation3::try_from_matrix`.
- Fixed spherical pole-crossing canonicalization so angles such as `polar = 100°` also rotate azimuth by `180°`, preserving the represented direction.
- Canonical spherical position construction now maps negative distances to the equivalent positive distance at the antipodal direction.
- Updated `affn-derive` frame-specific constructors to use the same spherical canonicalization rules as the core crate.
- Fixed `qtty` dependency metadata so the `astro` feature resolves against `qtty 0.6.1` in standalone builds and CI.

### Changed
- `Translation3` and `Isometry3` now carry the translation unit as a zero-cost type parameter with a `Meter` default for source compatibility.
- `Translation3::as_quantities::<U>()` now performs real unit conversion instead of re-wrapping raw magnitudes.
- CI check, clippy, test, and doctest commands now validate all feature combinations used by release builds.
- README feature/version guidance now matches the actual `0.6.x` public API.

## [0.6.0 - 2026-03-31]

### Added
- `#[repr(transparent)]` on `Direction<F>`, `Vector<F, U>`, `TypedPeriapsisParam<U, K>`, and `TypedSemiMajorAxisParam<U, K>` to guarantee transparent wrapper layout for FFI and zero-cost interop scenarios.
- Layout tests covering the new transparent-wrapper guarantees for cartesian and conic wrapper types.

### Changed
- README now documents the crate feature flags alongside the conic geometry guidance.

## [0.5.0 - 2026-03-27]

### Added
- `#[must_use]` on all constructors and pure transforms in `Rotation3`, `Translation3`, `Isometry3`, `Direction`.

### Changed
- `affn-derive` source split into `frame.rs` and `center.rs` submodules; `lib.rs` is now a thin entry-point (no user-visible API change).
- `cartesian/vector_serde.rs` and `cartesian/direction_serde.rs` merged into `cartesian/serde.rs` (no user-visible API change).
- `Rotation3` matrix multiply now uses `array::from_fn` instead of an indexed loop; removes the `#[allow(clippy::needless_range_loop)]` suppression.

### Fixed
- `Direction::new` doc clarified: `# Panics` section now references `try_new` as the fallible alternative.
- `Rotation3::from_matrix` doc updated with an explicit `# Preconditions` block describing the mathematical contract.
- `XYZ::magnitude_squared` doc explains why the return type is `f64` rather than `Quantity<U²>`.
- `classify_eccentricity_unchecked` doc explains the exact `e == 1.0` IEEE 754 boundary and its implications.
- `Direction` serde deserialization comment clarifies why `XYZ<f64>` is correct (directions are dimensionless).
- New `affn::conic` module for domain-agnostic conic geometry, including `ConicKind`, `ConicValidationError`, `ConicShape`, and kind markers `Elliptic`, `Parabolic`, and `Hyperbolic`.
- New validated conic parameterizations: erased forms `PeriapsisParam` and `SemiMajorAxisParam`, classification enums `ClassifiedPeriapsisParam` and `ClassifiedSemiMajorAxisParam`, typed wrappers `TypedPeriapsisParam` and `TypedSemiMajorAxisParam`, frame-tagged `ConicOrientation<F>`, and `OrientedConic<S, F>` aliases for common elliptic, parabolic, and hyperbolic combinations.
- Conversions between periapsis-distance and semi-major-axis conic forms, preserving eccentricity and preserving frame-tagged orientation on `OrientedConic`.
- `serde` support for conic shapes, orientations, and oriented conics under the existing `serde` feature, with round-trip coverage in the test suite.
- New `conic_showcase` example and expanded README guidance for the conic geometry layer.

### Changed
- Crate-level exports and `affn::prelude` now re-export the public conic geometry types.

## [0.4.1 - 2026-03-08]

### Added
- New astronomical frames behind the `astro` feature:
  - `EME2000`
  - `FK4B1950`
  - `TEME`
  - `MercuryFixed`
  - `VenusFixed`
  - `MarsFixed`
  - `MoonPrincipalAxes`
  - `JupiterSystemIII`
  - `SaturnFixed`
  - `UranusFixed`
  - `NeptuneFixed`
  - `PlutoFixed`
- Zero-cost `reinterpret_frame::<F2>()` helpers on Cartesian `Position`, `Vector`, and `Direction` for retagging values after an explicit transform.

## [0.3.3 - 2026-02-26]

### Added
- Custom format in display trait.

### Changed
- Changed the serialized field names from lon and lat to lon_deg and lat_deg.


## [0.3.2 - 2026-02-19]

### Fixed
- Published compatibility update for geodetic frames by pinning `affn-derive = 0.1.3`, ensuring `#[frame(ellipsoid = "...")]` generates `HasEllipsoid` implementations in downstream builds.

## [0.3.1 - 2026-02-19]

### Added
- New astronomical frames in `affn::frames::astro`: `GCRS`, `CIRS`, and `TIRS`.
- New ellipsoid API in `affn::ellipsoid`: `Ellipsoid`, `HasEllipsoid`, and predefined ellipsoids `Wgs84` and `Grs80`.
- New `affn::ellipsoidal` module with `ellipsoidal::Position<C, F, U>` for geodetic coordinates (`lon`, `lat`, `height`).
- Ellipsoid-aware geodetic conversions on `ellipsoidal::Position`: `to_cartesian` and `from_cartesian` (available when `F: HasEllipsoid`).
- Serde support for `ellipsoidal::Position`, preserving `lon`/`lat`/`height` payload compatibility.
- `#[frame(ellipsoid = "...")]` support in `affn-derive` to auto-implement `HasEllipsoid`.
- Geodetic frame-ellipsoid associations for built-in terrestrial frames: `ITRF` (`Grs80`) and `ECEF` (`Wgs84`).

### Changed
- Rotation constructors now use typed angles (`qtty::Radians`) in public APIs: `Rotation3::from_axis_angle`, `Rotation3::from_euler_xyz`, and `Rotation3::from_euler_zxz`.
- Added typed-axis helpers `Rotation3::rx`, `Rotation3::ry`, and `Rotation3::rz`; internal scalar axis-rotation builders are no longer public.
- Public exports and prelude now include ellipsoidal and ellipsoid types: `EllipsoidalPosition`, `Ellipsoid`, `HasEllipsoid`, `Wgs84`, and `Grs80`.

### Removed
- Removed the `geodesy` cargo feature and the legacy `geodesy::GeodeticCoord` type/module.

## [0.3.0 - 2026-02-12]

### Added
- Optional `astro` cargo feature with built-in astronomical frames in `affn::frames`: `ICRS`, `ICRF`, `EquatorialMeanJ2000`, `EquatorialMeanOfDate`, `EquatorialTrueOfDate`, `Horizontal`, `Ecliptic`, `ITRF`, `ECEF`, and `Galactic`.
- Feature-gated prelude re-exports for astronomical frames under `affn::prelude` (enabled with `astro`).
- `#[frame(inherent)]` support in `affn-derive` for generating frame-specific inherent constructors/accessors on `spherical::Direction` and `spherical::Position`.
- Shared spherical angular-separation helper using the numerically stable Vincenty formulation.
- `CenterParamsMismatchError` for operations on `Position` values with mismatched center runtime parameters.
- Checked `Position` operations that return errors instead of panicking on center-parameter mismatch: `try_distance_to` and `checked_sub`.
- Unit conversion helpers on Cartesian types: `Position::to_unit` and `Vector::to_unit`.

### Changed
- `spherical::Direction` and related call sites now use raw constructors (`new_raw`) in core APIs; canonicalization is handled by frame-specific generated constructors when available.
- Cartesian-to-spherical direction conversion now performs explicit azimuth normalization before raw construction.
- `frames` module layout was refactored to `src/frames/mod.rs` with feature-gated astronomical frame exports.
- `Position::distance_to` and `Position - Position` now enforce center-parameter compatibility in all builds (panic on mismatch, not debug-only).

### Removed
- Generic `spherical::Direction::ra()` and `spherical::Direction::dec()` aliases from the frame-agnostic direction type.
- Internal angle canonicalization helper functions in `spherical::direction`.

## [0.2.1 - 2026-02-09]

### Added
- `std::ops::Mul` overloads for `Rotation3`, `Translation3`, and `Isometry3` with raw array operands (`[f64; 3]`).
- Unit-aware `std::ops::Mul` overloads for affine operators using `[Quantity<U>; 3]` and `XYZ<Quantity<U>>`, preserving units through transforms.
- New operator-focused tests covering `Mul` behavior for raw arrays and `Quantity`-based operands.

## [0.2.0]

### Added
- New `affn-derive` proc-macro crate providing `#[derive(ReferenceFrame)]` and `#[derive(ReferenceCenter)]` (re-exported via `affn::prelude`).
- `ops` module with domain-agnostic affine operators: `Rotation3`, `Translation3`, and `Isometry3`.
- Cartesian line-of-sight helpers: `line_of_sight`, `line_of_sight_with_distance`, and `try_line_of_sight`.
- Cartesian ↔ spherical conversions for positions/directions (`to_spherical`, `from_spherical`), plus roundtrip example.
- More examples under `examples/` (basic cartesian algebra, parameterized centers, spherical roundtrip).
- GitHub Actions CI (`check`, `fmt`, `clippy`, `test`, `doctest`, `coverage`) and a local runner script (`ci-local.sh`).
- Integration tests for derive macros and expanded unit tests for cartesian/spherical types and formatting.

### Changed
- Crate is now fully domain-agnostic: concrete frames/centers are expected to live in downstream crates.
- `ReferenceCenter` and `ReferenceFrame` now require `Copy + Clone + Debug`; center runtime parameters are carried via `ReferenceCenter::Params`.
- `Position<C, F, U>` stores `C::Params` inline and adds `new_with_params` (plus convenience `new` for `Params = ()` centers).
- Public API reorganized with crate-level re-exports and a `prelude` for common imports (types, traits, derives, and operators).
- Version bumped from `0.1.0` to `0.2.0` and `Cargo.lock` updated to include `affn-derive`.

### Deprecated

### Removed
- Predefined astronomy-specific frames and centers (e.g., `ICRS`, `Ecliptic`, `Heliocentric`, `Geocentric`, `Topocentric`) from the core crate.
- `ObserverSite` and related astronomy-specific center parameter types from the core crate.

### Fixed
- Small performance improvements in affine operator hot paths (e.g., negation and loop-level optimizations).

### Security

## [0.1.0]

### Added
- Initial release (`mini-release`, commit `32695590db4480d0e3ce7c6e59c0e3a7a7ff3703`).
