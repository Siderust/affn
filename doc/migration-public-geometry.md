# Public geometry API migration

This guide covers the geometry API changes following the qtty 0.10 integration.
Use `affn::qtty` for units and quantities passed to affn. Crates that exchange
qtty values across this boundary must use a compatible qtty version.

| Previous call or type | Replacement |
| --- | --- |
| Cartesian `point.distance_to(&other)` or spherical `point.distance_to(&other)` | Use `point.try_distance_to(&other)?`. Cartesian, spherical and planar positions report context and numerical failures through `PositionError`. |
| Matching on `NumericalError` from a line-of-sight function | Match `PositionError::Numerical(error)` or `PositionError::CenterMismatch(error)`. Both functions accept real scalars and compare runtime center parameters. |
| Cartesian `direction.angle_to(&other)` | Use `direction.angular_separation(&other)`. |
| Spherical `direction.angular_separation(&other)` returning degrees | The result is now radians. Convert explicitly with `.to::<Degree>()` if needed. |
| Spherical `point.angular_separation(other)` | Extract both directions and call `point.direction().angular_separation(&other.direction())`. Check the observation origin first. At zero radius the stored angles are conventional. |
| Cartesian `direction.negate()` or `direction.display()` | Use unary `-direction` or the standard `Display` implementation through `format!("{direction}")`. |
| Planar `Vector::from_components` or `vector.components()` | Use `Vector::from_array` or `vector.as_array()`. Dereference the returned array reference if the caller needs an owned array. |
| Planar `PlanarSpace` or `FrameSpace` | Define a domain marker implementing `algebra::Space` for direct use of the generic algebra API. |
| Spherical `canonicalize_azimuth`, `canonicalize_polar` or `canonicalize_polar_azimuth` | Use the qtty angular `normalize` for an independent azimuth. Use spherical `Direction::try_new` to fold a complete pair. For a latitude that genuinely has no azimuth, use qtty's `wrap_quarter_fold`. |
| `Rotation2::new` or `Rotation2::from_matrix` | Use `Rotation2::from_angle` or `Rotation2::try_from_matrix`. |
| Operator `apply_xyz`, `Translation3::as_xyz` or `Translation3::from_xyz` | Prefer typed position and vector operators. For raw data, use the public array methods or the unit-typed translation quantity methods. |
| `XYZ::to_raw` or `XYZ::from_raw` | Keep the unit-typed components until the scalar boundary. At that boundary map the array using `Quantity::value` or `Quantity::new`. |
| `XYZ::normalize_unchecked` | Use `XYZ::try_normalize` or construct a frame-tagged Cartesian direction. |
| `ScalarCubicHermiteTable`, `ScalarHermiteNode` or `ScalarHermiteTableEvaluation` | Use `CubicHermiteTable<f64, f64>`, `HermiteNode<f64, f64>` or `HermiteTableEvaluation<f64, f64>`. Type inference often supplies these parameters. For custom interpolants, basis coefficients now use `A::Coefficient`, and the abscissa supplies typed delta scaling. |
| `PeriapsisParam::new_unchecked` or `SemiMajorAxisParam::new_unchecked` | Use `try_new`, or `try_new_const` for `f64` constant data. Match the result in a const function if your caller constructs a constant. |
| `TypedSemiMajorAxisParam::new_unchecked` | Use `new`, or `new_const` for a checked `f64` constant. Both return `None` if the shape's eccentricity belongs to a different conic kind. |
| `KindMarker::conic_kind()` | Use `KindMarker::KIND`. |
| `ConicOrientation::new` | Use `try_new` to canonicalize input, `try_new_strict` to validate canonical angles, or `from_canonical` for checked `f64` constants. |

Conic orientation deserialization requires canonical angles. For legacy data
containing unwrapped or unfolded angles, deserialize the three angles into a
caller-owned data struct and pass them to `ConicOrientation::try_new` before
writing the result. Affn's emitted orientations already use the canonical
intervals. If a custom frame reused a spherical field name, choose distinct
names and migrate the wire keys in the enclosing protocol.

Spherical poles now map to the exact Cartesian axis. On inverse conversion
the azimuth on that axis is zero. Ellipsoidal conversions use checked unit
conversion for finite inputs and report conversion range failures. They still
use the frame's ellipsoid and the documented iterative residual tolerances.
