# Geometry invariants and reference contexts

| Surface | Effective contract and remaining work |
| --- | --- |
| Cartesian and planar directions | Checked normalization rejects zero and non-finite inputs, scaling finite inputs before taking a norm. Cartesian typed rotation normalizes its result to remove residual norm error. Cartesian direction deserialization checks that the finite squared norm differs from one by at most `1e-10`. |
| Cartesian points and free vectors | Frame and center types are preserved by ordinary affine operators. Relabeling is explicit and requires the caller to establish the actual basis of the stored components. Cartesian position subtraction with parameterized centers has a fallible path for mismatched parameters. |
| Rotation matrices | The general matrix types model arbitrary linear maps. Rotation types own private coefficients. Checked matrix constructors require finite coefficients with orthogonality and determinant residuals at most `1e-7`. Inversion uses the transpose. Composition still accumulates floating-point and input residuals, including when a matrix is accepted near the tolerance boundary. |
| Translations and rigid transformations | A translation acts on affine points. For free vectors the linear part is the rotation, and the origin offset has no effect. Typed frame transforms preserve center parameters. Existing center-changing typed transforms require stateless affine centers. A center-changing transform that binds and checks source and destination parameter identities remains open. |
| Spherical positions and directions | Angle and radial fields remain publicly mutable. Unchecked constructors remain available, including generated code that constructs spherical coordinates. Canonicalizing paths do not establish finiteness for every input. |
| Ellipsoidal positions | Public longitude, latitude and height fields and raw constructors permit out-of-domain coordinates. The Cartesian conversion owns more specific numerical validation than the representation. |
| Serialization | Cartesian and angular direction readers apply their respective component and angle checks. The audit has not established equivalent constructor guarantees for every position deserializer. The rotation types have no direct Serde implementation. |
| Coordinate derivatives | The velocity alias represents a free vector with velocity units. Moving-reference coordinate derivatives require additional terms supplied by the caller. See [State and kinematics ownership](state-kinematics.md). |

The active and passive application paths share the rotation matrix kernel.
`FrameTransform` carries the static source and destination and requires the
caller to supply the applicable coordinate map. The matrix represents the source
basis vectors in the destination basis. Center transforms use the additive
translation of the coordinates, so a displacement from the source origin to
the destination origin must enter the center transform with the opposite sign.

See the migration section in [State and kinematics ownership](state-kinematics.md)
for changes to Cartesian rotation, direction construction and metadata relabeling.
