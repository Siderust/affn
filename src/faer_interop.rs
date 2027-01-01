// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Vallés Puig, Ramon

//! Optional explicit conversions between typed affine geometry and `faer`.
//!
//! Enable the `faer` feature to use this module. The geometry kernel stays
//! independent of `faer`: ordinary 2D and 3D primitives remain fixed-size
//! `affn` values. `faer` is the numerical backend for callers that need
//! dynamic matrices, factorizations or later Jacobian and covariance work.
//!
//! ## Semantic boundary
//!
//! Every conversion is explicit. There is no blanket [`From`] implementation,
//! because a `faer` column or matrix has no frame, center or unit.
//!
//! | `affn` value | `faer` value | Preserved | Caller-retained |
//! | --- | --- | --- | --- |
//! | [`Vector`] | 3×1 [`Col`] | scalar components in the source unit | frame and unit |
//! | [`Position`] | 3×1 [`Col`] | Cartesian coordinates in the source unit | center, frame, unit and center parameters |
//! | [`Direction`] | 3×1 [`Col`] | dimensionless components | frame |
//! | [`Translation3`] | 3×1 [`Col`] | offset components in the source unit | unit |
//! | [`Rotation3`] | 3×3 [`Mat`] | row-major rotation entries | none beyond the operator itself |
//! | [`Isometry3`] | 3×3 [`Mat`] and 3×1 [`Col`] | rotation and translation separately | translation unit |
//! | [`FrameMatrix3`] | 3×3 [`Mat`] | row-major entries | frame |
//! | [`SymmetricFrameMatrix3`] | 3×3 [`Mat`] | symmetric entries | frame and symmetry |
//! | [`FrameMatrix6`] | 6×6 [`Mat`] | `[r, v]` block layout | frame |
//!
//! Reconstruction takes the missing tags from the caller. A 3×1 column can
//! become a position only when the caller supplies the center parameters.
//! Direction reconstruction normalizes a finite nonzero column. Rotation
//! reconstruction uses [`Rotation3::try_from_matrix`] and rejects matrices
//! that are not proper rotations.
//!
//! Homogeneous 4×4 packing is intentionally absent: it would mix a
//! dimensionless rotation with a unit-typed translation in one untyped
//! matrix.
//!
//! The feature requires `alloc`. With default `std`, `faer/std` is enabled.
//! Without `std`, `faer` is built with its own default features disabled.
//!
//! ```rust
//! use affn::cartesian::Displacement;
//! use affn::faer_interop::{vector_from_col, vector_to_col};
//! use affn::frames::ReferenceFrame;
//! use affn::qtty::unit::Meter;
//!
//! #[derive(Debug, Copy, Clone)]
//! struct World;
//! impl ReferenceFrame for World {
//!     fn frame_name() -> &'static str { "World" }
//! }
//!
//! let displacement = Displacement::<World, Meter>::new(1.0, 2.0, 3.0);
//! let column = vector_to_col(&displacement);
//! let recovered = vector_from_col::<World, Meter, f64>(column.as_ref()).unwrap();
//! assert_eq!(recovered, displacement);
//! ```

use crate::cartesian::{Direction, Position, Vector};
use crate::centers::ReferenceCenter;
use crate::frames::ReferenceFrame;
use crate::matrix3::{FrameMatrix3, SymmetricFrameMatrix3};
use crate::matrix6::FrameMatrix6;
use crate::ops::{Isometry3, Rotation3, Translation3};
use crate::NumericalError;
use faer::{Col, ColRef, Mat, MatRef};
use qtty::length::LengthUnit;
use qtty::{Quantity, Real, Unit};

/// Re-export of the optional [`faer`] crate used by this module.
pub use faer;

/// Failure while converting between typed geometry and a `faer` matrix.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum FaerInteropError {
    /// The matrix or column does not have the required shape.
    Shape {
        /// Observed row count.
        rows: usize,
        /// Observed column count.
        cols: usize,
        /// Required row count.
        expected_rows: usize,
        /// Required column count.
        expected_cols: usize,
    },
    /// A reconstructed component is NaN or infinite.
    NonFinite,
    /// A reconstructed direction is the zero vector.
    ZeroDirection,
    /// A reconstructed 3×3 matrix is not a proper rotation.
    InvalidRotation,
    /// A reconstructed symmetric matrix is not symmetric within tolerance.
    NotSymmetric,
}

impl core::fmt::Display for FaerInteropError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Shape {
                rows,
                cols,
                expected_rows,
                expected_cols,
            } => write!(
                f,
                "faer matrix shape {rows}×{cols} does not match {expected_rows}×{expected_cols}"
            ),
            Self::NonFinite => f.write_str("faer matrix contains a non-finite component"),
            Self::ZeroDirection => f.write_str("faer column has no direction"),
            Self::InvalidRotation => f.write_str("faer matrix is not a proper rotation"),
            Self::NotSymmetric => f.write_str("faer matrix is not symmetric"),
        }
    }
}

impl core::error::Error for FaerInteropError {}

impl From<NumericalError> for FaerInteropError {
    fn from(error: NumericalError) -> Self {
        match error {
            NumericalError::NonFiniteInput => Self::NonFinite,
            NumericalError::ZeroVector => Self::ZeroDirection,
            NumericalError::InvalidRotation => Self::InvalidRotation,
            NumericalError::OutOfRange | NumericalError::InvalidCoordinates => Self::NonFinite,
        }
    }
}

fn require_shape(
    rows: usize,
    cols: usize,
    expected_rows: usize,
    expected_cols: usize,
) -> Result<(), FaerInteropError> {
    if rows == expected_rows && cols == expected_cols {
        Ok(())
    } else {
        Err(FaerInteropError::Shape {
            rows,
            cols,
            expected_rows,
            expected_cols,
        })
    }
}

fn col3<S: Real>(values: [S; 3]) -> Col<S> {
    Col::from_fn(3, |i| values[i])
}

fn read_col3<S: Real>(column: ColRef<'_, S>) -> Result<[S; 3], FaerInteropError> {
    require_shape(column.nrows(), 1, 3, 1)?;
    let values = [column[0], column[1], column[2]];
    if values.iter().all(|value| value.is_finite()) {
        Ok(values)
    } else {
        Err(FaerInteropError::NonFinite)
    }
}

fn mat_from_array<S: Copy, const N: usize>(data: [[S; N]; N]) -> Mat<S> {
    Mat::from_fn(N, N, |i, j| data[i][j])
}

fn read_square<S: Real, const N: usize>(
    matrix: MatRef<'_, S>,
) -> Result<[[S; N]; N], FaerInteropError> {
    require_shape(matrix.nrows(), matrix.ncols(), N, N)?;
    let mut data = [[S::ZERO; N]; N];
    for (i, row) in data.iter_mut().enumerate() {
        for (j, slot) in row.iter_mut().enumerate() {
            let value = matrix[(i, j)];
            if !value.is_finite() {
                return Err(FaerInteropError::NonFinite);
            }
            *slot = value;
        }
    }
    Ok(data)
}

fn rotation_array<S: Real>(rotation: &Rotation3<S>) -> [[S; 3]; 3] {
    let x = rotation.apply_array([S::ONE, S::ZERO, S::ZERO]);
    let y = rotation.apply_array([S::ZERO, S::ONE, S::ZERO]);
    let z = rotation.apply_array([S::ZERO, S::ZERO, S::ONE]);
    [[x[0], y[0], z[0]], [x[1], y[1], z[1]], [x[2], y[2], z[2]]]
}

/// Convert a free vector to a 3×1 column of scalar components.
///
/// The returned column stores the components in unit `U`. Frame and unit
/// remain the caller's responsibility.
#[must_use]
pub fn vector_to_col<F: ReferenceFrame, U: Unit, S: Real>(vector: &Vector<F, U, S>) -> Col<S> {
    col3([vector.x().value(), vector.y().value(), vector.z().value()])
}

/// Reconstruct a free vector from a 3×1 column.
///
/// The caller supplies the frame and unit. Components must be finite.
pub fn vector_from_col<F: ReferenceFrame, U: Unit, S: Real>(
    column: ColRef<'_, S>,
) -> Result<Vector<F, U, S>, FaerInteropError> {
    let [x, y, z] = read_col3(column)?;
    Ok(Vector::from_array([
        Quantity::new(x),
        Quantity::new(y),
        Quantity::new(z),
    ]))
}

/// Convert a position to a 3×1 column of Cartesian coordinates.
///
/// The column stores coordinates relative to the position's center, in unit
/// `U`. Center, frame, unit and center parameters are caller-retained.
#[must_use]
pub fn position_to_col<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real>(
    position: &Position<C, F, U, S>,
) -> Col<S> {
    col3([
        position.x().value(),
        position.y().value(),
        position.z().value(),
    ])
}

/// Reconstruct a position from a 3×1 column and explicit center parameters.
///
/// The caller supplies the center, frame, unit and center parameters. The
/// column itself carries none of those tags.
pub fn position_from_col<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, S: Real>(
    center_params: C::Params,
    column: ColRef<'_, S>,
) -> Result<Position<C, F, U, S>, FaerInteropError> {
    let [x, y, z] = read_col3(column)?;
    Ok(Position::from_array(
        center_params,
        [Quantity::new(x), Quantity::new(y), Quantity::new(z)],
    ))
}

/// Convert a unit direction to a 3×1 column of dimensionless components.
#[must_use]
pub fn direction_to_col<F: ReferenceFrame, S: Real>(direction: &Direction<F, S>) -> Col<S> {
    col3(direction.as_array())
}

/// Reconstruct a direction from a 3×1 column.
///
/// The column is normalized. A zero or non-finite column is rejected.
pub fn direction_from_col<F: ReferenceFrame, S: Real>(
    column: ColRef<'_, S>,
) -> Result<Direction<F, S>, FaerInteropError> {
    let values = read_col3(column)?;
    Direction::from_array(values).map_err(FaerInteropError::from)
}

/// Convert a translation to a 3×1 column of offset components.
#[must_use]
pub fn translation_to_col<U: Unit, S: Real>(translation: &Translation3<U, S>) -> Col<S> {
    col3(*translation.as_array())
}

/// Reconstruct a translation from a 3×1 column.
///
/// The caller supplies the unit. Components must be finite.
pub fn translation_from_col<U: Unit, S: Real>(
    column: ColRef<'_, S>,
) -> Result<Translation3<U, S>, FaerInteropError> {
    Translation3::from_array(read_col3(column)?).map_err(FaerInteropError::from)
}

/// Convert a rotation operator to a 3×3 row-major matrix.
#[must_use]
pub fn rotation_to_mat<S: Real>(rotation: &Rotation3<S>) -> Mat<S> {
    mat_from_array(rotation_array(rotation))
}

/// Reconstruct a rotation from a 3×3 matrix.
///
/// The matrix must be a proper rotation under [`Rotation3::try_from_matrix`].
pub fn rotation_from_mat<S: Real>(matrix: MatRef<'_, S>) -> Result<Rotation3<S>, FaerInteropError> {
    Rotation3::try_from_matrix(read_square(matrix)?).map_err(FaerInteropError::from)
}

/// Convert an isometry to a rotation matrix and a translation column.
///
/// The two parts stay separate so the translation unit is not mixed into a
/// homogeneous matrix.
#[must_use]
pub fn isometry_to_faer<U: Unit, S: Real>(isometry: &Isometry3<U, S>) -> (Mat<S>, Col<S>) {
    (
        rotation_to_mat(&isometry.rotation()),
        translation_to_col(isometry.translation()),
    )
}

/// Reconstruct an isometry from a rotation matrix and a translation column.
pub fn isometry_from_faer<U: Unit, S: Real>(
    rotation: MatRef<'_, S>,
    translation: ColRef<'_, S>,
) -> Result<Isometry3<U, S>, FaerInteropError> {
    Ok(Isometry3::new(
        rotation_from_mat(rotation)?,
        translation_from_col(translation)?,
    ))
}

/// Convert a frame-tagged 3×3 matrix to a `faer` matrix.
#[must_use]
pub fn frame_matrix3_to_mat<F>(matrix: &FrameMatrix3<F>) -> Mat<f64> {
    mat_from_array(*matrix.as_array())
}

/// Reconstruct a frame-tagged 3×3 matrix from a `faer` matrix.
///
/// The caller supplies the frame tag.
pub fn frame_matrix3_from_mat<F>(
    matrix: MatRef<'_, f64>,
) -> Result<FrameMatrix3<F>, FaerInteropError> {
    Ok(FrameMatrix3::from_array(read_square(matrix)?))
}

/// Convert a symmetric frame-tagged 3×3 matrix to a `faer` matrix.
#[must_use]
pub fn symmetric_matrix3_to_mat<F>(matrix: &SymmetricFrameMatrix3<F>) -> Mat<f64> {
    mat_from_array(*matrix.as_array())
}

/// Reconstruct a symmetric frame-tagged 3×3 matrix from a `faer` matrix.
///
/// Off-diagonal pairs must agree within `1e-12`. The stored matrix is then
/// rebuilt from the upper triangle.
pub fn symmetric_matrix3_from_mat<F>(
    matrix: MatRef<'_, f64>,
) -> Result<SymmetricFrameMatrix3<F>, FaerInteropError> {
    let data = read_square::<f64, 3>(matrix)?;
    for (i, row) in data.iter().enumerate() {
        for (j, &value) in row.iter().enumerate().skip(i + 1) {
            if (value - data[j][i]).abs() > 1e-12 {
                return Err(FaerInteropError::NotSymmetric);
            }
        }
    }
    Ok(SymmetricFrameMatrix3::from_upper(data))
}

/// Convert a frame-tagged 6×6 matrix to a `faer` matrix.
///
/// The `[r, v]` block layout is preserved as ordinary row and column indices.
#[must_use]
pub fn frame_matrix6_to_mat<F>(matrix: &FrameMatrix6<F>) -> Mat<f64> {
    mat_from_array(*matrix.as_array())
}

/// Reconstruct a frame-tagged 6×6 matrix from a `faer` matrix.
///
/// The caller supplies the frame tag. The input must be 6×6.
pub fn frame_matrix6_from_mat<F>(
    matrix: MatRef<'_, f64>,
) -> Result<FrameMatrix6<F>, FaerInteropError> {
    Ok(FrameMatrix6::from_array(read_square(matrix)?))
}
