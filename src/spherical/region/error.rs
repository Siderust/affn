//! Validation errors for geodesic surface regions.

use core::fmt;

use crate::cartesian::{CenterParamsMismatchError, PositionError};
use crate::NumericalError;

/// Failure to construct or query a geodesic surface region.
///
/// Constructors validate topology before returning a value, so a successful
/// [`super::GeodesicRing`], [`super::GeodesicPolygon`], or
/// [`super::GeodesicMultiPolygon`] satisfies the documented contracts.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub enum GeodesicRegionError {
    /// A coordinate component is NaN or infinite.
    NonFiniteInput,
    /// A vertex fails the reference-surface membership contract.
    InvalidSurfaceVertex,
    /// The operands use different runtime center parameters.
    CenterMismatch(CenterParamsMismatchError),
    /// Sphere radii or center parameters are incompatible across region parts.
    IncompatibleSphere,
    /// The closed union covers the sphere and has no boundary to measure.
    EmptyBoundary,
    /// The angular radius of a spherical cap is outside `[0, π]`.
    InvalidCapRadius,
    /// Fewer than three vertices remain after rejecting duplicates.
    InsufficientVertices,
    /// Consecutive vertices coincide within the angular round-off allowance.
    DuplicateVertex {
        /// Index of the first of the coincident pair (cyclic).
        index: usize,
    },
    /// An edge is too short to define a geodesic direction.
    DegenerateEdge {
        /// Index of the edge start vertex.
        index: usize,
    },
    /// An edge joins nearly antipodal vertices, so the minor arc is undefined.
    AmbiguousAntipodalEdge {
        /// Index of the edge start vertex.
        index: usize,
    },
    /// Non-adjacent edges meet, or adjacent edges meet beyond their shared vertex.
    SelfIntersectingRing {
        /// First edge index in the intersecting pair.
        edge_a: usize,
        /// Second edge index in the intersecting pair.
        edge_b: usize,
    },
    /// The ring has numerically zero solid angle or no certifiable interior witness.
    DegenerateInterior,
    /// A hole ring was not constructed with [`super::InteriorSelection::Oriented`].
    InvalidHoleInteriorSelection {
        /// Index of the offending hole.
        hole: usize,
    },
    /// A hole is not contained in the selected outer region.
    HoleOutsideRegion {
        /// Index of the offending hole.
        hole: usize,
    },
    /// Two holes have overlapping interiors.
    IntersectingHoles {
        /// First hole index.
        hole_a: usize,
        /// Second hole index.
        hole_b: usize,
    },
    /// Two multipolygon components have overlapping interiors.
    OverlappingComponents {
        /// First component index.
        component_a: usize,
        /// Second component index.
        component_b: usize,
    },
    /// A numerical contract outside the structured topology cases failed.
    Numerical(NumericalError),
}

impl fmt::Display for GeodesicRegionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NonFiniteInput => write!(f, "non-finite geodesic region input"),
            Self::InvalidSurfaceVertex => {
                write!(f, "vertex is not on the reference surface")
            }
            Self::CenterMismatch(error) => error.fmt(f),
            Self::IncompatibleSphere => {
                write!(
                    f,
                    "geodesic region parts use incompatible sphere radii or centers"
                )
            }
            Self::EmptyBoundary => write!(f, "the region has no boundary"),
            Self::InvalidCapRadius => write!(f, "cap radius must be between zero and π radians"),
            Self::InsufficientVertices => {
                write!(f, "geodesic ring requires at least three distinct vertices")
            }
            Self::DuplicateVertex { index } => {
                write!(f, "duplicate or coincident ring vertex at index {index}")
            }
            Self::DegenerateEdge { index } => {
                write!(f, "degenerate geodesic edge starting at index {index}")
            }
            Self::AmbiguousAntipodalEdge { index } => {
                write!(
                    f,
                    "ambiguous antipodal geodesic edge starting at index {index}"
                )
            }
            Self::SelfIntersectingRing { edge_a, edge_b } => {
                write!(
                    f,
                    "self-intersecting ring: edges {edge_a} and {edge_b} intersect"
                )
            }
            Self::DegenerateInterior => {
                write!(f, "geodesic ring has a numerically degenerate interior")
            }
            Self::InvalidHoleInteriorSelection { hole } => {
                write!(f, "hole {hole} must use InteriorSelection::Oriented")
            }
            Self::HoleOutsideRegion { hole } => {
                write!(f, "hole {hole} is not contained in the outer region")
            }
            Self::IntersectingHoles { hole_a, hole_b } => {
                write!(f, "holes {hole_a} and {hole_b} have overlapping interiors")
            }
            Self::OverlappingComponents {
                component_a,
                component_b,
            } => {
                write!(
                    f,
                    "multipolygon components {component_a} and {component_b} overlap"
                )
            }
            Self::Numerical(error) => error.fmt(f),
        }
    }
}

impl core::error::Error for GeodesicRegionError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::CenterMismatch(error) => Some(error),
            Self::Numerical(error) => Some(error),
            _ => None,
        }
    }
}

impl From<NumericalError> for GeodesicRegionError {
    #[inline]
    fn from(error: NumericalError) -> Self {
        match error {
            NumericalError::NonFiniteInput => Self::NonFiniteInput,
            NumericalError::InvalidCoordinates => Self::InvalidSurfaceVertex,
            other => Self::Numerical(other),
        }
    }
}

impl From<PositionError> for GeodesicRegionError {
    #[inline]
    fn from(error: PositionError) -> Self {
        match error {
            PositionError::CenterMismatch(error) => Self::CenterMismatch(error),
            PositionError::Numerical(error) => error.into(),
        }
    }
}
