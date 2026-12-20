//! Point membership relative to a geodesic surface region.

/// Classification of a surface point relative to a geodesic region.
///
/// Boundary membership uses the documented angular round-off allowance of the
/// region constructors. Points within that allowance of the region boundary
/// are [`PointClassification::Boundary`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum PointClassification {
    /// Strictly inside the selected region.
    Interior,
    /// On the boundary within the angular membership allowance.
    Boundary,
    /// Strictly outside the selected region.
    Exterior,
}

/// Intersection of two closed geodesic regions on the same sphere.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum RegionRelation {
    /// The regions share no points within the angular allowance.
    Disjoint,
    /// The regions meet, but their open interiors are disjoint.
    Touching,
    /// The open interiors intersect, including containment and equality.
    Overlapping,
}

/// Selects which of the two regions bounded by an oriented ring is the interior.
///
/// A simple closed geodesic ring divides the sphere into two complementary
/// open regions. Neither is assumed to be the smaller.
/// [`InteriorSelection::Oriented`] chooses the left-hand side of the directed
/// boundary when looking along the outward surface normal;
/// [`InteriorSelection::Complement`] chooses the opposite side.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[non_exhaustive]
pub enum InteriorSelection {
    /// Left-hand region of the oriented boundary (outward-normal view).
    #[default]
    Oriented,
    /// Right-hand region; the complement of [`InteriorSelection::Oriented`].
    Complement,
}

impl InteriorSelection {
    /// Returns the opposite interior selection.
    #[inline]
    #[must_use]
    pub const fn complement(self) -> Self {
        match self {
            Self::Oriented => Self::Complement,
            Self::Complement => Self::Oriented,
        }
    }
}
