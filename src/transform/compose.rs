//! Operator composition used by [`super::Transform::then`].
//!
//! `next.after(previous)` builds the operator that applies `previous` first,
//! then `next`, matching `result = next * previous`.

use crate::ops::{Isometry3, Rotation3, Translation3};
use crate::NumericalError;
use qtty::{Real, Unit};

/// Compose `Self` after `Prev`: apply `Prev` first, then `Self`.
pub trait ComposeAfter<Prev> {
    /// Operator type of the composed transform.
    type Output;
    /// Builds `Self ∘ Prev` (apply `Prev`, then `Self`).
    fn after(self, prev: Prev) -> Result<Self::Output, NumericalError>;
}

// -----------------------------------------------------------------------------
// Same-kind composition
// -----------------------------------------------------------------------------

impl<S: Real> ComposeAfter<Rotation3<S>> for Rotation3<S> {
    type Output = Rotation3<S>;

    #[inline]
    fn after(self, prev: Rotation3<S>) -> Result<Rotation3<S>, NumericalError> {
        // self * prev — apply prev first
        Ok(self.compose(&prev))
    }
}

impl<U: Unit, S: Real> ComposeAfter<Translation3<U, S>> for Translation3<U, S> {
    type Output = Translation3<U, S>;

    #[inline]
    fn after(self, prev: Translation3<U, S>) -> Result<Translation3<U, S>, NumericalError> {
        // Translations commute; compose as vector sum (self + prev).
        self.compose(&prev)
    }
}

impl<U: Unit, S: Real> ComposeAfter<Isometry3<U, S>> for Isometry3<U, S> {
    type Output = Isometry3<U, S>;

    #[inline]
    fn after(self, prev: Isometry3<U, S>) -> Result<Isometry3<U, S>, NumericalError> {
        self.compose(&prev)
    }
}

// -----------------------------------------------------------------------------
// Rotation ↔ Translation → Isometry
// -----------------------------------------------------------------------------

impl<U: Unit, S: Real> ComposeAfter<Rotation3<S>> for Translation3<U, S> {
    type Output = Isometry3<U, S>;

    #[inline]
    fn after(self, prev: Rotation3<S>) -> Result<Isometry3<U, S>, NumericalError> {
        // Translation * Rotation = (R, t)
        Ok(Isometry3::new(prev, self))
    }
}

impl<U: Unit, S: Real> ComposeAfter<Translation3<U, S>> for Rotation3<S> {
    type Output = Isometry3<U, S>;

    #[inline]
    fn after(self, prev: Translation3<U, S>) -> Result<Isometry3<U, S>, NumericalError> {
        // Rotation * Translation = (R, R * t)
        let rotated_t = self.apply_array(*prev.as_array());
        Ok(Isometry3::new(self, Translation3::from_result(rotated_t)?))
    }
}

// -----------------------------------------------------------------------------
// Mixing with Isometry3
// -----------------------------------------------------------------------------

impl<U: Unit, S: Real> ComposeAfter<Rotation3<S>> for Isometry3<U, S> {
    type Output = Isometry3<U, S>;

    #[inline]
    fn after(self, prev: Rotation3<S>) -> Result<Isometry3<U, S>, NumericalError> {
        self.compose(&Isometry3::from_rotation(prev))
    }
}

impl<U: Unit, S: Real> ComposeAfter<Isometry3<U, S>> for Rotation3<S> {
    type Output = Isometry3<U, S>;

    #[inline]
    fn after(self, prev: Isometry3<U, S>) -> Result<Isometry3<U, S>, NumericalError> {
        Isometry3::from_rotation(self).compose(&prev)
    }
}

impl<U: Unit, S: Real> ComposeAfter<Translation3<U, S>> for Isometry3<U, S> {
    type Output = Isometry3<U, S>;

    #[inline]
    fn after(self, prev: Translation3<U, S>) -> Result<Isometry3<U, S>, NumericalError> {
        self.compose(&Isometry3::from_translation(prev))
    }
}

impl<U: Unit, S: Real> ComposeAfter<Isometry3<U, S>> for Translation3<U, S> {
    type Output = Isometry3<U, S>;

    #[inline]
    fn after(self, prev: Isometry3<U, S>) -> Result<Isometry3<U, S>, NumericalError> {
        Isometry3::from_translation(self).compose(&prev)
    }
}
