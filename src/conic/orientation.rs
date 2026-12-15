//! Frame-tagged orientation values for conic sections.

use core::marker::PhantomData;

use qtty::{unit::Degree, Quantity, Real};

type Angle<S> = Quantity<Degree, S>;

use crate::frames::ReferenceFrame;

use super::ConicValidationError;

/// Orientation of a conic in 3D space within a specific reference frame.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ConicOrientation<F: ReferenceFrame, S: Real = f64> {
    inclination: Angle<S>,
    longitude_of_ascending_node: Angle<S>,
    argument_of_periapsis: Angle<S>,
    _frame: PhantomData<F>,
}

impl<F: ReferenceFrame, S: Real> ConicOrientation<F, S> {
    /// Constructs a validated orientation in frame `F`, **canonicalizing**
    /// out-of-range angles into their conventional intervals.
    ///
    /// All three angles must be finite; non-finite inputs return
    /// [`ConicValidationError::InvalidOrientation`].
    ///
    /// Canonicalization policy:
    ///
    /// * `longitude_of_ascending_node` and `argument_of_periapsis` are wrapped
    ///   into `[0°, 360°)` with qtty angle wrapping.
    /// * `inclination` is folded into `[0°, 180°]`. The raw value is first
    ///   wrapped into `[0°, 360°)`; if the result exceeds `180°`, it is
    ///   reflected as `i' = 360° - i` and the longitude of the ascending node
    ///   is rotated by `180°`. The argument of periapsis is wrapped independently.
    ///
    /// Use [`Self::try_new_strict`] if you instead want out-of-range inputs
    /// to be rejected rather than silently canonicalized.
    pub fn try_new(
        inclination: Angle<S>,
        longitude_of_ascending_node: Angle<S>,
        argument_of_periapsis: Angle<S>,
    ) -> Result<Self, ConicValidationError> {
        if !inclination.is_finite()
            || !longitude_of_ascending_node.is_finite()
            || !argument_of_periapsis.is_finite()
        {
            return Err(ConicValidationError::InvalidOrientation);
        }

        let mut lan_deg = longitude_of_ascending_node.wrap_pos();
        let aop_deg = argument_of_periapsis.wrap_pos();

        let mut i_deg = inclination.wrap_pos();
        if i_deg > Angle::<S>::half_turn() {
            i_deg = Angle::<S>::full_turn() - i_deg;
            lan_deg = (lan_deg + Angle::<S>::half_turn()).wrap_pos();
        }

        Ok(Self {
            inclination: i_deg,
            longitude_of_ascending_node: lan_deg,
            argument_of_periapsis: aop_deg,
            _frame: PhantomData,
        })
    }

    /// Constructs a validated orientation in frame `F` **without**
    /// canonicalizing the inputs.
    ///
    /// All three angles must be finite; non-finite inputs return
    /// [`ConicValidationError::InvalidOrientation`].
    ///
    /// In addition, each angle must already lie within its conventional
    /// interval:
    ///
    /// * `inclination` ∈ `[0°, 180°]`
    /// * `longitude_of_ascending_node` ∈ `[0°, 360°)`
    /// * `argument_of_periapsis` ∈ `[0°, 360°)`
    ///
    /// Any value outside its range produces
    /// [`ConicValidationError::OutOfRange`] identifying the offending field.
    /// Use [`Self::try_new`] if you prefer silent canonicalization.
    pub fn try_new_strict(
        inclination: Angle<S>,
        longitude_of_ascending_node: Angle<S>,
        argument_of_periapsis: Angle<S>,
    ) -> Result<Self, ConicValidationError> {
        if !inclination.is_finite()
            || !longitude_of_ascending_node.is_finite()
            || !argument_of_periapsis.is_finite()
        {
            return Err(ConicValidationError::InvalidOrientation);
        }

        if !(Angle::zero()..=Angle::<S>::half_turn()).contains(&inclination) {
            return Err(ConicValidationError::OutOfRange {
                field: "inclination",
                value: inclination.value().to_f64(),
            });
        }

        if !(Angle::zero()..Angle::<S>::full_turn()).contains(&longitude_of_ascending_node) {
            return Err(ConicValidationError::OutOfRange {
                field: "longitude_of_ascending_node",
                value: longitude_of_ascending_node.value().to_f64(),
            });
        }

        if !(Angle::zero()..Angle::<S>::full_turn()).contains(&argument_of_periapsis) {
            return Err(ConicValidationError::OutOfRange {
                field: "argument_of_periapsis",
                value: argument_of_periapsis.value().to_f64(),
            });
        }

        Ok(Self {
            inclination,
            longitude_of_ascending_node,
            argument_of_periapsis,
            _frame: PhantomData,
        })
    }

    /// Returns the stored inclination of the conic plane.
    #[inline]
    pub const fn inclination(&self) -> Angle<S> {
        self.inclination
    }

    /// Returns the stored longitude of the ascending node.
    #[inline]
    pub const fn longitude_of_ascending_node(&self) -> Angle<S> {
        self.longitude_of_ascending_node
    }

    /// Returns the stored argument of periapsis.
    #[inline]
    pub const fn argument_of_periapsis(&self) -> Angle<S> {
        self.argument_of_periapsis
    }
}

impl<F: ReferenceFrame> ConicOrientation<F> {
    /// Constructs an `f64` orientation from canonical angles in a const context.
    ///
    /// Inclination must be in `[0°, 180°]`. Both other angles must be in
    /// `[0°, 360°)`. All three angles must be finite.
    pub const fn from_canonical(
        inclination: Angle<f64>,
        longitude_of_ascending_node: Angle<f64>,
        argument_of_periapsis: Angle<f64>,
    ) -> Result<Self, ConicValidationError> {
        let i = inclination.value();
        let lan = longitude_of_ascending_node.value();
        let aop = argument_of_periapsis.value();
        if !i.is_finite() || !lan.is_finite() || !aop.is_finite() {
            return Err(ConicValidationError::InvalidOrientation);
        }
        let (field, value) = if i < 0.0 || i > 180.0 {
            ("inclination", i)
        } else if lan < 0.0 || lan >= 360.0 {
            ("longitude_of_ascending_node", lan)
        } else if aop < 0.0 || aop >= 360.0 {
            ("argument_of_periapsis", aop)
        } else {
            return Ok(Self {
                inclination,
                longitude_of_ascending_node,
                argument_of_periapsis,
                _frame: PhantomData,
            });
        };
        Err(ConicValidationError::OutOfRange { field, value })
    }
}

#[cfg(feature = "serde")]
mod orientation_serde {
    use super::*;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    #[derive(Serialize, Deserialize)]
    #[serde(bound(serialize = "S: Serialize", deserialize = "S: Deserialize<'de>"))]
    struct ConicOrientationProxy<S: Real> {
        inclination: Angle<S>,
        longitude_of_ascending_node: Angle<S>,
        argument_of_periapsis: Angle<S>,
    }

    impl<F: ReferenceFrame, S: Real + Serialize> Serialize for ConicOrientation<F, S> {
        fn serialize<Ser: Serializer>(&self, s: Ser) -> Result<Ser::Ok, Ser::Error> {
            ConicOrientationProxy {
                inclination: self.inclination,
                longitude_of_ascending_node: self.longitude_of_ascending_node,
                argument_of_periapsis: self.argument_of_periapsis,
            }
            .serialize(s)
        }
    }

    impl<'de, F: ReferenceFrame, S: Real + Deserialize<'de>> Deserialize<'de>
        for ConicOrientation<F, S>
    {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            let proxy = ConicOrientationProxy::deserialize(d)?;
            ConicOrientation::try_new_strict(
                proxy.inclination,
                proxy.longitude_of_ascending_node,
                proxy.argument_of_periapsis,
            )
            .map_err(serde::de::Error::custom)
        }
    }
}
