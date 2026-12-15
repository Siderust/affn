//! Serde implementation for Spherical Direction type.

use super::Direction;
use crate::frames::SphericalNaming;
use crate::serde_utils::{collect_field, skip_unknown, spherical_field_names, take_required};
use core::fmt;
use core::marker::PhantomData;
use qtty::{unit::Degree, Quantity, Real};
use serde::de::{MapAccess, Visitor};
use serde::ser::SerializeStruct;
use serde::{Deserialize, Serialize};
use serde::{Deserializer, Serializer};

use alloc::string::String;

impl<F: SphericalNaming, S: Real + Serialize> Serialize for Direction<F, S> {
    fn serialize<Ser: Serializer>(&self, serializer: Ser) -> Result<Ser::Ok, Ser::Error> {
        let (polar_name, azimuth_name, _) =
            spherical_field_names::<F>(false).map_err(serde::ser::Error::custom)?;

        let mut state = serializer.serialize_struct("Direction", 2)?;
        state.serialize_field(polar_name, &self.polar)?;
        state.serialize_field(azimuth_name, &self.azimuth)?;
        state.end()
    }
}

impl<'de, F: SphericalNaming, S: Real + Deserialize<'de>> Deserialize<'de> for Direction<F, S> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct DirectionVisitor<F, S>(PhantomData<(F, S)>);

        impl<'de, F: SphericalNaming, S: Real + Deserialize<'de>> Visitor<'de> for DirectionVisitor<F, S> {
            type Value = Direction<F, S>;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                write!(
                    formatter,
                    "a spherical direction with '{}' and '{}' fields",
                    F::polar_name(),
                    F::azimuth_name()
                )
            }

            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Self::Value, M::Error> {
                let (polar_name, azimuth_name, _) =
                    spherical_field_names::<F>(false).map_err(serde::de::Error::custom)?;

                let mut polar: Option<Quantity<Degree, S>> = None;
                let mut azimuth: Option<Quantity<Degree, S>> = None;

                while let Some(key) = map.next_key::<String>()? {
                    if key == polar_name {
                        collect_field(&mut polar, polar_name, &mut map)?;
                    } else if key == azimuth_name {
                        collect_field(&mut azimuth, azimuth_name, &mut map)?;
                    } else {
                        skip_unknown(&mut map)?;
                    }
                }

                let polar = take_required(polar, polar_name)?;
                let azimuth = take_required(azimuth, azimuth_name)?;

                Direction::try_from_canonical(polar, azimuth).map_err(serde::de::Error::custom)
            }
        }

        deserializer.deserialize_map(DirectionVisitor(PhantomData))
    }
}
