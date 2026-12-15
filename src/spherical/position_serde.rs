//! Serde implementations for Spherical coordinate types.

use super::Position;
use crate::centers::ReferenceCenter;
use crate::frames::SphericalNaming;
use crate::serde_utils::{
    collect_field, has_center_params, skip_unknown, spherical_field_names, take_required,
};
use core::fmt;
use core::marker::PhantomData;
use qtty::length::LengthUnit;
use qtty::Quantity;
use qtty::{unit::Degree, Real};
use serde::de::{MapAccess, Visitor};
use serde::ser::SerializeStruct;
use serde::Serializer;
use serde::{Deserialize, Serialize};

use alloc::string::String;

impl<C, F, U, S> Serialize for Position<C, F, U, S>
where
    C: ReferenceCenter,
    C::Params: Serialize + 'static,
    F: SphericalNaming,
    U: LengthUnit,
    S: Real + Serialize,
{
    fn serialize<Ser: Serializer>(&self, serializer: Ser) -> Result<Ser::Ok, Ser::Error> {
        let (polar_name, azimuth_name, distance_name) =
            spherical_field_names::<F>(true).map_err(serde::ser::Error::custom)?;
        let has_params = has_center_params(&self.center_params);

        let field_count = if has_params { 4 } else { 3 };
        let mut state = serializer.serialize_struct("Position", field_count)?;
        state.serialize_field(polar_name, &self.polar)?;
        state.serialize_field(azimuth_name, &self.azimuth)?;
        state.serialize_field(distance_name, &self.distance)?;
        if has_params {
            state.serialize_field("center_params", self.center_params())?;
        }
        state.end()
    }
}

impl<'de, C, F, U, S> Deserialize<'de> for Position<C, F, U, S>
where
    C: ReferenceCenter,
    C::Params: Deserialize<'de> + 'static,
    F: SphericalNaming,
    U: LengthUnit,
    S: Real + Deserialize<'de>,
{
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct PositionVisitor<C, F, U, S>(PhantomData<(C, F, U, S)>);

        impl<'de, C, F, U, S> Visitor<'de> for PositionVisitor<C, F, U, S>
        where
            C: ReferenceCenter,
            C::Params: Deserialize<'de> + 'static,
            F: SphericalNaming,
            U: LengthUnit,
            S: Real + Deserialize<'de>,
        {
            type Value = Position<C, F, U, S>;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                write!(
                    formatter,
                    "a spherical position with '{}', '{}', and '{}' fields",
                    F::polar_name(),
                    F::azimuth_name(),
                    F::distance_name()
                )
            }

            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Self::Value, M::Error> {
                let (polar_name, azimuth_name, distance_name) =
                    spherical_field_names::<F>(true).map_err(serde::de::Error::custom)?;

                let mut polar: Option<Quantity<Degree, S>> = None;
                let mut azimuth: Option<Quantity<Degree, S>> = None;
                let mut distance: Option<Quantity<U, S>> = None;
                let mut center_params: Option<C::Params> = None;

                while let Some(key) = map.next_key::<String>()? {
                    if key == polar_name {
                        collect_field(&mut polar, polar_name, &mut map)?;
                    } else if key == azimuth_name {
                        collect_field(&mut azimuth, azimuth_name, &mut map)?;
                    } else if key == distance_name {
                        collect_field(&mut distance, distance_name, &mut map)?;
                    } else if key == "center_params" {
                        collect_field(&mut center_params, "center_params", &mut map)?;
                    } else {
                        skip_unknown(&mut map)?;
                    }
                }

                let polar = take_required(polar, polar_name)?;
                let azimuth = take_required(azimuth, azimuth_name)?;
                let distance = take_required(distance, distance_name)?;
                let center_params =
                    crate::serde_utils::read_center_params::<_, M::Error>(center_params)?;

                Position::from_canonical_with_params(center_params, polar, azimuth, distance)
                    .map_err(serde::de::Error::custom)
            }
        }

        deserializer.deserialize_map(PositionVisitor(PhantomData))
    }
}
