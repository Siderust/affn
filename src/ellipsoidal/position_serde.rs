//! Serde implementations for Ellipsoidal Position.
//!
//! Serialised format: `{"lon_deg": …, "lat_deg": …, "height": …}` (plus optional
//! `"center_params"` when center parameters are not `()`).  `lon_deg` and `lat_deg`
//! carry explicit degree suffixes because the fields are always `Degrees`;
//! `height` has no unit suffix because the length unit is generic (`Quantity<U>`).

use super::Position;
use crate::centers::ReferenceCenter;
use crate::frames::ReferenceFrame;
use crate::serde_utils::{collect_field, has_center_params, skip_unknown, take_required};
use core::fmt;
use core::marker::PhantomData;
use qtty::length::LengthUnit;
use qtty::Quantity;
use qtty::{unit::Degree, Real};
use serde::de::{MapAccess, Visitor};
use serde::ser::SerializeStruct;
use serde::{Deserialize, Serialize, Serializer};

use alloc::string::String;

impl<C, F, U, S> Serialize for Position<C, F, U, S>
where
    C: ReferenceCenter,
    C::Params: Serialize + 'static,
    F: ReferenceFrame,
    U: LengthUnit,
    S: Real + Serialize,
{
    fn serialize<Ser: Serializer>(&self, serializer: Ser) -> Result<Ser::Ok, Ser::Error> {
        let has_params = has_center_params(&self.center_params);
        let field_count = if has_params { 4 } else { 3 };
        let mut state = serializer.serialize_struct("Position", field_count)?;
        state.serialize_field("lon_deg", &self.lon)?;
        state.serialize_field("lat_deg", &self.lat)?;
        state.serialize_field("height", &self.height)?;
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
    F: ReferenceFrame,
    U: LengthUnit,
    S: Real + Deserialize<'de>,
{
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct EllipsoidalVisitor<C, F, U, S>(PhantomData<(C, F, U, S)>);

        impl<'de, C, F, U, S> Visitor<'de> for EllipsoidalVisitor<C, F, U, S>
        where
            C: ReferenceCenter,
            C::Params: Deserialize<'de> + 'static,
            F: ReferenceFrame,
            U: LengthUnit,
            S: Real + Deserialize<'de>,
        {
            type Value = Position<C, F, U, S>;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                write!(
                    formatter,
                    "an ellipsoidal position with 'lon_deg', 'lat_deg', and 'height' fields"
                )
            }

            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Self::Value, M::Error> {
                let mut lon: Option<Quantity<Degree, S>> = None;
                let mut lat: Option<Quantity<Degree, S>> = None;
                let mut height: Option<Quantity<U, S>> = None;
                let mut center_params: Option<C::Params> = None;

                while let Some(key) = map.next_key::<String>()? {
                    match key.as_str() {
                        "lon_deg" => collect_field(&mut lon, "lon_deg", &mut map)?,
                        "lat_deg" => collect_field(&mut lat, "lat_deg", &mut map)?,
                        "height" => collect_field(&mut height, "height", &mut map)?,
                        "center_params" => {
                            collect_field(&mut center_params, "center_params", &mut map)?
                        }
                        _ => skip_unknown(&mut map)?,
                    }
                }

                let lon = take_required(lon, "lon_deg")?;
                let lat = take_required(lat, "lat_deg")?;
                let height = take_required(height, "height")?;
                let center_params =
                    crate::serde_utils::read_center_params::<_, M::Error>(center_params)?;

                Position::from_canonical_with_params(center_params, lon, lat, height)
                    .map_err(serde::de::Error::custom)
            }
        }

        deserializer.deserialize_map(EllipsoidalVisitor(PhantomData))
    }
}
