//! Serde implementations for Cartesian Position type.

use super::Position;
use crate::cartesian::xyz::XYZ;
use crate::centers::ReferenceCenter;
use crate::frames::ReferenceFrame;
use crate::serde_utils::{collect_field, has_center_params, skip_unknown, take_required};
use core::fmt;
use core::marker::PhantomData;
use qtty::length::LengthUnit;
use qtty::{Quantity, Scalar};
use serde::de::{MapAccess, Visitor};
use serde::ser::SerializeStruct;
use serde::{Deserialize, Serialize};

use alloc::string::String;

impl<C, F, U, Sc> Serialize for Position<C, F, U, Sc>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    Sc: Scalar + Serialize,
    C::Params: Serialize + 'static,
{
    fn serialize<Ser: serde::Serializer>(&self, serializer: Ser) -> Result<Ser::Ok, Ser::Error> {
        let has_params = has_center_params(self.center_params());
        let field_count = if has_params { 2 } else { 1 };

        let mut state = serializer.serialize_struct("Position", field_count)?;
        state.serialize_field("xyz", &self.xyz)?;
        if has_params {
            state.serialize_field("center_params", self.center_params())?;
        }
        state.end()
    }
}

impl<'de, C, F, U, Sc> Deserialize<'de> for Position<C, F, U, Sc>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
    Sc: Scalar + Deserialize<'de>,
    C::Params: Deserialize<'de> + 'static,
{
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct PositionVisitor<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit, Sc>(
            PhantomData<(C, F, U, Sc)>,
        );

        impl<'de, C, F, U, Sc> Visitor<'de> for PositionVisitor<C, F, U, Sc>
        where
            C: ReferenceCenter,
            F: ReferenceFrame,
            U: LengthUnit,
            Sc: Scalar + Deserialize<'de>,
            C::Params: Deserialize<'de> + 'static,
        {
            type Value = Position<C, F, U, Sc>;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                formatter.write_str("struct Position")
            }

            fn visit_map<V: MapAccess<'de>>(self, mut map: V) -> Result<Self::Value, V::Error> {
                let mut xyz: Option<XYZ<Quantity<U, Sc>>> = None;
                let mut center_params: Option<C::Params> = None;

                while let Some(key) = map.next_key::<String>()? {
                    match key.as_str() {
                        "xyz" => collect_field(&mut xyz, "xyz", &mut map)?,
                        "center_params" => {
                            collect_field(&mut center_params, "center_params", &mut map)?
                        }
                        _ => skip_unknown(&mut map)?,
                    }
                }

                let xyz = take_required(xyz, "xyz")?;
                let center_params =
                    crate::serde_utils::read_center_params::<_, V::Error>(center_params)?;
                Ok(Position::from_xyz_with_params(center_params, xyz))
            }
        }

        deserializer.deserialize_struct(
            "Position",
            &["xyz", "center_params"],
            PositionVisitor(PhantomData),
        )
    }
}
