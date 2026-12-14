//! Serde implementations for Cartesian Vector and Direction types.

use super::{Direction, Vector};
use crate::cartesian::xyz::XYZ;
use crate::frames::ReferenceFrame;
use crate::numerical::tolerance;
use crate::serde_utils::{collect_field, skip_unknown, take_required};
use core::fmt;
use core::marker::PhantomData;
use qtty::{Quantity, Real, Scalar, Unit};
use serde::de::{MapAccess, Visitor};
use serde::ser::SerializeStruct;
use serde::{Deserialize, Serialize};

#[derive(Deserialize)]
#[serde(field_identifier, rename_all = "snake_case")]
enum ComponentField {
    Xyz,
    #[serde(other)]
    Unknown,
}

// =============================================================================
// Vector<F, U, S>
// =============================================================================

impl<F, U, Sc> Serialize for Vector<F, U, Sc>
where
    F: ReferenceFrame,
    U: Unit,
    Sc: Scalar + Serialize,
{
    fn serialize<Ser: serde::Serializer>(&self, serializer: Ser) -> Result<Ser::Ok, Ser::Error> {
        let mut state = serializer.serialize_struct("Vector", 1)?;
        state.serialize_field("xyz", &self.xyz)?;
        state.end()
    }
}

impl<'de, F, U, Sc> Deserialize<'de> for Vector<F, U, Sc>
where
    F: ReferenceFrame,
    U: Unit,
    Sc: Scalar + Deserialize<'de>,
{
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct VectorVisitor<F, U, Sc>(PhantomData<(F, U, Sc)>);

        impl<'de, F, U, Sc> Visitor<'de> for VectorVisitor<F, U, Sc>
        where
            F: ReferenceFrame,
            U: Unit,
            Sc: Scalar + Deserialize<'de>,
        {
            type Value = Vector<F, U, Sc>;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                formatter.write_str("a Vector with an xyz field")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut xyz: Option<XYZ<Quantity<U, Sc>>> = None;
                while let Some(key) = map.next_key::<ComponentField>()? {
                    match key {
                        ComponentField::Xyz => collect_field(&mut xyz, "xyz", &mut map)?,
                        ComponentField::Unknown => skip_unknown(&mut map)?,
                    }
                }
                Ok(Vector::from_xyz(take_required(xyz, "xyz")?))
            }
        }

        deserializer.deserialize_struct("Vector", &["xyz"], VectorVisitor(PhantomData))
    }
}

// =============================================================================
// Direction<F, S>
// =============================================================================

impl<F, Sc> Serialize for Direction<F, Sc>
where
    F: ReferenceFrame,
    Sc: Real + Serialize,
{
    fn serialize<Ser: serde::Serializer>(&self, serializer: Ser) -> Result<Ser::Ok, Ser::Error> {
        let mut state = serializer.serialize_struct("Direction", 1)?;
        state.serialize_field("xyz", &self.xyz)?;
        state.end()
    }
}

impl<'de, F, Sc> Deserialize<'de> for Direction<F, Sc>
where
    F: ReferenceFrame,
    Sc: Real + Deserialize<'de>,
{
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct DirectionVisitor<F, Sc>(PhantomData<(F, Sc)>);

        impl<'de, F, Sc> Visitor<'de> for DirectionVisitor<F, Sc>
        where
            F: ReferenceFrame,
            Sc: Real + Deserialize<'de>,
        {
            type Value = Direction<F, Sc>;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                formatter.write_str("a Direction with an xyz field")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut xyz: Option<XYZ<Sc>> = None;
                while let Some(key) = map.next_key::<ComponentField>()? {
                    match key {
                        ComponentField::Xyz => collect_field(&mut xyz, "xyz", &mut map)?,
                        ComponentField::Unknown => skip_unknown(&mut map)?,
                    }
                }
                let xyz = take_required(xyz, "xyz")?;
                let squared_norm = xyz.raw_dot(&xyz);
                let tol = tolerance::<Sc>(1e-10, 16.0);
                if !squared_norm.is_finite() || (squared_norm - Sc::ONE).abs() > tol {
                    return Err(serde::de::Error::custom(
                        "expected finite unit direction components",
                    ));
                }
                Ok(Direction::from_xyz_unchecked(xyz))
            }
        }

        deserializer.deserialize_struct("Direction", &["xyz"], DirectionVisitor(PhantomData))
    }
}
