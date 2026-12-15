//! Shared serde utility functions.
//!
//! These helpers consolidate the boilerplate that appears in every
//! `*_serde.rs` module across the crate: per-field duplicate guards,
//! missing-field unwrapping, and unknown-field skipping inside hand-written
//! `Visitor::visit_map` bodies. They also expose [`has_center_params`] for the
//! `center_params` skip-serialize logic shared by all coordinate types.
//!
//! The helpers are `pub(crate)` only — they are an internal implementation
//! detail and not part of the public API.

use serde::de::{self, MapAccess};
use serde::Deserialize;

/// Unit parameters identify a stateless center. Other types carry explicit
/// context, even when their in-memory representation is zero sized.
pub(crate) fn has_center_params<T: 'static>(_: &T) -> bool {
    core::any::TypeId::of::<T>() != core::any::TypeId::of::<()>()
}

pub(crate) fn read_center_params<T, E>(params: Option<T>) -> Result<T, E>
where
    T: Default + 'static,
    E: de::Error,
{
    match params {
        Some(params) => Ok(params),
        None if core::any::TypeId::of::<T>() == core::any::TypeId::of::<()>() => Ok(T::default()),
        None => Err(E::missing_field("center_params")),
    }
}

/// Deserialize the next value from `map` and store it in `slot`, erroring
/// with `duplicate_field(name)` if `slot` was already populated.
pub(crate) fn collect_field<'de, T, M>(
    slot: &mut Option<T>,
    name: &'static str,
    map: &mut M,
) -> Result<(), M::Error>
where
    T: Deserialize<'de>,
    M: MapAccess<'de>,
{
    if slot.is_some() {
        return Err(de::Error::duplicate_field(name));
    }
    *slot = Some(map.next_value()?);
    Ok(())
}

/// Unwrap a required field collected via [`collect_field`], producing a
/// `missing_field(name)` error when the field was never seen.
pub(crate) fn take_required<T, E>(slot: Option<T>, name: &'static str) -> Result<T, E>
where
    E: de::Error,
{
    slot.ok_or_else(|| E::missing_field(name))
}

/// Consume and discard the next value — the canonical "ignore unknown
/// field" branch of `visit_map`.
pub(crate) fn skip_unknown<'de, M>(map: &mut M) -> Result<(), M::Error>
where
    M: MapAccess<'de>,
{
    let _ = map.next_value::<de::IgnoredAny>()?;
    Ok(())
}

/// Validates the field names before reading or writing a spherical map.
pub(crate) fn spherical_field_names<F: crate::frames::SphericalNaming>(
    position: bool,
) -> Result<(&'static str, &'static str, &'static str), &'static str> {
    let polar = F::polar_name();
    let azimuth = F::azimuth_name();
    let distance = F::distance_name();
    let names = [polar, azimuth, distance];
    let active = if position { &names[..] } else { &names[..2] };
    for (index, name) in active.iter().enumerate() {
        if name.is_empty() || *name == "center_params" || active[..index].contains(name) {
            return Err(
                "spherical field names must be distinct, nonempty, and reserve center_params",
            );
        }
    }
    Ok((polar, azimuth, distance))
}
