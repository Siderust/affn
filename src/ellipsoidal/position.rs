//! # Ellipsoidal Position
//!
//! This module defines the core ellipsoidal [`Position`] type
//! (center + frame + height-above-ellipsoid).
//!
//! ## Mathematical Model
//!
//! An ellipsoidal position represents a point via:
//! - **lon (λ)**: Geodetic longitude, positive **eastward** — range `[-180°, +180°)`
//! - **lat (φ)**: Geodetic latitude, positive **northward** — range `[-90°, +90°]`
//! - **height (h)**: Height above the reference ellipsoid
//!
//! ## Type Parameters
//!
//! - `C`: Reference center (defines the origin)
//! - `F`: Reference frame (carries the ellipsoid via [`HasEllipsoid`])
//! - `U`: Length unit for the height (defaults to [`Meter`])
//!
//! ## Conversion to Cartesian
//!
//! Call [`to_cartesian()`](Position::to_cartesian) to get a
//! [`cartesian::Position<C, F, U>`](crate::cartesian::Position).  This method
//! is only available when `F: HasEllipsoid`, ensuring that the correct ellipsoid
//! constants are used at compile time.
//!
//! ## Example
//!
//! ```rust
//! use affn::ellipsoidal::Position;
//! use affn::frames::ReferenceFrame;
//! use affn::centers::ReferenceCenter;
//! use qtty::unit::*; use qtty::{Quantity, M, KM, DEG, RAD, SEC}; use qtty::angular::{Degrees, Radians}; use qtty::length::{Meters, Kilometers};
//!
//! #[derive(Debug, Copy, Clone)]
//! struct Geocentric;
//! impl ReferenceCenter for Geocentric {
//!     type Params = ();
//!     fn center_name() -> &'static str { "Geocentric" }
//! }
//!
//! // Any frame with HasEllipsoid works; for a standalone example we use
//! // the built-in ECEF frame (requires the `astro` feature).
//! # #[cfg(feature = "astro")]
//! let pos = Position::<Geocentric, affn::frames::ECEF, Meter>::new(
//!     -17.89 * DEG,
//!     28.76 * DEG,
//!     2200.0 * M,
//! ).unwrap();
//! ```

use crate::centers::ReferenceCenter;
use crate::ellipsoid::{Ellipsoid, HasEllipsoid};
use crate::frames::ReferenceFrame;
use qtty::convert::ScalarUnitConvert;
use qtty::length::LengthUnit;
use qtty::unit::{Degree, Meter, Radian};
use qtty::{Quantity, Real, Transcendental};

use core::marker::PhantomData;

type Angle<S> = Quantity<Degree, S>;

// Serde implementations in separate module
#[cfg(feature = "serde")]
#[path = "position_serde.rs"]
mod position_serde;

/// Error returned by [`Position::from_cartesian`] when the Bowring
/// iteration fails to converge below the latitude residual threshold
/// within the iteration cap. The residual is reported in radians as `f64`.
#[derive(Debug, Clone, PartialEq)]
pub struct GeodeticConvergenceError {
    /// Number of Bowring iterations performed before giving up.
    pub iterations: u32,
    /// Absolute latitude residual `(lat_new - lat_prev).abs()` (in radians)
    /// observed at the last iteration.
    pub last_residual: f64,
}

impl core::fmt::Display for GeodeticConvergenceError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "geodetic Bowring iteration failed to converge after {} iterations \
             (last latitude residual: {:e} rad)",
            self.iterations, self.last_residual
        )
    }
}

impl core::error::Error for GeodeticConvergenceError {}

/// Failure to convert between Cartesian and geodetic coordinates.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub enum GeodeticError {
    /// Input or output violates the numerical domain.
    Numerical(crate::NumericalError),
    /// The frame's reference ellipsoid is unsupported.
    InvalidEllipsoid,
    /// The input is within the central region where a unique inverse is not guaranteed.
    AmbiguousInterior,
    /// The latitude iteration did not satisfy its convergence threshold.
    Convergence(GeodeticConvergenceError),
}

impl From<crate::NumericalError> for GeodeticError {
    fn from(error: crate::NumericalError) -> Self {
        Self::Numerical(error)
    }
}

impl core::fmt::Display for GeodeticError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Numerical(error) => error.fmt(f),
            Self::InvalidEllipsoid => f.write_str("unsupported geodetic reference ellipsoid"),
            Self::AmbiguousInterior => {
                f.write_str("Cartesian point lies in the ambiguous geodetic interior")
            }
            Self::Convergence(error) => error.fmt(f),
        }
    }
}

impl core::error::Error for GeodeticError {}

fn ellipsoid_parameters<E: Ellipsoid, S: Real>() -> Result<(S, S, S), GeodeticError> {
    let (a, f) = (E::A, E::F);
    let b = a * (1.0 - f);
    let e2 = f * (2.0 - f);
    if !a.is_finite() || !b.is_normal() || a <= 0.0 || !(0.0..1.0).contains(&f) || e2 >= 1.0 {
        return Err(GeodeticError::InvalidEllipsoid);
    }
    let [a, b, e2] = [a, b, e2].map(S::from_f64);
    if !a.is_finite() || !b.is_finite() || b <= S::ZERO || e2 >= S::ONE {
        return Err(GeodeticError::InvalidEllipsoid);
    }
    Ok((a, b, e2))
}

/// An ellipsoidal **position** (center + frame + height above ellipsoid).
///
/// This is the fundamental ellipsoidal (geodetic) coordinate type,
/// analogous to [`spherical::Position`](crate::spherical::Position) for
/// spherical coordinates.
///
/// # Type Parameters
///
/// - `C`: The reference center (e.g., `Geocentric`)
/// - `F`: The reference frame; determines the ellipsoid via
///   [`HasEllipsoid`]
/// - `U`: The length unit for the height (defaults to [`Meter`])
///
/// # Field conventions
///
/// | Field    | Meaning                                    |
/// |----------|--------------------------------------------|
/// | `lon`    | Geodetic longitude, positive **eastward**  |
/// | `lat`    | Geodetic latitude, positive **northward**  |
/// | `height` | Height above the reference ellipsoid        |
///
/// # Correctness note
///
/// Do **not** convert this value using spherical-to-Cartesian formulas.
/// Always use the ellipsoid-aware
/// [`to_cartesian`](Position::to_cartesian) method.
#[derive(Debug, Clone, Copy)]
pub struct Position<C: ReferenceCenter, F: ReferenceFrame, U: LengthUnit = Meter, S: Real = f64> {
    /// Geodetic longitude (positive eastward), in degrees.
    lon: Angle<S>,
    /// Geodetic latitude (positive northward), in degrees.
    lat: Angle<S>,
    /// Height above the reference ellipsoid.
    height: Quantity<U, S>,

    center_params: C::Params,
    _frame: PhantomData<F>,
}

// =============================================================================
// PartialEq (conditional on C::Params: PartialEq)
// =============================================================================

impl<C, F, U, S: Real> PartialEq for Position<C, F, U, S>
where
    C: ReferenceCenter,
    C::Params: PartialEq,
    F: ReferenceFrame,
    U: LengthUnit,
{
    fn eq(&self, other: &Self) -> bool {
        self.lon == other.lon
            && self.lat == other.lat
            && self.height == other.height
            && self.center_params == other.center_params
    }
}

// =============================================================================
// Constructors with explicit center parameters
// =============================================================================

impl<C, F, U, S: Real> Position<C, F, U, S>
where
    C: ReferenceCenter,
    F: ReferenceFrame,
    U: LengthUnit,
{
    /// Const-fn constructor with explicit center parameters.
    ///
    /// Longitude and latitude are stored **as-is** (no normalisation).
    /// Use [`new_with_params`](Self::new_with_params) if you want automatic
    /// normalisation.
    const fn new_raw_with_params(
        center_params: C::Params,
        lon: Angle<S>,
        lat: Angle<S>,
        height: Quantity<U, S>,
    ) -> Self {
        Self {
            lon,
            lat,
            height,
            center_params,
            _frame: PhantomData,
        }
    }

    /// Returns canonical east-positive geodetic longitude.
    pub const fn longitude(&self) -> Angle<S> {
        self.lon
    }

    /// Returns canonical north-positive geodetic latitude.
    pub const fn latitude(&self) -> Angle<S> {
        self.lat
    }

    /// Returns the signed height above the reference ellipsoid.
    pub const fn ellipsoidal_height(&self) -> Quantity<U, S> {
        self.height
    }

    /// Constructor with explicit center parameters and lon/lat normalisation.
    ///
    /// Longitude is normalised to `[-180°, +180°)` and latitude to `[-90°, +90°]`
    /// (pole-crossing is reflected into longitude).
    pub fn new_with_params(
        center_params: C::Params,
        lon: Angle<S>,
        lat: Angle<S>,
        height: Quantity<U, S>,
    ) -> Result<Self, crate::NumericalError> {
        if !lon.value().is_finite() || !lat.value().is_finite() || !height.value().is_finite() {
            return Err(crate::NumericalError::NonFiniteInput);
        }
        let (lon_n, lat_n) = super::normalize_lon_lat(lon, lat);
        Ok(Self::new_raw_with_params(
            center_params,
            lon_n,
            lat_n,
            height,
        ))
    }

    /// Constructs a position with explicit center parameters, finite height,
    /// longitude in `[-180°, 180°)` and latitude in `[-90°, 90°]`.
    pub fn from_canonical_with_params(
        center_params: C::Params,
        lon: Angle<S>,
        lat: Angle<S>,
        height: Quantity<U, S>,
    ) -> Result<Self, crate::NumericalError> {
        Self::validate_coordinates(lon, lat, height)?;
        Ok(Self::new_raw_with_params(center_params, lon, lat, height))
    }

    fn validate_coordinates(
        lon: Angle<S>,
        lat: Angle<S>,
        height: Quantity<U, S>,
    ) -> Result<(), crate::NumericalError> {
        let l = lon.value();
        let p = lat.value();
        if !l.is_finite() || !p.is_finite() || !height.value().is_finite() {
            return Err(crate::NumericalError::NonFiniteInput);
        }
        let half = Angle::<S>::half_turn().value();
        if l < S::ZERO - half || l >= half || p.abs() > Angle::<S>::quarter_turn().value() {
            return Err(crate::NumericalError::InvalidCoordinates);
        }
        Ok(())
    }

    /// Returns a reference to the center parameters.
    #[inline]
    pub fn center_params(&self) -> &C::Params {
        &self.center_params
    }
}

// =============================================================================
// Convenience constructors for centers with Params = ()
// =============================================================================

impl<C, F, U, S: Real> Position<C, F, U, S>
where
    C: ReferenceCenter<Params = ()>,
    F: ReferenceFrame,
    U: LengthUnit,
{
    /// Const-fn constructor (no normalisation) for centers with `Params = ()`.
    const fn new_raw(lon: Angle<S>, lat: Angle<S>, height: Quantity<U, S>) -> Self {
        Self::new_raw_with_params((), lon, lat, height)
    }

    /// Constructs a position from canonical angles and finite height.
    pub fn try_from_canonical(
        lon: Angle<S>,
        lat: Angle<S>,
        height: Quantity<U, S>,
    ) -> Result<Self, crate::NumericalError> {
        match Self::validate_coordinates(lon, lat, height) {
            Ok(()) => Ok(Self::new_raw(lon, lat, height)),
            Err(error) => Err(error),
        }
    }

    /// Normalising constructor for centers with `Params = ()`.
    pub fn new(
        lon: Angle<S>,
        lat: Angle<S>,
        height: Quantity<U, S>,
    ) -> Result<Self, crate::NumericalError> {
        Self::new_with_params((), lon, lat, height)
    }

    /// The geodetic origin: (0°E, 0°N, 0 height-units).
    pub const ORIGIN: Self = Self::new_raw(Angle::zero(), Angle::zero(), Quantity::zero());
}

// =============================================================================
// Ellipsoid-aware conversions (trait-gated on HasEllipsoid)
// =============================================================================

impl<C, F, U, S: Transcendental + ScalarUnitConvert> Position<C, F, U, S>
where
    C: ReferenceCenter,
    F: ReferenceFrame + HasEllipsoid,
    U: LengthUnit,
{
    /// Converts to a Cartesian ECEF position using the ellipsoid of frame `F`.
    ///
    /// The ellipsoid constants are obtained from `F::Ellipsoid` at compile time.
    ///
    /// # Type Parameter
    ///
    /// - `TargetU`: length unit for the output `Position`
    ///
    /// # Example
    ///
    /// ```rust
    /// use affn::ellipsoidal::Position;
    /// use affn::centers::ReferenceCenter;
    /// use qtty::unit::*; use qtty::{Quantity, M, KM, DEG, RAD, SEC}; use qtty::angular::{Degrees, Radians}; use qtty::length::{Meters, Kilometers};
    ///
    /// #[derive(Debug, Copy, Clone)]
    /// struct Geocentric;
    /// impl ReferenceCenter for Geocentric {
    ///     type Params = ();
    ///     fn center_name() -> &'static str { "Geocentric" }
    /// }
    ///
    /// # #[cfg(feature = "astro")]
    /// {
    ///     let obs = Position::<Geocentric, affn::frames::ECEF, Meter>::new(
    ///         -17.89 * DEG, 28.76 * DEG, 2200.0 * M,
    ///     ).unwrap();
    ///     let cart: affn::cartesian::Position<Geocentric, affn::frames::ECEF, Meter> =
    ///         obs.to_cartesian().unwrap();
    ///     // X ≈ 5 390 km, Y ≈ −1 730 km, Z ≈ 3 050 km (approx. La Palma)
    /// }
    /// ```
    pub fn to_cartesian<TargetU: LengthUnit>(
        &self,
    ) -> Result<crate::cartesian::Position<C, F, TargetU, S>, GeodeticError>
    where
        C::Params: Clone,
    {
        let (a, _, e2) = ellipsoid_parameters::<F::Ellipsoid, S>()?;
        if !self.lon.value().is_finite()
            || !self.lat.value().is_finite()
            || !self.height.value().is_finite()
        {
            return Err(crate::NumericalError::NonFiniteInput.into());
        }
        if self.lat.abs() > Angle::<S>::quarter_turn() {
            return Err(crate::NumericalError::InvalidCoordinates.into());
        }

        let lat_rad = self.lat.to::<Radian>();
        let lon_rad = self.lon.to::<Radian>();
        let h = self
            .height
            .try_to::<Meter>()
            .map_err(crate::NumericalError::from)?;

        let (sin_lat, cos_lat) = lat_rad.sin_cos();
        let (sin_lon, cos_lon) = lon_rad.sin_cos();

        // Radius of curvature in the prime vertical (metres)
        let n = Quantity::<Meter, S>::new(a / (S::ONE - e2 * sin_lat * sin_lat).sqrt());

        // Geocentric Cartesian coordinates (metres)
        let x_m = (n + h) * cos_lat * cos_lon;
        let y_m = (n + h) * cos_lat * sin_lon;
        let z_m = (n * (S::ONE - e2) + h) * sin_lat;

        if ![x_m, y_m, z_m]
            .iter()
            .all(|coordinate| coordinate.is_finite())
        {
            return Err(crate::NumericalError::OutOfRange.into());
        }
        Ok(crate::cartesian::Position::new_with_params(
            self.center_params.clone(),
            x_m.try_to::<TargetU>()
                .map_err(crate::NumericalError::from)?,
            y_m.try_to::<TargetU>()
                .map_err(crate::NumericalError::from)?,
            z_m.try_to::<TargetU>()
                .map_err(crate::NumericalError::from)?,
        ))
    }

    /// Constructs an ellipsoidal position from a Cartesian ECEF position using
    /// the ellipsoid of frame `F`.
    ///
    /// Uses Bowring's latitude initialization and fixed-point iteration.
    /// The iteration must converge within five steps. The latitude residual
    /// must be below the larger of 1e-14 radians and four machine epsilons.
    /// Reconstructed Cartesian components must agree within the larger of
    /// 1e-13 and eight machine epsilons, multiplied by the largest of the
    /// semi-major axis and the absolute input component values. The ellipsoid
    /// constants are rounded to the selected scalar. Exact poles use zero longitude.
    ///
    /// Supports oblate ellipsoids and spheres. The inverse excludes the closed
    /// ball enclosing the evolute, of radius `a * e² / (1 - f)`, including
    /// the origin. In this region a unique geodetic normal is not guaranteed.
    ///
    /// # Type Parameter
    ///
    /// - `SourceU`: length unit of the input `Position`
    ///
    /// # Example
    ///
    /// ```rust
    /// use affn::ellipsoidal::Position;
    /// use affn::centers::ReferenceCenter;
    /// use qtty::unit::*; use qtty::{Quantity, M, KM, DEG, RAD, SEC}; use qtty::angular::{Degrees, Radians}; use qtty::length::{Meters, Kilometers};
    ///
    /// #[derive(Debug, Copy, Clone)]
    /// struct Geocentric;
    /// impl ReferenceCenter for Geocentric {
    ///     type Params = ();
    ///     fn center_name() -> &'static str { "Geocentric" }
    /// }
    ///
    /// # #[cfg(feature = "astro")]
    /// {
    ///     let obs = Position::<Geocentric, affn::frames::ECEF, Meter>::new(
    ///         -17.89 * DEG, 28.76 * DEG, 2200.0 * M,
    ///     ).unwrap();
    ///     let cart = obs.to_cartesian::<Meter>().unwrap();
    ///     let back = Position::<Geocentric, affn::frames::ECEF, Meter>::from_cartesian(&cart).unwrap();
    ///     assert!((back.latitude().value() - obs.latitude().value()).abs() < 1e-10);
    /// }
    /// ```
    pub fn from_cartesian<SourceU: LengthUnit>(
        pos: &crate::cartesian::Position<C, F, SourceU, S>,
    ) -> Result<Self, GeodeticError>
    where
        C::Params: Clone,
    {
        const MAX_ITERATIONS: u32 = 5;
        const CONVERGENCE_THRESHOLD: f64 = 1e-14;

        let (a, b, e2) = ellipsoid_parameters::<F::Ellipsoid, S>()?;
        if !pos.is_finite() {
            return Err(crate::NumericalError::NonFiniteInput.into());
        }
        let to_meters = |coordinate: Quantity<SourceU, S>| {
            coordinate
                .try_to::<Meter>()
                .map(Quantity::value)
                .map_err(crate::NumericalError::from)
        };
        let [x, y, z] = [
            to_meters(pos.x())?,
            to_meters(pos.y())?,
            to_meters(pos.z())?,
        ];
        let p = x.hypot(y);
        let radius = p.hypot(z);
        if !radius.is_finite() {
            return Err(crate::NumericalError::OutOfRange.into());
        }
        if radius <= (a / b) * (a * e2) {
            return Err(GeodeticError::AmbiguousInterior);
        }

        let lon_rad = if p == S::ZERO { S::ZERO } else { y.atan2(x) };
        let axis_ratio = b / a;
        let theta = z.atan2(p * axis_ratio);
        let (sin_theta, cos_theta) = theta.sin_cos();
        let mut lat = (z + (a * e2 / axis_ratio) * sin_theta * sin_theta * sin_theta)
            .atan2(p - (a * e2) * cos_theta * cos_theta * cos_theta);

        let threshold = crate::numerical::tolerance::<S>(CONVERGENCE_THRESHOLD, 4.0);
        let mut last_residual = S::INFINITY;
        let mut iterations: u32 = 0;
        for _ in 0..MAX_ITERATIONS {
            iterations += 1;
            let sin_lat = lat.sin();
            let new_lat = {
                let n = a / (S::ONE - e2 * sin_lat * sin_lat).sqrt();
                (z + e2 * n * sin_lat).atan2(p)
            };
            last_residual = (new_lat - lat).abs();
            lat = new_lat;
            if last_residual < threshold {
                break;
            }
        }

        if !last_residual.is_finite() || last_residual >= threshold {
            return Err(GeodeticError::Convergence(GeodeticConvergenceError {
                iterations,
                last_residual: last_residual.to_f64(),
            }));
        }

        let (sin_lat, cos_lat) = lat.sin_cos();
        let h = p * cos_lat + z * sin_lat - a * (S::ONE - e2 * sin_lat * sin_lat).sqrt();
        if !h.is_finite() {
            return Err(crate::NumericalError::OutOfRange.into());
        }
        let height = Quantity::<Meter, S>::new(h)
            .try_to::<U>()
            .map_err(crate::NumericalError::from)?;
        let result = Self::new_with_params(
            pos.center_params().clone(),
            Quantity::<Radian, S>::new(lon_rad).to::<Degree>(),
            Quantity::<Radian, S>::new(lat).to::<Degree>(),
            height,
        )?;

        let recovered = result.to_cartesian::<Meter>()?;
        let limit =
            crate::numerical::tolerance::<S>(1e-13, 8.0) * a.max(x.abs()).max(y.abs()).max(z.abs());
        if recovered
            .as_array()
            .iter()
            .zip([x, y, z])
            .any(|(actual, expected)| (actual.value() - expected).abs() > limit)
        {
            return Err(crate::NumericalError::OutOfRange.into());
        }
        Ok(result)
    }
}

// =============================================================================
// Default (Params = (), U = Meter)
// =============================================================================

impl<C, F, S: Real> Default for Position<C, F, Meter, S>
where
    C: ReferenceCenter<Params = ()>,
    F: ReferenceFrame,
{
    /// Returns the geodetic origin: (0°E, 0°N, 0 m).
    fn default() -> Self {
        Self::ORIGIN
    }
}

// =============================================================================
// Display
// =============================================================================

impl<C, F, U> Position<C, F, U>
where
    C: ReferenceCenter<Params = ()>,
    F: ReferenceFrame,
    U: LengthUnit,
{
    /// Constructs an f64 position from canonical coordinates in a const context.
    pub const fn from_canonical(
        lon: Angle<f64>,
        lat: Angle<f64>,
        height: Quantity<U>,
    ) -> Result<Self, crate::NumericalError> {
        let l = lon.value();
        let p = lat.value();
        if !l.is_finite() || !p.is_finite() || !height.value().is_finite() {
            return Err(crate::NumericalError::NonFiniteInput);
        }
        if l < -180.0 || l >= 180.0 || p.abs() > 90.0 {
            return Err(crate::NumericalError::InvalidCoordinates);
        }
        Ok(Self::new_raw(lon, lat, height))
    }
}

impl_quantity_fmt_triplet! {
    impl[C, F, U, S] for Position<C, F, U, S>
    where {
        C: ReferenceCenter,
        F: ReferenceFrame,
        U: LengthUnit,
        S: Real,
    },
    fmt_each: { Angle<S>, Quantity<U, S>, },
    |this, f, FmtOne| {
        write!(
            f,
            "Center: {}, Frame: {}, lon: ",
            C::center_name(),
            F::frame_name()
        )?;
        FmtOne::fmt(&this.lon, f)?;
        write!(f, ", lat: ")?;
        FmtOne::fmt(&this.lat, f)?;
        write!(f, ", h: ")?;
        FmtOne::fmt(&this.height, f)
    }
}

// =============================================================================
// Unit tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DeriveReferenceCenter as ReferenceCenter, DeriveReferenceFrame as ReferenceFrame};
    use std::string::ToString;

    #[allow(unused_imports)]
    use qtty::angular::{Degrees, Radians};
    #[allow(unused_imports)]
    use qtty::length::{Kilometers, Meters};
    use qtty::unit::{Kilometer, Meter};
    use qtty::{DEG, M};
    #[derive(Debug, Copy, Clone, ReferenceFrame)]
    struct TestFrame;

    #[derive(Debug, Copy, Clone, ReferenceCenter)]
    struct TestCenter;

    #[derive(Clone, Debug, Default, PartialEq)]
    struct TestParams {
        id: i32,
    }

    #[derive(Debug, Copy, Clone, ReferenceCenter)]
    #[center(params = TestParams)]
    struct ParamCenter;

    #[test]
    fn new_stores_values() {
        let p = Position::<TestCenter, TestFrame, Meter>::new(10.0 * DEG, 20.0 * DEG, 100.0 * M)
            .unwrap();
        assert_eq!(p.lon, 10.0 * DEG);
        assert_eq!(p.lat, 20.0 * DEG);
        assert_eq!(p.height, 100.0 * M);
    }

    #[test]
    fn new_normalises_angles() {
        let p = Position::<TestCenter, TestFrame, Meter>::new(540.0 * DEG, 100.0 * DEG, 1.0 * M)
            .unwrap();
        assert_eq!(p.lon, 0.0 * DEG);
        assert_eq!(p.lat, 80.0 * DEG);
    }

    #[test]
    fn new_raw_does_not_normalise() {
        let p =
            Position::<TestCenter, TestFrame, Meter>::new_raw(540.0 * DEG, 100.0 * DEG, 1.0 * M);
        assert_eq!(p.lon, 540.0 * DEG);
        assert_eq!(p.lat, 100.0 * DEG);
    }

    #[test]
    fn default_is_origin() {
        let d = Position::<TestCenter, TestFrame, Meter>::default();
        assert_eq!(d.lon, 0.0 * DEG);
        assert_eq!(d.lat, 0.0 * DEG);
        assert_eq!(d.height, 0.0 * M);
    }

    #[test]
    fn equality_and_inequality() {
        let a =
            Position::<TestCenter, TestFrame, Meter>::new(1.0 * DEG, 2.0 * DEG, 3.0 * M).unwrap();
        let b =
            Position::<TestCenter, TestFrame, Meter>::new(1.0 * DEG, 2.0 * DEG, 3.0 * M).unwrap();
        let c =
            Position::<TestCenter, TestFrame, Meter>::new(1.0 * DEG, 2.0 * DEG, 4.0 * M).unwrap();
        assert_eq!(a, b);
        assert_ne!(a, c);
    }

    #[test]
    fn generic_height_unit() {
        let p = Position::<TestCenter, TestFrame, Kilometer>::new(
            0.0 * DEG,
            0.0 * DEG,
            Kilometers::new(10.0),
        )
        .unwrap();
        assert_eq!(p.height, Kilometers::new(10.0));
    }

    #[test]
    fn with_center_params() {
        let params = TestParams { id: 42 };
        let p = Position::<ParamCenter, TestFrame, Meter>::new_raw_with_params(
            params.clone(),
            5.0 * DEG,
            10.0 * DEG,
            2.0 * M,
        );
        assert_eq!(p.center_params(), &params);
    }

    #[test]
    fn new_folds_pole_crossing() {
        let p =
            Position::<TestCenter, TestFrame, Meter>::new(0.0 * DEG, 271.0 * DEG, 0.0 * M).unwrap();
        assert_eq!(p.lat, -89.0 * DEG);
    }

    #[test]
    fn display() {
        let p = Position::<TestCenter, TestFrame, Meter>::new(10.0 * DEG, 20.0 * DEG, 100.0 * M)
            .unwrap();
        let s = p.to_string();
        assert!(s.contains("TestCenter"));
        assert!(s.contains("TestFrame"));

        let s_prec = format!("{:.2}", p);
        let expected_h_prec = format!("{:.2}", p.height);
        assert!(s_prec.contains(&format!("h: {expected_h_prec}")));

        let s_exp = format!("{:.3e}", p);
        let expected_lon_exp = format!("{:.3e}", p.lon);
        assert!(s_exp.contains(&format!("lon: {expected_lon_exp}")));
    }

    #[derive(Debug, Copy, Clone, ReferenceFrame)]
    struct TestEllipsoidFrame;

    impl crate::ellipsoid::HasEllipsoid for TestEllipsoidFrame {
        type Ellipsoid = crate::ellipsoid::Wgs84;
    }

    #[test]
    fn from_cartesian_round_trip_converges() {
        let original = Position::<TestCenter, TestEllipsoidFrame, Meter>::new(
            -17.89 * DEG,
            28.76 * DEG,
            2200.0 * M,
        )
        .unwrap();
        let cart = original.to_cartesian::<Meter>().unwrap();
        let back = Position::<TestCenter, TestEllipsoidFrame, Meter>::from_cartesian(&cart)
            .expect("Bowring iteration should converge for a well-defined point");

        // Sub-microarcsecond agreement on lon/lat (1 µas ≈ 2.78e-10 deg).
        let max_angle_err_deg = 1.0e-10;
        assert!(
            (back.lon.value() - original.lon.value()).abs() < max_angle_err_deg,
            "longitude residual {} exceeds tolerance",
            (back.lon.value() - original.lon.value()).abs()
        );
        assert!(
            (back.lat.value() - original.lat.value()).abs() < max_angle_err_deg,
            "latitude residual {} exceeds tolerance",
            (back.lat.value() - original.lat.value()).abs()
        );
        // Height should round-trip to sub-millimetre.
        assert!(
            (back.height.value() - original.height.value()).abs() < 1.0e-6,
            "height residual {} m exceeds tolerance",
            (back.height.value() - original.height.value()).abs()
        );
    }

    #[test]
    fn geodetic_convergence_error_display_mentions_residual() {
        let err = GeodeticConvergenceError {
            iterations: 5,
            last_residual: 1.5e-10,
        };
        let msg = format!("{err}");
        assert!(msg.contains("5"));
        assert!(msg.contains("1.5e-10"));
    }
}
