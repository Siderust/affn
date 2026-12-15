//! Spherical geodesic predicates on unit vectors.
//!
//! Algorithms operate on dimensionless unit directions so poles and antimeridian
//! crossings need no longitude chart. Edge geodesics are minor great-circle arcs.
//!
//! # Point classification
//!
//! Oriented angle sums around a query point do **not** identify the selected
//! region when that region also contains the query's antipode: both cells of a
//! simple closed curve then yield a near-zero turning sum. Membership is instead
//! decided by geodesic crossing parity from a cached left-hand interior witness
//! (classical ray casting on the sphere; see O'Rourke, *Computational Geometry
//! in C*, and the spherical adaptation used in GeographicLib's polygon tools).
//!
//! # References
//!
//! - [Bevis & Cambareri (1987)](https://doi.org/10.1007/BF00897611), computing
//!   the area of a spherical polygon via Girard's theorem;
//! - [van Oosterom & Strackee (1983)](https://doi.org/10.1109/TBME.1983.325207),
//!   solid angle of a triangle from three unit vectors;
//! - [O'Rourke, *Computational Geometry in C*](https://doi.org/10.1017/CBO9780511804120),
//!   point-in-polygon by crossing parity.

use qtty::{Real, Transcendental};

use crate::components::{cross, dot};
use crate::numerical::{epsilon, negate};

/// Machine-epsilon multiple used for angular membership and antipodal tests.
///
/// Sixteen ulps cover a cross product, an `atan2`, and a few subsequent
/// comparisons on unit vectors. It is an angular allowance in radians, not a
/// length tolerance, and is independent of the sphere radius.
#[inline]
pub(crate) fn angular_tolerance<S: Real>() -> S {
    S::from_f64(16.0) * epsilon::<S>()
}

#[inline]
fn triple<S: Real>(a: [S; 3], b: [S; 3], c: [S; 3]) -> S {
    dot(a, cross(b, c))
}

#[inline]
fn norm<S: Real>(v: [S; 3]) -> S {
    crate::components::norm(v)
}

#[inline]
fn scale<S: Real>(v: [S; 3], factor: S) -> [S; 3] {
    crate::components::scale(v, factor)
}

#[inline]
fn sub<S: Real>(a: [S; 3], b: [S; 3]) -> [S; 3] {
    crate::components::sub(a, b)
}

#[inline]
fn add<S: Real>(a: [S; 3], b: [S; 3]) -> [S; 3] {
    crate::components::add(a, b)
}

#[inline]
fn nearly_equal<S: Real>(a: [S; 3], b: [S; 3], tol: S) -> bool {
    // Chord length ≈ angle for small separations of unit vectors.
    norm(sub(a, b)) <= tol
}

/// Rejects edges whose endpoints are antipodal within tolerance (`a·b ≤ -1 + tol`).
#[inline]
pub(crate) fn is_antipodal_pair<S: Real>(a: [S; 3], b: [S; 3], tol: S) -> bool {
    // Compare the supplement of the angle: |π − θ| ≲ tol ⇔ a·b ≤ −cos(tol) ≈ −1 + tol²/2.
    // Using `−1 + tol` matches the documented angular allowance for small `tol`.
    dot(a, b) <= S::from_f64(-1.0) + tol
}

/// True when the minor arc `(a, b)` is shorter than π by more than `tol`.
#[inline]
pub(crate) fn is_degenerate_edge<S: Real>(a: [S; 3], b: [S; 3], tol: S) -> bool {
    nearly_equal(a, b, tol)
}

fn try_normalize<S: Real>(v: [S; 3]) -> Option<[S; 3]> {
    let n = norm(v);
    if n == S::ZERO {
        None
    } else {
        Some(scale(v, S::ONE / n))
    }
}

/// Left-hand interior angle at `b` on the path `a → b → c`, in `(0, 2π]`.
fn left_interior_angle<S: Transcendental>(a: [S; 3], b: [S; 3], c: [S; 3]) -> S {
    let ua = sub(a, scale(b, dot(a, b)));
    let uc = sub(c, scale(b, dot(c, b)));
    let mut angle = negate(triple(b, ua, uc)).atan2(dot(ua, uc));
    if angle <= S::ZERO {
        angle += S::from_f64(2.0 * core::f64::consts::PI);
    }
    angle
}

/// Signed solid angle (steradians) of the left-hand region of an oriented ring.
///
/// Uses Girard's theorem: `Ω = Σ α_i − (n − 2)π` with left-hand interior angles.
/// The magnitude is the area of the left-hand region. The sign follows net
/// geodesic turning so counter-clockwise boundaries yield positive values.
/// Pure great-circle rings have zero turning and report a positive measure;
/// side selection uses the interior witness, not the solid-angle sign.
pub(crate) fn signed_solid_angle<S: Transcendental>(vertices: &[[S; 3]]) -> S {
    let n = vertices.len();
    debug_assert!(n >= 3);
    let pi = S::from_f64(core::f64::consts::PI);
    let mut angle_sum = S::ZERO;
    for i in 0..n {
        let prev = vertices[(i + n - 1) % n];
        let curr = vertices[i];
        let next = vertices[(i + 1) % n];
        angle_sum += left_interior_angle(prev, curr, next);
    }
    let magnitude = (angle_sum - S::from_f64((n as f64) - 2.0) * pi).abs();
    let turn_sum = net_turn(vertices);
    if turn_sum < negate(angular_tolerance::<S>()) {
        negate(magnitude)
    } else {
        magnitude
    }
}

fn net_turn<S: Transcendental>(vertices: &[[S; 3]]) -> S {
    let n = vertices.len();
    let pi = S::from_f64(core::f64::consts::PI);
    let two_pi = S::from_f64(2.0 * core::f64::consts::PI);
    let mut turn_sum = S::ZERO;
    for i in 0..n {
        let prev = vertices[(i + n - 1) % n];
        let curr = vertices[i];
        let next = vertices[(i + 1) % n];
        let interior = left_interior_angle(prev, curr, next);
        let mut turn = pi - interior;
        if turn > pi {
            turn -= two_pi;
        } else if turn <= negate(pi) {
            turn += two_pi;
        }
        turn_sum += turn;
    }
    turn_sum
}

/// A point in the open left-hand region of a validated simple ring.
///
/// Constructed by stepping from the midpoint of the first usable edge along the
/// left-pointing plane normal `normalize(a × b)`. Multiple step sizes are tried
/// so thin belts still receive a witness off the boundary band.
pub(crate) fn left_interior_witness<S: Transcendental>(vertices: &[[S; 3]]) -> Option<[S; 3]> {
    side_interior_witness(vertices, true)
}

/// A point in the open right-hand region (complement of the left-hand side).
pub(crate) fn right_interior_witness<S: Transcendental>(vertices: &[[S; 3]]) -> Option<[S; 3]> {
    side_interior_witness(vertices, false)
}

fn side_interior_witness<S: Transcendental>(vertices: &[[S; 3]], left: bool) -> Option<[S; 3]> {
    let tol = angular_tolerance::<S>();
    let n = vertices.len();
    let scales = [
        S::from_f64(1.0e-3),
        S::from_f64(1.0e-2),
        S::from_f64(1.0e-4),
        S::from_f64(5.0e-2),
        S::from_f64(1.0e-5),
        S::from_f64(1.0e-1),
    ];
    for i in 0..n {
        let a = vertices[i];
        let b = vertices[(i + 1) % n];
        let normal = match try_normalize(cross(a, b)) {
            Some(normal) => normal,
            None => continue,
        };
        let step = if left {
            normal
        } else {
            scale(normal, negate(S::ONE))
        };
        let mid = match try_normalize(add(a, b)) {
            Some(mid) => mid,
            None => continue,
        };
        for &scale_factor in &scales {
            let candidate = match try_normalize(add(mid, scale(step, scale_factor))) {
                Some(candidate) => candidate,
                None => continue,
            };
            if distance_to_ring(candidate, vertices) > tol {
                return Some(candidate);
            }
        }
    }
    None
}

/// Membership of `q` in the open left-hand region via crossing parity from `witness`.
///
/// Counts proper intersections of a geodesic chain from `witness` to `q` with the
/// ring edges. Even parity ⇒ same region as the witness (left); odd ⇒ right.
/// Antipodal `witness`/`q` pairs are routed through an auxiliary helper point.
pub(crate) fn point_in_left_region<S: Transcendental>(
    q: [S; 3],
    vertices: &[[S; 3]],
    witness: [S; 3],
) -> bool {
    let tol = angular_tolerance::<S>();
    if nearly_equal(q, witness, tol) {
        return true;
    }
    let crossings = if is_antipodal_pair(witness, q, tol) {
        let helper = antipodal_route_helper(witness, q, vertices, tol);
        geodesic_edge_crossings(witness, helper, vertices, tol)
            + geodesic_edge_crossings(helper, q, vertices, tol)
    } else {
        geodesic_edge_crossings(witness, q, vertices, tol)
    };
    crossings % 2 == 0
}

fn antipodal_route_helper<S: Real>(
    from: [S; 3],
    to: [S; 3],
    vertices: &[[S; 3]],
    tol: S,
) -> [S; 3] {
    // Prefer a coordinate axis far from both endpoints, else a ring vertex offset.
    for axis in [
        [S::ONE, S::ZERO, S::ZERO],
        [S::ZERO, S::ONE, S::ZERO],
        [S::ZERO, S::ZERO, S::ONE],
    ] {
        if !nearly_equal(axis, from, tol)
            && !nearly_equal(axis, to, tol)
            && !nearly_equal(scale(axis, negate(S::ONE)), from, tol)
            && !nearly_equal(scale(axis, negate(S::ONE)), to, tol)
        {
            return axis;
        }
    }
    vertices.first().copied().unwrap_or(from)
}

fn geodesic_edge_crossings<S: Real>(
    from: [S; 3],
    to: [S; 3],
    vertices: &[[S; 3]],
    tol: S,
) -> usize {
    let n = vertices.len();
    let mut count = 0usize;
    for i in 0..n {
        let a = vertices[i];
        let b = vertices[(i + 1) % n];
        if arcs_properly_cross(from, to, a, b, tol) {
            count += 1;
        }
    }
    count
}

/// True when open minor arcs `(a,b)` and `(c,d)` cross at an interior point.
fn arcs_properly_cross<S: Real>(a: [S; 3], b: [S; 3], c: [S; 3], d: [S; 3], tol: S) -> bool {
    matches!(
        classify_arc_relation(a, b, c, d, tol),
        ArcRelation::ProperCrossing
    )
}

/// Angular distance from unit point `p` to the minor geodesic arc `(a, b)`.
pub(crate) fn distance_to_arc<S: Transcendental>(a: [S; 3], b: [S; 3], p: [S; 3]) -> S {
    let tol = angular_tolerance::<S>();
    if nearly_equal(a, p, tol) || nearly_equal(b, p, tol) {
        return S::ZERO;
    }
    let ab = cross(a, b);
    let ab_norm = norm(ab);
    if ab_norm == S::ZERO {
        return endpoint_distance(a, b, p);
    }
    let n = scale(ab, S::ONE / ab_norm);
    let height = dot(p, n);
    let plane_distance = height.abs().asin();
    let projected = sub(p, scale(n, height));
    let proj_norm = norm(projected);
    if proj_norm == S::ZERO {
        return endpoint_distance(a, b, p);
    }
    let foot = scale(projected, S::ONE / proj_norm);
    if on_minor_arc(a, b, foot, tol) {
        plane_distance
    } else {
        endpoint_distance(a, b, p)
    }
}

fn endpoint_distance<S: Transcendental>(a: [S; 3], b: [S; 3], p: [S; 3]) -> S {
    let da = norm(cross(a, p)).atan2(dot(a, p));
    let db = norm(cross(b, p)).atan2(dot(b, p));
    da.min(db)
}

/// Inclusive membership of `p` on the closed minor arc `(a, b)`.
pub(crate) fn on_minor_arc<S: Real>(a: [S; 3], b: [S; 3], p: [S; 3], tol: S) -> bool {
    if nearly_equal(a, p, tol) || nearly_equal(b, p, tol) {
        return true;
    }
    let ab = cross(a, b);
    let ab_norm = norm(ab);
    if ab_norm <= tol {
        return nearly_equal(a, p, tol);
    }
    if dot(p, ab).abs() > tol * ab_norm {
        return false;
    }
    let ap_ab = dot(cross(a, p), ab);
    let bp_ba = dot(cross(b, p), cross(b, a));
    ap_ab >= negate(tol) * ab_norm && bp_ba >= negate(tol) * ab_norm
}

/// Strict relative-interior membership on the open minor arc `(a, b)`.
fn in_open_minor_arc<S: Real>(a: [S; 3], b: [S; 3], p: [S; 3], tol: S) -> bool {
    on_minor_arc(a, b, p, tol) && !nearly_equal(a, p, tol) && !nearly_equal(b, p, tol)
}

/// Topology relation between two minor geodesic arcs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArcRelation {
    /// No shared points within tolerance.
    Disjoint,
    /// Exactly one shared endpoint; no positive-length overlap.
    SharedEndpoint,
    /// An endpoint of one arc lies in the relative interior of the other.
    EndpointOnEdge,
    /// Transverse intersection of open arcs.
    ProperCrossing,
    /// Positive-length shared set (partial, contained, coincident, or reversed).
    Overlap,
}

impl ArcRelation {
    /// Relations that invalidate simple-ring / hole / multipolygon topology.
    #[inline]
    pub(crate) fn is_improper(self) -> bool {
        matches!(self, Self::ProperCrossing | Self::Overlap)
    }
}

/// Classifies the relation between minor arcs `(a,b)` and `(c,d)`.
pub(crate) fn classify_arc_relation<S: Real>(
    a: [S; 3],
    b: [S; 3],
    c: [S; 3],
    d: [S; 3],
    tol: S,
) -> ArcRelation {
    let n1 = cross(a, b);
    let n2 = cross(c, d);
    let n1n = norm(n1);
    let n2n = norm(n2);
    if n1n <= tol || n2n <= tol {
        return ArcRelation::Disjoint;
    }

    let axis = cross(n1, n2);
    let axis_n = norm(axis);
    if axis_n <= tol * n1n * n2n {
        return coplanar_arc_relation(a, b, c, d, tol);
    }

    let p = scale(axis, S::ONE / axis_n);
    let q = scale(p, negate(S::ONE));
    let hit_p = in_open_minor_arc(a, b, p, tol) && in_open_minor_arc(c, d, p, tol);
    let hit_q = in_open_minor_arc(a, b, q, tol) && in_open_minor_arc(c, d, q, tol);
    if hit_p || hit_q {
        return ArcRelation::ProperCrossing;
    }

    // Intersection at an endpoint only.
    endpoint_contact_relation(a, b, c, d, tol)
}

fn endpoint_contact_relation<S: Real>(
    a: [S; 3],
    b: [S; 3],
    c: [S; 3],
    d: [S; 3],
    tol: S,
) -> ArcRelation {
    let shared_endpoint = (nearly_equal(a, c, tol) || nearly_equal(a, d, tol))
        || (nearly_equal(b, c, tol) || nearly_equal(b, d, tol));
    if shared_endpoint {
        return ArcRelation::SharedEndpoint;
    }
    let endpoint_on_edge = in_open_minor_arc(a, b, c, tol)
        || in_open_minor_arc(a, b, d, tol)
        || in_open_minor_arc(c, d, a, tol)
        || in_open_minor_arc(c, d, b, tol);
    if endpoint_on_edge {
        ArcRelation::EndpointOnEdge
    } else {
        ArcRelation::Disjoint
    }
}

fn coplanar_arc_relation<S: Real>(
    a: [S; 3],
    b: [S; 3],
    c: [S; 3],
    d: [S; 3],
    tol: S,
) -> ArcRelation {
    // Midpoints detect partial overlaps that endpoint sampling alone misses
    // (e.g. equatorial 0°→90° with 45°→135°).
    if let Some(mid_ab) = try_normalize(add(a, b)) {
        if in_open_minor_arc(c, d, mid_ab, tol) {
            return ArcRelation::Overlap;
        }
    }
    if let Some(mid_cd) = try_normalize(add(c, d)) {
        if in_open_minor_arc(a, b, mid_cd, tol) {
            return ArcRelation::Overlap;
        }
    }

    let c_on = on_minor_arc(a, b, c, tol);
    let d_on = on_minor_arc(a, b, d, tol);
    let a_on = on_minor_arc(c, d, a, tol);
    let b_on = on_minor_arc(c, d, b, tol);

    // Contained or coincident (including reversed).
    if c_on && d_on && !nearly_equal(c, d, tol) {
        return ArcRelation::Overlap;
    }
    if a_on && b_on && !nearly_equal(a, b, tol) {
        return ArcRelation::Overlap;
    }

    // One endpoint of each arc in the relative interior of the other ⇒ partial overlap.
    let c_int = in_open_minor_arc(a, b, c, tol);
    let d_int = in_open_minor_arc(a, b, d, tol);
    let a_int = in_open_minor_arc(c, d, a, tol);
    let b_int = in_open_minor_arc(c, d, b, tol);
    if (c_int || d_int) && (a_int || b_int) {
        return ArcRelation::Overlap;
    }

    endpoint_contact_relation(a, b, c, d, tol)
}

/// Classifies arcs, treating expected shared endpoints as non-improper when requested.
pub(crate) fn arc_relation<S: Real>(
    a: [S; 3],
    b: [S; 3],
    c: [S; 3],
    d: [S; 3],
    tol: S,
    allow_endpoint_contact: bool,
) -> ArcRelation {
    let relation = classify_arc_relation(a, b, c, d, tol);
    if allow_endpoint_contact {
        match relation {
            ArcRelation::SharedEndpoint | ArcRelation::EndpointOnEdge => relation,
            other => other,
        }
    } else {
        relation
    }
}

/// Minimum angular distance from `p` to any edge of the ring.
pub(crate) fn distance_to_ring<S: Transcendental>(p: [S; 3], vertices: &[[S; 3]]) -> S {
    let n = vertices.len();
    let mut best = S::from_f64(core::f64::consts::PI);
    for i in 0..n {
        let d = distance_to_arc(vertices[i], vertices[(i + 1) % n], p);
        if d < best {
            best = d;
        }
    }
    best
}

/// True when the open left-hand interiors of two rings intersect.
pub(crate) fn left_interiors_overlap<S: Transcendental>(
    a: &[[S; 3]],
    a_witness: [S; 3],
    b: &[[S; 3]],
    b_witness: [S; 3],
) -> bool {
    let tol = angular_tolerance::<S>();
    // Witness of one strictly inside the other ⇒ overlap.
    if distance_to_ring(a_witness, b) > tol && point_in_left_region(a_witness, b, b_witness) {
        return true;
    }
    if distance_to_ring(b_witness, a) > tol && point_in_left_region(b_witness, a, a_witness) {
        return true;
    }
    // Vertices of one in the open left interior of the other.
    for &p in a {
        if distance_to_ring(p, b) <= tol {
            continue;
        }
        if point_in_left_region(p, b, b_witness) {
            return true;
        }
    }
    for &p in b {
        if distance_to_ring(p, a) <= tol {
            continue;
        }
        if point_in_left_region(p, a, a_witness) {
            return true;
        }
    }
    let n = a.len();
    let m = b.len();
    for i in 0..n {
        for j in 0..m {
            // Transverse crossings force overlapping open interiors. Positive-length
            // boundary coincidence alone is permitted boundary contact.
            if matches!(
                classify_arc_relation(a[i], a[(i + 1) % n], b[j], b[(j + 1) % m], tol),
                ArcRelation::ProperCrossing
            ) {
                return true;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(x: f64, y: f64, z: f64) -> [f64; 3] {
        let n = (x * x + y * y + z * z).sqrt();
        [x / n, y / n, z / n]
    }

    fn ll(lon_deg: f64, lat_deg: f64) -> [f64; 3] {
        let lon = lon_deg.to_radians();
        let lat = lat_deg.to_radians();
        [lat.cos() * lon.cos(), lat.cos() * lon.sin(), lat.sin()]
    }

    #[test]
    fn equator_square_has_hemisphere_area() {
        let ring = [
            v(1.0, 0.0, 0.0),
            v(0.0, 1.0, 0.0),
            v(-1.0, 0.0, 0.0),
            v(0.0, -1.0, 0.0),
        ];
        let area = signed_solid_angle(&ring);
        assert!((area - core::f64::consts::TAU).abs() < 1e-12);
        let witness = left_interior_witness(&ring).unwrap();
        assert!(point_in_left_region(v(0.0, 0.0, 1.0), &ring, witness));
        assert!(!point_in_left_region(v(0.0, 0.0, -1.0), &ring, witness));
    }

    #[test]
    fn minor_arc_membership_rejects_major_arc_point() {
        let a = v(1.0, 0.0, 0.0);
        let b = v(0.0, 1.0, 0.0);
        let on = v(1.0, 1.0, 0.0);
        let off = v(-1.0, -1.0, 0.0);
        assert!(on_minor_arc(a, b, on, 1e-12));
        assert!(!on_minor_arc(a, b, off, 1e-12));
    }

    #[test]
    fn antipodal_belt_contains_both_equatorial_antipodes() {
        let ring = [
            ll(-30.0, -10.0),
            ll(90.0, -10.0),
            ll(210.0, -10.0),
            ll(210.0, 10.0),
            ll(90.0, 10.0),
            ll(-30.0, 10.0),
        ];
        let witness = left_interior_witness(&ring).unwrap();
        assert!(point_in_left_region(ll(0.0, 0.0), &ring, witness));
        assert!(point_in_left_region(ll(180.0, 0.0), &ring, witness));
        assert!(!point_in_left_region(ll(0.0, 90.0), &ring, witness));
    }

    #[test]
    fn equatorial_partial_overlap_is_detected() {
        let a = ll(0.0, 0.0);
        let b = ll(90.0, 0.0);
        let c = ll(45.0, 0.0);
        let d = ll(135.0, 0.0);
        assert_eq!(
            classify_arc_relation(a, b, c, d, 1e-12),
            ArcRelation::Overlap
        );
    }

    #[test]
    fn coincident_and_reversed_arcs_overlap() {
        let a = ll(0.0, 0.0);
        let b = ll(90.0, 0.0);
        assert_eq!(
            classify_arc_relation(a, b, a, b, 1e-12),
            ArcRelation::Overlap
        );
        assert_eq!(
            classify_arc_relation(a, b, b, a, 1e-12),
            ArcRelation::Overlap
        );
    }

    #[test]
    fn arc_relation_taxonomy() {
        let a = ll(0.0, 0.0);
        let b = ll(90.0, 0.0);
        let c = ll(45.0, 0.0);
        let d = ll(135.0, 0.0);
        let e = ll(180.0, 0.0);
        let f = ll(180.0, 10.0);
        // Disjoint
        assert_eq!(
            classify_arc_relation(a, b, e, f, 1e-12),
            ArcRelation::Disjoint
        );
        // Shared endpoint
        assert_eq!(
            classify_arc_relation(a, b, b, d, 1e-12),
            ArcRelation::SharedEndpoint
        );
        // Endpoint on edge
        assert_eq!(
            classify_arc_relation(a, b, c, f, 1e-12),
            ArcRelation::EndpointOnEdge
        );
        // Partial overlap
        assert_eq!(
            classify_arc_relation(a, b, c, d, 1e-12),
            ArcRelation::Overlap
        );
        // Contained
        assert_eq!(
            classify_arc_relation(a, d, b, c, 1e-12),
            ArcRelation::Overlap
        );
        // Proper crossing: equator vs meridian through mid-arc
        let n = ll(45.0, -30.0);
        let s = ll(45.0, 30.0);
        assert_eq!(
            classify_arc_relation(a, b, n, s, 1e-12),
            ArcRelation::ProperCrossing
        );
    }
}
