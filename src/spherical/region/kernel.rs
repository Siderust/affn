//! Spherical geodesic predicates on unit vectors.
//!
//! Algorithms operate on dimensionless unit directions so poles and antimeridian
//! crossings need no longitude chart. Edge geodesics are minor great-circle arcs.
//! References:
//! - [Bevis & Cambareri (1987)](https://doi.org/10.1007/BF00897611), computing
//!   the area of a spherical polygon via Girard's theorem;
//! - [van Oosterom & Strackee (1983)](https://doi.org/10.1109/TBME.1983.325207),
//!   solid angle of a triangle from three unit vectors;
//! - [O'Rourke, *Computational Geometry in C*](https://doi.org/10.1017/CBO9780511804120),
//!   point-in-polygon via oriented angle sums (adapted to the sphere).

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
fn nearly_equal<S: Real>(a: [S; 3], b: [S; 3], tol: S) -> bool {
    // Chord length ≈ angle for small separations of unit vectors.
    norm(sub(a, b)) <= tol
}

/// Rejects edges whose endpoints are antipodal within tolerance (`a·b ≤ -1 + tol`).
#[inline]
pub(crate) fn is_antipodal_pair<S: Real>(a: [S; 3], b: [S; 3], tol: S) -> bool {
    dot(a, b) <= S::from_f64(-1.0) + tol
}

/// True when the minor arc `(a, b)` is shorter than π by more than `tol`.
#[inline]
pub(crate) fn is_degenerate_edge<S: Real>(a: [S; 3], b: [S; 3], tol: S) -> bool {
    nearly_equal(a, b, tol)
}

/// Left-hand interior angle at `b` on the path `a → b → c`, in `(0, 2π]`.
///
/// Measured from the tangent toward `a` to the tangent toward `c`. A straight
/// geodesic contributes `π`, so Girard's theorem assigns area `2π` to an
/// equatorial ring. The sine term uses the left-hand orientation relative to
/// the outward radial. Mapping through `(0, 2π]` avoids the `atan2(-0, -1) = -π`
/// signed-zero collapse on great-circle rings.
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
/// The magnitude is the area of the left-hand region. The sign is taken from the
/// net geodesic turning so counter-clockwise boundaries (viewed from outside)
/// yield positive values and clockwise boundaries yield negative values. Pure
/// great-circle rings have zero turning; their measure is reported positive and
/// side selection is expressed by [`super::InteriorSelection`] plus point
/// classification. Regions larger than a hemisphere have `|Ω| > 2π`.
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

/// Signed angle sum of ring edges as seen from unit point `q`.
///
/// For a simple closed geodesic ring that does not contain `q` on its boundary,
/// the sum is approximately `+2π` in the positive-winding cell, `-2π` in the
/// negative-winding cell, and near zero elsewhere. Hemispherical great-circle
/// rings fill the sphere with the two non-zero cells only. See
/// [`point_in_left_region`] for the mapping onto the geometric left-hand side.
pub(crate) fn oriented_angle_sum<S: Transcendental>(q: [S; 3], vertices: &[[S; 3]]) -> S {
    let n = vertices.len();
    let mut sum = S::ZERO;
    for i in 0..n {
        let a = vertices[i];
        let b = vertices[(i + 1) % n];
        let qa = cross(q, a);
        let qb = cross(q, b);
        sum += triple(q, a, b).atan2(dot(qa, qb));
    }
    sum
}

/// Whether the boundary's left-hand region coincides with the positive-winding cell.
///
/// Counter-clockwise boundaries (non-negative net turn, or a great-circle ring
/// whose first edge normal lies in the positive cell) use the positive cell as
/// left. Clockwise boundaries use the complement of the negative cell, which
/// covers large left-hand regions for small clockwise loops.
pub(crate) fn left_is_positive_cell<S: Transcendental>(vertices: &[[S; 3]]) -> bool {
    let turn = net_turn(vertices);
    let tol = angular_tolerance::<S>();
    if turn > tol {
        true
    } else if turn < negate(tol) {
        false
    } else {
        let probe = cross(vertices[0], vertices[1]);
        let pn = norm(probe);
        if pn <= tol {
            true
        } else {
            let probe = scale(probe, S::ONE / pn);
            oriented_angle_sum(probe, vertices) > S::from_f64(core::f64::consts::PI)
        }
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

/// Membership of `q` in the open left-hand region of an oriented ring.
pub(crate) fn point_in_left_region<S: Transcendental>(
    q: [S; 3],
    vertices: &[[S; 3]],
    left_is_positive: bool,
) -> bool {
    let sum = oriented_angle_sum(q, vertices);
    let pi = S::from_f64(core::f64::consts::PI);
    if left_is_positive {
        sum > pi
    } else {
        // Left equals the complement of the negative-winding cell.
        sum >= negate(pi)
    }
}

/// Angular distance from unit point `p` to the minor geodesic arc `(a, b)`.
pub(crate) fn distance_to_arc<S: Transcendental>(a: [S; 3], b: [S; 3], p: [S; 3]) -> S {
    if nearly_equal(a, p, angular_tolerance()) || nearly_equal(b, p, angular_tolerance()) {
        return S::ZERO;
    }
    let ab = cross(a, b);
    let ab_norm = norm(ab);
    if ab_norm == S::ZERO {
        return a
            .into_iter()
            .zip(p)
            .map(|(u, v)| (u - v) * (u - v))
            .fold(S::ZERO, |s, x| s + x)
            .sqrt()
            .asin();
    }
    // Foot of the perpendicular on the great circle, choosing the side of the minor arc.
    let n = scale(ab, S::ONE / ab_norm);
    let height = dot(p, n);
    // sin(angular distance to plane) = |p·n| for unit p, n.
    let plane_distance = height.abs().asin();
    let projected = sub(p, scale(n, height));
    let proj_norm = norm(projected);
    if proj_norm == S::ZERO {
        // p is ±n, orthogonal to the edge plane: nearest points are the endpoints.
        return endpoint_distance(a, b, p);
    }
    let foot = scale(projected, S::ONE / proj_norm);
    if on_minor_arc(a, b, foot, angular_tolerance()) {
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

/// Inclusive membership of `p` on the minor arc `(a, b)`.
pub(crate) fn on_minor_arc<S: Real>(a: [S; 3], b: [S; 3], p: [S; 3], tol: S) -> bool {
    if nearly_equal(a, p, tol) || nearly_equal(b, p, tol) {
        return true;
    }
    let ab = cross(a, b);
    let ab_norm = norm(ab);
    if ab_norm <= tol {
        return nearly_equal(a, p, tol);
    }
    // Distance to the supporting great circle.
    if dot(p, ab).abs() > tol * ab_norm {
        return false;
    }
    // Within the wedge of the minor arc: (a×p)·(a×b) ≥ 0 and (b×p)·(b×a) ≥ 0.
    let ap_ab = dot(cross(a, p), ab);
    let bp_ba = dot(cross(b, p), cross(b, a));
    ap_ab >= negate(tol) * ab_norm && bp_ba >= negate(tol) * ab_norm
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArcRelation {
    Disjoint,
    /// Share an endpoint that is an expected ring adjacency.
    TouchAtEndpoint,
    /// Proper crossing or positive-length overlap.
    Improper,
}

/// Classifies the relation between minor arcs `(a,b)` and `(c,d)`.
pub(crate) fn arc_relation<S: Real>(
    a: [S; 3],
    b: [S; 3],
    c: [S; 3],
    d: [S; 3],
    tol: S,
    allow_endpoint: bool,
) -> ArcRelation {
    let endpoint_touch = (nearly_equal(a, c, tol) || nearly_equal(a, d, tol))
        || (nearly_equal(b, c, tol) || nearly_equal(b, d, tol));
    if endpoint_touch && allow_endpoint {
        // Adjacent ring edges may share exactly one vertex; reject overlap along a segment.
        if arcs_overlap_segment(a, b, c, d, tol) {
            return ArcRelation::Improper;
        }
        return ArcRelation::TouchAtEndpoint;
    }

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
        // Coplanar great circles: improper if the minor arcs overlap in a segment.
        if arcs_overlap_segment(a, b, c, d, tol) {
            ArcRelation::Improper
        } else if endpoint_touch {
            ArcRelation::TouchAtEndpoint
        } else {
            ArcRelation::Disjoint
        }
    } else {
        let p = scale(axis, S::ONE / axis_n);
        let q = scale(p, negate(S::ONE));
        let hit = (on_minor_arc(a, b, p, tol) && on_minor_arc(c, d, p, tol))
            || (on_minor_arc(a, b, q, tol) && on_minor_arc(c, d, q, tol));
        if hit {
            if endpoint_touch && allow_endpoint {
                ArcRelation::TouchAtEndpoint
            } else {
                ArcRelation::Improper
            }
        } else {
            ArcRelation::Disjoint
        }
    }
}

fn arcs_overlap_segment<S: Real>(a: [S; 3], b: [S; 3], c: [S; 3], d: [S; 3], tol: S) -> bool {
    // A positive-length overlap requires an interior sample of one arc on the other.
    let samples = [c, d, a, b];
    let mut interior_hits = 0u8;
    for &p in &samples {
        let on_ab = on_minor_arc(a, b, p, tol);
        let on_cd = on_minor_arc(c, d, p, tol);
        if on_ab && on_cd {
            let at_allowed_end = nearly_equal(p, a, tol)
                || nearly_equal(p, b, tol)
                || nearly_equal(p, c, tol)
                || nearly_equal(p, d, tol);
            if !at_allowed_end {
                return true;
            }
            interior_hits = interior_hits.saturating_add(1);
        }
    }
    // Both endpoints of a shorter arc lie on the other ⇒ segment overlap.
    let c_on = on_minor_arc(a, b, c, tol);
    let d_on = on_minor_arc(a, b, d, tol);
    if c_on && d_on && !nearly_equal(c, d, tol) {
        return true;
    }
    let a_on = on_minor_arc(c, d, a, tol);
    let b_on = on_minor_arc(c, d, b, tol);
    if a_on && b_on && !nearly_equal(a, b, tol) {
        return true;
    }
    let _ = interior_hits;
    false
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
pub(crate) fn left_interiors_overlap<S: Transcendental>(a: &[[S; 3]], b: &[[S; 3]]) -> bool {
    let tol = angular_tolerance::<S>();
    let a_pos = left_is_positive_cell(a);
    let b_pos = left_is_positive_cell(b);
    for &p in a {
        if distance_to_ring(p, b) <= tol {
            continue;
        }
        if point_in_left_region(p, b, b_pos) {
            return true;
        }
    }
    for &p in b {
        if distance_to_ring(p, a) <= tol {
            continue;
        }
        if point_in_left_region(p, a, a_pos) {
            return true;
        }
    }
    let n = a.len();
    let m = b.len();
    for i in 0..n {
        for j in 0..m {
            if arc_relation(a[i], a[(i + 1) % n], b[j], b[(j + 1) % m], tol, true)
                == ArcRelation::Improper
            {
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
        let north = oriented_angle_sum(v(0.0, 0.0, 1.0), &ring);
        let south = oriented_angle_sum(v(0.0, 0.0, -1.0), &ring);
        assert!(north > 0.0);
        assert!(south < 0.0);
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
}
