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

use alloc::vec::Vec;
use core::ops::ControlFlow;

use super::error::GeodesicRegionError;
use crate::NumericalError;
use qtty::{Real, Transcendental};

use crate::components::{cross, dot};
use crate::numerical::{epsilon, negate};

/// Machine-epsilon multiple used for angular membership and antipodal tests.
///
/// Sixteen ulps cover the arc-normal calculation and subsequent
/// comparisons on unit vectors. It is an angular allowance in radians, not a
/// length tolerance, and is independent of the sphere radius.
#[inline]
pub(crate) fn angular_tolerance<S: Real>() -> S {
    S::from_f64(16.0) * epsilon::<S>()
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

/// Unnormalized left-hand plane normal of the directed minor arc.
#[inline]
fn arc_normal<S: Real>(a: [S; 3], b: [S; 3]) -> [S; 3] {
    // (a - b) × (a + b) = 2(a × b). For nearby or nearly antipodal unit
    // directions, one factor is small, so the products being subtracted
    // shrink with the expected cross product.
    scale(cross(sub(a, b), add(a, b)), S::from_f64(0.5))
}

#[inline]
fn nearly_equal<S: Real>(a: [S; 3], b: [S; 3], tol: S) -> bool {
    // Chord length ≈ angle for small separations of unit vectors.
    norm(sub(a, b)) <= tol
}

/// Antipodal chord length approximates the angular supplement at scalar precision.
#[inline]
pub(crate) fn is_antipodal_pair<S: Real>(a: [S; 3], b: [S; 3], tol: S) -> bool {
    norm(add(a, b)) <= tol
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
    // Crossing each tangent with b rotates both by the same quarter turn
    // in the tangent plane, preserving their oriented angle.
    let na = arc_normal(a, b);
    let nc = arc_normal(c, b);
    let mut angle = negate(dot(b, cross(na, nc))).atan2(dot(na, nc));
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
/// Constructed by stepping from an edge midpoint along the left-pointing plane
/// normal, with the offset bounded by clearance to the remaining edges.
pub(crate) fn left_interior_witness<S: Transcendental>(vertices: &[[S; 3]]) -> Option<[S; 3]> {
    let tol = angular_tolerance::<S>();
    let n = vertices.len();
    for i in 0..n {
        let a = vertices[i];
        let b = vertices[(i + 1) % n];
        let normal = try_normalize(arc_normal(a, b))?;
        let mid = try_normalize(add(a, b))?;
        // Stay inside the open ball around the midpoint that meets no other edge.
        let mut clearance = endpoint_distance(a, b, mid);
        for j in 0..n {
            if j != i {
                clearance = clearance.min(distance_to_arc(vertices[j], vertices[(j + 1) % n], mid));
            }
        }
        let angle = (clearance * S::from_f64(0.5)).min(S::from_f64(0.1));
        let candidate = try_normalize(add(scale(mid, angle.cos()), scale(normal, angle.sin())))?;
        if angle > tol && distance_to_ring(candidate, vertices) > tol {
            return Some(candidate);
        }
    }
    None
}

fn unresolved() -> GeodesicRegionError {
    NumericalError::OutOfRange.into()
}

pub(crate) fn point_in_left_region<S: Transcendental>(
    q: [S; 3],
    vertices: &[[S; 3]],
    witness: [S; 3],
) -> Result<bool, GeodesicRegionError> {
    let tol = angular_tolerance::<S>();
    if nearly_equal(q, witness, tol) {
        return Ok(true);
    }
    let count = if is_antipodal_pair(witness, q, tol) {
        let helper = antipodal_route_helper(witness, q, vertices, tol).ok_or_else(unresolved)?;
        geodesic_edge_crossings(witness, helper, vertices, tol)?
            + geodesic_edge_crossings(helper, q, vertices, tol)?
    } else {
        geodesic_edge_crossings(witness, q, vertices, tol)?
    };
    Ok(count % 2 == 0)
}

fn antipodal_route_helper<S: Transcendental>(
    from: [S; 3],
    to: [S; 3],
    vertices: &[[S; 3]],
    tol: S,
) -> Option<[S; 3]> {
    for axis in [
        [S::ONE, S::ZERO, S::ZERO],
        [S::ZERO, S::ONE, S::ZERO],
        [S::ZERO, S::ZERO, S::ONE],
    ] {
        for sign in [S::ONE, negate(S::ONE)] {
            let axis = scale(axis, sign);
            for p in [
                Some(axis),
                try_normalize(add(axis, from)),
                try_normalize(add(axis, to)),
            ]
            .into_iter()
            .flatten()
            {
                if !nearly_equal(p, from, tol)
                    && !nearly_equal(p, to, tol)
                    && !is_antipodal_pair(p, from, tol)
                    && !is_antipodal_pair(p, to, tol)
                    && distance_to_ring(p, vertices) > tol
                {
                    return Some(p);
                }
            }
        }
    }
    None
}

fn geodesic_edge_crossings<S: Real>(
    from: [S; 3],
    to: [S; 3],
    vertices: &[[S; 3]],
    tol: S,
) -> Result<usize, GeodesicRegionError> {
    let normal = try_normalize(arc_normal(from, to)).ok_or_else(unresolved)?;
    // Assign points on the path plane to the positive half-space. Crossings
    // through vertices count once; tangencies count twice or zero.
    let height = |p| {
        let h = dot(normal, p);
        if h.abs() <= tol {
            S::ZERO
        } else {
            h
        }
    };
    let mut count = 0;
    for i in 0..vertices.len() {
        let a = vertices[i];
        let b = vertices[(i + 1) % vertices.len()];
        let ha = height(a);
        let hb = height(b);
        if (ha < S::ZERO) != (hb < S::ZERO) {
            let hit = if ha == S::ZERO {
                a
            } else if hb == S::ZERO {
                b
            } else {
                // Intersect the two planes. The equivalent weighted endpoint
                // sum loses precision when a and b are nearly antipodal.
                // normal × (a × b) = hb·a - ha·b, which points into the
                // minor arc when ha < 0.
                let edge_normal = try_normalize(arc_normal(a, b)).ok_or_else(unresolved)?;
                let axis = arc_normal(normal, edge_normal);
                let hit = try_normalize(axis).ok_or_else(unresolved)?;
                if ha < S::ZERO {
                    hit
                } else {
                    scale(hit, negate(S::ONE))
                }
            };
            if on_minor_arc(from, to, hit, tol) {
                count += 1;
            }
        }
    }
    Ok(count)
}

/// Angular distance from unit point `p` to the minor geodesic arc `(a, b)`.
pub(crate) fn distance_to_arc<S: Transcendental>(a: [S; 3], b: [S; 3], p: [S; 3]) -> S {
    match try_normalize(arc_normal(a, b)) {
        Some(normal) => BoundaryArc { a, b, normal }.distance(p),
        None => endpoint_distance(a, b, p),
    }
}

/// A boundary subarc retains its parent plane when it is split by a contact.
#[derive(Clone, Copy, Debug)]
pub(super) struct BoundaryArc<S> {
    a: [S; 3],
    b: [S; 3],
    normal: [S; 3],
}

impl<S: Transcendental> BoundaryArc<S> {
    fn try_new(a: [S; 3], b: [S; 3]) -> Result<Self, GeodesicRegionError> {
        let normal = try_normalize(arc_normal(a, b)).ok_or_else(unresolved)?;
        Ok(Self { a, b, normal })
    }

    pub(super) fn distance(self, p: [S; 3]) -> S {
        let Self { a, b, normal } = self;
        // The orthogonal projection picks the nearest point of the supporting
        // circle. If it lies outside the arc, an endpoint is the closest point.
        // atan2 retains precision near both zero and π/2.
        let tangent = cross(p, normal);
        let horizontal = norm(tangent);
        if horizontal != S::ZERO {
            let foot = cross(normal, tangent.map(|value| value / horizontal));
            if dot(arc_normal(a, foot), normal) >= S::ZERO
                && dot(arc_normal(foot, b), normal) >= S::ZERO
            {
                return dot(p, normal).abs().atan2(horizontal);
            }
        }
        endpoint_distance(a, b, p)
    }
}

fn endpoint_distance<S: Transcendental>(a: [S; 3], b: [S; 3], p: [S; 3]) -> S {
    let da = norm(arc_normal(a, p)).atan2(dot(a, p));
    let db = norm(arc_normal(b, p)).atan2(dot(b, p));
    da.min(db)
}

/// Inclusive membership of `p` on the closed minor arc `(a, b)`.
pub(crate) fn on_minor_arc<S: Real>(a: [S; 3], b: [S; 3], p: [S; 3], tol: S) -> bool {
    if nearly_equal(a, p, tol) || nearly_equal(b, p, tol) {
        return true;
    }
    let ab = arc_normal(a, b);
    let ab_norm = norm(ab);
    if ab_norm <= tol {
        return nearly_equal(a, p, tol);
    }
    if dot(p, ab).abs() > tol * ab_norm {
        return false;
    }
    let ap_ab = dot(arc_normal(a, p), ab);
    let pb_ab = dot(arc_normal(p, b), ab);
    ap_ab >= negate(tol) * ab_norm && pb_ab >= negate(tol) * ab_norm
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

/// Classifies the relation between minor arcs `(a,b)` and `(c,d)`.
pub(crate) fn classify_arc_relation<S: Real>(
    a: [S; 3],
    b: [S; 3],
    c: [S; 3],
    d: [S; 3],
    tol: S,
) -> ArcRelation {
    let n1 = arc_normal(a, b);
    let n2 = arc_normal(c, d);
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

/// A selected side of a simple ring. A polygon intersects the selected outer
/// side and the unselected sides of its holes.
#[derive(Clone, Copy)]
pub(super) struct RingSide<'a, S> {
    pub vertices: &'a [[S; 3]],
    pub witness: [S; 3],
    pub left: bool,
}
impl<S: Transcendental> RingSide<'_, S> {
    pub(super) fn contains_direction(&self, point: [S; 3]) -> Result<bool, GeodesicRegionError> {
        Ok(point_in_left_region(point, self.vertices, self.witness)? == self.left)
    }

    fn adjacent_membership(
        &self,
        midpoint: [S; 3],
        normal: [S; 3],
        tol: S,
    ) -> Result<[bool; 2], GeodesicRegionError> {
        for i in 0..self.vertices.len() {
            let a = self.vertices[i];
            let b = self.vertices[(i + 1) % self.vertices.len()];
            let edge_normal = try_normalize(arc_normal(a, b)).ok_or_else(unresolved)?;
            if norm(cross(normal, edge_normal)) <= tol && on_minor_arc(a, b, midpoint, tol) {
                let left = (dot(normal, edge_normal) > S::ZERO) == self.left;
                return Ok([left, !left]);
            }
        }
        if distance_to_ring(midpoint, self.vertices) <= tol {
            return Err(unresolved());
        }
        let inside = self.contains_direction(midpoint)?;
        Ok([inside, inside])
    }
}

fn edges<S: Copy>(vertices: &[[S; 3]]) -> impl Iterator<Item = ([S; 3], [S; 3])> + Clone + '_ {
    let iter = vertices.iter().copied();
    iter.clone().zip(iter.cycle().skip(1))
}

pub(super) fn boundaries_meet<S: Transcendental>(
    first: &[RingSide<'_, S>],
    second: &[RingSide<'_, S>],
) -> bool {
    let tol = angular_tolerance::<S>();
    let mut first = first.iter().flat_map(|ring| edges(ring.vertices));
    let second = second.iter().flat_map(|ring| edges(ring.vertices));
    first.any(|(a, b)| {
        second
            .clone()
            .any(|(c, d)| classify_arc_relation(a, b, c, d, tol) != ArcRelation::Disjoint)
    })
}

/// Examine the two cells adjacent to every boundary subarc in the combined
/// arrangement. Every nonempty open intersection has such an adjacent cell.
pub(super) fn regions_overlap<S: Transcendental>(
    first: &[RingSide<'_, S>],
    second: &[RingSide<'_, S>],
) -> Result<bool, GeodesicRegionError> {
    let found = visit_subarcs(&[first, second], |arc, midpoint, tol| {
        let first = adjacent_region_membership(first, arc, midpoint, tol);
        if matches!(first, Ok([false, false])) {
            return Ok(ControlFlow::Continue(()));
        }
        let second = adjacent_region_membership(second, arc, midpoint, tol);
        // Either region can rule out both cells on its own.
        if matches!(second, Ok([false, false])) {
            return Ok(ControlFlow::Continue(()));
        }
        let [first_left, first_right] = first?;
        let [second_left, second_right] = second?;
        if (first_left && second_left) || (first_right && second_right) {
            return Ok(ControlFlow::Break(()));
        }
        Ok(ControlFlow::Continue(()))
    })?;
    Ok(found.is_break())
}

/// The closed union includes all input boundaries. A subarc remains on the
/// union boundary exactly when at least one adjacent open cell is unfilled.
pub(super) fn union_boundary<S: Transcendental>(
    components: &[&[RingSide<'_, S>]],
) -> Result<Vec<BoundaryArc<S>>, GeodesicRegionError> {
    if let [single] = components {
        return single
            .iter()
            .flat_map(|ring| edges(ring.vertices))
            .map(|(a, b)| BoundaryArc::try_new(a, b))
            .collect();
    }
    let mut boundary = Vec::new();
    let _ = visit_subarcs(components, |arc, midpoint, tol| {
        let mut filled = [false; 2];
        for component in components {
            let adjacent = adjacent_region_membership(component, arc, midpoint, tol)?;
            filled[0] |= adjacent[0];
            filled[1] |= adjacent[1];
            if filled[0] && filled[1] {
                return Ok(ControlFlow::Continue(()));
            }
        }
        boundary.push(arc);
        Ok(ControlFlow::Continue(()))
    })?;
    Ok(boundary)
}

fn adjacent_region_membership<S: Transcendental>(
    sides: &[RingSide<'_, S>],
    arc: BoundaryArc<S>,
    midpoint: [S; 3],
    tol: S,
) -> Result<[bool; 2], GeodesicRegionError> {
    let mut filled = [true; 2];
    for side in sides {
        let membership = side.adjacent_membership(midpoint, arc.normal, tol)?;
        filled[0] &= membership[0];
        filled[1] &= membership[1];
        if !filled[0] && !filled[1] {
            break;
        }
    }
    Ok(filled)
}

fn visit_subarcs<S: Transcendental>(
    components: &[&[RingSide<'_, S>]],
    mut visit: impl FnMut(BoundaryArc<S>, [S; 3], S) -> Result<ControlFlow<()>, GeodesicRegionError>,
) -> Result<ControlFlow<()>, GeodesicRegionError> {
    let tol = angular_tolerance::<S>();
    let arcs = components
        .iter()
        .flat_map(|rings| rings.iter().flat_map(|ring| edges(ring.vertices)));
    // A caller can terminate once a subarc proves the requested relation.
    let mut unresolved_subarc = None;
    for (a, b) in arcs.clone() {
        let normal = BoundaryArc::try_new(a, b)?.normal;
        let mut cuts = alloc::vec![a, b];
        for (c, d) in arcs.clone() {
            for p in [c, d] {
                if on_minor_arc(a, b, p, tol) {
                    cuts.push(p);
                }
            }
            if classify_arc_relation(a, b, c, d, tol) == ArcRelation::ProperCrossing {
                let p = try_normalize(cross(normal, arc_normal(c, d))).ok_or_else(unresolved)?;
                cuts.push(if on_minor_arc(a, b, p, tol) {
                    p
                } else {
                    scale(p, negate(S::ONE))
                });
            }
        }
        let angle = |p| norm(arc_normal(a, p)).atan2(dot(a, p));
        cuts.sort_by(|p, q| {
            angle(*p)
                .partial_cmp(&angle(*q))
                .unwrap_or(core::cmp::Ordering::Equal)
        });
        cuts.dedup_by(|p, q| nearly_equal(*p, *q, tol));
        for pair in cuts.windows(2) {
            let midpoint = try_normalize(add(pair[0], pair[1])).ok_or_else(unresolved)?;
            let arc = BoundaryArc {
                a: pair[0],
                b: pair[1],
                normal,
            };
            match visit(arc, midpoint, tol) {
                Ok(ControlFlow::Break(())) => return Ok(ControlFlow::Break(())),
                Ok(ControlFlow::Continue(())) => {}
                Err(error @ GeodesicRegionError::Numerical(_)) => {
                    unresolved_subarc.get_or_insert(error);
                }
                Err(error) => return Err(error),
            }
        }
    }
    unresolved_subarc.map_or(Ok(ControlFlow::Continue(())), Err)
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
        assert!(point_in_left_region(v(0.0, 0.0, 1.0), &ring, witness).unwrap());
        assert!(!point_in_left_region(v(0.0, 0.0, -1.0), &ring, witness).unwrap());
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
    fn nearly_antipodal_arc_midpoint_distance_stays_within_angular_tolerance() {
        let a = v(2.0, 1.0, 2.0);
        let gap = 1e-8;
        // Perturb the antipode along the orthogonal direction (-2, 2, 1).
        let b = v(-2.0 - 2.0 * gap, -1.0 + 2.0 * gap, -2.0 + gap);
        let midpoint = try_normalize(add(a, b)).unwrap();
        let distance = distance_to_arc(a, b, midpoint);
        assert!(distance <= angular_tolerance::<f64>(), "{distance:e} rad");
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
        assert!(point_in_left_region(ll(0.0, 0.0), &ring, witness).unwrap());
        assert!(point_in_left_region(ll(180.0, 0.0), &ring, witness).unwrap());
        assert!(!point_in_left_region(ll(0.0, 90.0), &ring, witness).unwrap());
    }

    #[test]
    fn vertex_crossings_and_tangent_contacts() {
        let ring = [
            v(1., -1., 1.),
            v(1., 1., 1.),
            v(-1., 1., 1.),
            v(-1., -1., 1.),
        ];
        let inside = v(0., 0., 1.);
        // The meridian through a corner leaves the square at that vertex.
        assert!(!point_in_left_region(v(2., 2., 1.), &ring, inside).unwrap());
        // The extended great circle of one edge touches the boundary along that edge.
        assert_eq!(
            geodesic_edge_crossings(v(2., -1., 1.), v(-2., -1., 1.), &ring, angular_tolerance())
                .unwrap()
                % 2,
            0
        );
        // The direct path to the antipode is undefined; the routed path leaves the square.
        assert!(!point_in_left_region(v(0., 0., -1.), &ring, inside).unwrap());
    }

    #[test]
    fn antipodal_route_avoids_boundary_axis() {
        let ring = [v(1., 0., 0.), v(0., 1., 0.), v(-1., 0., 0.), v(0., -1., 0.)];
        let north = v(0., 0., 1.);
        let south = v(0., 0., -1.);
        let helper = antipodal_route_helper(north, south, &ring, angular_tolerance()).unwrap();
        assert!(distance_to_ring(helper, &ring) > angular_tolerance());
        assert!(!point_in_left_region(south, &ring, north).unwrap());
    }

    #[test]
    fn antipodal_threshold_matches_scalar_epsilon() {
        let tol = angular_tolerance::<f32>();
        let a = [1_f32, 0., 0.];
        assert!(is_antipodal_pair(a, [-1., tol * 0.5, 0.], tol));
        assert!(!is_antipodal_pair(a, [-1., tol * 2., 0.], tol));
        let tol = angular_tolerance::<f64>();
        let a = [1_f64, 0., 0.];
        assert!(is_antipodal_pair(a, [-1., tol * 0.5, 0.], tol));
        assert!(!is_antipodal_pair(a, [-1., tol * 2., 0.], tol));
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
