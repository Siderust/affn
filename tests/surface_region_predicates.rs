//! Analytic checks use hemispheres, coordinate octants and polar squares.
//! The fixtures require no reference data or longitude chart.

#![cfg(feature = "alloc")]

use core::f64::consts::{FRAC_PI_2, FRAC_PI_4, PI};

use affn::qtty::{
    unit::{Kilometer, Meter, Radian},
    Quantity, Transcendental,
};
use affn::spherical::region::{
    GeodesicMultiPolygon, GeodesicPolygon, GeodesicRegionError, GeodesicRing, InteriorSelection,
    PointClassification, RegionRelation, SphericalCap,
};
use affn::spherical::Sphere;
use affn::{DeriveReferenceFrame, NumericalError, Position, ReferenceCenter, Rotation3};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Axes;

type Surface = Sphere<(), Axes, Meter>;
type Ring = GeodesicRing<(), Axes, Meter>;
type Polygon = GeodesicPolygon<(), Axes, Meter>;

const X: [f64; 3] = [1.0, 0.0, 0.0];
const Y: [f64; 3] = [0.0, 1.0, 0.0];
const Z: [f64; 3] = [0.0, 0.0, 1.0];
const NEG_X: [f64; 3] = [-1.0, 0.0, 0.0];
const NEG_Y: [f64; 3] = [0.0, -1.0, 0.0];
const NEG_Z: [f64; 3] = [0.0, 0.0, -1.0];
const EQUATOR: [[f64; 3]; 4] = [X, Y, NEG_X, NEG_Y];
const TOL: f64 = 16.0 * f64::EPSILON;

fn sphere(radius: f64) -> Surface {
    Sphere::try_new((), Quantity::new(radius)).unwrap()
}

fn project(surface: &Surface, [x, y, z]: [f64; 3]) -> Position<(), Axes, Meter> {
    surface.project_radially(&Position::new(x, y, z)).unwrap()
}

fn ring(surface: &Surface, vertices: impl IntoIterator<Item = [f64; 3]>) -> Ring {
    GeodesicRing::try_new(
        surface,
        vertices.into_iter().map(|xyz| project(surface, xyz)),
        InteriorSelection::Oriented,
    )
    .unwrap()
}

fn polygon(outer: Ring) -> Polygon {
    GeodesicPolygon::try_new(outer, []).unwrap()
}

fn polar_square(surface: &Surface, t: f64) -> Ring {
    ring(
        surface,
        [[-t, -t, 1.0], [t, -t, 1.0], [t, t, 1.0], [-t, t, 1.0]],
    )
}

fn close(actual: f64, expected: f64, radius: f64) {
    assert!(
        (actual - expected).abs() <= 2.0 * TOL * radius,
        "{actual:e} versus {expected:e}"
    );
}

#[test]
fn analytic_edge_and_vertex_distances_scale_with_sphere_radius() {
    for radius in [1.0, 10.0, 1e6] {
        let surface = sphere(radius);
        let hemi = polygon(ring(&surface, EQUATOR));
        let octant = polygon(ring(&surface, [X, Y, Z]));
        // A hemisphere's distance to the equator is the absolute latitude.
        // The near-pole case checks that a dot rounded to 1 preserves distance.
        for (xyz, latitude) in [
            ([1.0, 0.0, 1.0], FRAC_PI_4),
            ([1.0, 0.0, -1.0], -FRAC_PI_4),
            ([1e-10, 0.0, 1.0], FRAC_PI_2 - 1e-10),
            (Z, FRAC_PI_2),
        ] {
            let query = project(&surface, xyz);
            close(
                hemi.distance_to_boundary(&query).unwrap().value(),
                radius * latitude.abs(),
                radius,
            );
            close(
                hemi.signed_distance(&query).unwrap().value(),
                -radius * latitude,
                radius,
            );
        }

        // For this point the feet on the supporting circles miss the edges.
        // The nearest point in the octant is the +X vertex.
        let query = project(&surface, [1.0, -1.0, -1.0]);
        let vertex_distance = (1.0 / 3.0_f64.sqrt()).acos();
        close(
            octant.signed_distance(&query).unwrap().value(),
            radius * vertex_distance,
            radius,
        );

        // Boundary distances snap to zero at 16ε radians, independent of R.
        let near = project(&surface, [1.0, 0.0, TOL / 2.0]);
        assert_eq!(hemi.classify(&near).unwrap(), PointClassification::Boundary);
        assert_eq!(hemi.signed_distance(&near).unwrap().value(), 0.0);
        let beyond = project(&surface, [1.0, 0.0, 2.0 * TOL]);
        assert_eq!(
            hemi.classify(&beyond).unwrap(),
            PointClassification::Interior
        );
        assert!(hemi.signed_distance(&beyond).unwrap().value() < 0.0);
    }
}

#[test]
fn polar_hole_has_positive_distance_and_its_edge_is_included() {
    let surface = sphere(2.0);
    let t = 0.25_f64;
    let annulus =
        GeodesicPolygon::try_new(ring(&surface, EQUATOR), [polar_square(&surface, t)]).unwrap();
    let pole = project(&surface, Z);
    let nearest = project(&surface, [t, 0.0, 1.0]);
    // The nearest point on the edge x = t · z is in the XZ plane.
    let expected = 2.0 * t.atan();
    assert_eq!(
        annulus.classify(&pole).unwrap(),
        PointClassification::Exterior
    );
    close(
        annulus.signed_distance(&pole).unwrap().value(),
        expected,
        2.0,
    );
    assert_eq!(
        annulus.classify(&nearest).unwrap(),
        PointClassification::Boundary
    );
    assert_eq!(annulus.distance_to_boundary(&nearest).unwrap().value(), 0.0);
    assert_eq!(annulus.signed_distance(&nearest).unwrap().value(), 0.0);
}

#[test]
fn region_relation_covers_containment_crossings_and_both_contact_dimensions() {
    let surface = sphere(1.0);
    let north = polygon(ring(&surface, EQUATOR));
    let octant = polygon(ring(&surface, [X, Y, Z]));
    let south_octant = polygon(ring(&surface, [Y, X, NEG_Z]));
    let opposite = polygon(ring(&surface, [NEG_X, NEG_Z, NEG_Y]));
    let at_vertex = polygon(ring(&surface, [NEG_X, Y, NEG_Z]));
    let crossing = polygon(ring(
        &surface,
        [[1.0, -0.5, 0.5], [1.0, 1.0, -0.5], [1.0, 1.0, 1.0]],
    ));
    let contained = polygon(polar_square(&surface, 0.2));

    for (a, b, expected) in [
        (&north, &contained, RegionRelation::Overlapping),
        (&octant, &crossing, RegionRelation::Overlapping),
        (&octant, &octant, RegionRelation::Overlapping),
        (&octant, &south_octant, RegionRelation::Touching),
        (&octant, &at_vertex, RegionRelation::Touching),
        (&octant, &opposite, RegionRelation::Disjoint),
    ] {
        assert_eq!(a.relation_to_polygon(b).unwrap(), expected);
        assert_eq!(b.relation_to_polygon(a).unwrap(), expected);
        let a = GeodesicMultiPolygon::try_new([a.clone()]).unwrap();
        let b = GeodesicMultiPolygon::try_new([b.clone()]).unwrap();
        assert_eq!(a.relation_to_multipolygon(&b).unwrap(), expected);
    }

    let hole = polar_square(&surface, 0.4);
    let annulus = GeodesicPolygon::try_new(ring(&surface, EQUATOR), [hole.clone()]).unwrap();
    assert_eq!(
        annulus.relation_to_polygon(&contained).unwrap(),
        RegionRelation::Disjoint
    );
    assert_eq!(
        annulus.relation_to_polygon(&polygon(hole)).unwrap(),
        RegionRelation::Touching
    );

    let loop_only = polar_square(&surface, 0.1);
    let loop_only = GeodesicPolygon::try_new(loop_only.clone(), [loop_only]).unwrap();
    assert_eq!(
        loop_only.relation_to_polygon(&contained).unwrap(),
        RegionRelation::Touching
    );
}

#[test]
fn union_distance_omits_a_partially_shared_edge_and_its_hole_seams() {
    let surface = sphere(1.0);
    let north = polygon(ring(&surface, EQUATOR));
    // The lower octant only fills the middle half of the north polygon's
    // +X to +Y edge. Its partial seam ends at two T junctions.
    let left = [1.0, (PI / 8.0).tan(), 0.0];
    let right = [(PI / 8.0).tan(), 1.0, 0.0];
    let south = polygon(ring(&surface, [right, left, NEG_Z]));
    let union = GeodesicMultiPolygon::try_new([north, south]).unwrap();
    let middle = project(&surface, [1.0, 1.0, 0.0]);
    assert_eq!(
        union.classify(&middle).unwrap(),
        PointClassification::Interior
    );
    close(
        union.signed_distance(&middle).unwrap().value(),
        -PI / 8.0,
        1.0,
    );
    for xyz in [X, left, right] {
        let point = project(&surface, xyz);
        assert_eq!(
            union.classify(&point).unwrap(),
            PointClassification::Boundary
        );
        assert_eq!(union.distance_to_boundary(&point).unwrap().value(), 0.0);
    }

    let hole = polar_square(&surface, 0.25);
    let annulus = GeodesicPolygon::try_new(ring(&surface, EQUATOR), [hole.clone()]).unwrap();
    let filled = GeodesicMultiPolygon::try_new([annulus, polygon(hole)]).unwrap();
    let rim = project(&surface, [0.25, 0.0, 1.0]);
    assert_eq!(
        filled.classify(&rim).unwrap(),
        PointClassification::Interior
    );
    close(
        filled.distance_to_boundary(&rim).unwrap().value(),
        4.0_f64.atan(),
        1.0,
    );
}

#[test]
fn multipolygon_predicates_consider_all_disconnected_components() {
    let surface = sphere(1.0);
    let north = polygon(polar_square(&surface, 0.2));
    let south = polygon(ring(
        &surface,
        [
            [0.2, 0.2, -1.0],
            [0.2, -0.2, -1.0],
            [-0.2, -0.2, -1.0],
            [-0.2, 0.2, -1.0],
        ],
    ));
    let union = GeodesicMultiPolygon::try_new([north, south.clone()]).unwrap();
    let other = GeodesicMultiPolygon::try_new([south.clone()]).unwrap();
    let south_pole = project(&surface, NEG_Z);
    close(
        union.signed_distance(&south_pole).unwrap().value(),
        -0.2_f64.atan(),
        1.0,
    );
    close(
        union
            .signed_distance(&project(&surface, Y))
            .unwrap()
            .value(),
        FRAC_PI_2 - 0.2_f64.atan(),
        1.0,
    );
    assert_eq!(
        union.relation_to_multipolygon(&other).unwrap(),
        RegionRelation::Overlapping
    );
    assert_eq!(
        south.relation_to_multipolygon(&union).unwrap(),
        RegionRelation::Overlapping
    );
    let cap = SphericalCap::try_new(&surface, &south_pole, Quantity::new(0.0)).unwrap();
    assert!(union.intersects_cap(&cap).unwrap());
}

#[test]
fn caps_include_containment_tangencies_and_endpoint_radii() {
    let surface = sphere(1.0);
    let hole_radius = 0.25_f64;
    let hole = polar_square(&surface, hole_radius);
    let annulus = GeodesicPolygon::try_new(ring(&surface, EQUATOR), [hole.clone()]).unwrap();
    let pole = project(&surface, Z);
    let tangency = hole_radius.atan();
    let cap_from = |xyz, angle| {
        SphericalCap::try_new(&surface, &project(&surface, xyz), Quantity::new(angle)).unwrap()
    };
    let hemisphere = polygon(ring(&surface, EQUATOR));
    assert!(!annulus
        .intersects_cap(&cap_from(Z, tangency - 8.0 * TOL))
        .unwrap());
    assert!(annulus.intersects_cap(&cap_from(Z, tangency)).unwrap());
    assert!(annulus
        .intersects_cap(&cap_from(Z, tangency + 8.0 * TOL))
        .unwrap());
    assert!(hemisphere.intersects_cap(&cap_from(Z, 0.0)).unwrap());
    assert!(!hemisphere.intersects_cap(&cap_from(NEG_Z, 0.0)).unwrap());
    assert!(hemisphere.intersects_cap(&cap_from(X, 0.0)).unwrap());
    assert!(hemisphere.intersects_cap(&cap_from(NEG_Z, PI)).unwrap());
    // The cap contains an entire polygon and its center is outside that polygon.
    let enclosed = polygon(hole);
    assert_eq!(
        enclosed.classify(&project(&surface, NEG_X)).unwrap(),
        PointClassification::Exterior
    );
    assert!(enclosed.intersects_cap(&cap_from(NEG_X, 2.0)).unwrap());
    // The cap meets an octant at its vertex, not the foot on any supporting plane.
    let octant = polygon(ring(&surface, [X, Y, Z]));
    let from = [1.0, -1.0, -1.0];
    let vertex = (1.0 / 3.0_f64.sqrt()).acos();
    assert!(!octant
        .intersects_cap(&cap_from(from, vertex - 8.0 * TOL))
        .unwrap());
    assert!(octant.intersects_cap(&cap_from(from, vertex)).unwrap());

    assert!(matches!(
        SphericalCap::try_new(&surface, &pole, Quantity::new(-TOL)),
        Err(GeodesicRegionError::InvalidCapRadius)
    ));
    assert!(matches!(
        SphericalCap::try_new(&surface, &pole, Quantity::new(PI + TOL)),
        Err(GeodesicRegionError::InvalidCapRadius)
    ));
    assert!(matches!(
        SphericalCap::try_new(&surface, &pole, Quantity::new(f64::NAN)),
        Err(GeodesicRegionError::NonFiniteInput)
    ));
}

#[test]
fn full_sphere_union_has_no_boundary() {
    let surface = sphere(1.0);
    let north = polygon(ring(&surface, EQUATOR));
    // The opposite hemisphere subdivides the same equator differently.
    let south = polygon(ring(
        &surface,
        [
            [1.0, 1.0, 0.0],
            [1.0, -1.0, 0.0],
            [-1.0, -1.0, 0.0],
            [-1.0, 1.0, 0.0],
        ],
    ));
    let full = GeodesicMultiPolygon::try_new([north, south]).unwrap();
    for xyz in [X, Z, NEG_Z] {
        let query = project(&surface, xyz);
        assert_eq!(
            full.classify(&query).unwrap(),
            PointClassification::Interior
        );
        assert!(matches!(
            full.distance_to_boundary(&query),
            Err(GeodesicRegionError::EmptyBoundary)
        ));
        assert!(matches!(
            full.signed_distance(&query),
            Err(GeodesicRegionError::EmptyBoundary)
        ));
        let cap = SphericalCap::try_new(&surface, &query, Quantity::new(0.0)).unwrap();
        assert!(full.intersects_cap(&cap).unwrap());
    }
}

#[test]
fn rotating_a_polygon_across_the_antimeridian_preserves_predicates() {
    let surface = sphere(1.0);
    let vertices = [
        [1.0, -0.3, -0.2],
        [1.0, 0.3, -0.2],
        [1.0, 0.3, 0.2],
        [1.0, -0.3, 0.2],
    ];
    let half_turn = |[x, y, z]: [f64; 3]| [-x, -y, z];
    let original = polygon(ring(&surface, vertices));
    let rotated = polygon(ring(&surface, vertices.map(half_turn)));
    for xyz in [X, [1.0, 1.0, 0.0], [1.0, 0.0, 0.2]] {
        let before = project(&surface, xyz);
        let after = project(&surface, half_turn(xyz));
        assert_eq!(
            original.classify(&before).unwrap(),
            rotated.classify(&after).unwrap()
        );
        close(
            original.signed_distance(&before).unwrap().value(),
            rotated.signed_distance(&after).unwrap().value(),
            1.0,
        );
        for radius in [0.1, 0.5, 1.0] {
            let before = SphericalCap::try_new(&surface, &before, Quantity::new(radius)).unwrap();
            let after = SphericalCap::try_new(&surface, &after, Quantity::new(radius)).unwrap();
            assert_eq!(
                original.intersects_cap(&before).unwrap(),
                rotated.intersects_cap(&after).unwrap()
            );
        }
    }
}

#[derive(Debug, Copy, Clone)]
struct Site;

impl ReferenceCenter for Site {
    type Params = u32;

    fn center_name() -> &'static str {
        "site"
    }
}

#[test]
fn predicates_validate_runtime_sphere_and_point_compatibility() {
    let make = |site, r| {
        let surface =
            Sphere::<Site, Axes, Kilometer, f32>::try_new(site, Quantity::new(r)).unwrap();
        let point = |x, y, z| Position::new_with_params(site, x, y, z);
        let outer = GeodesicRing::try_new(
            &surface,
            [point(r, 0.0, 0.0), point(0.0, r, 0.0), point(0.0, 0.0, r)],
            InteriorSelection::Oriented,
        )
        .unwrap();
        let polygon = GeodesicPolygon::try_new(outer, []).unwrap();
        let cap = SphericalCap::try_new(
            &surface,
            &point(r, 0.0, 0.0),
            Quantity::<Radian, f32>::new(0.5),
        )
        .unwrap();
        (polygon, cap)
    };
    let (a, cap) = make(1, 2.0);
    let (wrong_center, wrong_center_cap) = make(2, 2.0);
    let (wrong_radius, wrong_radius_cap) = make(1, 3.0);
    let wrong_point = Position::new_with_params(2, 2.0, 0.0, 0.0);
    let off_surface = Position::new_with_params(1, 3.0, 0.0, 0.0);

    let south = Position::new_with_params(1, 0.0, 0.0, -2.0);
    let distance: Quantity<Kilometer, f32> = a.signed_distance(&south).unwrap();
    assert!((distance.value() - core::f32::consts::PI).abs() < 16.0 * f32::EPSILON);
    assert!(a.intersects_cap(&cap).unwrap());
    assert!(matches!(
        a.relation_to_polygon(&wrong_center),
        Err(GeodesicRegionError::IncompatibleSphere)
    ));
    assert!(matches!(
        a.relation_to_polygon(&wrong_radius),
        Err(GeodesicRegionError::IncompatibleSphere)
    ));
    for cap in [wrong_center_cap, wrong_radius_cap] {
        assert!(matches!(
            a.intersects_cap(&cap),
            Err(GeodesicRegionError::IncompatibleSphere)
        ));
    }
    assert!(matches!(
        a.distance_to_boundary(&wrong_point),
        Err(GeodesicRegionError::CenterMismatch(_))
    ));
    assert!(matches!(
        a.signed_distance(&off_surface),
        Err(GeodesicRegionError::InvalidSurfaceVertex)
    ));
    assert!(SphericalCap::try_new(a.sphere(), &wrong_point, Quantity::new(0.0)).is_err());
}

#[test]
fn distance_reports_length_overflow_and_underflow() {
    let large = sphere(f64::MAX);
    let north = polygon(ring(&large, EQUATOR));
    assert!(matches!(
        north.signed_distance(&Position::new(0.0, 0.0, f64::MAX)),
        Err(GeodesicRegionError::Numerical(NumericalError::OutOfRange))
    ));

    // Integer coordinates in units of the least subnormal lie exactly on a
    // radius-3 sphere. The first edge has normal (6,-3,-6) and its interior
    // foot is closest to (-2,-1,-2) at angular distance asin(1/9).
    // The corresponding length is below half a subnormal.
    let subnormal = f64::from_bits(1);
    let small = sphere(3.0 * subnormal);
    let tiny_point = |x, y, z| Position::new(x * subnormal, y * subnormal, z * subnormal);
    let vertices = [
        tiny_point(-2.0, -2.0, -1.0),
        tiny_point(-1.0, 2.0, -2.0),
        tiny_point(3.0, 0.0, 0.0),
    ];
    let tilted = GeodesicRing::try_new(&small, vertices, InteriorSelection::Oriented).unwrap();
    let near_edge = tiny_point(-2.0, -1.0, -2.0);
    assert!(matches!(
        polygon(tilted).distance_to_boundary(&near_edge),
        Err(GeodesicRegionError::Numerical(NumericalError::OutOfRange))
    ));
}

fn chart_polygon<S: Transcendental>(
    vertices: [[f64; 2]; 4],
) -> GeodesicPolygon<(), Axes, Meter, S> {
    let surface = Sphere::try_new((), Quantity::new(S::ONE)).unwrap();
    // In the x = 1 gnomonic chart, straight segments map to minor arcs.
    let vertices = vertices.map(|[y, z]| {
        surface
            .project_radially(&Position::new(S::ONE, S::from_f64(y), S::from_f64(z)))
            .unwrap()
    });
    let outer = GeodesicRing::try_new(&surface, vertices, InteriorSelection::Oriented).unwrap();
    GeodesicPolygon::try_new(outer, []).unwrap()
}

fn check_nearly_parallel_overlap<S: Transcendental>(epsilon: f64) {
    let a = chart_polygon::<S>([[-0.5, 0.0], [0.125, 0.0], [0.125, 0.5], [-0.5, 0.5]]);
    let b = chart_polygon::<S>([
        [-0.625, -48.0 * epsilon],
        [0.0625, -32.0 * epsilon],
        [0.0625, 0.25],
        [-0.625, 0.25],
    ]);
    // The lower edges have a separation of a few angular allowances, but
    // (y = 0, z = 1/8) is well inside both convex quadrilaterals.
    let witness = a
        .sphere()
        .project_radially(&Position::new(S::ONE, S::ZERO, S::from_f64(0.125)))
        .unwrap();
    for polygon in [&a, &b] {
        assert_eq!(
            polygon.classify(&witness).unwrap(),
            PointClassification::Interior
        );
    }
    assert_eq!(
        a.relation_to_polygon(&b).unwrap(),
        RegionRelation::Overlapping
    );
    assert_eq!(
        b.relation_to_polygon(&a).unwrap(),
        RegionRelation::Overlapping
    );
}

#[test]
fn nearly_parallel_overlap_is_symmetric_in_f32() {
    check_nearly_parallel_overlap::<f32>(f64::from(f32::EPSILON));
}

#[test]
fn nearly_parallel_overlap_is_symmetric_in_f64() {
    check_nearly_parallel_overlap::<f64>(f64::EPSILON);
}

#[test]
fn component_order_preserves_overlap_and_unresolved_relations() {
    let a = chart_polygon::<f64>([[-0.5, 0.0], [0.125, 0.0], [0.125, 0.5], [-0.5, 0.5]]);
    // The upper edge of the query approaches the lower edge of a within
    // the angular allowance. The nearby subarcs leave the relation unresolved.
    let query = chart_polygon::<f64>([
        [-0.625, -0.5],
        [0.0625, -0.5],
        [0.0625, -f64::EPSILON],
        [-0.625, -42.0 * f64::EPSILON],
    ]);
    for (first, second) in [(&a, &query), (&query, &a)] {
        assert!(matches!(
            first.relation_to_polygon(second),
            Err(GeodesicRegionError::Numerical(NumericalError::OutOfRange))
        ));
    }
    let query_union = GeodesicMultiPolygon::try_new([query.clone()]).unwrap();
    let unresolved = GeodesicMultiPolygon::try_new([a.clone()]).unwrap();
    assert!(matches!(
        unresolved.relation_to_multipolygon(&query_union),
        Err(GeodesicRegionError::Numerical(NumericalError::OutOfRange))
    ));

    // Sharing part of the lower edge does not resolve a possible interior overlap.
    let touching = chart_polygon::<f64>([[-0.25, -0.75], [0.0, -0.75], [0.0, -0.5], [-0.25, -0.5]]);
    assert_eq!(
        touching.relation_to_polygon(&query).unwrap(),
        RegionRelation::Touching
    );
    for components in [[a.clone(), touching.clone()], [touching, a.clone()]] {
        let union = GeodesicMultiPolygon::try_new(components).unwrap();
        assert!(matches!(
            union.relation_to_polygon(&query),
            Err(GeodesicRegionError::Numerical(NumericalError::OutOfRange))
        ));
    }

    // The other component has positive clearance inside the query.
    let contained =
        chart_polygon::<f64>([[-0.25, -0.375], [0.0, -0.375], [0.0, -0.25], [-0.25, -0.25]]);
    for components in [[a.clone(), contained.clone()], [contained, a]] {
        let union = GeodesicMultiPolygon::try_new(components).unwrap();
        assert_eq!(
            union.relation_to_polygon(&query).unwrap(),
            RegionRelation::Overlapping
        );
        assert_eq!(
            query.relation_to_multipolygon(&union).unwrap(),
            RegionRelation::Overlapping
        );
        assert_eq!(
            union.relation_to_multipolygon(&query_union).unwrap(),
            RegionRelation::Overlapping
        );
        assert_eq!(
            query_union.relation_to_multipolygon(&union).unwrap(),
            RegionRelation::Overlapping
        );
    }
}

#[test]
fn complementary_regions_with_a_nearly_antipodal_edge_cover_the_rotated_sphere() {
    let surface = sphere(1.0);
    let vertices = [X, [-1.0, 1e-4, 0.0], Z];
    for (axis, angle) in [([1.0, 2.0, 3.0], 0.7), ([-3.0, 1.0, 2.0], -1.1)] {
        let rotation = Rotation3::from_axis_angle(axis, Quantity::new(angle)).unwrap();
        let project_rotated = |xyz| project(&surface, rotation.apply_array(xyz));
        let make = |selection| {
            polygon(
                GeodesicRing::try_new(&surface, vertices.map(project_rotated), selection).unwrap(),
            )
        };
        let a = make(InteriorSelection::Oriented);
        let b = make(InteriorSelection::Complement);
        for (first, second) in [(&a, &b), (&b, &a)] {
            assert_eq!(
                first.relation_to_polygon(second).unwrap(),
                RegionRelation::Touching
            );
        }
        let north = project_rotated([0.0, 1.0, 1.0]);
        let south = project_rotated([0.0, 1.0, -1.0]);
        assert_eq!(a.classify(&north).unwrap(), PointClassification::Interior);
        assert_eq!(b.classify(&south).unwrap(), PointClassification::Interior);

        for components in [[a.clone(), b.clone()], [b, a]] {
            let union = GeodesicMultiPolygon::try_new(components).unwrap();
            for point in [north, south, project_rotated(X)] {
                assert_eq!(
                    union.classify(&point).unwrap(),
                    PointClassification::Interior
                );
                assert!(matches!(
                    union.distance_to_boundary(&point),
                    Err(GeodesicRegionError::EmptyBoundary)
                ));
            }
        }
    }
}
