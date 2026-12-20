//! Geodesic ring, polygon, and multipolygon contracts.
//!
//! Expected results use closed-form spherical excess (Girard's theorem),
//! hemisphere solid angles (`2π`), and explicit geometric constructions. They
//! are not taken from the implementation under test.

#![cfg(feature = "alloc")]

use affn::cartesian::Direction;
use affn::ops::Rotation3;
use affn::qtty::{unit::Meter, Quantity, Transcendental};
use affn::spherical::region::{
    GeodesicMultiPolygon, GeodesicPolygon, GeodesicRegionError, GeodesicRing, InteriorSelection,
    PointClassification,
};
use affn::spherical::Sphere;
use affn::{DeriveReferenceFrame, Position};

#[derive(Debug, Copy, Clone, DeriveReferenceFrame)]
struct Axes;

type Point = Position<(), Axes, Meter>;
type Surface = Sphere<(), Axes, Meter>;

const ROUNDING: f64 = 16.0 * f64::EPSILON;

fn sphere(radius: f64) -> Surface {
    Surface::try_new((), Quantity::new(radius)).unwrap()
}

fn point(x: f64, y: f64, z: f64) -> Point {
    Point::new(x, y, z)
}

fn on_sphere(surface: &Surface, x: f64, y: f64, z: f64) -> Point {
    surface.project_radially(&point(x, y, z)).unwrap()
}

fn close(actual: f64, expected: f64, scale: f64) {
    assert!(
        (actual - expected).abs() <= ROUNDING * scale.max(1.0),
        "{actual:e} versus {expected:e}, scale {scale:e}"
    );
}

/// Counter-clockwise equatorial square; Oriented interior is the northern hemisphere.
fn northern_hemisphere(surface: &Surface) -> GeodesicRing<(), Axes, Meter> {
    let r = surface.radius().value();
    GeodesicRing::try_new(
        surface,
        [
            point(r, 0.0, 0.0),
            point(0.0, r, 0.0),
            point(-r, 0.0, 0.0),
            point(0.0, -r, 0.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap()
}

#[test]
fn simple_hemisphere_classification_and_area() {
    let surface = sphere(2.0);
    let ring = northern_hemisphere(&surface);
    close(ring.signed_solid_angle(), core::f64::consts::TAU, 1.0);
    close(
        ring.surface_area().value(),
        4.0 * core::f64::consts::TAU,
        4.0,
    );

    let north = point(0.0, 0.0, 2.0);
    let south = point(0.0, 0.0, -2.0);
    let on_edge = point(2.0, 0.0, 0.0);
    assert_eq!(
        ring.classify(&north).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        ring.classify(&south).unwrap(),
        PointClassification::Exterior
    );
    assert_eq!(
        ring.classify(&on_edge).unwrap(),
        PointClassification::Boundary
    );
}

#[test]
fn complement_selects_southern_hemisphere() {
    let surface = sphere(1.0);
    let south = GeodesicRing::try_new(
        &surface,
        [
            point(1.0, 0.0, 0.0),
            point(0.0, 1.0, 0.0),
            point(-1.0, 0.0, 0.0),
            point(0.0, -1.0, 0.0),
        ],
        InteriorSelection::Complement,
    )
    .unwrap();
    assert_eq!(
        south.classify(&point(0.0, 0.0, -1.0)).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        south.classify(&point(0.0, 0.0, 1.0)).unwrap(),
        PointClassification::Exterior
    );
    close(
        south.signed_solid_angle().abs(),
        core::f64::consts::TAU,
        1.0,
    );
}

#[test]
fn clockwise_orientation_selects_southern_as_oriented() {
    let surface = sphere(1.0);
    let ring = GeodesicRing::try_new(
        &surface,
        [
            point(1.0, 0.0, 0.0),
            point(0.0, -1.0, 0.0),
            point(-1.0, 0.0, 0.0),
            point(0.0, 1.0, 0.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    // Great-circle rings report a positive left-hand measure; orientation is
    // observed through point classification rather than the solid-angle sign.
    close(ring.signed_solid_angle().abs(), core::f64::consts::TAU, 1.0);
    assert_eq!(
        ring.classify(&point(0.0, 0.0, -1.0)).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        ring.classify(&point(0.0, 0.0, 1.0)).unwrap(),
        PointClassification::Exterior
    );
}

#[test]
fn octant_triangle_area_is_half_pi() {
    // Spherical triangle with three right angles (octant): excess = π/2.
    let surface = sphere(3.0);
    let r = 3.0;
    let ring = GeodesicRing::try_new(
        &surface,
        [point(r, 0.0, 0.0), point(0.0, r, 0.0), point(0.0, 0.0, r)],
        InteriorSelection::Oriented,
    )
    .unwrap();
    close(ring.signed_solid_angle(), core::f64::consts::FRAC_PI_2, 1.0);
    let inside = on_sphere(&surface, 1.0, 1.0, 1.0);
    let outside = on_sphere(&surface, 1.0, 1.0, -1.0);
    assert_eq!(
        ring.classify(&inside).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        ring.classify(&outside).unwrap(),
        PointClassification::Exterior
    );
}

#[test]
fn concave_l_shape_keeps_missing_rectangle_exterior() {
    let surface = sphere(1.0);
    // L-shaped polygon near the north pole: the missing corner of the bounding
    // rectangle is exterior while the L bars are interior.
    let ring = GeodesicRing::try_new(
        &surface,
        [
            on_sphere(&surface, 0.0, 0.0, 1.0),
            on_sphere(&surface, 0.4, 0.0, 1.0),
            on_sphere(&surface, 0.4, 0.15, 1.0),
            on_sphere(&surface, 0.15, 0.15, 1.0),
            on_sphere(&surface, 0.15, 0.4, 1.0),
            on_sphere(&surface, 0.0, 0.4, 1.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    let missing_corner = on_sphere(&surface, 0.3, 0.3, 1.0);
    assert_eq!(
        ring.classify(&missing_corner).unwrap(),
        PointClassification::Exterior
    );
    let in_bar = on_sphere(&surface, 0.3, 0.05, 1.0);
    assert_eq!(
        ring.classify(&in_bar).unwrap(),
        PointClassification::Interior
    );
}

#[test]
fn region_larger_than_hemisphere_via_complement() {
    let surface = sphere(1.0);
    // Small octant as Oriented; Complement is the remaining 7/8 sphere.
    let small = GeodesicRing::try_new(
        &surface,
        [
            point(1.0, 0.0, 0.0),
            point(0.0, 1.0, 0.0),
            point(0.0, 0.0, 1.0),
        ],
        InteriorSelection::Complement,
    )
    .unwrap();
    close(
        small.signed_solid_angle().abs(),
        4.0 * core::f64::consts::PI - core::f64::consts::FRAC_PI_2,
        1.0,
    );
    assert!(small.signed_solid_angle().abs() > 2.0 * core::f64::consts::PI);
    assert_eq!(
        small.classify(&point(0.0, 0.0, -1.0)).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        small.classify(&on_sphere(&surface, 1.0, 1.0, 1.0)).unwrap(),
        PointClassification::Exterior
    );
}

#[test]
fn polar_cap_and_south_polar_region() {
    let surface = sphere(1.0);
    let north_cap = GeodesicRing::try_new(
        &surface,
        [
            on_sphere(&surface, 1.0, 0.0, 2.0),
            on_sphere(&surface, 0.0, 1.0, 2.0),
            on_sphere(&surface, -1.0, 0.0, 2.0),
            on_sphere(&surface, 0.0, -1.0, 2.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    assert_eq!(
        north_cap.classify(&point(0.0, 0.0, 1.0)).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        north_cap.classify(&point(0.0, 0.0, -1.0)).unwrap(),
        PointClassification::Exterior
    );

    let south_cap = GeodesicRing::try_new(
        &surface,
        [
            on_sphere(&surface, 1.0, 0.0, -2.0),
            on_sphere(&surface, 0.0, -1.0, -2.0),
            on_sphere(&surface, -1.0, 0.0, -2.0),
            on_sphere(&surface, 0.0, 1.0, -2.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    assert_eq!(
        south_cap.classify(&point(0.0, 0.0, -1.0)).unwrap(),
        PointClassification::Interior
    );
}

#[test]
fn antimeridian_crossing_quadrilateral() {
    let surface = sphere(1.0);
    // Vertices straddle x < 0 with y changing sign: the polygon crosses the
    // conventional antimeridian in a lon/lat chart without special casing.
    let ring = GeodesicRing::try_new(
        &surface,
        [
            on_sphere(&surface, -1.0, -0.2, 0.3),
            on_sphere(&surface, -1.0, 0.2, 0.3),
            on_sphere(&surface, -1.0, 0.2, -0.3),
            on_sphere(&surface, -1.0, -0.2, -0.3),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    let inside = on_sphere(&surface, -1.0, 0.0, 0.0);
    let outside = on_sphere(&surface, 1.0, 0.0, 0.0);
    assert_eq!(
        ring.classify(&inside).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        ring.classify(&outside).unwrap(),
        PointClassification::Exterior
    );
}

#[test]
fn polygon_with_hole() {
    let surface = sphere(1.0);
    let outer = northern_hemisphere(&surface);
    let hole = GeodesicRing::try_new(
        &surface,
        [
            on_sphere(&surface, 0.3, 0.0, 1.0),
            on_sphere(&surface, 0.0, 0.3, 1.0),
            on_sphere(&surface, -0.3, 0.0, 1.0),
            on_sphere(&surface, 0.0, -0.3, 1.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    let polygon = GeodesicPolygon::try_new(outer, [hole]).unwrap();
    assert_eq!(
        polygon.classify(&point(0.0, 0.0, 1.0)).unwrap(),
        PointClassification::Exterior
    );
    assert_eq!(
        polygon
            .classify(&on_sphere(&surface, 1.0, 1.0, 1.0))
            .unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        polygon.classify(&point(0.0, 0.0, -1.0)).unwrap(),
        PointClassification::Exterior
    );
    // Hole boundary is polygon boundary.
    let hole_vertex = on_sphere(&surface, 0.3, 0.0, 1.0);
    assert_eq!(
        polygon.classify(&hole_vertex).unwrap(),
        PointClassification::Boundary
    );
}

#[test]
fn multipolygon_disconnected_islands() {
    let surface = sphere(1.0);
    let north = GeodesicPolygon::try_new(
        GeodesicRing::try_new(
            &surface,
            [
                on_sphere(&surface, 0.4, 0.0, 1.0),
                on_sphere(&surface, 0.0, 0.4, 1.0),
                on_sphere(&surface, -0.4, 0.0, 1.0),
                on_sphere(&surface, 0.0, -0.4, 1.0),
            ],
            InteriorSelection::Oriented,
        )
        .unwrap(),
        [],
    )
    .unwrap();
    let south = GeodesicPolygon::try_new(
        GeodesicRing::try_new(
            &surface,
            [
                on_sphere(&surface, 0.4, 0.0, -1.0),
                on_sphere(&surface, 0.0, -0.4, -1.0),
                on_sphere(&surface, -0.4, 0.0, -1.0),
                on_sphere(&surface, 0.0, 0.4, -1.0),
            ],
            InteriorSelection::Oriented,
        )
        .unwrap(),
        [],
    )
    .unwrap();
    let multi = GeodesicMultiPolygon::try_new([north, south]).unwrap();
    assert_eq!(
        multi.classify(&point(0.0, 0.0, 1.0)).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        multi.classify(&point(0.0, 0.0, -1.0)).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        multi.classify(&point(1.0, 0.0, 0.0)).unwrap(),
        PointClassification::Exterior
    );
}

#[test]
fn rotational_invariance_of_classification() {
    let surface = sphere(1.0);
    let ring = GeodesicRing::try_new(
        &surface,
        [
            point(1.0, 0.0, 0.0),
            point(0.0, 1.0, 0.0),
            point(0.0, 0.0, 1.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    // 90° rotation about z: (x,y,z) -> (-y,x,z)
    let rotated = GeodesicRing::try_new(
        &surface,
        [
            point(0.0, 1.0, 0.0),
            point(-1.0, 0.0, 0.0),
            point(0.0, 0.0, 1.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    close(ring.signed_solid_angle(), rotated.signed_solid_angle(), 1.0);
    let probe = on_sphere(&surface, 1.0, 1.0, 1.0);
    let probe_rot = on_sphere(&surface, -1.0, 1.0, 1.0);
    assert_eq!(
        ring.classify(&probe).unwrap(),
        rotated.classify(&probe_rot).unwrap()
    );
}

#[test]
fn cyclic_permutation_preserves_geometry() {
    let surface = sphere(1.0);
    let verts = [
        point(1.0, 0.0, 0.0),
        point(0.0, 1.0, 0.0),
        point(0.0, 0.0, 1.0),
    ];
    let a = GeodesicRing::try_new(&surface, verts, InteriorSelection::Oriented).unwrap();
    let b = GeodesicRing::try_new(
        &surface,
        [verts[1], verts[2], verts[0]],
        InteriorSelection::Oriented,
    )
    .unwrap();
    close(a.signed_solid_angle(), b.signed_solid_angle(), 1.0);
    let probe = on_sphere(&surface, 1.0, 1.0, 1.0);
    assert_eq!(a.classify(&probe).unwrap(), b.classify(&probe).unwrap());
}

#[test]
fn radius_scales_area_but_not_solid_angle_or_membership() {
    let unit = sphere(1.0);
    let scaled = sphere(5.0);
    let unit_ring = GeodesicRing::try_new(
        &unit,
        [
            point(1.0, 0.0, 0.0),
            point(0.0, 1.0, 0.0),
            point(0.0, 0.0, 1.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    let scaled_ring = GeodesicRing::try_new(
        &scaled,
        [
            point(5.0, 0.0, 0.0),
            point(0.0, 5.0, 0.0),
            point(0.0, 0.0, 5.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    close(
        unit_ring.signed_solid_angle(),
        scaled_ring.signed_solid_angle(),
        1.0,
    );
    close(
        scaled_ring.surface_area().value() / unit_ring.surface_area().value(),
        25.0,
        25.0,
    );
}

#[test]
fn rejects_nonfinite_off_surface_antipodal_and_self_intersecting() {
    let surface = sphere(1.0);
    assert!(matches!(
        GeodesicRing::try_new(
            &surface,
            [
                point(f64::NAN, 0.0, 0.0),
                point(0.0, 1.0, 0.0),
                point(0.0, 0.0, 1.0),
            ],
            InteriorSelection::Oriented,
        ),
        Err(GeodesicRegionError::NonFiniteInput)
    ));
    assert!(matches!(
        GeodesicRing::try_new(
            &surface,
            [
                point(0.5, 0.0, 0.0),
                point(0.0, 1.0, 0.0),
                point(0.0, 0.0, 1.0),
            ],
            InteriorSelection::Oriented,
        ),
        Err(GeodesicRegionError::InvalidSurfaceVertex)
    ));
    assert!(matches!(
        GeodesicRing::try_new(
            &surface,
            [
                point(1.0, 0.0, 0.0),
                point(-1.0, 0.0, 0.0),
                point(0.0, 0.0, 1.0),
            ],
            InteriorSelection::Oriented,
        ),
        Err(GeodesicRegionError::AmbiguousAntipodalEdge { .. })
    ));
    // Bow-tie self-intersection on the sphere.
    let bowtie = GeodesicRing::try_new(
        &surface,
        [
            on_sphere(&surface, 1.0, 0.2, 0.2),
            on_sphere(&surface, -1.0, 0.2, 0.2),
            on_sphere(&surface, 1.0, -0.2, 0.2),
            on_sphere(&surface, -1.0, -0.2, 0.2),
        ],
        InteriorSelection::Oriented,
    );
    assert!(matches!(
        bowtie,
        Err(GeodesicRegionError::SelfIntersectingRing { .. })
    ));
    assert!(matches!(
        GeodesicRing::try_new(
            &surface,
            [point(1.0, 0.0, 0.0), point(0.0, 1.0, 0.0)],
            InteriorSelection::Oriented,
        ),
        Err(GeodesicRegionError::InsufficientVertices)
    ));
}

#[test]
fn rejects_invalid_holes_and_overlapping_components() {
    let surface = sphere(1.0);
    let outer = northern_hemisphere(&surface);
    let outside_hole = GeodesicRing::try_new(
        &surface,
        [
            on_sphere(&surface, 0.3, 0.0, -1.0),
            on_sphere(&surface, 0.0, 0.3, -1.0),
            on_sphere(&surface, -0.3, 0.0, -1.0),
            on_sphere(&surface, 0.0, -0.3, -1.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    assert!(matches!(
        GeodesicPolygon::try_new(outer.clone(), [outside_hole]),
        Err(GeodesicRegionError::HoleOutsideRegion { .. })
    ));

    let hole_a = GeodesicRing::try_new(
        &surface,
        [
            on_sphere(&surface, 0.5, 0.0, 1.0),
            on_sphere(&surface, 0.0, 0.5, 1.0),
            on_sphere(&surface, -0.5, 0.0, 1.0),
            on_sphere(&surface, 0.0, -0.5, 1.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    let hole_b = GeodesicRing::try_new(
        &surface,
        [
            on_sphere(&surface, 0.2, 0.0, 1.0),
            on_sphere(&surface, 0.0, 0.2, 1.0),
            on_sphere(&surface, -0.2, 0.0, 1.0),
            on_sphere(&surface, 0.0, -0.2, 1.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    // hole_b nested inside hole_a ⇒ overlapping hole interiors.
    assert!(matches!(
        GeodesicPolygon::try_new(outer, [hole_a, hole_b]),
        Err(GeodesicRegionError::IntersectingHoles { .. })
    ));

    let island = GeodesicPolygon::try_new(
        GeodesicRing::try_new(
            &surface,
            [
                on_sphere(&surface, 0.4, 0.0, 1.0),
                on_sphere(&surface, 0.0, 0.4, 1.0),
                on_sphere(&surface, -0.4, 0.0, 1.0),
                on_sphere(&surface, 0.0, -0.4, 1.0),
            ],
            InteriorSelection::Oriented,
        )
        .unwrap(),
        [],
    )
    .unwrap();
    assert!(matches!(
        GeodesicMultiPolygon::try_new([island.clone(), island]),
        Err(GeodesicRegionError::OverlappingComponents { .. })
    ));
}

#[test]
fn nearly_antipodal_and_nearly_degenerate_edges() {
    let surface = sphere(1.0);
    let nearly = GeodesicRing::try_new(
        &surface,
        [
            point(1.0, 0.0, 0.0),
            on_sphere(&surface, -1.0, 0.05, 0.0),
            point(0.0, 0.0, 1.0),
        ],
        InteriorSelection::Oriented,
    );
    // Slightly off antipodal should succeed and classify.
    let ring = nearly.unwrap();
    assert!(ring.signed_solid_angle().abs() > 0.0);

    let dup = GeodesicRing::try_new(
        &surface,
        [
            point(1.0, 0.0, 0.0),
            point(1.0, 0.0, 0.0),
            point(0.0, 1.0, 0.0),
        ],
        InteriorSelection::Oriented,
    );
    assert!(matches!(
        dup,
        Err(GeodesicRegionError::DegenerateEdge { .. }
            | GeodesicRegionError::DuplicateVertex { .. })
    ));
}

#[test]
fn antipodal_belt_contains_equatorial_antipodes() {
    // Longitude/latitude vertices (degrees). The Oriented belt contains both
    // (0°, 0°) and (180°, 0°) — antipodal interior points that defeat angle-sum
    // cell selection.
    let surface = sphere(1.0);
    let verts = [
        (-30.0_f64, -10.0),
        (90.0, -10.0),
        (210.0, -10.0),
        (210.0, 10.0),
        (90.0, 10.0),
        (-30.0, 10.0),
    ]
    .map(|(lon_deg, lat_deg): (f64, f64)| {
        let lon = lon_deg.to_radians();
        let lat = lat_deg.to_radians();
        point(lat.cos() * lon.cos(), lat.cos() * lon.sin(), lat.sin())
    });
    let ring = GeodesicRing::try_new(&surface, verts, InteriorSelection::Oriented).unwrap();
    assert_eq!(
        ring.classify(&point(1.0, 0.0, 0.0)).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        ring.classify(&point(-1.0, 0.0, 0.0)).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        ring.classify(&point(0.0, 0.0, 1.0)).unwrap(),
        PointClassification::Exterior
    );
}

#[test]
fn northern_hemisphere_rejects_reversed_polar_hole() {
    // A CW polar ring has Oriented interior covering most of the sphere; its
    // vertices lie in the northern hemisphere, but the selected hole interior
    // does not. Containment must reject that configuration.
    let surface = sphere(1.0);
    let outer = northern_hemisphere(&surface);
    let reversed_polar = GeodesicRing::try_new(
        &surface,
        [
            on_sphere(&surface, 1.0, 0.0, 2.0),
            on_sphere(&surface, 0.0, -1.0, 2.0),
            on_sphere(&surface, -1.0, 0.0, 2.0),
            on_sphere(&surface, 0.0, 1.0, 2.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    // Sanity: Oriented interior of the reversed polar ring contains the south pole.
    assert_eq!(
        reversed_polar.classify(&point(0.0, 0.0, -1.0)).unwrap(),
        PointClassification::Interior
    );
    assert!(matches!(
        GeodesicPolygon::try_new(outer, [reversed_polar]),
        Err(GeodesicRegionError::HoleOutsideRegion { .. })
    ));
}

#[test]
fn multipolygon_geometric_area_sums_absolute_components() {
    // Southern hemisphere via Complement of the CCW equator square, plus a
    // northern octant. Geometric area must be 2π + π/2 = 5π/2, not |2π − π/2|.
    let surface = sphere(1.0);
    let south = GeodesicPolygon::try_new(
        GeodesicRing::try_new(
            &surface,
            [
                point(1.0, 0.0, 0.0),
                point(0.0, 1.0, 0.0),
                point(-1.0, 0.0, 0.0),
                point(0.0, -1.0, 0.0),
            ],
            InteriorSelection::Complement,
        )
        .unwrap(),
        [],
    )
    .unwrap();
    let octant = GeodesicPolygon::try_new(
        GeodesicRing::try_new(
            &surface,
            [
                point(1.0, 0.0, 0.0),
                point(0.0, 1.0, 0.0),
                point(0.0, 0.0, 1.0),
            ],
            InteriorSelection::Oriented,
        )
        .unwrap(),
        [],
    )
    .unwrap();
    let multi = GeodesicMultiPolygon::try_new([south, octant]).unwrap();
    close(
        multi.geometric_solid_angle(),
        2.5 * core::f64::consts::PI,
        1.0,
    );
    close(
        multi.surface_area().value(),
        2.5 * core::f64::consts::PI,
        1.0,
    );
    // Oriented sum cancels; geometric measure must not follow |sum|.
    assert!((multi.signed_solid_angle().abs() - 1.5 * core::f64::consts::PI).abs() < 1e-12);
}

#[test]
fn complementary_ring_areas_sum_to_full_sphere() {
    let surface = sphere(2.0);
    let oriented = northern_hemisphere(&surface);
    let complement = GeodesicRing::try_new(
        &surface,
        [
            point(2.0, 0.0, 0.0),
            point(0.0, 2.0, 0.0),
            point(-2.0, 0.0, 0.0),
            point(0.0, -2.0, 0.0),
        ],
        InteriorSelection::Complement,
    )
    .unwrap();
    close(
        oriented.geometric_solid_angle() + complement.geometric_solid_angle(),
        4.0 * core::f64::consts::PI,
        1.0,
    );
    close(
        oriented.surface_area().value() + complement.surface_area().value(),
        4.0 * core::f64::consts::PI * 4.0,
        4.0,
    );
}

#[test]
fn f32_scalar_hemisphere() {
    let surface = Sphere::<(), Axes, Meter, f32>::try_new((), Quantity::new(1.0)).unwrap();
    let ring = GeodesicRing::try_new(
        &surface,
        [
            Position::new(1.0f32, 0.0, 0.0),
            Position::new(0.0f32, 1.0, 0.0),
            Position::new(-1.0f32, 0.0, 0.0),
            Position::new(0.0f32, -1.0, 0.0),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    assert!((ring.signed_solid_angle() - core::f32::consts::TAU).abs() < 1e-5);
    assert_eq!(
        ring.classify(&Position::new(0.0f32, 0.0, 1.0)).unwrap(),
        PointClassification::Interior
    );
}

#[test]
fn thin_rectangle_does_not_invert_membership() {
    let s = sphere(1.0);
    let vertices = [
        (-0.2, -0.00001),
        (0.2, -0.00001),
        (0.2, 0.00001),
        (-0.2, 0.00001),
    ];
    for shift in 0..4 {
        let ring = GeodesicRing::try_new(
            &s,
            (0..4).map(|i| {
                let (x, y) = vertices[(i + shift) % 4];
                on_sphere(&s, x, y, 1.0)
            }),
            InteriorSelection::Oriented,
        )
        .unwrap();
        assert_eq!(
            ring.classify(&point(0.0, 0.0, 1.0)).unwrap(),
            PointClassification::Interior
        );
        assert_eq!(
            ring.classify(&on_sphere(&s, 0.0, 0.01, 1.0)).unwrap(),
            PointClassification::Exterior
        );
    }
}

#[test]
fn island_inside_hole_is_valid() {
    let s = sphere(1.0);
    let cap = |r: f64| {
        GeodesicRing::try_new(
            &s,
            [(-r, -r), (r, -r), (r, r), (-r, r)].map(|(x, y)| on_sphere(&s, x, y, 1.0)),
            InteriorSelection::Oriented,
        )
        .unwrap()
    };
    // The old outer witness is just inside the first edge, inside this cavity.
    let outer = cap(0.5);
    let hole = cap(0.4999);
    let island = GeodesicPolygon::try_new(cap(0.4998), []).unwrap();
    let annulus = GeodesicPolygon::try_new(outer, [hole]).unwrap();
    let multi = GeodesicMultiPolygon::try_new([annulus, island]).unwrap();
    assert_eq!(
        multi.classify(&point(0.0, 0.0, 1.0)).unwrap(),
        PointClassification::Interior
    );
}

#[test]
fn rejects_vertex_on_nonadjacent_edge() {
    let s = sphere(1.0);
    let vertices = [(-1., 0.), (1., 0.), (1., 1.), (0., 0.), (-1., 1.)];
    assert!(matches!(
        GeodesicRing::try_new(
            &s,
            vertices.map(|(x, y)| on_sphere(&s, x, y, 1.0)),
            InteriorSelection::Oriented
        ),
        Err(GeodesicRegionError::SelfIntersectingRing { .. })
    ));
}

#[test]
fn resolves_nearly_antipodal_edge_above_angular_allowance() {
    let s = sphere(1.0);
    let ring = GeodesicRing::try_new(
        &s,
        [
            point(1., 0., 0.),
            on_sphere(&s, -1., 1e-8, 0.),
            point(0., 0., 1.),
        ],
        InteriorSelection::Oriented,
    );
    assert!(ring.is_ok(), "{ring:?}");
}

fn check_rotated_nearly_antipodal_edges<S: Transcendental>(gaps: [S; 2]) {
    let s = Sphere::<(), Axes, Meter, S>::try_new((), Quantity::new(S::ONE)).unwrap();
    let cast = S::from_f64;
    let on_surface = |[x, y, z]: [S; 3]| s.project_radially(&Position::new(x, y, z)).unwrap();
    for (axis, angle) in [
        ([1.0, 2.0, 3.0], 0.7),
        ([-3.0, 1.0, 2.0], -1.1),
        ([2.0, -4.0, 1.0], 2.3),
    ] {
        let rotation =
            Rotation3::from_axis_angle(axis.map(cast), Quantity::new(cast(angle))).unwrap();
        let vertex = |v| on_surface(rotation.apply_array(v));
        for gap in gaps {
            let ring = GeodesicRing::try_new(
                &s,
                [
                    vertex([S::ONE, S::ZERO, S::ZERO]),
                    vertex([cast(-1.0), gap, S::ZERO]),
                    vertex([S::ZERO, S::ZERO, S::ONE]),
                ],
                InteriorSelection::Oriented,
            )
            .unwrap();
            let [a, b, c] = core::array::from_fn(|i| ring.vertex_directions()[i].as_array());
            // A positive combination lies on the minor arc of the stored endpoints.
            // Normalize their sum before forming the second, asymmetric combination.
            let midpoint = Direction::<Axes, S>::from_array(core::array::from_fn(|i| a[i] + b[i]))
                .unwrap()
                .as_array();
            for sample in [midpoint, core::array::from_fn(|i| a[i] + midpoint[i])] {
                assert_eq!(
                    ring.classify(&on_surface(sample)).unwrap(),
                    PointClassification::Boundary,
                    "axis {axis:?}, angle {angle}, antipodal gap {gap}"
                );
            }
            for (offset, expected) in [
                (0.01, PointClassification::Interior),
                (-0.01, PointClassification::Exterior),
            ] {
                let query = on_surface(core::array::from_fn(|i| midpoint[i] + cast(offset) * c[i]));
                assert_eq!(
                    ring.classify(&query).unwrap(),
                    expected,
                    "axis {axis:?}, angle {angle}, antipodal gap {gap}, offset {offset}"
                );
            }
            assert_eq!(
                ring.classify(&on_surface(midpoint.map(|x| S::ZERO - x)))
                    .unwrap(),
                PointClassification::Exterior
            );
        }
    }
}

#[test]
fn rotated_nearly_antipodal_boundaries_f32() {
    check_rotated_nearly_antipodal_edges([1e-4_f32, 64.0 * f32::EPSILON]);
}

#[test]
fn rotated_nearly_antipodal_boundaries_f64() {
    check_rotated_nearly_antipodal_edges([1e-8_f64, 64.0 * f64::EPSILON]);
}

#[test]
fn shared_hole_boundary_accepts_island_but_not_overlapping_fill() {
    let s = sphere(1.0);
    let cap = |r: f64| {
        GeodesicRing::try_new(
            &s,
            [(-r, -r), (r, -r), (r, r), (-r, r)].map(|(x, y)| on_sphere(&s, x, y, 1.0)),
            InteriorSelection::Oriented,
        )
        .unwrap()
    };
    let annulus = GeodesicPolygon::try_new(cap(0.7), [cap(0.3)]).unwrap();
    let island = GeodesicPolygon::try_new(cap(0.3), []).unwrap();
    assert!(GeodesicMultiPolygon::try_new([annulus.clone(), island]).is_ok());
    let overlapping = GeodesicPolygon::try_new(cap(0.4), []).unwrap();
    assert!(matches!(
        GeodesicMultiPolygon::try_new([annulus, overlapping]),
        Err(GeodesicRegionError::OverlappingComponents { .. })
    ));
}

#[test]
fn f32_thin_region_membership() {
    let s = Sphere::<(), Axes, Meter, f32>::try_new((), Quantity::new(1.0)).unwrap();
    let p = |x, y| s.project_radially(&Position::new(x, y, 1.0)).unwrap();
    let ring = GeodesicRing::try_new(
        &s,
        [
            p(-0.2, -0.0001),
            p(0.2, -0.0001),
            p(0.2, 0.0001),
            p(-0.2, 0.0001),
        ],
        InteriorSelection::Oriented,
    )
    .unwrap();
    assert_eq!(
        ring.classify(&p(0., 0.)).unwrap(),
        PointClassification::Interior
    );
    assert_eq!(
        ring.classify(&p(0., 0.01)).unwrap(),
        PointClassification::Exterior
    );
}
