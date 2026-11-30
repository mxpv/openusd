//! Implicit shapes: each USD shape's attributes, one to one, under a schema
//! named after its Hydra prim type, in the sorted order of UsdImaging's
//! mapped data source. Shapes are not converted to meshes.

use crate::hd::tokens::implicit as t;
use crate::hd::tokens::prim_type as p;
use crate::usd_imaging::table::{Member, TableAdapter};

/// The adapter of `Sphere` prims.
pub const SPHERE: TableAdapter = shape(p::SPHERE, &[Member::Attr(t::RADIUS, "radius")]);
/// The adapter of `Cube` prims.
pub const CUBE: TableAdapter = shape(p::CUBE, &[Member::Attr(t::SIZE, "size")]);
/// The adapter of `Cone` prims.
pub const CONE: TableAdapter = shape(p::CONE, AXIS_HEIGHT_RADIUS);
/// The adapter of `Cylinder` prims.
pub const CYLINDER: TableAdapter = shape(p::CYLINDER, AXIS_HEIGHT_RADIUS);
/// The adapter of `Cylinder_1` prims, a cylinder with a radius per end.
pub const CYLINDER_1: TableAdapter = shape(p::CYLINDER, AXIS_HEIGHT_RADII);
/// The adapter of `Capsule` prims.
pub const CAPSULE: TableAdapter = shape(p::CAPSULE, AXIS_HEIGHT_RADIUS);
/// The adapter of `Capsule_1` prims, a capsule with a radius per end.
pub const CAPSULE_1: TableAdapter = shape(p::CAPSULE, AXIS_HEIGHT_RADII);
/// The adapter of `Plane` prims.
pub const PLANE: TableAdapter = shape(
    p::PLANE,
    &[
        Member::Attr(t::AXIS, "axis"),
        Member::Attr(t::DOUBLE_SIDED, "doubleSided"),
        Member::Attr(t::LENGTH, "length"),
        Member::Attr(t::WIDTH, "width"),
    ],
);

/// A cone's, cylinder's or capsule's members.
const AXIS_HEIGHT_RADIUS: &[Member] = &[
    Member::Attr(t::AXIS, "axis"),
    Member::Attr(t::HEIGHT, "height"),
    Member::Attr(t::RADIUS, "radius"),
];

/// A cylinder's or capsule's members, with a radius per end.
const AXIS_HEIGHT_RADII: &[Member] = &[
    Member::Attr(t::AXIS, "axis"),
    Member::Attr(t::HEIGHT, "height"),
    Member::Attr(t::RADIUS_BOTTOM, "radiusBottom"),
    Member::Attr(t::RADIUS_TOP, "radiusTop"),
];

/// A shape's adapter: its members under a schema named after its Hydra
/// prim type.
const fn shape(prim_type: &'static str, members: &'static [Member]) -> TableAdapter {
    TableAdapter {
        prim_type,
        schema: prim_type,
        members,
    }
}
