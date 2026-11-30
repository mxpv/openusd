//! The `mesh` data of `Mesh` prims: topology, subdivision scheme and tags,
//! and sidedness, as UsdImaging's mesh data source: only the topology's
//! arrays are flagged time-varying, and a topology or subdivision tag edit
//! dirties its whole container.

use crate::hd::tokens::mesh as t;
use crate::hd::tokens::prim_type;
use crate::usd_imaging::table::{Member, TableAdapter};

/// The adapter of `Mesh` prims.
pub const MESH: TableAdapter = TableAdapter {
    prim_type: prim_type::MESH,
    schema: t::MESH,
    members: MEMBERS,
};

const MEMBERS: &[Member] = &[
    Member::Nested(
        t::TOPOLOGY,
        &[
            Member::Attr(t::FACE_VERTEX_COUNTS, "faceVertexCounts"),
            Member::Attr(t::FACE_VERTEX_INDICES, "faceVertexIndices"),
            Member::Attr(t::HOLE_INDICES, "holeIndices"),
            Member::Unflagged(t::ORIENTATION, "orientation"),
        ],
    ),
    Member::Unflagged(t::SUBDIVISION_SCHEME, "subdivisionScheme"),
    Member::Nested(
        t::SUBDIVISION_TAGS,
        &[
            Member::Unflagged(t::INTERPOLATE_BOUNDARY, "interpolateBoundary"),
            Member::Unflagged(t::FACE_VARYING_LINEAR_INTERPOLATION, "faceVaryingLinearInterpolation"),
            Member::Unflagged(t::TRIANGLE_SUBDIVISION_RULE, "triangleSubdivisionRule"),
            Member::Unflagged(t::CORNER_INDICES, "cornerIndices"),
            Member::Unflagged(t::CORNER_SHARPNESSES, "cornerSharpnesses"),
            Member::Unflagged(t::CREASE_INDICES, "creaseIndices"),
            Member::Unflagged(t::CREASE_LENGTHS, "creaseLengths"),
            Member::Unflagged(t::CREASE_SHARPNESSES, "creaseSharpnesses"),
        ],
    ),
    Member::Unflagged(t::DOUBLE_SIDED, "doubleSided"),
];
