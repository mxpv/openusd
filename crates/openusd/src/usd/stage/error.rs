//! The error a stage-tier edit fails with.

use crate::{pcp, sdf, tf, ts, usd};

use super::EditTargetArc;

/// Errors raised by [`Stage`](super::Stage)'s authoring methods.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum StageAuthoringError {
    /// A path argument failed to parse.
    #[error(transparent)]
    Parse(#[from] sdf::PathParseError),

    /// No prim composes at the path, so there is nothing to author against:
    /// a prim-handle setter never conjures a prim (C++ `UsdPrim` setters on
    /// an invalid prim).
    #[error("no prim composes at {path}")]
    PrimNotValid {
        /// The path nothing composes at.
        path: sdf::Path,
    },

    /// The path lies inside an instancing prototype (`/__Prototype_N`), a
    /// composed namespace nothing authors into (C++ `_ValidateEditPrim`:
    /// "authoring to an instancing prototype is not allowed").
    #[error("authoring to an instancing prototype is not allowed: {path}")]
    PrototypeEdit {
        /// The prototype path the edit named.
        path: sdf::Path,
    },

    /// The path is an instance proxy — a view into a prototype through an
    /// instance — so an opinion authored there would compose nowhere
    /// (C++ `_ValidateEditPrim`: "authoring to an instance proxy is not
    /// allowed").
    #[error("authoring to an instance proxy is not allowed: {path}")]
    InstanceProxyEdit {
        /// The instance-proxy path the edit named.
        path: sdf::Path,
    },
    /// A relationship target or attribute connection names a prototype, or
    /// an object within one, which no layer can name (C++
    /// `UsdRelationship::_GetTargetForAuthoring`: "Cannot target a prototype
    /// or an object within a prototype").
    #[error("a target cannot name a prototype or an object within one: {path}")]
    PrototypeTarget {
        /// The target as given.
        path: sdf::Path,
    },

    /// The layer at the current edit target rejected the authoring call.
    #[error(transparent)]
    Layer(sdf::AuthoringError),

    /// A value does not fit the attribute's declared type, or the declaration
    /// itself is unusable — whether the composed declaration said so, before
    /// the write, or the edit target's own, as the spec was written. Every
    /// path into this error lifts the layer tier's
    /// [`AuthoringError::ValueType`](sdf::AuthoringError::ValueType) here, so
    /// there is one variant to match.
    #[error(transparent)]
    ValueType(#[from] sdf::ValueTypeError),

    /// A spline cannot be retimed into the edit target's layer time.
    #[error(transparent)]
    Spline(#[from] ts::Error),

    /// The edit-target layer declares the attribute as a type that does not
    /// agree with the composed one, so writing the composed-type value would
    /// leave the layer inconsistent with its own declaration.
    #[error(transparent)]
    LocalTypeConflict(Box<TypeConflict>),

    /// The edit target, or a declaration it would copy, holds a property of
    /// the other kind at the path: an attribute where a relationship was asked
    /// for, or the reverse.
    #[error("{path} is a {found} spec where a {expected} spec was expected")]
    SpecKindMismatch {
        /// The property path.
        path: sdf::Path,
        /// The kind the call needed.
        expected: sdf::SpecType,
        /// The kind found instead.
        found: sdf::SpecType,
    },

    /// The field is authored only through its dedicated, validated setter,
    /// never through the generic metadata calls.
    #[error("field {field} is authored through its own setter, not as metadata")]
    ReservedField {
        /// The refused field.
        field: &'static str,
    },

    /// A [`sdf::LayerSink`] rejected the staged edit from its
    /// [`before_commit`](sdf::LayerSink::before_commit), so the whole edit rolled
    /// back.
    #[error(transparent)]
    Rejected(#[from] sdf::sink::Error),

    /// A composed-stage query needed to route or validate the authoring call failed.
    #[error(transparent)]
    Composition(pcp::QueryError),

    /// The prim's schemas reject the API schema being applied.
    #[error(transparent)]
    Schema(#[from] usd::ApplyApiError),

    /// A name argument is not a legal identifier for what it names.
    #[error("invalid {what} {name:?}: must be a valid identifier")]
    InvalidIdentifier {
        /// The offending name.
        name: String,
        /// What the name was for.
        what: &'static str,
    },

    /// The named layer is not present in this stage's layer graph.
    #[error("layer {layer:?} is not in the stage")]
    LayerNotFound {
        /// The offending layer's identifier.
        layer: String,
    },

    /// The edit target moved while a [`StageEdit`](crate::usd::StageEdit) was
    /// open. Every queued property resolved its spec path, its value and its
    /// sample time through the target the batch planned against, so committing
    /// them through another one would write them somewhere else.
    #[error("the edit target moved while the batch was open")]
    EditTargetMoved,

    /// A property planned on one stage was handed to another stage's
    /// [`StageEdit`](crate::usd::StageEdit), which has none of that stage's
    /// layers to write it to.
    #[error("property {path} belongs to another stage than the batch")]
    EditOfAnotherStage {
        /// The property's path on its own stage.
        path: sdf::Path,
    },

    /// A prim operation queued in a [`StageEdit`](crate::usd::StageEdit) would
    /// change the schema of a prim a queued property was planned against, or
    /// a property was planned against a schema the batch has since changed.
    /// The property's declaration came from the schema the commit would not
    /// leave.
    #[error("a queued property under {path} was planned against a schema the batch changes")]
    PlannedTypeChanged {
        /// The prim whose schema changed.
        path: sdf::Path,
    },

    /// A [`StageEdit`](crate::usd::StageEdit) cannot tell what the prim at
    /// `path` composes to: a spec the batch queued revives a culled arc target
    /// its composition reads, which only rebuilding the prim's index answers.
    #[error("the effect of the batch's queued specs on {path} cannot be planned")]
    PlannedEffectUnknown {
        /// The prim the batch cannot plan against.
        path: sdf::Path,
    },

    /// A change made outside a [`StageEdit`](crate::usd::StageEdit) while it
    /// was open — a commit, a muting or load-rule change — moved a prim the
    /// batch had read, so its plans no longer hold.
    #[error("{path} changed while the batch was open")]
    PlanStale {
        /// The prim that changed.
        path: sdf::Path,
    },

    /// A [`StageEdit`](crate::usd::StageEdit) was given the same property
    /// twice. Each queued property resolves its declaration before the batch
    /// opens, so a second plan for one property would be resolved against a
    /// stage the first has not changed yet.
    #[error("property {path} appears more than once in the batch")]
    DuplicateProperty {
        /// The repeated property's path.
        path: sdf::Path,
    },

    /// A [`Stage::batch_edit`](super::Stage::batch_edit) named the same layer
    /// more than once. Each layer in a batch is opened with a single mutable
    /// edit view, so a repeat would alias it.
    #[error("layer {layer:?} appears more than once in the batch")]
    DuplicateLayer {
        /// The repeated layer's identifier.
        layer: String,
    },

    /// No composition arc of the requested kind authors a spec on the prim, so
    /// no arc-based edit target can be built for it.
    #[error("prim {path} has no {arc:?} arc to author into")]
    NoArcNode {
        /// The prim path the arc target was requested for.
        path: sdf::Path,
        /// The arc kind that was requested.
        arc: EditTargetArc,
    },

    /// The edit target was built against a different stage's composition and
    /// cannot be applied here.
    #[error("edit target belongs to a different stage")]
    EditTargetWrongStage,

    /// An arc edit target's captured authoring stack cannot be resolved on this
    /// stage: a layer in its source chain failed to load, so the (possibly
    /// contextual) stack it authors into cannot be composed here. Authoring
    /// into a substitute stack would land opinions in the wrong members, so the
    /// call fails instead.
    #[error("edit target authoring stack unavailable: layer {layer:?} cannot be loaded")]
    EditTargetStackUnavailable {
        /// Identifier of the source-chain layer that could not be loaded.
        layer: String,
    },

    /// The path being authored falls outside the current edit target's mapping
    /// co-domain, so it cannot be translated to a layer-local spec path. The
    /// local and variant edit targets map every path (their mapping carries an
    /// identity catch-all), so this arises for arc-based targets with a
    /// restricted domain — authoring a path the arc does not reach, or
    /// replaying a [`Diff`](crate::usd::Diff) one of whose paths the target
    /// cannot express.
    #[error("path {path} is outside the current edit target")]
    OutsideEditTarget {
        /// The path that could not be mapped, in the namespace it was
        /// presented in (composed stage namespace, or the diff's own layer
        /// namespace for [`Stage::apply_diff`](super::Stage::apply_diff)).
        path: sdf::Path,
    },

    /// An edit target is asked of a variant set that selects no variant on
    /// its prim, so there is no variant to author into.
    #[error("variant set {set:?} on {prim} selects no variant")]
    NoVariantSelection {
        /// The prim.
        prim: sdf::Path,
        /// The variant set.
        set: String,
    },

    /// Stage-level metadata (the time-code range and rates) resolves only from
    /// the root and session layers (session over root), so it can be authored
    /// only when the current edit target is one of them. Mirrors C++
    /// `UsdStage`, which authors into the edit-target layer when it is the root
    /// or session layer and warns otherwise — authoring elsewhere would write
    /// an opinion stage-metadata resolution never reads.
    #[error("stage metadata can only be authored on the root or session layer, not edit-target layer {layer:?}")]
    StageMetadataTarget {
        /// The current edit target's layer identifier.
        layer: String,
    },

    /// The layers' store refused the edit, or a read it made, most often
    /// because an edit of the stage's layers was already in progress or a
    /// [`sdf::LayerGuard`] borrows the layer ([`sdf::LayerError::Busy`]). An
    /// edit's own failure is not this variant.
    #[error(transparent)]
    Registry(sdf::LayerError),
}

/// The payload of [`StageAuthoringError::LocalTypeConflict`]: which
/// declaration composition found and which the edit-target layer holds.
#[derive(Debug, thiserror::Error)]
#[error("{path} composes as {effective} but the edit-target layer declares it {local}")]
pub struct TypeConflict {
    /// The attribute path.
    pub path: sdf::Path,
    /// The composed declaration the value was validated against.
    pub effective: tf::Token,
    /// The edit-target layer's own declaration.
    pub local: tf::Token,
}

/// Lifts a value-type failure to its own stage variant and keeps every other
/// layer failure under [`Layer`](StageAuthoringError::Layer).
impl From<sdf::AuthoringError> for StageAuthoringError {
    fn from(error: sdf::AuthoringError) -> Self {
        match error {
            sdf::AuthoringError::ValueType(error) => Self::ValueType(error),
            other => Self::Layer(other),
        }
    }
}

impl From<sdf::DataError> for StageAuthoringError {
    fn from(error: sdf::DataError) -> Self {
        Self::Layer(error.into())
    }
}

impl From<sdf::SpecError> for StageAuthoringError {
    fn from(error: sdf::SpecError) -> Self {
        Self::Layer(error.into())
    }
}

impl From<sdf::EditError> for StageAuthoringError {
    fn from(error: sdf::EditError) -> Self {
        match error {
            sdf::EditError::Author(e) => Self::from(e),
            sdf::EditError::Rejected(e) => Self::Rejected(e),
        }
    }
}

/// A query's store refusal is [`Registry`](StageAuthoringError::Registry), as
/// an edit's is, and a field it fails to decode is
/// [`Layer`](StageAuthoringError::Layer), as a direct read's is; its other
/// failures are [`Composition`](StageAuthoringError::Composition).
impl From<pcp::QueryError> for StageAuthoringError {
    fn from(error: pcp::QueryError) -> Self {
        match error {
            pcp::QueryError::Layer(e) => Self::from(*e),
            pcp::QueryError::Data(e) => Self::from(*e),
            other => Self::Composition(other),
        }
    }
}

/// An edit's own failure and a field that fails to decode keep their stage
/// variants; the layer registry's refusal of the edit is
/// [`Registry`](StageAuthoringError::Registry).
impl From<sdf::LayerError> for StageAuthoringError {
    fn from(error: sdf::LayerError) -> Self {
        match error {
            sdf::LayerError::Edit(e) => Self::from(e),
            sdf::LayerError::Data(e) => Self::from(e),
            other => Self::Registry(other),
        }
    }
}
