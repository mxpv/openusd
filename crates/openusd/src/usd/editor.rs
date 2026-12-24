//! Stage-level namespace editing, the Rust port of C++ `UsdNamespaceEditor`
//! (`pxr/usd/usd/namespaceEditor.h`).
//!
//! [`NamespaceEditor`] renames, reparents, and deletes prims and properties on
//! a composed [`Stage`], fixing up everything that points at the moved or
//! deleted objects — relationship targets, attribute connections, and internal
//! references / inherits / specializes — and authoring relocates when a
//! prim's opinions arrive across a reference or payload arc. A relocate moves
//! prims alone, so a property with an opinion across an arc below the edit
//! target is refused
//! ([`PropertyAcrossArc`](NamespaceEditError::PropertyAcrossArc)).
//!
//! Unlike C++, which applies one edit at a time, edits batch: each staging call
//! appends to an ordered queue and [`apply`](NamespaceEditor::apply) commits the
//! whole batch. The batch is sequential — a later edit sees the result of the
//! earlier ones, so `move /A → /B` then `delete /B/Child` resolves naturally.
//! This falls out of the atomic copy-on-write staging: structural ops stage in
//! each layer's overlay, whose reads already reflect the prior edits, and all
//! layers commit together once the batch authors cleanly.
//!
//! The current edit target selects one of two authoring shapes. An identity
//! target on the local root layer stack authors across the stack's layers, as
//! C++ does: it moves local specs directly and synthesizes `layerRelocates` for
//! content that arrives across a reference or payload arc. A variant or
//! cross-arc edit target authors into the layer stack it writes to — the
//! referenced asset's stack for an arc target, the root stack for a variant —
//! in that target's namespace, with each edit path mapped through the target: a
//! variant move lands at the `{set=sel}` paths, a cross-arc move edits the
//! shared source layer.
//!
//! A mapped target edits whatever its own layer stack can reach. Content with a
//! spec in that stack moves or deletes directly across the stack's layers;
//! content arriving across an arc nested below the target has no spec to move,
//! so the editor synthesizes a `layerRelocates` pair into the target's stack (in
//! the target's namespace) — the only stack where, per spec §10.3.2.6, that
//! relocate takes effect. Two sources cannot be expressed that way and are
//! rejected ([`RequiresRelocate`](NamespaceEditError::RequiresRelocate)): one
//! that also composes from a layer stack the target does not own — a stronger
//! override above a reference target, or a sibling arc — and one arriving
//! across an arc inside a variant, which no relocate can name. A move onto a
//! destination already occupied on the composed stage collides
//! ([`DestinationExists`](NamespaceEditError::DestinationExists)) rather than
//! silently merging.
//!
//! In both shapes the structural move is `sdf::move_spec`, which moves each
//! record beneath the source as it is held, the paths its fields hold left as
//! authored, and removes the source; the fixup then rewrites those paths. A
//! rename returns the new name to the old one's place in the owner's child
//! list. A
//! reparent removes the ancestors of its source it leaves as inert `over`s in
//! each layer it moved the source out of, as C++ applies each reparent under
//! `SdfCleanupEnabler`, so a later edit in the batch finds no spec there to
//! move or delete. The fixup remaps embedded paths in place through
//! [`Value::filter_map_paths`](crate::vt::Value::filter_map_paths), preserving
//! list-op structure rather than flattening opinions. The local-stack fixup
//! remaps in stage namespace; the mapped fixup lifts each path to stage
//! namespace, follows the batch's moves, then maps it back into the target
//! layer's namespace.

use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::ops::ControlFlow;

use super::composition::{CompositionHooks, StackPin};
use super::sink::Renamed;
use super::{EditTarget, Prim, Stage, StageAuthoringError};
use crate::{Result, pcp, sdf, tf, vt};

/// Batches namespace edits — prim/property renames, reparents, and deletes —
/// and applies them to a [`Stage`] with full target/connection/reference fixup.
/// Mirrors C++ `UsdNamespaceEditor`.
///
/// Stage an edit with one of the staging methods, then [`apply`](Self::apply)
/// (or check feasibility first with [`can_apply`](Self::can_apply)). A
/// successful [`apply`](Self::apply) clears the queue.
pub struct NamespaceEditor {
    stage: Stage,
    edits: Vec<NamespaceEdit>,
}

/// One staged namespace edit. Paths are in composed stage namespace and are
/// interpreted after the edits queued before them. `kind` is fixed by the
/// staging method (a prim or a property edit) and the paths are validated
/// against it, so a prim path passed to a property method is rejected.
enum NamespaceEdit {
    /// Remove the object (prim or property) at `path` and its namespace
    /// descendants.
    Delete { path: sdf::Path, kind: ObjectKind },
    /// Move the object at `src` (and its descendants) to `dst`.
    Move {
        src: sdf::Path,
        dst: sdf::Path,
        kind: ObjectKind,
    },
}

/// Whether a staged edit targets a prim or a property. The staging method fixes
/// this, and each edit path is checked to be of the matching kind.
#[derive(Clone, Copy, PartialEq)]
enum ObjectKind {
    Prim,
    Property,
}

impl ObjectKind {
    /// Whether `path` is of this kind — a property path for `Property`, a
    /// non-property (prim) path for `Prim`.
    fn matches(self, path: &sdf::Path) -> bool {
        path.is_property() == (self == ObjectKind::Property)
    }
}

impl NamespaceEdit {
    /// The path the edit reads from — the move source or the deletion target.
    fn source(&self) -> &sdf::Path {
        match self {
            NamespaceEdit::Delete { path, .. } => path,
            NamespaceEdit::Move { src, .. } => src,
        }
    }
}

/// Errors raised while staging, validating, or applying a namespace edit.
#[derive(Debug, thiserror::Error)]
pub enum NamespaceEditError {
    /// [`apply`](NamespaceEditor::apply) was called with no edits staged.
    #[error("no namespace edits staged")]
    NoEdits,

    /// A source path is not an absolute prim or property path.
    #[error("source path {0} is not an absolute prim or property path")]
    InvalidSource(sdf::Path),

    /// A destination path is not a valid absolute object path.
    #[error("destination path {0} is not a valid absolute object path")]
    InvalidDestination(sdf::Path),

    /// An edit targets the pseudo-root, which cannot be renamed or deleted.
    #[error("cannot namespace-edit the pseudo-root")]
    PseudoRoot,

    /// Nothing is composed at a source path (accounting for the edits queued
    /// before it).
    #[error("nothing composed at the source path {0}")]
    SourceNotFound(sdf::Path),

    /// An object already exists at a destination path.
    #[error("an object already exists at the destination {0}")]
    DestinationExists(sdf::Path),

    /// The batch cannot be expressed as a valid relocate set: deleting a
    /// cross-arc prim would orphan a descendant an earlier edit relocated out of
    /// it, or the synthesized relocates violate Pcp's structural/conflict rules.
    /// USD relocates cannot represent the requested namespace, so the batch is
    /// rejected rather than authored as relocates Pcp would silently drop.
    #[error("the requested edits cannot be represented as valid relocates (at {0})")]
    UnrepresentableRelocateBatch(sdf::Path),

    /// A destination is the source itself or a descendant of it, so the move
    /// would nest a subtree inside itself.
    #[error("destination {dst} is the source or a descendant of {src}")]
    DestinationUnderSource {
        /// The move's source path.
        src: sdf::Path,
        /// The move's destination path.
        dst: sdf::Path,
    },

    /// An edit path is the wrong namespace kind for the operation — a prim path
    /// passed to a property edit, or a property path to a prim edit.
    #[error("path is the wrong namespace kind for this edit (prim vs property)")]
    KindMismatch,

    /// An edit against a mapped (variant or cross-arc) edit target cannot be
    /// expressed through the target's own layer stack: the source composes from
    /// a layer stack the target does not own — a stronger override above a
    /// reference target, or a sibling arc — so a direct edit would leave it
    /// composed and no relocate the target's stack can carry would suppress it.
    /// Content arriving across an arc nested below the target is realized by a
    /// synthesized relocate, except inside a variant, where this is raised: a
    /// relocate path cannot hold a variant selection.
    #[error("the edit at {0} would need a relocate the current edit target cannot author")]
    RequiresRelocate(sdf::Path),

    /// A property edit would leave opinions that arrive across a composition
    /// arc below the edit target, which only a relocate could move, and
    /// relocates move prims alone. C++ refuses the same edits on the root
    /// layer stack, the one target it edits.
    #[error("the property at {0} composes opinions across a composition arc, which relocates cannot move")]
    PropertyAcrossArc(sdf::Path),

    /// A composed-stage query needed to validate or apply an edit failed.
    #[error(transparent)]
    Composition(pcp::QueryError),

    /// Authoring the edit onto a layer failed.
    #[error(transparent)]
    Stage(#[from] StageAuthoringError),
}

impl From<sdf::sink::Error> for NamespaceEditError {
    fn from(error: sdf::sink::Error) -> Self {
        NamespaceEditError::Stage(StageAuthoringError::Rejected(error))
    }
}

/// A query's store refusal and a field it fails to decode take the stage's
/// variants, as an edit's do (see [`StageAuthoringError`]'s conversion).
impl From<pcp::QueryError> for NamespaceEditError {
    fn from(error: pcp::QueryError) -> Self {
        match error {
            pcp::QueryError::Layer(_) | pcp::QueryError::Data(_) => Self::Stage(error.into()),
            other => Self::Composition(other),
        }
    }
}

impl From<sdf::LayerError> for NamespaceEditError {
    fn from(error: sdf::LayerError) -> Self {
        NamespaceEditError::Stage(error.into())
    }
}

impl NamespaceEditor {
    /// Create an editor with an empty edit queue targeting `stage`.
    pub fn new(stage: &Stage) -> Self {
        Self {
            stage: stage.clone(),
            edits: Vec::new(),
        }
    }

    /// Stage a move of the prim at `old` to `new`. Mirrors C++
    /// `MovePrimAtPath`.
    pub fn move_prim(
        &mut self,
        old: impl sdf::IntoPath,
        new: impl sdf::IntoPath,
    ) -> Result<&mut Self, sdf::PathParseError> {
        Ok(self.push_move(sdf::try_into_path(old)?, sdf::try_into_path(new)?, ObjectKind::Prim))
    }

    /// Stage a move of the property at `old` to `new`. Mirrors C++
    /// `MovePropertyAtPath`.
    pub fn move_property(
        &mut self,
        old: impl sdf::IntoPath,
        new: impl sdf::IntoPath,
    ) -> Result<&mut Self, sdf::PathParseError> {
        Ok(self.push_move(sdf::try_into_path(old)?, sdf::try_into_path(new)?, ObjectKind::Property))
    }

    /// Stage a deletion of the prim at `path`. Mirrors C++ `DeletePrimAtPath`.
    pub fn delete_prim(&mut self, path: impl sdf::IntoPath) -> Result<&mut Self, sdf::PathParseError> {
        Ok(self.push_delete(sdf::try_into_path(path)?, ObjectKind::Prim))
    }

    /// Stage a deletion of the property at `path`. Mirrors C++
    /// `DeletePropertyAtPath`.
    pub fn delete_property(&mut self, path: impl sdf::IntoPath) -> Result<&mut Self, sdf::PathParseError> {
        Ok(self.push_delete(sdf::try_into_path(path)?, ObjectKind::Property))
    }

    fn push_move(&mut self, src: sdf::Path, dst: sdf::Path, kind: ObjectKind) -> &mut Self {
        self.edits.push(NamespaceEdit::Move { src, dst, kind });
        self
    }

    fn push_delete(&mut self, path: sdf::Path, kind: ObjectKind) -> &mut Self {
        self.edits.push(NamespaceEdit::Delete { path, kind });
        self
    }

    /// Stage a rename of `prim` to the sibling name `new_name`. Mirrors C++
    /// `RenamePrim`.
    pub fn rename_prim(&mut self, prim: &Prim, new_name: &str) -> Result<&mut Self, NamespaceEditError> {
        let src = prim.path().clone();
        let parent = src.parent().ok_or(NamespaceEditError::PseudoRoot)?;
        let dst = parent
            .append_child(new_name)
            .map_err(|_| NamespaceEditError::InvalidDestination(src.clone()))?;
        Ok(self.push_move(src, dst, ObjectKind::Prim))
    }

    /// Stage a reparent of `prim` under `new_parent`, keeping its name. Mirrors
    /// C++ `ReparentPrim`.
    pub fn reparent_prim(&mut self, prim: &Prim, new_parent: &Prim) -> Result<&mut Self, NamespaceEditError> {
        let name = prim.path().name().ok_or(NamespaceEditError::PseudoRoot)?.to_owned();
        self.reparent_prim_with_name(prim, new_parent, &name)
    }

    /// Stage a reparent of `prim` under `new_parent`, renaming it to `new_name`.
    /// Mirrors C++ `ReparentPrim` with a new name.
    pub fn reparent_prim_with_name(
        &mut self,
        prim: &Prim,
        new_parent: &Prim,
        new_name: &str,
    ) -> Result<&mut Self, NamespaceEditError> {
        let src = prim.path().clone();
        let dst = new_parent
            .path()
            .append_child(new_name)
            .map_err(|_| NamespaceEditError::InvalidDestination(src.clone()))?;
        Ok(self.push_move(src, dst, ObjectKind::Prim))
    }

    /// Check whether [`apply`](Self::apply) would succeed, without changing the
    /// stage. Mirrors C++ `CanApplyEdits`. This runs the same path as
    /// [`apply`](Self::apply) but always rolls the transactions back, so any
    /// error surfaces here exactly as it would there.
    pub fn can_apply(&self) -> Result<(), NamespaceEditError> {
        self.execute(false)
    }

    /// Apply every staged edit to the stage's local layer stack, fixing up
    /// targets / connections / internal references and authoring relocates for
    /// prims composed across an arc. On success the edit queue is cleared.
    /// Mirrors C++ `ApplyEdits`.
    ///
    /// The whole batch is atomic: the edits stage into every affected layer's
    /// overlay in order, and the layers commit together only once every one has
    /// authored cleanly. An authoring error rolls every layer back, so a failed
    /// apply leaves the stage exactly as it was. This atomicity is only against
    /// authoring errors,
    /// not a database-style guarantee: a layer's backing
    /// [`AbstractData`](sdf::AbstractData) can be any implementation (an
    /// in-memory store, `CrateData`, a custom backend), and committing a staged
    /// edit into it is not assumed to itself be atomic or recoverable.
    ///
    /// When the batch touches more than one layer, the single
    /// [`CommittedChange`](super::CommittedChange) delivered to
    /// [`after_commit`](super::StageSink::after_commit) carries each layer's
    /// change record ([`layer_changes`](super::CommittedChange::layer_changes)),
    /// so a [`ReplayStage`](super::ReplayStage) records one forward diff per
    /// edited layer and an [`UndoStage`](super::UndoStage) one inverse per
    /// layer.
    pub fn apply(&mut self) -> Result<(), NamespaceEditError> {
        self.execute(true)?;
        self.edits.clear();
        Ok(())
    }

    /// Stage the batch onto the local layer stack as one atomic multi-layer edit.
    /// Runs in two phases. First a [`NamespaceProjection`] replays the batch over
    /// the composed pre-batch namespace to settle the cross-arc facts the staged
    /// overlays cannot see — whether each source/destination resolves to content
    /// realized by a relocate — and to build the relocate plan; this must finish
    /// before the layer graph is borrowed mutably, since composition queries and
    /// layer mutation cannot borrow the stage at once. Then each edit stages in
    /// order against every affected layer, combining its projected facts with the
    /// staged overlays (which reflect the prior edits), embedded paths are
    /// remapped, and the relocates authored. The layers either commit together
    /// (driving one composition-invalidation cycle) or — when `commit` is false —
    /// roll back for a dry run. The shared path behind
    /// [`can_apply`](Self::can_apply) and [`apply`](Self::apply).
    ///
    /// Any failure — an invalid edit or an authoring error — rolls every layer
    /// back, so a failed batch leaves the stage untouched and the cache valid. A
    /// dry run runs this same path, so [`can_apply`](Self::can_apply) reports an
    /// error exactly as
    /// [`apply`](Self::apply) would hit it.
    fn execute(&self, commit: bool) -> Result<(), NamespaceEditError> {
        if self.edits.is_empty() {
            return Err(NamespaceEditError::NoEdits);
        }
        match self.plan()? {
            BatchPlan::LocalStack {
                layer_ids,
                seeds,
                relocates,
                per_edit,
            } => self.execute_local_stack(commit, layer_ids, seeds, relocates, per_edit),
            BatchPlan::Mapped {
                pin,
                target,
                per_edit,
                stack_layer_ids,
                seeds,
                relocates,
            } => self.execute_mapped(commit, pin, &target, per_edit, stack_layer_ids, seeds, relocates),
        }
    }

    /// Stage the batch into the local root layer stack: direct structural moves
    /// and deletes at the composed (stage == spec) paths across the local
    /// layers it writes, embedded-path fixup, and synthesized relocates for
    /// content that arrives across an arc. The identity-target authoring shape
    /// behind [`execute`](Self::execute).
    fn execute_local_stack(
        &self,
        commit: bool,
        layer_ids: Vec<pcp::LayerId>,
        seeds: HashMap<pcp::LayerId, sdf::RelocateList>,
        relocate_plan: RelocateStackPlan,
        mut plan: Vec<EditPlan>,
    ) -> Result<(), NamespaceEditError> {
        let resolved = relocate_plan.resolve(seeds)?;
        let written = self.local_writes(&layer_ids, &resolved)?;
        let renamed = self.renamed(commit, &written, |path| Some(path.clone()))?;
        let moves = self.edits.iter().zip(&mut plan).filter_map(|(edit, plan)| match edit {
            NamespaceEdit::Move { dst, .. } => Some((dst, &mut plan.occupied)),
            NamespaceEdit::Delete { .. } => None,
        });
        self.mark_held_outside(&layer_ids, &written, moves)?;
        // TODO(perf): `local_writes` scans the stack layers holding no source
        // and no relocate change for embedded paths before any edit is
        // validated, and the fixup below scans the written layers again.
        // Collecting every rewrite for a layer written for its fixup alone
        // would let the transaction skip rescanning it.
        self.stage
            .author_layers_txn(&written, None, commit, renamed, |ids, edits| {
                for (edit, plan) in self.edits.iter().zip(&plan) {
                    apply_edit(edits, edit, plan)?;
                }
                for (id, layer) in ids.iter().zip(edits.iter_mut()) {
                    fixup_embedded_paths(layer, &self.edits)?;
                    // The plan is the sole authority for relocates; the generic
                    // fixup above leaves them alone.
                    if let Some(next) = resolved.change_for(*id) {
                        layer.set_relocates(next).map_err(StageAuthoringError::Layer)?;
                    }
                }
                Ok(())
            })
            .map(|_changed| ())
    }

    /// Stage the batch into the layer a variant or cross-arc edit target writes
    /// to, in that target's namespace, across the target's own layer stack. Each
    /// edit's paths are mapped through the target ([`MappedEdit`]); a directly
    /// reachable source moves or deletes as a spec edit in the target layer, and
    /// a source arriving across an arc nested below the target is realized by a
    /// relocate synthesized into the target's layer stack
    /// ([`RelocateStackPlan`], resolved per stack layer). Embedded paths are
    /// fixed up through the lift-then-map chain on the stack layers. The mapped
    /// authoring shape behind [`execute`](Self::execute).
    ///
    /// The whole batch — spec moves, relocates, and fixups — commits together as
    /// one atomic transaction over the stack layers it writes (or dry-runs for
    /// [`can_apply`](Self::can_apply)). An edit whose source composes from a
    /// layer stack the target does not own is rejected by
    /// [`plan_mapped`](Self::plan_mapped) before staging, since no relocate in
    /// the target's stack can express it.
    #[allow(clippy::too_many_arguments)] // The mapped plan's parts, moved in whole.
    fn execute_mapped(
        &self,
        commit: bool,
        pin: StackPin<'_>,
        target: &EditTarget,
        mut per_edit: Vec<MappedEdit>,
        stack_layer_ids: Vec<pcp::LayerId>,
        seeds: HashMap<pcp::LayerId, sdf::RelocateList>,
        relocates: RelocateStackPlan,
    ) -> Result<(), NamespaceEditError> {
        let resolved = relocates.resolve(seeds)?;
        let written = self.mapped_writes(&stack_layer_ids, &resolved, target, &per_edit)?;
        let moves = per_edit.iter_mut().filter_map(|mapped| {
            let MappedEdit { dst, occupied, .. } = mapped;
            Some((dst.as_ref()?, occupied))
        });
        self.mark_held_outside(&stack_layer_ids, &written, moves)?;
        let renamed = self.renamed(commit, &written, |path| target.map_to_spec_path(path))?;
        // The reads are done: the edit's end may sweep the stack once it no
        // longer holds the transaction's layers.
        drop(pin);

        // TODO(perf): as in `execute_local_stack`, the embedded paths are
        // scanned before validation and again in the fixup.
        self.stage
            .author_layers_txn(&written, Some(target.map_function()), commit, renamed, |ids, edits| {
                for mapped in &per_edit {
                    apply_mapped_edit(edits, mapped)?;
                }
                for (id, layer) in ids.iter().zip(edits.iter_mut()) {
                    fixup_mapped_paths(layer, target, &self.edits)?;
                    // The plan owns relocates; the generic fixup leaves them alone.
                    if let Some(next) = resolved.change_for(*id) {
                        layer.set_relocates(next).map_err(StageAuthoringError::Layer)?;
                    }
                }
                Ok(())
            })
            .map(|_changed| ())
    }

    /// The properties the batch renames in place, for the notice that names
    /// them ([`ObjectsChanged::renamed_properties`]), or `None` unless the
    /// edit commits, a sink asks for that notice and the batch renames one.
    ///
    /// Each property the batch renames in place ([`renamed_in_place`]) is
    /// named by its stage path before the batch and the name the batch
    /// leaves it with. So is each composed property reading the spec
    /// `site` gives for that path in one of `layers`, the layers the batch
    /// writes, at its own path (C++ `UsdNamespaceEditor` gathering the
    /// dependent namespace edits), when the batch leaves its prim where it
    /// is.
    ///
    /// TODO: C++ also moves the dependent prims' own specs of a renamed
    /// property (`PcpGatherDependentNamespaceEdits`), so the property it names
    /// at a dependent composes at the new name alone. The editor moves only
    /// the specs at the edited path, and a dependent holding its own opinion
    /// keeps the old name too. Whether a dependent's prim stays is judged by
    /// projecting it through the batch's own edits, so a prim that goes with
    /// another the batch moves or deletes (`/Alias/R` when `/Alias`
    /// references `/Parent` and the batch deletes `/Parent/R`) is still named.
    ///
    /// [`ObjectsChanged::renamed_properties`]: super::ObjectsChanged::renamed_properties
    fn renamed(
        &self,
        commit: bool,
        layers: &[pcp::LayerId],
        site: impl Fn(&sdf::Path) -> Option<sdf::Path>,
    ) -> Result<Option<Renamed>, NamespaceEditError> {
        if !commit || !self.stage.wants_objects() {
            return Ok(None);
        }
        let mut renamed = renamed_in_place(&self.edits);
        if renamed.is_empty() {
            return Ok(None);
        }
        let (at, sites): (Vec<usize>, Vec<(sdf::Path, sdf::Path)>) = (renamed.iter().enumerate())
            .filter_map(|(i, (origin, _))| Some((i, (origin.clone(), site(origin)?))))
            .unzip();
        // Property edits leave every prim where it is.
        let prim_edits = self.edits.iter().any(|edit| !edit.source().is_property());
        let stays = |prim: &sdf::Path| !prim_edits || project_path(prim, &self.edits).as_ref() == Some(prim);
        let found = self.stage.property_dependents(layers, &sites, stays)?;
        // A property the batch renames itself keeps the name it gives it.
        let own: sdf::PathSet = match found.is_empty() {
            true => sdf::PathSet::default(),
            false => renamed.iter().map(|(origin, _)| origin.clone()).collect(),
        };
        for (i, path) in found {
            if !own.contains(&path) {
                let name = renamed[at[i]].1.clone();
                renamed.push((path, name));
            }
        }
        renamed.sort_unstable();
        renamed.dedup();
        Ok(Some(renamed.into()))
    }
    /// Resolve the current edit target into a [`BatchPlan`], the read-only first
    /// half of [`execute`](Self::execute) shared with
    /// [`layers_to_edit`](Self::layers_to_edit). An identity local-stack target
    /// plans direct authoring plus relocate synthesis
    /// ([`plan_local_stack`](Self::plan_local_stack)); a variant or cross-arc
    /// target plans direct mapped authoring ([`plan_mapped`](Self::plan_mapped)).
    /// Runs before the layer graph is borrowed mutably for staging: composition
    /// queries and layer mutation cannot borrow the stage at once.
    fn plan(&self) -> Result<BatchPlan<'_>, NamespaceEditError> {
        let edit_target = self.stage.edit_target_layer_id()?;
        let layer_ids = self.stage.root_stack_layer_ids();
        let target = self.stage.edit_target();
        // An identity mapping into a local-stack layer authors at the composed
        // (stage == spec) paths verbatim, so the batch can move local specs
        // directly and synthesize relocates for cross-arc content. Any other
        // target is single-layer and mapped: every path goes through the target
        // and only directly reachable content is edited.
        if layer_ids.contains(&edit_target) && target.map_function().is_identity() {
            self.plan_local_stack(layer_ids, edit_target)
        } else {
            self.plan_mapped(edit_target, target)
        }
    }

    /// Plan the identity local-stack authoring shape: seed every local-stack
    /// layer's relocates and evolve them through the edits, deciding per edit
    /// whether its source and destination resolve to cross-arc content.
    fn plan_local_stack(
        &self,
        layer_ids: Vec<pcp::LayerId>,
        edit_target: pcp::LayerId,
    ) -> Result<BatchPlan<'_>, NamespaceEditError> {
        // `seeds` (per layer) is the baseline each layer's final list is compared
        // against; the plan tracks per-occurrence freshness so validation blames
        // only the pairs this batch created or changed.
        let seeds = seed_relocates(&self.stage.layer_view()?, &layer_ids);
        let projection = NamespaceProjection::new(&self.stage);
        let mut relocates = RelocateStackPlan::new(&layer_ids, &seeds, edit_target);
        let mut per_edit: Vec<EditPlan> = Vec::with_capacity(self.edits.len());
        // TODO(perf): each edit replays the growing `earlier` prefix through
        // `cross_arc_facts`/`occupied` (premove/project over all prior edits),
        // making the projection work O(edits^2); a forward cumulative path
        // projection would make it linear if batches ever grow large.
        for (i, edit) in self.edits.iter().enumerate() {
            validate_edit_shape(edit)?;
            let earlier = &self.edits[..i];
            if projection.property_across_arc(edit.source(), earlier)? {
                return Err(NamespaceEditError::PropertyAcrossArc(edit.source().clone()));
            }
            let entry = match edit {
                NamespaceEdit::Move { src, dst, .. } => {
                    let occupied = projection.occupied(dst, earlier)?;
                    let (present, masks) = projection.cross_arc_facts(src, earlier)?;
                    if present && masks {
                        return Err(NamespaceEditError::UnrepresentableRelocateBatch(src.clone()));
                    }
                    relocates.record_move(src, dst, present)?;
                    EditPlan { present, occupied }
                }
                NamespaceEdit::Delete { path, .. } => {
                    let (present, masks) = projection.cross_arc_facts(path, earlier)?;
                    if present && masks {
                        return Err(NamespaceEditError::UnrepresentableRelocateBatch(path.clone()));
                    }
                    relocates.record_delete(path, present)?;
                    EditPlan {
                        present,
                        occupied: false,
                    }
                }
            };
            per_edit.push(entry);
        }
        Ok(BatchPlan::LocalStack {
            layer_ids,
            seeds,
            relocates,
            per_edit,
        })
    }

    /// Plan the mapped authoring shape for a variant or cross-arc `target`:
    /// translate each edit's paths into the target layer's namespace, rejecting a
    /// move endpoint the target cannot express
    /// ([`StageAuthoringError::OutsideEditTarget`]), classify each source against
    /// the edit-target node's subtree, and evolve a [`RelocateStackPlan`] over the
    /// target's own layer stack for the sources that need a relocate.
    ///
    /// The target writes into one layer stack — its own. A source's contributing
    /// opinions are reachable through that stack when they sit at or below the
    /// edit-target node ([`NamespaceProjection::target_facts`]): a spec in the
    /// target's own stack moves directly, and content arriving across an arc
    /// nested below the target is realized by a relocate synthesized into the
    /// target's stack (in target namespace). A source that also composes from a
    /// layer stack the target does not own — a stronger override above a
    /// reference target, or a sibling arc — cannot be expressed through the
    /// target's stack and is rejected
    /// ([`RequiresRelocate`](NamespaceEditError::RequiresRelocate)), as is one
    /// that needs a relocate inside a variant. Per spec §10.3.2.6 a relocate
    /// only takes effect in the stack where its bringing-in arc is authored, so
    /// authoring it anywhere else would not relink composition.
    fn plan_mapped(&self, layer_id: pcp::LayerId, target: EditTarget) -> Result<BatchPlan<'_>, NamespaceEditError> {
        self.stage.settle()?;
        let map = |path: &sdf::Path| {
            target
                .map_to_spec_path(path)
                .ok_or_else(|| NamespaceEditError::Stage(StageAuthoringError::OutsideEditTarget { path: path.clone() }))
        };
        // The target authors into its own layer stack; seed the relocate plan
        // from that stack's existing pairs, under one graph borrow.
        // Pinned while the plan and the batch read the stage, which may sweep
        // stacks: the plan carries the pin.
        let pin = self
            .stage
            .mapped_target_stack(layer_id)
            .map_err(NamespaceEditError::Stage)?;
        let stack_id = pin.id();
        let (stack_layer_ids, seeds) = {
            let layers = self.stage.layer_view()?;
            let ids = layers.distinct_members(stack_id);
            let seeds = seed_relocates(&layers, &ids);
            (ids, seeds)
        };
        let projection = NamespaceProjection::new(&self.stage);
        let mut relocates = RelocateStackPlan::new(&stack_layer_ids, &seeds, layer_id);
        let mut per_edit: Vec<MappedEdit> = Vec::with_capacity(self.edits.len());
        // The edits planned so far, in the target's namespace.
        let mut mapped_earlier: Vec<NamespaceEdit> = Vec::with_capacity(self.edits.len());
        // TODO(perf): like `plan_local_stack`, each edit rebuilds the composed
        // index for its source prim (`target_facts` clones the cached index) and
        // replays the growing `earlier` prefix, making the projection work
        // O(edits^2); a forward cumulative path projection would make it linear.
        for (i, edit) in self.edits.iter().enumerate() {
            validate_edit_shape(edit)?;
            let earlier = &self.edits[..i];
            let stage_src = edit.source().clone();
            let src = map(&stage_src)?;
            let composed = self.stage.has_spec(&stage_src)?;
            let facts = projection.target_facts(&stage_src, earlier, &mapped_earlier, stack_id, &target)?;
            // A contributor in a layer stack the target does not own survives a
            // direct edit and cannot be relocated from the target's stack.
            if facts.outside {
                return Err(NamespaceEditError::RequiresRelocate(stage_src));
            }
            // A masking relocate target cannot be moved or deleted as one
            // relocate: doing so reveals the masked plain content at the old path.
            if facts.masks {
                return Err(NamespaceEditError::UnrepresentableRelocateBatch(stage_src));
            }
            if facts.property_below {
                return Err(NamespaceEditError::PropertyAcrossArc(stage_src));
            }
            // A prim arriving across an arc below the target needs a relocate,
            // whose paths hold no variant selection; a property is moved or
            // deleted directly.
            let relocated = facts.below_target;
            if relocated && src.has_variant_selection() {
                return Err(NamespaceEditError::RequiresRelocate(stage_src));
            }
            let (dst, occupied, mapped) = match edit {
                NamespaceEdit::Move { dst, kind, .. } => {
                    let mapped_dst = map(dst)?;
                    let occupied = projection.occupied(dst, earlier)?;
                    relocates.record_move(&src, &mapped_dst, relocated)?;
                    let mapped = NamespaceEdit::Move {
                        src: src.clone(),
                        dst: mapped_dst.clone(),
                        kind: *kind,
                    };
                    (Some(mapped_dst), occupied, mapped)
                }
                NamespaceEdit::Delete { kind, .. } => {
                    relocates.record_delete(&src, relocated)?;
                    let mapped = NamespaceEdit::Delete {
                        path: src.clone(),
                        kind: *kind,
                    };
                    (None, false, mapped)
                }
            };
            mapped_earlier.push(mapped);
            per_edit.push(MappedEdit {
                stage_src,
                src,
                dst,
                composed,
                occupied,
                relocated,
            });
        }
        Ok(BatchPlan::Mapped {
            pin,
            target,
            per_edit,
            stack_layer_ids,
            seeds,
            relocates,
        })
    }

    /// The identifiers of the layers a successful apply would write, which its
    /// transaction takes: of the local stack, or of a mapped target's own
    /// stack. A layer holding a spec at a source path (the structural move or
    /// delete), one whose `layerRelocates` the batch would change — including a
    /// sublayer whose relocate follows a moved or deleted prim — or one whose
    /// embedded paths the fixup rewrites, or whose fixup scan fails.
    ///
    /// The counterpart of C++ `GetLayersToEdit`, which returns only the layers
    /// holding a spec at a source path, and an empty list, with a coding error,
    /// for a batch that cannot apply. This reports the layers the batch's
    /// relocates and fixup write too, and lists them for a batch whose edits
    /// would fail while staging.
    pub fn layers_to_edit(&self) -> Result<Vec<String>, NamespaceEditError> {
        if self.edits.is_empty() {
            return Ok(Vec::new());
        }
        // TODO(perf): this preflight runs the full `plan()` — composed-index
        // builds and relocate analysis per edit — because the evolved relocates
        // decide which layers' `layerRelocates` change. A future fast path could
        // skip the composition projection when no edit is cross-arc and no layer
        // authors relocates, leaving only the cheap per-layer spec scan. Such a
        // path must still settle the stage: `plan` reaches `root_stack_layer_ids`,
        // whose drain is what lets a dry run validate against composed state
        // (`Stage::author_layers_txn` does not drain for a dry run).
        // The pin, for a mapped target, keeps its stack through the names'
        // lookup below.
        let (ids, _pin) = match self.plan()? {
            BatchPlan::LocalStack {
                layer_ids,
                seeds,
                relocates,
                ..
            } => (self.local_writes(&layer_ids, &relocates.resolve(seeds)?)?, None),
            // A mapped target authors into its own layer stack: any stack layer
            // holding the source (a spec move or delete), any whose relocates
            // change, and any whose embedded paths the mapped fixup rewrites.
            BatchPlan::Mapped {
                pin,
                target,
                stack_layer_ids,
                seeds,
                relocates,
                per_edit,
            } => (
                self.mapped_writes(&stack_layer_ids, &relocates.resolve(seeds)?, &target, &per_edit)?,
                Some(pin),
            ),
        };
        let layers = self.stage.layer_view()?;
        Ok(ids
            .into_iter()
            .filter_map(|id| layers.try_identifier(id).map(str::to_owned))
            .collect())
    }

    /// The local-stack layers in `layer_ids` a successful apply writes (see
    /// [`touched_layers`](Self::touched_layers)).
    fn local_writes(
        &self,
        layer_ids: &[pcp::LayerId],
        resolved: &ResolvedRelocates,
    ) -> Result<Vec<pcp::LayerId>, NamespaceEditError> {
        let sources: Vec<&sdf::Path> = self.edits.iter().map(NamespaceEdit::source).collect();
        self.touched_layers(layer_ids, resolved, &sources, |p| {
            Ok(project_value_path(p, &self.edits))
        })
    }

    /// The layers of a mapped target's stack in `layer_ids` a successful apply
    /// of `per_edit` writes (see [`touched_layers`](Self::touched_layers)).
    fn mapped_writes(
        &self,
        layer_ids: &[pcp::LayerId],
        resolved: &ResolvedRelocates,
        target: &EditTarget,
        per_edit: &[MappedEdit],
    ) -> Result<Vec<pcp::LayerId>, NamespaceEditError> {
        let sources: Vec<&sdf::Path> = per_edit.iter().map(|mapped| &mapped.src).collect();
        self.touched_layers(layer_ids, resolved, &sources, |p| {
            remap_embedded_path(p, target, &self.edits)
        })
    }

    /// Set each move's `occupied` flag in `moves` when a layer in `layer_ids`
    /// outside `written` holds a spec at its destination. The batch leaves
    /// such a layer as it is, so its spec blocks the move whatever the batch's
    /// earlier edits did.
    ///
    /// C++ `UsdNamespaceEditor` refuses a move onto a composed object
    /// (`GetObjectAtPath`) or onto a spec in a layer holding the source
    /// (`PcpGatherLayersToEditForSpecMove`). It lets a move land on a spec the
    /// stage does not compose (beneath an inactive prim, say) in a layer
    /// holding no source, merging the two; this refuses that move, as the
    /// staged check of the layers the batch writes refuses it in a layer
    /// written for a fixup or a relocate.
    fn mark_held_outside<'m>(
        &self,
        layer_ids: &[pcp::LayerId],
        written: &[pcp::LayerId],
        moves: impl IntoIterator<Item = (&'m sdf::Path, &'m mut bool)>,
    ) -> Result<(), NamespaceEditError> {
        let layers = self.stage.layer_view()?;
        let outside: Vec<&sdf::Layer> = layer_ids
            .iter()
            .filter(|id| !written.contains(id))
            .filter_map(|&id| layers.try_layer(id))
            .collect();
        for (dst, occupied) in moves {
            *occupied |= outside.iter().any(|layer| layer.data().has_spec(dst));
        }
        Ok(())
    }

    /// The layers in `layer_ids`, in order, a successful apply would write:
    /// one holding a spec at any path in `sources` (a structural move or
    /// delete), one whose `layerRelocates` the batch would change (`resolved`),
    /// or one whose embedded paths the fixup `rewrite` would rewrite (a
    /// relationship/connection/internal-reference target into a moved or deleted
    /// object, even with no source spec of its own). The batch's transaction
    /// takes these layers alone, so a borrow of another layer of the stack does
    /// not stop it, and every write the transaction makes has its test here.
    /// A layer whose fixup scan fails is counted, so the transaction's fixup
    /// reports the failure after the batch's edits validate.
    // TODO(perf): each layer is independent — the spec scan, the relocate
    // comparison, and the embedded-path scan can run in parallel.
    fn touched_layers(
        &self,
        layer_ids: &[pcp::LayerId],
        resolved: &ResolvedRelocates,
        sources: &[&sdf::Path],
        rewrite: impl Fn(&sdf::Path) -> Result<Option<sdf::Path>, NamespaceEditError>,
    ) -> Result<Vec<pcp::LayerId>, NamespaceEditError> {
        let layers = self.stage.layer_view()?;
        let mut result = Vec::new();
        for &id in layer_ids {
            let Some(layer) = layers.try_layer(id) else { continue };
            let touches = sources.iter().any(|src| layer.data().has_spec(src))
                || resolved.changed(id)
                || layer_fixup_touches(layer.data(), &rewrite);
            if touches {
                result.push(id);
            }
        }
        Ok(result)
    }
}

/// The read-only result of [`NamespaceEditor::plan`], one variant per authoring
/// shape. Consumed by `execute` to validate and stage, and by `layers_to_edit`
/// to report which layers a successful apply would write.
enum BatchPlan<'a> {
    /// An identity local-stack target: the local-stack layer ids, each layer's
    /// seed relocates, the evolved relocate stack plan, and the per-edit
    /// cross-arc facts.
    LocalStack {
        layer_ids: Vec<pcp::LayerId>,
        seeds: HashMap<pcp::LayerId, sdf::RelocateList>,
        relocates: RelocateStackPlan,
        per_edit: Vec<EditPlan>,
    },
    /// A variant or cross-arc target: the layer it writes to, that target
    /// (carrying the namespace mapping), the batch edits translated into the
    /// target layer's namespace, and — for content arriving across an arc nested
    /// below the target — the relocate plan over the target's own layer stack
    /// (its member layer ids and their seed relocates) that realizes those
    /// edits. A pure direct move authors no relocates, leaving the plan a no-op.
    /// `pin` keeps the target's stack from the stack sweep until the batch's
    /// reads are done.
    Mapped {
        pin: StackPin<'a>,
        target: EditTarget,
        per_edit: Vec<MappedEdit>,
        stack_layer_ids: Vec<pcp::LayerId>,
        seeds: HashMap<pcp::LayerId, sdf::RelocateList>,
        relocates: RelocateStackPlan,
    },
}

/// One batch edit translated into a mapped target layer's namespace. A move
/// moves the source spec subtree to the destination; a delete (`dst` is
/// `None`) removes the source spec. When `relocated`, the source's content
/// arrives across an arc nested below the edit target, so a synthesized
/// relocate (authored separately into the target's layer stack) realizes
/// the edit and the structural op authors nothing for it.
struct MappedEdit {
    /// The edit's source path in composed stage namespace, for error reporting.
    stage_src: sdf::Path,
    /// The source spec path in the target layer's namespace — a move source or
    /// a deletion target.
    src: sdf::Path,
    /// The destination spec path for a move, `None` for a delete.
    dst: Option<sdf::Path>,
    /// Whether the source composes on the stage before the batch, separating a
    /// source that arrives across a deeper arc (and would need a relocate) from
    /// one that is simply absent.
    composed: bool,
    /// Whether a composed object already occupies the move destination on the
    /// stage (a referenced or otherwise cross-arc occupant the target layer's
    /// overlay alone cannot see), or a target-stack layer the batch does not
    /// write holds a spec there. Always `false` for a delete.
    occupied: bool,
    /// Whether the edit is realized by a relocate synthesized into the target's
    /// own layer stack — content arriving across an arc nested below the edit
    /// target, which has no spec in the target's stack to move directly. The
    /// structural op may author nothing yet the source still counts as present.
    relocated: bool,
}

impl MappedEdit {
    /// The error for a source the structural op could not author and that no
    /// synthesized relocate realizes: a composed source thus reaches the stage
    /// only from a layer stack the target cannot author into
    /// ([`RequiresRelocate`](NamespaceEditError::RequiresRelocate)); an uncomposed
    /// one is simply missing ([`SourceNotFound`](NamespaceEditError::SourceNotFound)).
    fn unreachable_source(&self) -> NamespaceEditError {
        if self.composed {
            NamespaceEditError::RequiresRelocate(self.stage_src.clone())
        } else {
            NamespaceEditError::SourceNotFound(self.stage_src.clone())
        }
    }
}

/// Answers composed-namespace questions the staged layer overlays cannot.
///
/// A referenced or payload prim has no local spec, and relocates take effect
/// only on recomposition — which does not happen between the edits of a batch —
/// so the overlays alone cannot tell whether a source composes or a destination
/// is occupied after the earlier edits. Each query replays the edit prefix
/// against the pre-batch `stage`, mapping a path back to its pre-batch location
/// and confirming the content still lands there.
struct NamespaceProjection<'a> {
    stage: &'a Stage,
}

impl<'a> NamespaceProjection<'a> {
    fn new(stage: &'a Stage) -> Self {
        Self { stage }
    }

    /// The cross-arc facts for a move or delete of `path` after the `earlier`
    /// edits, read from one composed-index build.
    ///
    /// `realized` is whether the edit must be realized by a relocate: its opinion
    /// arrives across an arc rooted away from `path`, so it has no local spec of
    /// its own to move. `masks` is whether `path` is a relocate target that also
    /// masks its own direct ancestral content — content composed directly at
    /// `path` (through a plain arc) that a relocate happens to shadow. Moving or
    /// deleting such a path would reveal the masked content, leaving `path` still
    /// composed, so the edit cannot be expressed as a single relocate and the
    /// batch is rejected. In the composed index the relocated-in content sits
    /// under a `Relocate` arc while the masked content reaches `path` through a
    /// plain arc; both kinds present means a masking relocate target. Property
    /// paths are never realized by a relocate.
    fn cross_arc_facts(&self, path: &sdf::Path, earlier: &[NamespaceEdit]) -> Result<(bool, bool), NamespaceEditError> {
        if path.is_property() {
            return Ok((false, false));
        }
        let Some(origin) = projected_origin(path, earlier) else {
            return Ok((false, false));
        };
        let index = Prim::new(self.stage, origin.prim_path())
            .prim_index()
            .graph_composed()?;
        let facts = classify_source_nodes(&index, None);
        Ok((facts.realized, facts.masks))
    }

    /// Whether the property at `path`, after the `earlier` edits, composes an
    /// opinion from a node below the local stack's root node. False for a prim.
    fn property_across_arc(&self, path: &sdf::Path, earlier: &[NamespaceEdit]) -> Result<bool, NamespaceEditError> {
        if !path.is_property() {
            return Ok(false);
        }
        // The arcs are those of the prim holding the property now, which an
        // earlier edit may have moved the property onto.
        let Some(prim) = projected_origin(&path.prim_path(), earlier) else {
            return Ok(false);
        };
        let index = Prim::new(self.stage, prim).prim_index().graph_composed()?;
        let Some(root) = index.local_root() else {
            return Ok(false);
        };
        Ok(self.property_sites(&index, root, path, earlier)?.below)
    }

    /// Where the nodes of `index` other than `top` hold a spec for a property
    /// named as `property` is, in any layer of their stack (C++
    /// `_ProcessPropEditRequiresRelocates`, which asks it of the nodes below the
    /// edit target's node).
    ///
    /// `top` is the node the batch writes at, and `earlier` the batch's edits so
    /// far in the namespace of its layer stack. `index` is the one built before
    /// the batch, so a layer of that stack is read as those edits leave it:
    /// a node's site sits where they moved it, and holds the property they
    /// left there. That covers an internal reference or a local class an
    /// earlier edit renamed or deleted, or whose property it moved or deleted.
    // TODO: a site that held no spec before the batch has no node to read
    // here, so a prim an earlier edit moved onto the target of an internal
    // arc goes unseen, as it does in `occupied`. Seeing it needs the index
    // recomposed over the staged layers, or a per-layer projection of the
    // batch.
    // TODO(perf): each node holding the property walks its parent links, each
    // spec node collects its stack's distinct layers, and the caller has
    // already built the index under another borrow of the layers. One pass
    // over the nodes that carries each node's subtree membership, run under
    // the borrow the index is read with, would do this once per edit.
    fn property_sites(
        &self,
        index: &pcp::PrimIndex,
        top: pcp::NodeId,
        property: &sdf::Path,
        earlier: &[NamespaceEdit],
    ) -> Result<PropertySites, NamespaceEditError> {
        let mut sites = PropertySites::default();
        let Some((_, name)) = property.split_property() else {
            return Ok(sites);
        };
        let layers = self.stage.layer_view()?;
        let stack = index.node(top).layer_stack_id();
        // `all_nodes` leaves out the inert nodes, which contribute no spec.
        for node in index.all_nodes().filter(|node| node.id() != top && node.has_specs()) {
            // The node's own path keeps a variant selection, which its map
            // function drops.
            let Ok(unedited) = node.path().append_property(name) else {
                continue;
            };
            let members = layers.distinct_members(node.layer_stack_id());
            let written = |id: &pcp::LayerId| layers.stack_contains(stack, *id);
            // In a layer the batch writes: where the earlier edits left the
            // node's site, then the spec they left under that name, as the
            // path it has before the batch.
            let edited = members
                .iter()
                .any(written)
                .then(|| project_path(node.path(), earlier))
                .flatten()
                .and_then(|site| site.append_property(name).ok())
                .and_then(|spec| projected_origin(&spec, earlier));
            let held = members.iter().any(|id| {
                let spec = if written(id) { edited.as_ref() } else { Some(&unedited) };
                spec.is_some_and(|spec| layers.try_layer(*id).is_some_and(|layer| layer.data().has_spec(spec)))
            });
            if !held {
                continue;
            }
            // One walk up from the node ends at `top` for a node below it. A
            // site it passes on the written stack that an earlier edit
            // deleted drops the arc the node arrives across.
            let mut below = false;
            let mut severed = false;
            let mut current = index.parent(node.id());
            while let Some(id) = current {
                if id == top {
                    below = true;
                    break;
                }
                let above = index.node(id);
                severed |= above.layer_stack_id() == stack && project_path(above.path(), earlier).is_none();
                current = index.parent(id);
            }
            if severed {
                continue;
            }
            if below {
                sites.below = true;
            } else {
                sites.outside = true;
            }
        }
        Ok(sites)
    }

    /// Whether a composed object (prim or property) occupies `path` after the
    /// `earlier` edits and so blocks a move onto it. A destination an earlier
    /// edit vacated round-trips to a different path and is free. Catches
    /// composed-only occupants the staged per-layer check cannot see, including a
    /// property arriving across a reference.
    fn occupied(&self, path: &sdf::Path, earlier: &[NamespaceEdit]) -> Result<bool, NamespaceEditError> {
        // TODO: the projection reads the stage as it was before the batch, so an
        // over an earlier reparent leaves inert, which `move_spec` removes,
        // still occupies its path here and still counts as a local spec in
        // `cross_arc_facts`. Projecting that cleanup needs each contributing
        // layer's specs under the vacated parent after the earlier edits, a
        // per-layer projection of the batch this composed one does not make.
        let Some(origin) = projected_origin(path, earlier) else {
            return Ok(false);
        };
        Ok(self.stage.has_spec(&origin)?)
    }

    /// Classify the source at `path`, after the `earlier` edits, against the
    /// edit-target node N — the node a mapped `target` writes into. N is the node
    /// whose path is the source mapped into the target's namespace, found among
    /// the nodes on the target's own layer stack `stack`. The facts decide how a
    /// mapped edit can be authored: a contributor at or below N is reachable
    /// through the target's stack (a direct spec move for N's own content, a
    /// relocate for content arriving across an arc below N), while a contributor
    /// outside N's subtree cannot be expressed through that stack.
    ///
    /// Keying N on the mapped path, not merely the stack, separates N from a
    /// same-stack sibling: a variant target's node sits on the root stack
    /// alongside a direct root opinion at the same composed path, and only the
    /// mapped path (`/Prim{set=sel}child` vs `/Prim/child`) tells them apart — so
    /// the direct opinion is correctly flagged outside the variant N's reach.
    ///
    /// A spec node below N counts as cross-arc content
    /// ([`below_target`](TargetFacts::below_target)) only when it sits in a
    /// different layer stack than N: a local class or variant arc within N's own
    /// stack moves with N's specs and needs no relocate.
    ///
    /// A property is classified by the nodes holding a spec for it
    /// ([`property_sites`](Self::property_sites)), read after `mapped_earlier`,
    /// the `earlier` edits in the target's namespace. It is never a relocate
    /// target, so it neither masks nor counts as content below the target.
    fn target_facts(
        &self,
        path: &sdf::Path,
        earlier: &[NamespaceEdit],
        mapped_earlier: &[NamespaceEdit],
        stack: pcp::LayerStackId,
        target: &EditTarget,
    ) -> Result<TargetFacts, NamespaceEditError> {
        // For a property, the prim holding it now, which an earlier edit may
        // have moved it onto.
        let Some(prim) = projected_origin(&path.prim_path(), earlier) else {
            return Ok(TargetFacts::default());
        };
        let index = Prim::new(self.stage, prim.clone()).prim_index().graph_composed()?;
        let target_spec = target.map_to_spec_path(&prim);
        let target_node = target_spec.as_ref().and_then(|spec| {
            index
                .all_nodes()
                .find(|node| node.layer_stack_id() == stack && node.path() == spec)
                .map(|node| node.id())
        });
        let Some(target_node) = target_node else {
            // The target does not reach this prim; the source composes (if at
            // all) only through stacks the target cannot author, an outside
            // contributor the direct edit path resolves into a missing-source or
            // requires-relocate error.
            return Ok(TargetFacts {
                outside: index.all_nodes().any(|node| node.has_specs()),
                ..TargetFacts::default()
            });
        };
        if path.is_property() {
            // A property composes from the nodes holding a spec for it, which
            // a prim spec alone does not make a node.
            let sites = self.property_sites(&index, target_node, path, mapped_earlier)?;
            return Ok(TargetFacts {
                outside: sites.outside,
                property_below: sites.below,
                ..TargetFacts::default()
            });
        }
        let facts = classify_source_nodes(&index, Some(target_node));
        Ok(TargetFacts {
            below_target: facts.below_target,
            outside: facts.outside,
            property_below: false,
            masks: facts.masks,
        })
    }
}

/// How a mapped edit's source composes relative to the edit-target node N (see
/// [`NamespaceProjection::target_facts`]). The default — no contributor below or
/// outside N — is a source reached directly through the target's own stack.
#[derive(Default)]
struct TargetFacts {
    /// A spec-bearing node in N's subtree is brought in by an arc rooted above
    /// the prim (due to an ancestor): content nested below the target with no
    /// spec at the mapped path to move, realized by a relocate synthesized into
    /// the target's stack.
    below_target: bool,
    /// A spec-bearing node sits outside N's subtree — a stronger override in an
    /// ancestor stack, or a sibling arc — so the source composes from a layer
    /// stack the target does not own and cannot be expressed through it.
    outside: bool,
    /// The source is a relocate target that also masks plain ancestral content
    /// reached through an arc. Moving or deleting it would retarget or drop the
    /// relocate and reveal the masked content at the old path, leaving the prim
    /// composed, so no single relocate can express the edit (mirrors the
    /// local-stack `masks` rejection in `cross_arc_facts`).
    masks: bool,
    /// The source is a property with a spec in a node of N's subtree below N.
    property_below: bool,
}

/// Where a property's specs sit relative to the node a batch writes at (see
/// [`NamespaceProjection::property_sites`]).
#[derive(Default)]
struct PropertySites {
    /// A node in the subtree below the written node holds a spec.
    below: bool,
    /// A node outside the written node's subtree holds a spec.
    outside: bool,
}

/// The non-empty `layerRelocates` of each layer in `layer_ids`, keyed by layer:
/// the per-layer baseline a [`RelocateStackPlan`] seeds from and validation
/// compares each layer's evolved list against.
fn seed_relocates(layers: &pcp::LayerView<'_>, layer_ids: &[pcp::LayerId]) -> HashMap<pcp::LayerId, sdf::RelocateList> {
    let mut seeds: HashMap<pcp::LayerId, sdf::RelocateList> = HashMap::new();
    for id in layer_ids {
        let Some(layer) = layers.try_layer(*id) else { continue };
        let pairs = layer.relocates();
        if !pairs.is_empty() {
            seeds.insert(*id, pairs);
        }
    }
    seeds
}

/// The composed-namespace classification of a source prim's spec-bearing nodes,
/// shared by the local-stack and mapped planners (see
/// [`classify_source_nodes`]). Each planner reads the subset it needs:
/// `cross_arc_facts` uses `realized` and `masks`, `target_facts` uses
/// `below_target`, `outside`, and `masks`.
struct SourceNodeFacts {
    /// A non-root node's opinion arrives across an arc rooted away from the prim,
    /// so the edit has no local spec to move and must be realized by a relocate
    /// (the local-stack cross-arc signal).
    realized: bool,
    /// The prim is a relocate target that also masks plain ancestral content: a
    /// node reached via a relocate coexists with one introduced away by a
    /// non-relocate arc, so moving or deleting it would reveal the masked content.
    masks: bool,
    /// A spec node in N's subtree is brought in by an arc rooted above the prim
    /// (due to an ancestor), so it has no spec at the mapped path to move
    /// directly: cross-arc content the mapped target realizes with a synthesized
    /// relocate. Covers content from another layer stack and content from an
    /// internal reference within N's own stack alike. Always `false` when no
    /// target node is given.
    below_target: bool,
    /// A spec node sits outside N's subtree — a contributor the mapped target's
    /// own layer stack cannot reach. Always `false` when no target node is given.
    outside: bool,
}

/// Walk the spec-bearing nodes of `index` once and classify them. A node is
/// introduced away when its arc is rooted off the path the index composes at
/// ([`PrimIndex::source_path`](pcp::PrimIndex::source_path)).
/// When `target_node` is given (the mapped edit-target node N and its layer
/// stack), nodes are also classified relative to N's subtree
/// ([`below_target`](SourceNodeFacts::below_target) /
/// [`outside`](SourceNodeFacts::outside)); without it those stay `false` and only
/// the local-stack signals are computed. The single source of the cross-arc and
/// masking classification both planners enforce.
// TODO(perf): each spec node walks parent links to the root twice
// (`node_under_relocate` and `node_in_subtree`), making this O(nodes × depth)
// per call; a single pass precomputing each node's depth and relocate-ancestor
// flag would make it linear.
fn classify_source_nodes(index: &pcp::PrimIndex, target_node: Option<pcp::NodeId>) -> SourceNodeFacts {
    let origin = index.source_path();
    let mut realized = false;
    let mut via_relocate = false;
    let mut direct_ancestral = false;
    let mut below_target = false;
    let mut outside = false;
    for node in index.all_nodes() {
        let id = node.id();
        if !node.has_specs() {
            continue;
        }
        // The introduction path of a node inside a variant carries `{set=sel}`,
        // which map functions never do; strip before mapping (C++
        // `PcpTranslatePathFromNodeToRoot`), so the comparison against the
        // selection-free `origin` stays like-for-like.
        let mut intro_path = index.graph().path_at_introduction(id);
        if intro_path.has_variant_selection() {
            intro_path = intro_path.strip_variant_selections();
        }
        let introduced_away = node
            .map_to_root()
            .map_source_to_target(&intro_path)
            .is_some_and(|intro| Some(&intro) != origin);
        if node.arc() != pcp::ArcType::Root && introduced_away {
            realized = true;
        }
        if node_under_relocate(index, id) {
            via_relocate = true;
        } else if introduced_away {
            direct_ancestral = true;
        }
        match target_node {
            Some(target) if id != target => {
                if node_in_subtree(index, id, target) {
                    // Content brought into N's subtree by an arc rooted above the
                    // prim (due to an ancestor) has no spec at the mapped path to
                    // move directly, so it needs a relocate — whether it arrives
                    // from another layer stack or from an internal reference
                    // within N's own stack. A direct arc on the prim itself (an
                    // inherit, a same-prim reference) moves with the spec.
                    below_target |= index.graph().is_due_to_ancestor(id);
                } else {
                    outside = true;
                }
            }
            _ => {}
        }
    }
    SourceNodeFacts {
        realized,
        masks: via_relocate && direct_ancestral,
        below_target,
        outside,
    }
}

/// Whether `node` is `ancestor` or one of its descendants in the composition
/// tree, walking parent links from `node` up to the root.
fn node_in_subtree(index: &pcp::PrimIndex, node: pcp::NodeId, ancestor: pcp::NodeId) -> bool {
    let mut current = Some(node);
    while let Some(id) = current {
        if id == ancestor {
            return true;
        }
        current = index.parent(id);
    }
    false
}

/// Whether `node` (or any ancestor in the composed index) was introduced by a
/// `Relocate` arc, so its content reaches the prim through a relocate rather
/// than directly.
fn node_under_relocate(index: &pcp::PrimIndex, node: pcp::NodeId) -> bool {
    let mut current = Some(node);
    while let Some(id) = current {
        if index.node(id).arc() == pcp::ArcType::Relocate {
            return true;
        }
        current = index.parent(id);
    }
    false
}

/// One relocate pair as the batch evolves it, tagged with the layer that owns
/// it. `source` is the path Pcp sees as the relocate source — in the current,
/// possibly already-relocated, parent namespace — and `target` the live composed
/// destination, or empty for a deletion.
struct RelocatedEntry {
    source: sdf::Path,
    target: sdf::Path,
    layer: pcp::LayerId,
    /// The pair this occurrence was seeded from, or `None` when the batch
    /// synthesized it.
    seed: Option<RelocateSeed>,
}

/// A relocate pair as the batch found it in its layer.
struct RelocateSeed {
    /// The pair as the layer authors it, whose paths may be relative. An
    /// occurrence the batch leaves unchanged is written back in this form.
    authored: sdf::Relocate,
    /// The pair with its paths absolute, as composition reads them.
    absolute: sdf::Relocate,
    /// Whether Pcp dropped this seed when classifying the pre-batch relocate set,
    /// for any reason — structurally invalid, duplicate source, or conflict. An
    /// immutable before-snapshot, used only to reject a batch that would make a
    /// previously-dropped pair live again; it is never consulted to decide how a
    /// pair evolves (that uses the live classification of the current pairs).
    ///
    /// Frozen at seed time, not recomputed at validation: a pair's seed-time
    /// status depends on the whole initial set, including pairs the batch later
    /// deletes (duplicate-source and conflict groups drop together), so it cannot
    /// be reconstructed from the surviving entries alone. This bool is the minimal
    /// record of the "before" half of the resurrection check; the live analysis
    /// over the current pairs supplies the "after" half.
    dropped: bool,
}

impl RelocatedEntry {
    /// Whether the batch created or changed this occurrence, so validation may
    /// blame it for being invalid or conflicting. The comparison is with the
    /// occurrence's own seed, as its value may coincide with another layer's
    /// pre-existing pair.
    fn is_fresh(&self) -> bool {
        self.seed.as_ref().is_none_or(|seed| {
            let (source, target) = &seed.absolute;
            source != &self.source || target != &self.target
        })
    }

    /// Whether the batch collapsed a created or non-identity seed pair to an
    /// identity relocate omitted from authored metadata.
    fn drops_as_identity(&self) -> bool {
        self.source == self.target && self.seed.as_ref().is_none_or(|seed| seed.absolute.0 != seed.absolute.1)
    }
}

/// The evolving `layerRelocates` of one layer stack — the local root stack for
/// an identity target, or a mapped target's own layer stack — in that stack's
/// namespace.
///
/// Pcp validates relocates over the combined layer stack, not the authoring
/// layer alone, so the plan owns every stack layer's pairs (tagged by owning
/// layer) and evolves them through each edit: a move reprojects endpoints, a
/// delete empties a target or drops a source, and a cross-arc move or delete
/// synthesizes a new pair — always on `edit_target`, the layer the editor
/// authors new pairs into. Authoring writes each layer's evolved list back to
/// that layer; validation runs over the combined set. Tracking every layer (not
/// just the authoring layer) lets a later edit recognize a relocate target an
/// earlier edit moved, and lets a delete reject an orphaned cross-layer relocate.
struct RelocateStackPlan {
    entries: Vec<RelocatedEntry>,
    edit_target: pcp::LayerId,
    layer_rank: HashMap<pcp::LayerId, usize>,
}

impl RelocateStackPlan {
    /// Seed the plan with each local-stack layer's existing relocates, tagged by
    /// owning layer. New pairs synthesized by the batch land on `edit_target`.
    fn new(
        layer_ids: &[pcp::LayerId],
        seeds: &HashMap<pcp::LayerId, sdf::RelocateList>,
        edit_target: pcp::LayerId,
    ) -> Self {
        let mut seen_layers: HashSet<pcp::LayerId> = HashSet::new();
        let ordered_layers: Vec<pcp::LayerId> = layer_ids
            .iter()
            .copied()
            .filter(|layer| seen_layers.insert(*layer))
            .collect();
        let layer_rank: HashMap<pcp::LayerId, usize> = ordered_layers
            .iter()
            .enumerate()
            .map(|(rank, layer)| (*layer, rank))
            .collect();
        let seeded: Vec<(pcp::LayerId, sdf::Relocate)> = ordered_layers
            .iter()
            .filter_map(|layer| seeds.get(layer).map(|pairs| (*layer, pairs)))
            .flat_map(|(layer, pairs)| pairs.iter().map(move |pair| (layer, pair.clone())))
            .collect();
        let pairs = pcp::absolute_relocates(seeded.iter().map(|(_, pair)| pair.clone()).collect());
        let status = pcp::analyze_relocate_occurrences(&pairs);
        let entries = seeded
            .into_iter()
            .zip(pairs)
            .zip(status)
            .map(|(((layer, authored), absolute), status)| RelocatedEntry {
                source: absolute.0.clone(),
                target: absolute.1.clone(),
                layer,
                seed: Some(RelocateSeed {
                    authored,
                    absolute,
                    // Pcp did not apply this seed over the initial stack: the
                    // before-snapshot for the resurrection check.
                    dropped: !status.is_active(),
                }),
            })
            .collect();
        Self {
            entries,
            edit_target,
            layer_rank,
        }
    }

    /// Record a move `src -> dst`. Always follows the moved subtree through every
    /// entry, so a relocate on any layer whose endpoint sits under `src` tracks
    /// the edit. When `cross_arc`, the move is realized by a relocate, so a fresh
    /// pair is appended on the edit target unless `src` is already a live target
    /// (then [`reproject`](Self::reproject) just retargets it, chain-free).
    // TODO(perf): this recomputes the active classification several times for one
    // edit — `continuation_source` and `prohibiting_source` each call
    // `active_relocates` -> `active_flags`, and `reproject` calls `active_flags`
    // again — all O(n^2) over an entry set that does not change until the
    // reproject. Compute `active_flags()` once here and thread the mask into
    // those helpers.
    fn record_move(&mut self, src: &sdf::Path, dst: &sdf::Path, cross_arc: bool) -> Result<(), NamespaceEditError> {
        let continues_source = self.continuation_source(src);
        if let Some(source) = self.prohibiting_source(dst)
            && (continues_source.as_ref() != Some(&source) || dst != &source)
        {
            return Err(NamespaceEditError::UnrepresentableRelocateBatch(source));
        }
        let continues = continues_source.is_some();
        self.reproject(src, dst);
        if cross_arc && !continues {
            self.insert_edit_target_entry(RelocatedEntry {
                source: src.clone(),
                target: dst.clone(),
                layer: self.edit_target,
                seed: None,
            });
        }
        Ok(())
    }

    /// Record a delete of `path`. Evolves every entry against the live
    /// classification: an active relocate wholly inside the deleted subtree
    /// (sourced under `path`) is removed with it, and an active relocate whose
    /// target is under `path` collapses to a deletion. Inert (dropped) pairs are
    /// left exactly as authored — they place no content, so deleting a directly
    /// composed prim must not rewrite them. When `cross_arc`, a deletion pair is
    /// appended on the edit target unless an active pair already targets `path`.
    /// Rejected as
    /// [`UnrepresentableRelocateBatch`](NamespaceEditError::UnrepresentableRelocateBatch)
    /// when an active relocate was sourced under `path` but targets outside it: a
    /// descendant relocated out of the deleted subtree would lose its source, and
    /// no valid relocate set keeps the moved child while deleting its parent.
    fn record_delete(&mut self, path: &sdf::Path, cross_arc: bool) -> Result<(), NamespaceEditError> {
        let active = self.active_flags();
        let orphans_child = self.entries.iter().zip(&active).any(|(e, &a)| {
            a && &e.source != path && e.source.has_prefix(path) && !e.target.is_empty() && !e.target.has_prefix(path)
        });
        if orphans_child {
            return Err(NamespaceEditError::UnrepresentableRelocateBatch(path.clone()));
        }
        let mut continues = false;
        let kept: Vec<RelocatedEntry> = std::mem::take(&mut self.entries)
            .into_iter()
            .zip(active)
            .filter_map(|(mut e, a)| {
                if a && &e.source != path && e.source.has_prefix(path) {
                    return None;
                }
                if a && &e.target == path {
                    continues = true;
                }
                if a && e.target.has_prefix(path) {
                    e.target = sdf::Path::default();
                }
                Some(e)
            })
            .collect();
        self.entries = kept;
        if cross_arc && !continues {
            self.insert_edit_target_entry(RelocatedEntry {
                source: path.clone(),
                target: sdf::Path::default(),
                layer: self.edit_target,
                seed: None,
            });
        }
        Ok(())
    }

    /// Insert a synthesized edit-target pair at the edit target's layer-stack
    /// strength, after any earlier pairs from the same layer.
    fn insert_edit_target_entry(&mut self, entry: RelocatedEntry) {
        debug_assert_eq!(entry.layer, self.edit_target);
        let edit_rank = self.layer_rank[&self.edit_target];
        let insert_at = self
            .entries
            .iter()
            .position(|e| self.layer_rank[&e.layer] > edit_rank)
            .unwrap_or(self.entries.len());
        self.entries.insert(insert_at, entry);
    }

    /// The live Pcp classification of the current entries, index-aligned: whether
    /// each occurrence is active over the current `(source, target)` set. Derived
    /// on demand from the current values — not cached — so it stays correct as the
    /// batch evolves the entries.
    // TODO(perf): re-analyzes the whole set (O(n^2)) on each call; n is small and
    // this is a cold authoring path, but a cached-and-invalidated mask would help.
    fn active_flags(&self) -> Vec<bool> {
        let pairs: sdf::RelocateList = self
            .entries
            .iter()
            .map(|e| (e.source.clone(), e.target.clone()))
            .collect();
        pcp::analyze_relocate_occurrences(&pairs)
            .into_iter()
            .map(|status| status.is_active())
            .collect()
    }

    fn active_relocates(&self) -> sdf::RelocateList {
        self.entries
            .iter()
            .zip(self.active_flags())
            .filter(|(_, active)| *active)
            .map(|(e, _)| (e.source.clone(), e.target.clone()))
            .collect()
    }

    fn continuation_source(&self, path: &sdf::Path) -> Option<sdf::Path> {
        self.active_relocates()
            .into_iter()
            .find_map(|(source, target)| (!target.is_empty() && target == *path).then_some(source))
    }

    /// The active relocate source that prohibits authoring at `path`, if any.
    fn prohibiting_source(&self, path: &sdf::Path) -> Option<sdf::Path> {
        self.active_relocates()
            .into_iter()
            .filter_map(|(source, _)| path.has_prefix(&source).then_some(source))
            .max_by_key(|source| source.element_count())
    }

    /// Follow a subtree moved from `old` to `new` through every entry. A target
    /// strictly under `old` is inside a renamed subtree and follows regardless of
    /// whether the pair is active. A target exactly equal to `old` follows only
    /// for the active relocate that actually places content there — an inert
    /// (dropped) pair that merely names `old` does not place the moved prim, so
    /// re-rooting it would manufacture a spurious conflict. A source strictly
    /// under `old` (a child already relocated out) follows; the pair whose source
    /// is exactly `old` keeps it (the pre-relocation location).
    fn reproject(&mut self, old: &sdf::Path, new: &sdf::Path) {
        let active = self.active_flags();
        for (e, is_active) in self.entries.iter_mut().zip(active) {
            if !e.target.is_empty() {
                if e.target == *old {
                    if is_active {
                        e.target = new.clone();
                    }
                } else {
                    e.target = rebased(&e.target, old, new);
                }
            }
            if &e.source != old {
                e.source = rebased(&e.source, old, new);
            }
        }
    }

    /// Every current pair across the stack, tagged with its freshness and
    /// dropped-seed provenance and with no-op `source == target` pairs dropped,
    /// for the combined Pcp-equivalent validation.
    fn combined(&self) -> Vec<pcp::BatchRelocate> {
        self.entries
            .iter()
            .filter(|e| e.source != e.target)
            .map(|e| pcp::BatchRelocate {
                pair: (e.source.clone(), e.target.clone()),
                fresh: e.is_fresh(),
                dropped_seed: e.seed.as_ref().is_some_and(|seed| seed.dropped),
            })
            .collect()
    }

    /// Validate the relocates Pcp will see: the combined set across the whole
    /// local stack. Pcp validates the layer stack as a whole, not the edit target
    /// alone, and a cross-layer conflict only appears in the combined list. Fresh
    /// occurrences are blamed for being dropped; seed occurrences that Pcp dropped
    /// before the batch are rejected if the edit would make them active.
    fn validate(&self) -> Result<(), NamespaceEditError> {
        let combined = self.combined();
        let pairs: sdf::RelocateList = combined.iter().map(|r| r.pair.clone()).collect();
        let status = pcp::analyze_relocate_occurrences(&pairs);
        if let Some(path) = pcp::first_unrepresentable_relocate(&combined, &status) {
            return Err(NamespaceEditError::UnrepresentableRelocateBatch(path));
        }
        if let Some((r, _)) = combined
            .iter()
            .zip(&status)
            .find(|(r, s)| r.dropped_seed && s.is_active())
        {
            return Err(NamespaceEditError::UnrepresentableRelocateBatch(r.pair.0.clone()));
        }
        Ok(())
    }

    /// The final relocate list per owning layer. A no-op `source == target` the
    /// batch produced (a pair folded to identity) is dropped, but one the batch
    /// left untouched is preserved as authored — an unrelated edit must not
    /// rewrite a layer's existing metadata away. A layer that had relocates but
    /// is absent from the result has had all its pairs removed and must be
    /// cleared by the caller.
    fn into_by_layer(self) -> HashMap<pcp::LayerId, sdf::RelocateList> {
        let mut by_layer: HashMap<pcp::LayerId, sdf::RelocateList> = HashMap::new();
        for e in self.entries {
            if e.drops_as_identity() {
                continue;
            }
            let fresh = e.is_fresh();
            let pair = match e.seed {
                Some(seed) if !fresh => seed.authored,
                _ => (e.source, e.target),
            };
            by_layer.entry(e.layer).or_default().push(pair);
        }
        by_layer
    }

    /// Validate the combined stack and resolve each layer's final
    /// `layerRelocates` against the `seeds` baseline. The shared back half of
    /// [`execute`](NamespaceEditor::execute) and
    /// [`layers_to_edit`](NamespaceEditor::layers_to_edit): both validate, fold
    /// the plan to per-layer lists, and compare against the seeds to touch a
    /// layer only when its relocates change.
    fn resolve(self, seeds: HashMap<pcp::LayerId, sdf::RelocateList>) -> Result<ResolvedRelocates, NamespaceEditError> {
        self.validate()?;
        Ok(ResolvedRelocates {
            seeds,
            final_by_layer: self.into_by_layer(),
        })
    }
}

/// Per-layer relocate authoring resolved from a validated [`RelocateStackPlan`]:
/// the final `layerRelocates` each layer should hold and the seed baseline to
/// compare against.
struct ResolvedRelocates {
    seeds: HashMap<pcp::LayerId, sdf::RelocateList>,
    final_by_layer: HashMap<pcp::LayerId, sdf::RelocateList>,
}

impl ResolvedRelocates {
    /// The relocate list `id` should hold after the batch when it differs from
    /// the layer's seed baseline, or `None` when unchanged. Authoring on a change
    /// covers clearing pairs the batch folded away, while skipping an unchanged
    /// layer leaves a pre-existing (possibly invalid) pair exactly as authored.
    fn change_for(&self, id: pcp::LayerId) -> Option<sdf::RelocateList> {
        self.changed(id)
            .then(|| self.final_by_layer.get(&id).cloned().unwrap_or_default())
    }

    /// Whether the batch changes the relocate list of `id` (see
    /// [`change_for`](Self::change_for)).
    fn changed(&self, id: pcp::LayerId) -> bool {
        let empty = sdf::RelocateList::default();
        self.final_by_layer.get(&id).unwrap_or(&empty) != self.seeds.get(&id).unwrap_or(&empty)
    }
}

/// The facts found for one edit before staging, read during it: whether the
/// source resolves to composed content realized by a relocate (so it has no
/// local spec yet counts as present), and whether the destination is
/// occupied, by any composed object (from [`NamespaceProjection`]) or by a spec
/// in a stack layer the batch does not write (once its layers are known). The
/// composed check accounts for the earlier edits; the outside-layer check holds
/// whatever they did, as the batch leaves such a layer as it is.
struct EditPlan {
    present: bool,
    occupied: bool,
}

/// Validate `edit` against the staged state and its [`EditPlan`], then stage it
/// into every layer the batch writes (`layers`). The staged overlays already
/// reflect the earlier edits, so local-spec checks read precise data: a
/// destination collision is a spec at `dst` in one of `layers`, or an occupant
/// from `plan` (a composed object, or a spec in a stack layer outside
/// `layers`), and a missing source is an edit that moves or removes nothing in
/// any of `layers` and is not realized by a relocate (`plan.present`).
fn apply_edit(
    layers: &mut [sdf::LayerEdit<'_>],
    edit: &NamespaceEdit,
    plan: &EditPlan,
) -> Result<(), NamespaceEditError> {
    validate_edit_shape(edit)?;
    match edit {
        NamespaceEdit::Move { src, dst, .. } => {
            // An occupant found before staging (`plan.occupied`) or a spec in
            // a layer the batch writes blocks the move.
            if plan.occupied || layers.iter().any(|layer| layer.data().has_spec(dst)) {
                return Err(NamespaceEditError::DestinationExists(dst.clone()));
            }
            stage_across_layers(layers, src, plan.present, |layer| {
                sdf::move_spec(layer.data_mut(), src, dst)
            })?;
        }
        NamespaceEdit::Delete { path, .. } => {
            stage_across_layers(layers, path, plan.present, |layer| layer.remove_spec(path))?;
        }
    }
    Ok(())
}

fn validate_edit_shape(edit: &NamespaceEdit) -> Result<(), NamespaceEditError> {
    match edit {
        NamespaceEdit::Move { src, dst, kind } => {
            check_editable(src, *kind, NamespaceEditError::InvalidSource)?;
            check_editable(dst, *kind, NamespaceEditError::InvalidDestination)?;
            if dst.has_prefix(src) {
                return Err(NamespaceEditError::DestinationUnderSource {
                    src: src.clone(),
                    dst: dst.clone(),
                });
            }
        }
        NamespaceEdit::Delete { path, kind } => {
            check_editable(path, *kind, NamespaceEditError::InvalidSource)?;
        }
    }
    Ok(())
}

/// Stage `op` into every layer, tracking whether any layer authored a change.
/// Errors with [`SourceNotFound`](NamespaceEditError::SourceNotFound) when no
/// layer did and the source is not realized through a relocate (`present`).
fn stage_across_layers(
    layers: &mut [sdf::LayerEdit<'_>],
    path: &sdf::Path,
    present: bool,
    mut op: impl FnMut(&mut sdf::LayerEdit<'_>) -> Result<bool, sdf::AuthoringError>,
) -> Result<(), NamespaceEditError> {
    let mut authored = false;
    for layer in layers.iter_mut() {
        if op(layer).map_err(StageAuthoringError::Layer)? {
            authored = true;
        }
    }
    if !authored && !present {
        return Err(NamespaceEditError::SourceNotFound(path.clone()));
    }
    Ok(())
}

/// Author one translated batch edit across the mapped target's layer stack: a
/// move moves the source spec subtree to the destination, a delete removes the
/// source spec, in whichever stack layers hold it.
/// A destination is blocked by an occupant found before staging
/// ([`MappedEdit::occupied`]) or a spec in a layer the batch writes. A source
/// the structural op could not author anywhere is reported through
/// [`unreachable_source`](MappedEdit::unreachable_source), unless the edit is
/// realized by a synthesized relocate ([`MappedEdit::relocated`]), which
/// authors the destination on its own.
fn apply_mapped_edit(layers: &mut [sdf::LayerEdit<'_>], edit: &MappedEdit) -> Result<(), NamespaceEditError> {
    let mut authored = false;
    match &edit.dst {
        Some(dst) => {
            // An occupant found before staging (`edit.occupied`) or a spec in
            // a layer the batch writes blocks the move.
            if edit.occupied || layers.iter().any(|layer| layer.data().has_spec(dst)) {
                return Err(NamespaceEditError::DestinationExists(dst.clone()));
            }
            for layer in layers.iter_mut() {
                authored |= sdf::move_spec(layer.data_mut(), &edit.src, dst).map_err(StageAuthoringError::Layer)?;
            }
        }
        None => {
            for layer in layers.iter_mut() {
                authored |= layer.remove_spec(&edit.src).map_err(StageAuthoringError::Layer)?;
            }
        }
    }
    if !authored && !edit.relocated {
        return Err(edit.unreachable_source());
    }
    Ok(())
}

/// Rewrite every embedded namespace path in `layer` for an identity local-stack
/// edit ([`project_value_path`]): a path under a move source re-roots onto the
/// destination, the target in each of its brackets with it, and one under a
/// deletion source drops out of its list op.
fn fixup_embedded_paths(layer: &mut sdf::LayerEdit<'_>, edits: &[NamespaceEdit]) -> Result<(), NamespaceEditError> {
    rewrite_embedded_paths(layer, |p| Ok(project_value_path(p, edits)))
}

/// Rewrite every embedded namespace path in `layer` for a mapped edit, through
/// the lift-then-map chain ([`remap_embedded_path`]): lift the layer-namespace
/// path to stage namespace, follow the batch's moves, then map it back into the
/// target layer's namespace.
fn fixup_mapped_paths(
    layer: &mut sdf::LayerEdit<'_>,
    target: &EditTarget,
    edits: &[NamespaceEdit],
) -> Result<(), NamespaceEditError> {
    rewrite_embedded_paths(layer, |p| remap_embedded_path(p, target, edits))
}

/// Hand `found` each embedded-path rewrite `rewrite` would make to `data`,
/// until it breaks: for each spec field whose value changes — a
/// relationship/connection/internal-reference target into a moved or deleted
/// object — the spec path, field name, and rewritten value, preserving
/// list-op structure. `rewrite` maps one path to its replacement, `Ok(None)`
/// to drop it from its list op, or an error to fail the batch.
///
/// `layerRelocates` is skipped: a layer-level relocate's source and target carry
/// different meaning, and a deleted target becomes the empty sentinel rather than
/// dropping out, so it is owned by [`RelocateStackPlan`] for a local-stack edit
/// and not modeled for a mapped target. Spec-level `relocates` are ordinary
/// embedded paths and are rewritten here. The children fields are skipped too:
/// a target, connection or mapper entry names a child spec by the key its
/// record is stored under, which a move keeps, as C++ keeps a moved target
/// spec's key and rewrites the `targetPaths` and `connectionPaths` list ops.
///
/// The shared scan behind [`rewrite_embedded_paths`], which applies the
/// rewrites, and [`layer_fixup_touches`], which only asks whether any exist.
//
// TODO(perf): scans every spec and field in the layer and clones each
// path-bearing value to compare. A path-keyed index of specs carrying
// target/connection/reference opinions would bound this to the opinions that
// can actually reference a moved object.
fn embedded_path_rewrites(
    data: &dyn sdf::AbstractData,
    rewrite: impl Fn(&sdf::Path) -> Result<Option<sdf::Path>, NamespaceEditError>,
    mut found: impl FnMut(&sdf::Path, &str, vt::Value) -> ControlFlow<()>,
) -> Result<ControlFlow<()>, NamespaceEditError> {
    // `filter_map_paths` takes a `Fn` that cannot itself fail, so a rejected
    // path is parked here and surfaced after the rewrite.
    let failed: Cell<Option<NamespaceEditError>> = Cell::new(None);
    // Whether `rewrite` changed or dropped a path of the value. The values
    // are compared as well, since a relocate keeps a target `rewrite` drops,
    // and a value holding a NaN is unequal to its own copy.
    let changed = Cell::new(false);
    for path in data.spec_paths() {
        let fields = data.list_fields(&path).unwrap_or_default();
        for field in &fields {
            if field == sdf::FieldKey::LayerRelocates.as_str() || sdf::is_children_field(field) {
                continue;
            }
            let Some(value) = data
                .try_field(&path, field)
                .map_err(|e| StageAuthoringError::Layer(e.into()))?
            else {
                continue;
            };
            if !value.has_embedded_paths() {
                continue;
            }
            changed.set(false);
            let rewritten = value.filter_map_paths(|p| match rewrite(p) {
                Ok(mapped) => {
                    if mapped.as_ref() != Some(p) {
                        changed.set(true);
                    }
                    mapped
                }
                Err(error) => {
                    failed.set(Some(error));
                    Some(p.clone())
                }
            });
            if let Some(error) = failed.take() {
                return Err(error);
            }
            if changed.get() && rewritten != *value && found(&path, field, rewritten).is_break() {
                return Ok(ControlFlow::Break(()));
            }
        }
    }
    Ok(ControlFlow::Continue(()))
}

/// Rewrite every embedded namespace path in `layer` through `rewrite` (see
/// [`embedded_path_rewrites`]), writing each changed field back.
fn rewrite_embedded_paths(
    layer: &mut sdf::LayerEdit<'_>,
    rewrite: impl Fn(&sdf::Path) -> Result<Option<sdf::Path>, NamespaceEditError>,
) -> Result<(), NamespaceEditError> {
    let mut changes = Vec::new();
    // The collector never breaks, so the scan runs to its end.
    let _: ControlFlow<()> = embedded_path_rewrites(layer.data(), rewrite, |path, field, value| {
        changes.push((path.clone(), field.to_owned(), value));
        ControlFlow::Continue(())
    })?;
    for (path, field, value) in changes {
        layer.data_mut().set_field(&path, &field, value);
    }
    Ok(())
}

/// Whether [`rewrite_embedded_paths`] would change any embedded path in `data`
/// (a relationship/connection/internal-reference target into a moved or
/// deleted object), or fail. The read-only preflight twin of
/// [`rewrite_embedded_paths`], so
/// [`touched_layers`](NamespaceEditor::touched_layers) names a layer the fixup
/// rewrites even when it holds no source spec and no relocate of its own.
/// Stops at the first rewrite.
fn layer_fixup_touches(
    data: &dyn sdf::AbstractData,
    rewrite: impl Fn(&sdf::Path) -> Result<Option<sdf::Path>, NamespaceEditError>,
) -> bool {
    !matches!(
        embedded_path_rewrites(data, rewrite, |_, _, _| ControlFlow::Break(())),
        Ok(ControlFlow::Continue(()))
    )
}

/// Rewrite one embedded namespace path for a mapped edit, as
/// [`project_value_path`] rewrites it in stage namespace: lift the path to
/// composed stage namespace through the target's mapping, outside its
/// brackets, and find the edits that apply to it there ([`applying`]). A
/// move re-roots it and the target in each of its brackets, each lifted the
/// same way and mapped back into the target layer's namespace; `Ok(None)`
/// drops a path a deletion removed. An `Err` rejects a re-rooted path the
/// arc cannot express ([`StageAuthoringError::OutsideEditTarget`]). A path,
/// or a bracketed target, the mapping cannot lift names nothing in the arc's
/// stage projection, so no stage-namespace move can affect it and it is left
/// as authored.
fn remap_embedded_path(
    path: &sdf::Path,
    target: &EditTarget,
    edits: &[NamespaceEdit],
) -> Result<Option<sdf::Path>, NamespaceEditError> {
    let Some(scene) = target.map_function().map_source_to_target(path) else {
        return Ok(Some(path.clone()));
    };
    let Some(moves) = applying(&scene, edits) else {
        return Ok(None);
    };
    if moves.is_empty() {
        return Ok(Some(path.clone()));
    }
    remap_moved(path, target, &moves).map(Some)
}

/// `path`, a path held in a mapped target layer, and the target in each of
/// its brackets, each re-rooted through `moves` in stage namespace and
/// mapped back, as [`remap_embedded_path`] rewrites a path the moves apply
/// to. A path the mapping cannot lift, or that no move re-roots, keeps its
/// own text.
fn remap_moved(
    path: &sdf::Path,
    target: &EditTarget,
    moves: &[(&sdf::Path, &sdf::Path)],
) -> Result<sdf::Path, NamespaceEditError> {
    let outer = match target.map_function().map_source_to_target(path) {
        Some(scene) => {
            let moved = moves
                .iter()
                .fold(scene.clone(), |path, (src, dst)| rebased(&path, src, dst));
            match moved == scene {
                true => path.clone(),
                false => target
                    .map_function()
                    .map_target_to_source(&moved)
                    .map(|mapped| mapped.strip_variant_selections())
                    .ok_or(StageAuthoringError::OutsideEditTarget { path: moved })?,
            }
        }
        None => path.clone(),
    };
    let mapped = outer.map_targets(&|bracketed| remap_moved(bracketed, target, moves))?;
    Ok(mapped.unwrap_or(outer))
}

/// `path` with prefix `from` rewritten to `to`, or `path` unchanged when it does
/// not start with `from`.
fn rebased(path: &sdf::Path, from: &sdf::Path, to: &sdf::Path) -> sdf::Path {
    path.replace_prefix(from, to).unwrap_or_else(|| path.clone())
}

/// The properties `edits` rename in place, each by its path before the
/// batch and the name the batch leaves it with: a property the batch moves
/// that it leaves on the prim it started on under another name. Each moved
/// property is followed by path through the batch, a prim move carrying the
/// properties beneath it and a prim deletion dropping them.
fn renamed_in_place(edits: &[NamespaceEdit]) -> Vec<(sdf::Path, tf::Token)> {
    // Each moved property's path as the batch goes, to the path it started at.
    let mut at: sdf::PathMap<sdf::Path> = sdf::PathMap::default();
    // The prim moves made so far, through which a property moved after them
    // is traced back to where it started.
    let mut prim_moves: Vec<(&sdf::Path, &sdf::Path)> = Vec::new();
    for edit in edits {
        match edit {
            NamespaceEdit::Move { src, dst, .. } if src.is_property() => {
                let origin = at.remove(src).unwrap_or_else(|| {
                    (prim_moves.iter().rev()).fold(src.clone(), |path, (from, to)| rebased(&path, to, from))
                });
                at.insert(dst.clone(), origin);
            }
            NamespaceEdit::Move { src, dst, .. } => {
                prim_moves.push((src, dst));
                if at.keys().any(|path| path.has_prefix(src)) {
                    at = at
                        .into_iter()
                        .map(|(path, origin)| (rebased(&path, src, dst), origin))
                        .collect();
                }
            }
            NamespaceEdit::Delete { path, .. } if path.is_property() => {
                at.remove(path);
            }
            NamespaceEdit::Delete { path, .. } => at.retain(|end, _| !end.has_prefix(path)),
        }
    }
    at.into_iter()
        .map(|(end, origin)| (origin, end))
        .filter(|(origin, end)| end != origin && end.same_prim(origin))
        .filter_map(|(origin, end)| match end.last_element()? {
            sdf::PathElement::Property(name) => Some((origin, tf::Token::from(name))),
            _ => None,
        })
        .collect()
}

/// A path a field holds through the batch, as C++ `UsdNamespaceEditor` fixes
/// a relationship target or connection: each move that applies to it
/// ([`applying`]) re-roots it and the target in each of its brackets
/// (C++ `SdfPath::ReplacePrefix`). `None` when a deletion removed it.
fn project_value_path(path: &sdf::Path, edits: &[NamespaceEdit]) -> Option<sdf::Path> {
    let moves = applying(path, edits)?;
    Some(
        moves
            .iter()
            .fold(path.clone(), |path, (src, dst)| path.reroot(src, dst)),
    )
}

/// The moves of the batch that apply to a path a field holds, in order, or
/// `None` when a deletion removes it. An edit applies where its source is a
/// prefix of the path outside its brackets, as the earlier moves left it,
/// as C++ `UsdNamespaceEditor` checks a target with `SdfPath::HasPrefix`: a
/// path naming an edited object only inside its brackets stays as authored.
fn applying<'a>(path: &sdf::Path, edits: &'a [NamespaceEdit]) -> Option<Vec<(&'a sdf::Path, &'a sdf::Path)>> {
    let mut current = path.clone();
    let mut moves = Vec::new();
    for edit in edits {
        match edit {
            NamespaceEdit::Delete { path: removed, .. } if current.has_prefix(removed) => return None,
            NamespaceEdit::Move { src, dst, .. } if current.has_prefix(src) => {
                current = rebased(&current, src, dst);
                moves.push((src, dst));
            }
            _ => {}
        }
    }
    Some(moves)
}

/// Apply the batch in order to one path, returning its post-batch path or
/// `None` if a deletion removed it.
fn project_path(path: &sdf::Path, edits: &[NamespaceEdit]) -> Option<sdf::Path> {
    let mut current = path.clone();
    for edit in edits {
        match edit {
            NamespaceEdit::Delete { path: removed, .. } => {
                if current.has_prefix(removed) {
                    return None;
                }
            }
            NamespaceEdit::Move { src, dst, .. } => {
                current = rebased(&current, src, dst);
            }
        }
    }
    Some(current)
}

/// Map `path` back through `earlier` moves, in reverse, to the namespace it
/// occupied before those edits ran. The inverse of [`project_path`] over the
/// move subsequence: each earlier move `src -> dst` is undone by rewriting the
/// `dst` prefix back to `src`, so a path that an earlier move landed under a
/// relocated subtree resolves to its pre-batch location (where its cross-arc
/// opinions can be looked up).
fn premove_path(path: &sdf::Path, earlier: &[NamespaceEdit]) -> sdf::Path {
    let mut original = path.clone();
    for edit in earlier.iter().rev() {
        if let NamespaceEdit::Move { src, dst, .. } = edit {
            original = rebased(&original, dst, src);
        }
    }
    original
}

/// The pre-batch origin a composed query at `path` should read, or `None` when
/// `path` is not where that origin lands after the `earlier` edits — an earlier
/// delete removed it, or it round-trips elsewhere — so the query has nothing to
/// read there. The shared guard the composed-namespace projections key on.
fn projected_origin(path: &sdf::Path, earlier: &[NamespaceEdit]) -> Option<sdf::Path> {
    let origin = premove_path(path, earlier);
    (project_path(&origin, earlier).as_ref() == Some(path)).then_some(origin)
}

/// Validate that `path` is an absolute, non-pseudo-root object path of the
/// edit's `kind`. A path that is not absolute, or that names neither a prim
/// nor a prim's own property, maps through `invalid` to the caller's
/// source or destination error variant; a path of the wrong kind (a prim path
/// for a property edit, or vice versa) is a [`KindMismatch`](NamespaceEditError::KindMismatch).
// TODO: C++ `UsdNamespaceEditor` also refuses a source inside a prototype or
// beneath an instance, and a new parent that is an instance; those checks are
// not ported.
fn check_editable(
    path: &sdf::Path,
    kind: ObjectKind,
    invalid: fn(sdf::Path) -> NamespaceEditError,
) -> Result<(), NamespaceEditError> {
    if path.is_abs_root() {
        return Err(NamespaceEditError::PseudoRoot);
    }
    // A prim or a prim's own property, outside any variant selection (C++
    // `_IsValidPrimEditPath` and `_IsValidPropertyEditPath`): a target path
    // or a relational attribute is neither.
    if !path.is_abs() || path.has_variant_selection() || !(path.is_prim() || path.is_prim_property()) {
        return Err(invalid(path.clone()));
    }
    if !kind.matches(path) {
        return Err(NamespaceEditError::KindMismatch);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::collections::HashSet;
    use std::rc::Rc;

    use tempfile::TempDir;

    use super::*;
    use crate::sdf::usda;
    use crate::sdf::{self, FieldKey, LayerOffset, Specifier, Variability, path};
    use crate::usd::stage::tests::MakeStage;
    use crate::usd::{self, EditTarget, EditTargetArc, Stage};

    /// Author into `layer` and commit, for building a test layer before it joins a
    /// stage.
    fn edit_layer(layer: &mut sdf::Layer, f: impl FnOnce(&mut sdf::LayerEdit<'_>)) {
        layer
            .edit(|e| {
                f(e);
                Ok(())
            })
            .expect("authored");
    }

    fn reference_model(edit: &mut sdf::LayerEdit<'_>) {
        sdf::PrimSpec::new(edit.data_mut(), "/Ref", Specifier::Def, "").unwrap();
        edit.data_mut().set_field(
            &path("/Ref").unwrap(),
            FieldKey::References.as_str(),
            reference("model.usda", "/Model"),
        );
    }

    /// A stage with `/A` (Xform) → `/A/Child`, a relationship `/Other.rel`
    /// targeting `[/A, /Keep]`, and an attribute `/Other.con` connected to
    /// `/A.out`, all authored in one anonymous root layer.
    fn sample() -> Stage {
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        stage.define_prim("/A").unwrap().set_type_name("Xform").unwrap();
        stage.define_prim("/A/Child").unwrap();
        stage.create_attribute("/A.out", "double").unwrap();
        stage.define_prim("/Keep").unwrap();
        stage.define_prim("/Other").unwrap();
        stage
            .create_relationship("/Other.rel")
            .unwrap()
            .set_targets([path("/A").unwrap(), path("/Keep").unwrap()])
            .unwrap();
        stage
            .create_attribute("/Other.con", "double")
            .unwrap()
            .set_connections([path("/A.out").unwrap()])
            .unwrap();
        stage
    }

    fn valid(stage: &Stage, p: &str) -> bool {
        stage.prim(path(p).unwrap()).unwrap().is_valid().unwrap()
    }

    /// A layer's relocates, read now.
    fn layer_relocates(layer: &sdf::LayerHandle) -> sdf::RelocateList {
        layer.relocates().expect("a live read")
    }

    fn rel_targets(stage: &Stage, p: &str) -> Vec<String> {
        stage
            .relationship(path(p).unwrap())
            .unwrap()
            .targets()
            .unwrap()
            .iter()
            .map(|t| t.as_str().to_owned())
            .collect()
    }

    fn connections(stage: &Stage, p: &str) -> Vec<String> {
        stage
            .attribute(path(p).unwrap())
            .unwrap()
            .connections()
            .unwrap()
            .iter()
            .map(|t| t.as_str().to_owned())
            .collect()
    }

    #[test]
    fn rename_subtree_targets() {
        let stage = sample();
        NamespaceEditor::new(&stage)
            .rename_prim(&stage.prim(path("/A").unwrap()).unwrap(), "B")
            .unwrap()
            .apply()
            .unwrap();

        // The subtree moves, and every external opinion that named the prim — a
        // relationship target and an attribute connection — follows it.
        assert!(valid(&stage, "/B"));
        assert!(valid(&stage, "/B/Child"));
        assert!(!valid(&stage, "/A"));
        assert_eq!(rel_targets(&stage, "/Other.rel"), vec!["/B", "/Keep"]);
        assert_eq!(connections(&stage, "/Other.con"), vec!["/B.out"]);
    }

    /// Of two targets a rename makes equal the first keeps its place, as C++
    /// `SdfListOp::ModifyOperations` keeps it. A list the rename changes no
    /// target of is left as authored, repeated items included.
    #[test]
    fn rename_merges_targets() {
        let stage = sample();
        let op = |ty, items: &[&str]| {
            let items: Vec<_> = items.iter().map(|item| path(item).unwrap()).collect();
            vt::Value::PathListOp(sdf::ListOp::default().with(ty, items))
        };
        let identifier = stage.root_layer().identifier().to_string();
        let field = FieldKey::TargetPaths.as_str();
        let (rel, other) = (path("/Other.rel").unwrap(), path("/Other.rel2").unwrap());
        let repeated = op(sdf::ListOpType::Added, &["/Keep", "/Keep"]);
        stage
            .edit_layer(&identifier, |layer| {
                let data = layer.data_mut();
                sdf::RelationshipSpec::new(&mut *data, other.clone(), sdf::Variability::Uniform, true)?;
                data.set_field(&rel, field, op(sdf::ListOpType::Appended, &["/A", "/Keep", "/B"]));
                data.set_field(&other, field, repeated.clone());
                Ok::<_, sdf::AuthoringError>(())
            })
            .unwrap();
        NamespaceEditor::new(&stage)
            .rename_prim(&stage.prim(path("/A").unwrap()).unwrap(), "B")
            .unwrap()
            .apply()
            .unwrap();
        let held = |at: &sdf::Path| {
            stage
                .root_layer()
                .borrow()
                .data()
                .try_field(at, field)
                .unwrap()
                .unwrap()
                .into_owned()
        };
        assert_eq!(held(&rel), op(sdf::ListOpType::Appended, &["/B", "/Keep"]));
        assert_eq!(held(&other), repeated);
    }

    /// The fixup of a deleted prim touches no layer whose fields it leaves as
    /// they are: a relocate keeps a target that is deleted, and a reference
    /// to another layer keeps its item, its custom data holding a NaN or not.
    #[test]
    fn fixup_leaves_unchanged() {
        use sdf::AbstractData as _;
        let touches = |field: FieldKey, value: vt::Value| {
            let mut data = sdf::Data::new();
            data.create_spec(sdf::Path::abs_root(), sdf::SpecType::PseudoRoot);
            sdf::PrimSpec::new(&mut data, "/X", sdf::Specifier::Over, "").unwrap();
            data.set_field(&path("/X").unwrap(), field.as_str(), value);
            layer_fixup_touches(&data, |target| {
                Ok((!target.has_prefix(&path("/N").unwrap())).then(|| target.clone()))
            })
        };
        let relocates = |from, to| vt::Value::Relocates(vec![(path(from).unwrap(), path(to).unwrap())]);
        assert!(!touches(FieldKey::Relocates, relocates("/X/A", "/N/C")));
        assert!(touches(FieldKey::Relocates, relocates("/N/C", "/X/A")));
        let reference = |asset: &str| {
            let reference = sdf::Reference {
                asset_path: asset.into(),
                prim_path: path("/N").unwrap(),
                custom_data: [("nan".to_string(), vt::Value::Double(f64::NAN))].into_iter().collect(),
                ..Default::default()
            };
            vt::Value::ReferenceListOp(sdf::ListOp::default().with(sdf::ListOpType::Prepended, [reference]))
        };
        assert!(!touches(FieldKey::References, reference("other.usda")));
        assert!(touches(FieldKey::References, reference("")));
    }

    /// A new name must be one prim identifier, so a rename or a reparent
    /// cannot move a prim deeper with a name like `B/C`.
    #[test]
    fn rename_refuses_path() {
        let stage = sample();
        let a = stage.prim(path("/A").unwrap()).unwrap();
        let keep = stage.prim(path("/Keep").unwrap()).unwrap();
        let mut editor = NamespaceEditor::new(&stage);
        for name in ["B/C", "..", "B.x", ""] {
            assert!(
                matches!(
                    editor.rename_prim(&a, name),
                    Err(NamespaceEditError::InvalidDestination(_))
                ),
                "{name:?}"
            );
            assert!(
                matches!(
                    editor.reparent_prim_with_name(&a, &keep, name),
                    Err(NamespaceEditError::InvalidDestination(_))
                ),
                "{name:?}"
            );
        }
    }

    #[test]
    fn reparent_under_parent() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .reparent_prim(
                &stage.prim(path("/A").unwrap()).unwrap(),
                &stage.prim(path("/Keep").unwrap()).unwrap(),
            )
            .unwrap();
        editor.apply().unwrap();

        assert!(valid(&stage, "/Keep/A"));
        assert!(valid(&stage, "/Keep/A/Child"));
        assert!(!valid(&stage, "/A"));
    }

    #[test]
    fn delete_subtree_targets() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_prim(path("/A").unwrap()).unwrap();
        editor.apply().unwrap();

        // The subtree is removed, and every external opinion that named the prim
        // is cleared: the relationship target drops, the connection empties.
        assert!(!valid(&stage, "/A"));
        assert!(!valid(&stage, "/A/Child"));
        assert_eq!(rel_targets(&stage, "/Other.rel"), vec!["/Keep"]);
        assert!(connections(&stage, "/Other.con").is_empty());
    }

    #[test]
    fn rename_fixes_internal_ref() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Other", Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &path("/Other").unwrap(),
                FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    prim_path: path("/A").unwrap(),
                    ..Default::default()
                }])),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        NamespaceEditor::new(&stage)
            .rename_prim(&stage.prim(path("/A").unwrap()).unwrap(), "B")
            .unwrap()
            .apply()
            .unwrap();

        let references = stage
            .root_layer()
            .borrow()
            .data()
            .try_field(&path("/Other").unwrap(), FieldKey::References.as_str())
            .unwrap()
            .unwrap()
            .into_owned()
            .try_as_reference_list_op()
            .unwrap();
        assert_eq!(references.prepended_items()[0].prim_path.as_str(), "/B");
    }

    /// A held target spec moves with its relationship under the key it was
    /// stored by, its children entry with it, while the `targetPaths` list op
    /// follows the batch, as C++ leaves `/T.r[/N/C]` beside a list op
    /// targeting `/T/C`.
    #[test]
    fn rename_keeps_target_key() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        let target = path("/A/C").unwrap();
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/A/C", Specifier::Def, "").unwrap();
            sdf::RelationshipSpec::new(e.data_mut(), "/A.r", Variability::Varying, false).unwrap();
            let rel = path("/A.r").unwrap();
            let targets = vt::Value::PathListOp(sdf::PathListOp::explicit([target.clone()]));
            e.data_mut().set_field(&rel, FieldKey::TargetPaths.as_str(), targets);
            let held = rel.append_target(&target).unwrap();
            e.data_mut()
                .create_spec(held.clone(), sdf::SpecType::RelationshipTarget);
            e.data_mut()
                .set_field(&held, FieldKey::Documentation.as_str(), vt::Value::from("kept"));
            let listed = vt::Value::PathVec(vec![target.clone()]);
            e.data_mut()
                .set_field(&rel, sdf::ChildrenKey::RelationshipTargetChildren.as_str(), listed);
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        NamespaceEditor::new(&stage)
            .rename_prim(&stage.prim(path("/A").unwrap()).unwrap(), "B")
            .unwrap()
            .apply()
            .unwrap();

        assert_eq!(rel_targets(&stage, "/B.r"), vec!["/B/C"]);
        let layer = stage.root_layer().borrow();
        let rel = path("/B.r").unwrap();
        let listed = layer
            .data()
            .try_field(&rel, sdf::ChildrenKey::RelationshipTargetChildren.as_str())
            .unwrap()
            .unwrap()
            .into_owned();
        assert_eq!(listed, vt::Value::PathVec(vec![target.clone()]));
        let held = rel.append_target(&target).unwrap();
        assert!(layer.data().has_field(&held, FieldKey::Documentation.as_str()));
    }

    #[test]
    fn rename_preserves_listop() {
        // A prepended (not explicit) target survives the fixup as prepended.
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Other", Specifier::Def, "").unwrap();
            sdf::RelationshipSpec::new(e.data_mut(), "/Other.rel", Variability::Varying, false).unwrap();
            e.data_mut().set_field(
                &path("/Other.rel").unwrap(),
                FieldKey::TargetPaths.as_str(),
                vt::Value::PathListOp(sdf::PathListOp::prepended([path("/A").unwrap()])),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());

        NamespaceEditor::new(&stage)
            .rename_prim(&stage.prim(path("/A").unwrap()).unwrap(), "B")
            .unwrap()
            .apply()
            .unwrap();

        let op = stage
            .root_layer()
            .borrow()
            .data()
            .try_field(&path("/Other.rel").unwrap(), FieldKey::TargetPaths.as_str())
            .unwrap()
            .unwrap()
            .into_owned()
            .try_as_path_list_op()
            .unwrap();
        assert!(op.explicit_items().is_empty());
        assert_eq!(op.prepended_items(), vec![path("/B").unwrap()]);
    }

    #[test]
    fn move_property_renames() {
        let stage = sample();
        NamespaceEditor::new(&stage)
            .move_property(path("/A.out").unwrap(), path("/A.renamed").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        assert!(stage.has_spec(&path("/A.renamed").unwrap()).unwrap());
        assert!(!stage.has_spec(&path("/A.out").unwrap()).unwrap());
    }

    /// A renamed prim or property keeps its place among its siblings.
    #[test]
    fn rename_keeps_place() {
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        for name in ["/A", "/B", "/C"] {
            stage.define_prim(name).unwrap();
        }
        for name in ["/A.x", "/A.y", "/A.z"] {
            stage.create_attribute(name, "double").unwrap();
        }
        NamespaceEditor::new(&stage)
            .move_prim(path("/B").unwrap(), path("/B2").unwrap())
            .unwrap()
            .move_property(path("/A.y").unwrap(), path("/A.y2").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let children = |owner: &str, key: &str| {
            let layer = stage.root_layer();
            let names = layer
                .borrow()
                .data()
                .field(&path(owner).unwrap(), key)
                .unwrap()
                .into_owned();
            names.try_as_token_vec().unwrap()
        };
        assert_eq!(children("/", "primChildren"), ["A", "B2", "C"]);
        assert_eq!(children("/A", "propertyChildren"), ["x", "y2", "z"]);
        assert_eq!(stage.prim("/").unwrap().child_names().unwrap(), ["A", "B2", "C"]);
    }

    /// A move under another parent appends to that parent's children, as C++
    /// does for any index past the end.
    #[test]
    fn reparent_appends() {
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        for name in ["/A", "/P", "/P/x", "/P/y"] {
            stage.define_prim(name).unwrap();
        }
        NamespaceEditor::new(&stage)
            .move_prim(path("/A").unwrap(), path("/P/A").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert_eq!(stage.prim("/P").unwrap().child_names().unwrap(), ["x", "y", "A"]);
    }

    /// A reparent removes the overs it leaves holding nothing, and keeps one
    /// still holding an opinion.
    #[test]
    fn reparent_removes_inert_overs() {
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        stage.define_prim("/A").unwrap();
        stage.override_prim("/A/Empty/Deeper/Leaf").unwrap();
        stage.override_prim("/A/Kept/Leaf").unwrap();
        stage.create_attribute("/A/Kept.x", "double").unwrap();
        NamespaceEditor::new(&stage)
            .move_prim(path("/A/Empty/Deeper/Leaf").unwrap(), path("/A/Leaf").unwrap())
            .unwrap()
            .move_prim(path("/A/Kept/Leaf").unwrap(), path("/A/Leaf2").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let layer = stage.root_layer();
        let data = layer.borrow();
        assert!(!data.data().has_spec(&path("/A/Empty").unwrap()));
        assert!(data.data().has_spec(&path("/A/Kept").unwrap()));
        assert!(data.data().has_spec(&path("/A/Leaf").unwrap()));
    }

    /// A later edit in the batch sees the over an earlier reparent removed, as
    /// two edits applied one after the other do.
    #[test]
    fn reparent_overs_sequential() {
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        stage.define_prim("/A").unwrap();
        stage.override_prim("/A/E/L").unwrap();
        let result = NamespaceEditor::new(&stage)
            .move_prim(path("/A/E/L").unwrap(), path("/X").unwrap())
            .unwrap()
            .move_prim(path("/A/E").unwrap(), path("/B").unwrap())
            .unwrap()
            .apply();
        assert!(
            matches!(result, Err(NamespaceEditError::SourceNotFound(_))),
            "{result:?}"
        );
    }

    /// An over a reparent leaves inert is gone before a later move of its
    /// ancestor in the batch.
    #[test]
    fn reparent_overs_follow() {
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        stage.define_prim("/A").unwrap();
        stage.override_prim("/A/E/L").unwrap();
        NamespaceEditor::new(&stage)
            .move_prim(path("/A/E/L").unwrap(), path("/X").unwrap())
            .unwrap()
            .move_prim(path("/A").unwrap(), path("/Z").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        let root = stage.root_layer();
        assert!(authored(&root, "/Z"));
        assert!(!authored(&root, "/Z/E"));
    }

    /// Moving a property to another prim removes the over it leaves holding
    /// nothing.
    #[test]
    fn reparent_property_overs() {
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        stage.define_prim("/A").unwrap();
        stage.override_prim("/A/O").unwrap();
        stage.create_attribute("/A/O.x", "double").unwrap();
        NamespaceEditor::new(&stage)
            .move_property(path("/A/O.x").unwrap(), path("/A.x").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        let root = stage.root_layer();
        assert!(!authored(&root, "/A/O"));
        assert!(authored(&root, "/A.x"));
    }

    /// A reparent removes the over it leaves only in a layer it moved the
    /// source out of: a layer the batch writes to fix an embedded path keeps
    /// its own empty over.
    #[test]
    fn reparent_overs_per_layer() {
        let root = "(\n    subLayers = [@./sub.usda@]\n)\ndef \"A\" {\n    over \"O\" {}\n    \
                    def \"R\" {\n        rel r = </A/O/Leaf>\n    }\n}\n";
        let sub = "over \"A\" {\n    over \"O\" {\n        def \"Leaf\" {}\n    }\n}\n";
        let (_dir, stage) = usd::stage::tests::scene(&[("root.usda", root), ("sub.usda", sub)]).unwrap();
        NamespaceEditor::new(&stage)
            .move_prim(path("/A/O/Leaf").unwrap(), path("/A/Leaf").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        let sub = sublayer(&stage);
        assert!(!authored(&sub, "/A/O"));
        assert!(authored(&stage.root_layer(), "/A/O"));
        let targets = stage.relationship("/A/R.r").unwrap().targets().unwrap();
        assert_eq!(targets, [path("/A/Leaf").unwrap()], "the root layer was written");
    }

    #[test]
    fn delete_property_works() {
        let stage = sample();
        NamespaceEditor::new(&stage)
            .delete_property(path("/A.out").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        assert!(!stage.has_spec(&path("/A.out").unwrap()).unwrap());
    }

    #[test]
    fn batched_two_moves() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/A").unwrap(), path("/B").unwrap())
            .unwrap()
            .move_prim(path("/Keep").unwrap(), path("/Kept").unwrap())
            .unwrap();
        editor.apply().unwrap();

        assert!(valid(&stage, "/B") && valid(&stage, "/Kept"));
        assert!(!valid(&stage, "/A") && !valid(&stage, "/Keep"));
    }

    #[test]
    fn batched_delete_then_move_onto() {
        // Deleting an object then moving another onto its vacated path succeeds:
        // the destination occupancy reflects the earlier delete, not just the
        // pre-batch state.
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .delete_prim(path("/Keep").unwrap())
            .unwrap()
            .move_prim(path("/A").unwrap(), path("/Keep").unwrap())
            .unwrap();
        editor.apply().unwrap();

        assert!(valid(&stage, "/Keep") && valid(&stage, "/Keep/Child"));
        assert!(!valid(&stage, "/A"));
    }

    #[test]
    fn batched_move_then_delete() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/A").unwrap(), path("/B").unwrap())
            .unwrap()
            .delete_prim(path("/B/Child").unwrap())
            .unwrap();
        editor.apply().unwrap();

        assert!(valid(&stage, "/B"));
        assert!(!valid(&stage, "/B/Child"));
    }

    #[test]
    fn local_child_no_relocate() {
        let stage = sample();
        NamespaceEditor::new(&stage)
            .move_prim(path("/A/Child").unwrap(), path("/B").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        assert!(valid(&stage, "/B"));
        assert!(!valid(&stage, "/A/Child"));
        let relocates = layer_relocates(&stage.root_layer());
        assert!(
            relocates.is_empty(),
            "local spec move should not author relocates: {relocates:?}"
        );
    }

    #[test]
    fn chained_move_then_move() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/A").unwrap(), path("/B").unwrap())
            .unwrap()
            .move_prim(path("/B").unwrap(), path("/C").unwrap())
            .unwrap();
        editor.apply().unwrap();

        assert!(valid(&stage, "/C") && valid(&stage, "/C/Child"));
        assert!(!valid(&stage, "/A") && !valid(&stage, "/B"));
        // A chained move drags the external target through both hops.
        assert_eq!(rel_targets(&stage, "/Other.rel"), vec!["/C", "/Keep"]);
    }

    #[test]
    fn fixup_across_sublayers() {
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        let mut sub = sdf::Layer::new_in_memory("sub.usda");
        edit_layer(&mut sub, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "Xform").unwrap();
        });
        let root_id = stage.root_layer().identifier().to_string();
        stage.insert_layer(&root_id, 0, sub, LayerOffset::IDENTITY).unwrap();
        stage.define_prim("/Other").unwrap();
        stage
            .create_relationship("/Other.rel")
            .unwrap()
            .set_targets([path("/A").unwrap()])
            .unwrap();

        NamespaceEditor::new(&stage)
            .rename_prim(&stage.prim(path("/A").unwrap()).unwrap(), "B")
            .unwrap()
            .apply()
            .unwrap();

        assert!(valid(&stage, "/B"));
        assert!(!valid(&stage, "/A"));
        assert_eq!(rel_targets(&stage, "/Other.rel"), vec!["/B"]);
    }

    /// A path naming a moved prim follows the move, its brackets with it, in
    /// a layer that holds nothing else the edit touches.
    #[test]
    fn fixup_bracket_sublayer() {
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        let mut sub = sdf::Layer::new_in_memory("sub.usda");
        edit_layer(&mut sub, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/G", Specifier::Def, "").unwrap();
            sdf::RelationshipSpec::new(e.data_mut(), "/G.out", Variability::Varying, false).unwrap();
        });
        let root_id = stage.root_layer().identifier().to_string();
        stage.insert_layer(&root_id, 0, sub, LayerOffset::IDENTITY).unwrap();
        stage
            .root_layer()
            .edit(|e| {
                sdf::PrimSpec::new(e.data_mut(), "/G", Specifier::Over, "")?;
                sdf::RelationshipSpec::new(e.data_mut(), "/G.t", Variability::Varying, false)?;
                let targets = sdf::PathListOp::explicit([path("/A.out[/A].w").unwrap()]);
                e.data_mut().set_field(
                    &path("/G.t").unwrap(),
                    FieldKey::TargetPaths.as_str(),
                    vt::Value::PathListOp(targets),
                );
                Ok(())
            })
            .unwrap();

        NamespaceEditor::new(&stage)
            .rename_prim(&stage.prim(path("/A").unwrap()).unwrap(), "B")
            .unwrap()
            .apply()
            .unwrap();

        assert_eq!(rel_targets(&stage, "/G.t"), vec!["/B.out[/B].w"]);
    }

    /// A target follows an edit only where the edit's source is a prefix of
    /// the target outside its brackets, which then follow with it, as C++
    /// `UsdNamespaceEditor` fixes a target with `HasPrefix` and
    /// `ReplacePrefix`: a target naming the moved prim only in its brackets
    /// stays as authored through a move and a delete.
    #[test]
    fn fixup_outer_prefix() {
        for delete in [false, true] {
            let stage = Stage::builder().in_memory("root.usda").unwrap();
            for prim in ["/N", "/N/C", "/G"] {
                stage.define_prim(prim).unwrap();
            }
            stage.create_relationship("/G.r").unwrap();
            let held = ["/G.out[/N].w", "/N/C.out[/N].w", "/N/C.out[/Z].w", "/N/C"];
            stage
                .root_layer()
                .edit(|e| {
                    let targets = sdf::PathListOp::explicit(held.map(|target| path(target).unwrap()));
                    e.data_mut().set_field(
                        &path("/G.r").unwrap(),
                        FieldKey::TargetPaths.as_str(),
                        vt::Value::PathListOp(targets),
                    );
                    Ok(())
                })
                .unwrap();
            let mut editor = NamespaceEditor::new(&stage);
            match delete {
                true => editor.delete_prim(path("/N").unwrap()).unwrap(),
                false => editor.move_prim(path("/N").unwrap(), path("/T").unwrap()).unwrap(),
            };
            editor.apply().unwrap();
            let expected: &[&str] = match delete {
                true => &["/G.out[/N].w"],
                false => &["/G.out[/N].w", "/T/C.out[/T].w", "/T/C.out[/Z].w", "/T/C"],
            };
            assert_eq!(rel_targets(&stage, "/G.r"), expected, "delete {delete}");
        }
    }

    /// A path a field holds that a move applies to keeps the variant
    /// selections of a bracketed target the move leaves, and one naming the
    /// moved prim only inside its brackets stays as authored.
    #[test]
    fn project_keeps_variants() {
        let edits = [NamespaceEdit::Move {
            src: path("/N").unwrap(),
            dst: path("/T").unwrap(),
            kind: ObjectKind::Prim,
        }];
        let held = path("/N.r[/Other{v=a}Child]").unwrap();
        let moved = path("/T.r[/Other{v=a}Child]").unwrap();
        assert_eq!(project_value_path(&held, &edits), Some(moved));
        let held = path("/G.r[/N/C].w").unwrap();
        assert_eq!(project_value_path(&held, &edits), Some(held.clone()));
    }

    /// Each move of a batch applies to a held path where its source is a
    /// prefix of the path as the earlier moves left it, outside its
    /// brackets, as C++ fixes a target one edit at a time: the last move
    /// leaves the bracket the first one re-rooted.
    #[test]
    fn project_move_chain() {
        let edits = [("/N", "/T"), ("/T/C", "/G/C"), ("/T", "/U")].map(|(src, dst)| NamespaceEdit::Move {
            src: path(src).unwrap(),
            dst: path(dst).unwrap(),
            kind: ObjectKind::Prim,
        });
        let held = path("/N/C.out[/N].w").unwrap();
        assert_eq!(project_value_path(&held, &edits), Some(path("/G/C.out[/T].w").unwrap()));
    }

    /// A root referencing `model.usda` so `/Ref/Geom` composes across the arc
    /// with no local spec — the case that needs a relocate to edit.
    fn referenced_stage() -> Stage {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
        });
        Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default())
    }

    #[test]
    fn relocate_moves_cross_arc() {
        let stage = referenced_stage();
        assert!(valid(&stage, "/Ref/Geom"));
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        // The relocate is authored on the local layer stack...
        let relocates = layer_relocates(&stage.root_layer());
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Geom").unwrap() && t == &path("/Ref/Renamed").unwrap())
        );
        // ...and the composed prim moves to the relocate target.
        assert!(valid(&stage, "/Ref/Renamed"));
        assert!(!valid(&stage, "/Ref/Geom"));
    }

    #[test]
    fn relocate_deletes_cross_arc() {
        let stage = referenced_stage();
        NamespaceEditor::new(&stage)
            .delete_prim(path("/Ref/Geom").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let relocates = layer_relocates(&stage.root_layer());
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Geom").unwrap() && t.is_empty())
        );
        assert!(!valid(&stage, "/Ref/Geom"));
    }

    #[test]
    fn rejects_composed_only_dst() {
        // `/Ref/Geom` composes across the reference with no local spec; a move
        // onto it must still collide rather than silently overlay it.
        let stage = referenced_stage();
        stage.define_prim("/Src").unwrap();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Src").unwrap(), path("/Ref/Geom").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::DestinationExists(_))
        ));
    }

    #[test]
    fn can_apply_dry_run() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor.move_prim(path("/A").unwrap(), path("/B").unwrap()).unwrap();
        // A feasible batch checks out, and the dry run leaves the stage untouched.
        editor.can_apply().unwrap();
        assert!(valid(&stage, "/A"));
        assert!(!valid(&stage, "/B"));
        // The same editor still applies for real afterward.
        editor.apply().unwrap();
        assert!(valid(&stage, "/B"));
        assert!(!valid(&stage, "/A"));
    }

    #[test]
    fn rejects_no_edits() {
        let stage = sample();
        assert!(matches!(
            NamespaceEditor::new(&stage).can_apply(),
            Err(NamespaceEditError::NoEdits)
        ));
    }

    #[test]
    fn rejects_missing_source() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor.move_prim(path("/Nope").unwrap(), path("/B").unwrap()).unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::SourceNotFound(_))));
    }

    #[test]
    fn rejects_collision() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor.move_prim(path("/A").unwrap(), path("/Keep").unwrap()).unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::DestinationExists(_))
        ));
    }

    #[test]
    fn rejects_self_descendant() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/A").unwrap(), path("/A/Inside").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::DestinationUnderSource { .. })
        ));
    }

    #[test]
    fn rejects_cross_arc_descendant() {
        let stage = referenced_stage();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Geom/Sub").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::DestinationUnderSource { .. })
        ));
    }

    #[test]
    fn rejects_kind_mismatch() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/A").unwrap(), path("/Other.con").unwrap())
            .unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::KindMismatch)));
    }

    #[test]
    fn rejects_prim_path_in_property_edit() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        // A prim path handed to a property method is rejected, not silently
        // moved as a prim subtree.
        editor.move_property(path("/A").unwrap(), path("/B").unwrap()).unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::KindMismatch)));
    }

    #[test]
    fn rejects_property_path_in_prim_edit() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_prim(path("/A.out").unwrap()).unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::KindMismatch)));
    }

    /// A stage whose root layer holds `/Prim`, and inside its `{set=sel}` variant
    /// a child `/Prim/child` (with an attribute connected to `/Prim/other.in`)
    /// and a sibling `/Prim/sibling`. The edit target is left on the variant, so
    /// a namespace edit authors at `{set=sel}` paths.
    fn variant_stage() -> Stage {
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        stage.define_prim("/Prim").unwrap();
        let root = stage.root_layer().identifier().to_string();
        stage
            .set_edit_target(EditTarget::for_local_direct_variant(root, path("/Prim{set=sel}").unwrap()).unwrap())
            .unwrap();
        stage.define_prim("/Prim/child").unwrap();
        stage
            .create_attribute("/Prim/child.out", "double")
            .unwrap()
            .set_connections([path("/Prim/other.in").unwrap()])
            .unwrap();
        stage.define_prim("/Prim/sibling").unwrap();
        stage
    }

    /// A variant-target rename authors at the `{set=sel}` paths: the child spec
    /// and its attribute move inside the variant, the connection target stays
    /// free of variant selections, and the variant sibling is untouched.
    #[test]
    fn variant_rename() {
        let stage = variant_stage();
        NamespaceEditor::new(&stage)
            .move_prim(path("/Prim/child").unwrap(), path("/Prim/renamed").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let layer = stage.root_layer().borrow();
        let data = layer.data();
        assert_eq!(
            data.spec_type(&path("/Prim{set=sel}renamed").unwrap()),
            Some(sdf::SpecType::Prim)
        );
        assert_eq!(
            data.spec_type(&path("/Prim{set=sel}renamed.out").unwrap()),
            Some(sdf::SpecType::Attribute)
        );
        assert!(!data.has_spec(&path("/Prim{set=sel}child").unwrap()));
        // The sibling inside the variant is left alone.
        assert_eq!(
            data.spec_type(&path("/Prim{set=sel}sibling").unwrap()),
            Some(sdf::SpecType::Prim)
        );
        // The connection target never carries a variant selection.
        let connections = data
            .try_field(
                &path("/Prim{set=sel}renamed.out").unwrap(),
                FieldKey::ConnectionPaths.as_str(),
            )
            .unwrap()
            .expect("connections authored")
            .into_owned()
            .try_as_path_list_op()
            .expect("connections are a path list op");
        assert_eq!(connections.explicit_items(), vec![path("/Prim/other.in").unwrap()]);
    }

    /// A variant-target reparent moves the child subtree under another variant
    /// prim, landing at the `{set=sel}` destination.
    #[test]
    fn variant_reparent() {
        let stage = variant_stage();
        NamespaceEditor::new(&stage)
            .move_prim(path("/Prim/child").unwrap(), path("/Prim/sibling/child").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let layer = stage.root_layer().borrow();
        let data = layer.data();
        assert_eq!(
            data.spec_type(&path("/Prim{set=sel}sibling/child").unwrap()),
            Some(sdf::SpecType::Prim)
        );
        assert!(!data.has_spec(&path("/Prim{set=sel}child").unwrap()));
    }

    /// A variant-target delete removes the child spec inside the variant.
    #[test]
    fn variant_delete() {
        let stage = variant_stage();
        NamespaceEditor::new(&stage)
            .delete_prim(path("/Prim/child").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let layer = stage.root_layer().borrow();
        let data = layer.data();
        assert!(!data.has_spec(&path("/Prim{set=sel}child").unwrap()));
        assert!(!data.has_spec(&path("/Prim{set=sel}child.out").unwrap()));
        assert_eq!(
            data.spec_type(&path("/Prim{set=sel}sibling").unwrap()),
            Some(sdf::SpecType::Prim)
        );
    }

    /// A variant edit target cannot author a direct (local) opinion that composes
    /// at the same path as the variant content. Moving such a prim is rejected
    /// rather than silently moving only the variant copy and leaving the stronger
    /// direct opinion composed: `/Prim/child` is defined both directly and inside
    /// the selected `{set=sel}` variant, so the variant target reaches only one of
    /// its two contributors.
    #[test]
    fn variant_rejects_direct_opinion() {
        let text = r#"#usda 1.0
            def "Prim" (
                variants = { string set = "sel" }
                variantSets = "set"
            ) {
                def "child" {}
                variantSet "set" = {
                    "sel" {
                        def "child" {}
                    }
                }
            }
"#;
        let stage = usda_stage(text);
        // The prim composes from both the direct opinion and the variant.
        assert!(valid(&stage, "/Prim/child"));
        let root = stage.root_layer().identifier().to_string();
        stage
            .set_edit_target(EditTarget::for_local_direct_variant(root, path("/Prim{set=sel}").unwrap()).unwrap())
            .unwrap();

        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Prim/child").unwrap(), path("/Prim/renamed").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::RequiresRelocate(_))
        ));
    }

    /// A prim arriving across an arc inside a variant moves or goes only by a
    /// relocate, and a relocate holds no variant selection, so an edit on the
    /// variant's target is refused.
    #[test]
    fn variant_arc_content_refused() {
        let text = r#"#usda 1.0
            def "Asset" {
                def "Child" {}
            }
            def "Prim" (
                variants = { string set = "sel" }
                variantSets = "set"
            ) {
                variantSet "set" = {
                    "sel" (references = </Asset>) {}
                }
            }
"#;
        let stage = usda_stage(text);
        assert!(valid(&stage, "/Prim/Child"));
        let root = stage.root_layer().identifier().to_string();
        stage
            .set_edit_target(EditTarget::for_local_direct_variant(root, path("/Prim{set=sel}").unwrap()).unwrap())
            .unwrap();

        let edits: [fn(&mut NamespaceEditor); 2] = [
            |editor| editor.move_prim("/Prim/Child", "/Prim/Renamed").map(drop).unwrap(),
            |editor| editor.delete_prim("/Prim/Child").map(drop).unwrap(),
        ];
        for stage_edit in edits {
            let mut editor = NamespaceEditor::new(&stage);
            stage_edit(&mut editor);
            assert!(matches!(
                editor.can_apply(),
                Err(NamespaceEditError::RequiresRelocate(_))
            ));
        }
    }

    /// A stage where `/Ref` references `model.usda`'s `/Model`, bringing in two
    /// children `/Ref/A` and `/Ref/B` with no local specs. The edit target is
    /// left on the reference arc, so a namespace edit authors into `model.usda`
    /// in the `/Model` namespace.
    fn arc_target_stage() -> Stage {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/A", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/B", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();
        stage
    }

    /// A path in the arc's layer naming the moved prim outside its brackets
    /// follows a move through the reference edit target, in the layer's
    /// namespace, with a bracketed target the move re-roots and beside one
    /// the arc does not reach. One naming it only inside its brackets stays
    /// as authored.
    #[test]
    fn arc_move_bracket_target() {
        let stage = arc_target_stage();
        let model = stage.layer("model.usda").unwrap().expect("model layer");
        let t = path("/Model/B.t").unwrap();
        model
            .edit(|e| {
                sdf::RelationshipSpec::new(e.data_mut(), "/Model/B.out", Variability::Varying, false)?;
                sdf::RelationshipSpec::new(e.data_mut(), "/Model/B.t", Variability::Varying, false)?;
                let targets = sdf::PathListOp::explicit([
                    path("/Model/B.out[/Model/A].w").unwrap(),
                    path("/Model/A.r[/Outside].w").unwrap(),
                    path("/Model/A.r[/Model/A/X].w").unwrap(),
                ]);
                e.data_mut()
                    .set_field(&t, FieldKey::TargetPaths.as_str(), vt::Value::PathListOp(targets));
                Ok(())
            })
            .unwrap();

        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/C").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let model = model.borrow();
        let targets = model
            .data()
            .try_field(&t, FieldKey::TargetPaths.as_str())
            .unwrap()
            .unwrap()
            .into_owned();
        let expected = sdf::PathListOp::explicit([
            path("/Model/B.out[/Model/A].w").unwrap(),
            path("/Model/C.r[/Outside].w").unwrap(),
            path("/Model/C.r[/Model/C/X].w").unwrap(),
        ]);
        assert_eq!(targets, vt::Value::PathListOp(expected));
    }

    /// A cross-arc move authors the structural move into the arc source layer
    /// (not the root), and the prim composes back through the arc.
    #[test]
    fn arc_move_child() {
        let stage = arc_target_stage();
        assert!(valid(&stage, "/Ref/A"));
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let model = stage.layer("model.usda").unwrap().expect("model layer").borrow();
        assert_eq!(
            model.data().spec_type(&path("/Model/Renamed").unwrap()),
            Some(sdf::SpecType::Prim)
        );
        assert!(!model.data().has_spec(&path("/Model/A").unwrap()));
        // The edit landed in the source layer, not the root.
        assert!(
            !stage
                .root_layer()
                .borrow()
                .data()
                .has_spec(&path("/Ref/Renamed").unwrap())
        );
        assert!(valid(&stage, "/Ref/Renamed"));
        assert!(!valid(&stage, "/Ref/A"));
        // No relocate is authored: the move is a direct edit of the source.
        assert!(layer_relocates(&stage.root_layer()).is_empty());
    }

    /// A cross-arc delete removes the spec from the arc source layer, so the prim
    /// stops composing.
    #[test]
    fn arc_delete_child() {
        let stage = arc_target_stage();
        NamespaceEditor::new(&stage)
            .delete_prim(path("/Ref/A").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let model = stage.layer("model.usda").unwrap().expect("model layer").borrow();
        assert!(!model.data().has_spec(&path("/Model/A").unwrap()));
        assert!(!valid(&stage, "/Ref/A"));
        assert!(valid(&stage, "/Ref/B"));
    }

    /// An arc edit target resolves to the referenced asset's own layer stack even
    /// when that asset is also sublayered into the root: the authoring stack is
    /// taken from the target node, not inferred from the layer's root-stack
    /// membership, so a valid cross-arc move is not wrongly rejected.
    #[test]
    fn arc_target_referenced_and_sublayered() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.data_mut().set_field(
                &sdf::Path::abs_root(),
                FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["model.usda".into()].into()),
            );
            reference_model(e);
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/A", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Ref/A"));
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();

        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        assert!(
            stage
                .layer("model.usda")
                .unwrap()
                .expect("model layer")
                .prim("/Model/Renamed")
                .unwrap()
                .is_some()
        );
        assert!(valid(&stage, "/Ref/Renamed"));
        assert!(!valid(&stage, "/Ref/A"));
        assert!(layer_relocates(&stage.root_layer()).is_empty());
    }

    /// A cross-arc move follows an external relationship target authored in the
    /// arc source layer: a sibling relationship to the moved prim is rewritten in
    /// the source's namespace and composes back through the arc.
    #[test]
    fn arc_move_fixes_target() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/A", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/B", Specifier::Def, "").unwrap();
            sdf::RelationshipSpec::new(e.data_mut(), "/Model/B.rel", Variability::Varying, false).unwrap();
            e.data_mut().set_field(
                &path("/Model/B.rel").unwrap(),
                FieldKey::TargetPaths.as_str(),
                vt::Value::PathListOp(sdf::PathListOp::explicit([path("/Model/A").unwrap()])),
            );
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();

        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        // The sibling relationship target follows the move, in the source layer's
        // namespace, and composes back through the arc.
        let model = stage.layer("model.usda").unwrap().expect("model layer").borrow();
        let op = model
            .data()
            .try_field(&path("/Model/B.rel").unwrap(), FieldKey::TargetPaths.as_str())
            .unwrap()
            .expect("targets authored")
            .into_owned()
            .try_as_path_list_op()
            .expect("targets are a path list op");
        assert_eq!(op.explicit_items(), vec![path("/Model/Renamed").unwrap()]);
        assert_eq!(rel_targets(&stage, "/Ref/B.rel"), vec!["/Ref/Renamed"]);
    }

    /// A move onto a destination occupied by another referenced child collides,
    /// detected against the arc source layer's overlay.
    #[test]
    fn arc_dest_occupied() {
        let stage = arc_target_stage();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/B").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::DestinationExists(_))
        ));
    }

    /// A move endpoint outside the arc's reach is rejected up front: the
    /// destination cannot be mapped into the arc source layer.
    #[test]
    fn mapped_outside_arc() {
        let stage = arc_target_stage();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/A").unwrap(), path("/Elsewhere").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::Stage(StageAuthoringError::OutsideEditTarget { .. }))
        ));
    }

    /// A `/Ref` referencing `model.usda`'s `/Model`, which itself references
    /// `deep.usda`'s `/Deep` so `/Ref/Inner` arrives across an arc nested below
    /// the reference target — it has no spec in `model.usda`. The edit target is
    /// left on the `/Ref` reference arc, writing into `model.usda`.
    fn deep_arc_stage() -> Stage {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            // /Model brings in its own children across a deeper reference, so
            // they have no spec in this layer.
            e.data_mut().set_field(
                &path("/Model").unwrap(),
                FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    asset_path: "deep.usda".into(),
                    prim_path: path("/Deep").unwrap(),
                    ..Default::default()
                }])),
            );
        });
        let mut deep = sdf::Layer::new_in_memory("deep.usda");
        edit_layer(&mut deep, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Deep", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Deep/Inner", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model, deep], 0, pcp::Diagnostics::default());
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();
        stage
    }

    /// A mapped move of a source arriving across an arc nested below the target
    /// synthesizes a relocate in the target's own layer stack (here
    /// `model.usda`), expressed in the target's namespace, and the prim composes
    /// back through the outer reference.
    #[test]
    fn mapped_deep_arc_move() {
        let stage = deep_arc_stage();
        assert!(valid(&stage, "/Ref/Inner"));

        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Inner").unwrap(), path("/Ref/Moved").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        // The relocate lands in the target's stack, in the target's namespace.
        let model = stage.layer("model.usda").unwrap().expect("model layer");
        assert!(
            layer_relocates(&model)
                .iter()
                .any(|(s, t)| s == &path("/Model/Inner").unwrap() && t == &path("/Model/Moved").unwrap())
        );
        // Not in the consuming root stack — a relocate there would be dropped.
        assert!(layer_relocates(&stage.root_layer()).is_empty());
        // The deeper-arc content composes back at the moved path.
        assert!(valid(&stage, "/Ref/Moved"));
        assert!(!valid(&stage, "/Ref/Inner"));
    }

    /// A rename through a reference edit target keeps its place in the
    /// target layer's child list.
    #[test]
    fn mapped_rename_keeps_place() {
        let stage = mapped_stage(|_| {});
        stage.define_prim("/Ref/C").unwrap();
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/A2").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let model = stage.layer("model.usda").unwrap().expect("model layer");
        let names = model
            .borrow()
            .data()
            .field(&path("/Model").unwrap(), "primChildren")
            .unwrap()
            .into_owned();
        assert_eq!(names.try_as_token_vec().unwrap(), ["A2", "C"]);
        assert_eq!(stage.prim("/Ref").unwrap().child_names().unwrap(), ["A2", "C"]);
    }

    /// A mapped delete of a source arriving across an arc nested below the
    /// target synthesizes a deletion relocate in the target's layer stack, so
    /// the prim stops composing.
    #[test]
    fn mapped_deep_arc_delete() {
        let stage = deep_arc_stage();
        assert!(valid(&stage, "/Ref/Inner"));

        NamespaceEditor::new(&stage)
            .delete_prim(path("/Ref/Inner").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let model = stage.layer("model.usda").unwrap().expect("model layer");
        assert!(
            layer_relocates(&model)
                .iter()
                .any(|(s, t)| s == &path("/Model/Inner").unwrap() && t.is_empty())
        );
        assert!(layer_relocates(&stage.root_layer()).is_empty());
        assert!(!valid(&stage, "/Ref/Inner"));
    }

    /// A mapped move of content an internal reference brings into the target —
    /// nested in the target's own layer stack, not a deeper external asset —
    /// still synthesizes a relocate there: the arc is rooted above the prim
    /// (`/Model` references `/Deep` within the same layer), so the source has no
    /// spec at the mapped path to move directly.
    #[test]
    fn mapped_internal_arc_relocates() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            // An internal reference (no asset path) to a sibling prim in the same
            // layer brings /Deep/Inner in at /Model/Inner with no spec there.
            e.data_mut().set_field(
                &path("/Model").unwrap(),
                FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    prim_path: path("/Deep").unwrap(),
                    ..Default::default()
                }])),
            );
            sdf::PrimSpec::new(e.data_mut(), "/Deep", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Deep/Inner", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Ref/Inner"));
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();

        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Inner").unwrap(), path("/Ref/Moved").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let model = stage.layer("model.usda").unwrap().expect("model layer");
        assert!(
            layer_relocates(&model)
                .iter()
                .any(|(s, t)| s == &path("/Model/Inner").unwrap() && t == &path("/Model/Moved").unwrap())
        );
        assert!(valid(&stage, "/Ref/Moved"));
        assert!(!valid(&stage, "/Ref/Inner"));
    }

    /// A mapped move authors into every layer of the target's own stack that
    /// holds the source, not only the layer the target writes to. When a
    /// referenced asset's root and its sublayer both carry the source spec,
    /// both move — leaving no residual opinion in the sublayer and needing no
    /// relocate, since the content is all local to the target's stack.
    #[test]
    fn mapped_within_stack_residue() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            e.data_mut().set_field(
                &sdf::Path::abs_root(),
                FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["model_sub.usda".into()].into()),
            );
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/A", Specifier::Def, "").unwrap();
        });
        let mut model_sub = sdf::Layer::new_in_memory("model_sub.usda");
        edit_layer(&mut model_sub, |e| {
            // The sublayer of the referenced asset also contributes /Model/A.
            sdf::PrimSpec::over(e.data_mut(), "/Model/A").unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/Model/A.attr", "double", Variability::Varying, false).unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model, model_sub], 0, pcp::Diagnostics::default());
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();

        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        // Both stack layers moved their spec; no residue lingers in the sublayer.
        let model = stage.layer("model.usda").unwrap().expect("model layer").borrow();
        let model_sub = stage
            .layer("model_sub.usda")
            .unwrap()
            .expect("model_sub layer")
            .borrow();
        assert_eq!(
            model.data().spec_type(&path("/Model/Renamed").unwrap()),
            Some(sdf::SpecType::Prim)
        );
        assert!(!model.data().has_spec(&path("/Model/A").unwrap()));
        assert_eq!(
            model_sub.data().spec_type(&path("/Model/Renamed.attr").unwrap()),
            Some(sdf::SpecType::Attribute)
        );
        assert!(!model_sub.data().has_spec(&path("/Model/A").unwrap()));
        // All content is local to the target's stack, so no relocate is needed.
        assert!(model.relocates().is_empty());
        assert!(valid(&stage, "/Ref/Renamed"));
        assert!(!valid(&stage, "/Ref/A"));
    }

    /// A mapped edit that writes more than one layer of the target's stack
    /// reports its committed change with the edit-target provenance, not
    /// `LocalStack`: every stack layer is authored in the target's namespace, so
    /// the merged change must translate through the target's mapping for sinks
    /// to see composed (`/Ref/...`) rather than layer (`/Model/...`) paths.
    #[test]
    fn mapped_multi_layer_provenance() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            e.data_mut().set_field(
                &sdf::Path::abs_root(),
                FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["model_sub.usda".into()].into()),
            );
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/A", Specifier::Def, "").unwrap();
        });
        let mut model_sub = sdf::Layer::new_in_memory("model_sub.usda");
        edit_layer(&mut model_sub, |e| {
            sdf::PrimSpec::over(e.data_mut(), "/Model/A").unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/Model/A.attr", "double", Variability::Varying, false).unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model, model_sub], 0, pcp::Diagnostics::default());
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();

        let seen: Rc<Cell<Option<&'static str>>> = Rc::new(Cell::new(None));
        let _sink = {
            let seen = seen.clone();
            stage
                .add_sink(move |_: &Stage, change: &usd::CommittedChange<'_>| {
                    seen.set(Some(match change.provenance {
                        usd::Provenance::LocalStack => "local",
                        usd::Provenance::EditTarget(_) => "target",
                        usd::Provenance::DirectLayerEdit => "direct",
                    }));
                })
                .unwrap()
        };

        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        // Both model.usda and model_sub.usda moved their spec, so the commit drains
        // two layer records; the change keeps the arc target's provenance.
        assert_eq!(seen.get(), Some("target"));
    }

    /// A move spanning the local layer stack replays onto a mirror one layer
    /// at a time, and undoes in both layers.
    #[test]
    fn multi_layer_replays() {
        let make = || {
            let mut root = sdf::Layer::new_in_memory("root.usda");
            edit_layer(&mut root, |e| {
                e.data_mut().set_field(
                    &sdf::Path::abs_root(),
                    FieldKey::SubLayers.as_str(),
                    vt::Value::StringVec(vec!["sub.usda".into()].into()),
                );
                sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "Xform").unwrap();
            });
            let mut sub = sdf::Layer::new_in_memory("sub.usda");
            edit_layer(&mut sub, |e| {
                sdf::PrimSpec::over(e.data_mut(), "/A").unwrap();
                sdf::AttributeSpec::new(e.data_mut(), "/A.attr", "double", Variability::Varying, false).unwrap();
            });
            Stage::builder().make_stage(vec![root, sub], 0, pcp::Diagnostics::default())
        };
        let has_spec = |stage: &Stage, layer: &str, at: &str| {
            let layer = stage.layer(layer).unwrap().expect("a layer of the stage");
            layer.borrow().data().spec_type(&path(at).unwrap()).is_some()
        };
        let move_a = |stage: &Stage| {
            NamespaceEditor::new(stage)
                .move_prim(path("/A").unwrap(), path("/B").unwrap())
                .unwrap()
                .apply()
                .unwrap();
        };

        let source = usd::ReplayStage::from(make());
        move_a(&source);
        let diffs = source.diff();
        assert_eq!(diffs.len(), 2, "one diff per edited layer: {diffs:?}");
        let mirror = make();
        for diff in &diffs {
            mirror.apply_diff(diff, usd::ApplyMode::SourceLayer).unwrap();
        }
        for layer in ["root.usda", "sub.usda"] {
            assert!(has_spec(&mirror, layer, "/B"), "{layer}");
            assert!(!has_spec(&mirror, layer, "/A"), "{layer}");
        }
        assert!(has_spec(&mirror, "sub.usda", "/B.attr"));

        let undo = usd::UndoStage::from(make());
        move_a(&undo);
        assert!(undo.undo().unwrap());
        for layer in ["root.usda", "sub.usda"] {
            assert!(has_spec(&undo, layer, "/A"), "{layer}");
            assert!(!has_spec(&undo, layer, "/B"), "{layer}");
        }
    }

    /// A failed mapped relocate batch leaves the target's layer stack and the
    /// cache untouched: a deep-arc move (which would synthesize a relocate)
    /// followed by a missing source rolls the whole batch back, authoring no
    /// relocate and leaving composition unchanged.
    #[test]
    fn mapped_relocate_atomic() {
        let stage = deep_arc_stage();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Inner").unwrap(), path("/Ref/Moved").unwrap())
            .unwrap()
            .move_prim(path("/Ref/Missing").unwrap(), path("/Ref/X").unwrap())
            .unwrap();
        assert!(editor.apply().is_err());

        let model = stage.layer("model.usda").unwrap().expect("model layer");
        assert!(layer_relocates(&model).is_empty());
        assert!(valid(&stage, "/Ref/Inner"));
        assert!(!valid(&stage, "/Ref/Moved"));
    }

    /// A mapped batch that would synthesize an unrepresentable relocate set is
    /// rejected, not authored: relocating a grandchild out of `/Ref/Inner` and
    /// then deleting `/Ref/Inner` would orphan the moved grandchild, which no
    /// valid relocate set in the target's stack can express.
    #[test]
    fn mapped_relocate_orphans_child() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            e.data_mut().set_field(
                &path("/Model").unwrap(),
                FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    asset_path: "deep.usda".into(),
                    prim_path: path("/Deep").unwrap(),
                    ..Default::default()
                }])),
            );
        });
        let mut deep = sdf::Layer::new_in_memory("deep.usda");
        edit_layer(&mut deep, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Deep", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Deep/Inner", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Deep/Inner/Grand", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model, deep], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Ref/Inner/Grand"));
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();

        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Inner/Grand").unwrap(), path("/Ref/Grand").unwrap())
            .unwrap()
            .delete_prim(path("/Ref/Inner").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
    }

    /// A failed mapped batch leaves the arc source layer and the cache untouched:
    /// a feasible move followed by an infeasible one rolls the whole batch back.
    #[test]
    fn mapped_atomic() {
        let stage = arc_target_stage();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/Moved").unwrap())
            .unwrap()
            .move_prim(path("/Ref/Missing").unwrap(), path("/Ref/X").unwrap())
            .unwrap();
        assert!(editor.apply().is_err());

        let model = stage.layer("model.usda").unwrap().expect("model layer").borrow();
        assert!(model.data().has_spec(&path("/Model/A").unwrap()));
        assert!(!model.data().has_spec(&path("/Model/Moved").unwrap()));
        assert!(valid(&stage, "/Ref/A"));
        assert!(!valid(&stage, "/Ref/Moved"));
    }

    /// A mapped batch with no edits staged is rejected the same as a local one.
    #[test]
    fn mapped_no_source() {
        let stage = arc_target_stage();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Missing").unwrap(), path("/Ref/X").unwrap())
            .unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::SourceNotFound(_))));
    }

    /// `layers_to_edit` for a mapped target names exactly the layer it writes to.
    #[test]
    fn mapped_layers_to_edit() {
        let stage = arc_target_stage();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap();
        assert_eq!(editor.layers_to_edit().unwrap(), vec!["model.usda".to_string()]);
    }

    /// A `/Ref` referencing `model.usda`'s `/Model`, which holds `/Model/A`
    /// and sublayers `model_sub.usda`, holding what `sub` authors. The edit
    /// target is the reference arc, whose stack is `model.usda` and its
    /// sublayer.
    fn mapped_stage(sub: impl FnOnce(&mut sdf::LayerEdit<'_>)) -> Stage {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            e.data_mut().set_field(
                &sdf::Path::abs_root(),
                FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["model_sub.usda".into()].into()),
            );
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/A", Specifier::Def, "").unwrap();
        });
        let mut model_sub = sdf::Layer::new_in_memory("model_sub.usda");
        edit_layer(&mut model_sub, sub);
        let stage = Stage::builder().make_stage(vec![root, model, model_sub], 0, pcp::Diagnostics::default());
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();
        stage
    }

    /// Authors `/Model/B.rel` targeting `/Model/A`.
    fn rel_to_a(e: &mut sdf::LayerEdit<'_>) {
        sdf::RelationshipSpec::new(e.data_mut(), "/Model/B.rel", Variability::Varying, false).unwrap();
        e.data_mut().set_field(
            &path("/Model/B.rel").unwrap(),
            FieldKey::TargetPaths.as_str(),
            vt::Value::PathListOp(sdf::PathListOp::explicit([path("/Model/A").unwrap()])),
        );
    }

    /// The batch renaming `/Ref/A` to `/Ref/Renamed` through the reference.
    fn rename_ref_a(stage: &Stage) -> NamespaceEditor {
        let mut editor = NamespaceEditor::new(stage);
        editor
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap();
        editor
    }

    /// `layers_to_edit` reports a target-stack layer the fixup rewrites even
    /// when it holds no source spec: a referenced asset's sublayer carrying
    /// only a relationship target to the moved prim is rewritten by `apply`, so
    /// the preflight names it after the layer holding the moved spec.
    #[test]
    fn mapped_layers_to_edit_fixup_only() {
        let stage = mapped_stage(rel_to_a);
        let layers = rename_ref_a(&stage).layers_to_edit().unwrap();
        assert_eq!(layers, ["model.usda", "model_sub.usda"]);
    }

    /// A destination whose only spec, in a sublayer, an earlier edit of the
    /// batch removes is free for a later move.
    #[test]
    fn vacated_dst_sublayer() {
        let (_dir, stage, _sub) = guarded_stage("def \"X\" {\n    def \"Y\" {}\n}");
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .delete_prim(path("/X/Y").unwrap())
            .unwrap()
            .move_prim(path("/A").unwrap(), path("/X/Y").unwrap())
            .unwrap();
        editor.apply().unwrap();
        assert!(valid(&stage, "/X/Y"));
        assert!(!valid(&stage, "/A"));
    }

    /// Through a mapped target, a spec at the destination in a target-stack
    /// layer the batch does not write blocks the move, where the stage
    /// composes nothing there (beneath an inactive prim), and a borrow of that
    /// layer does not turn it into `Busy`.
    #[test]
    fn mapped_dst_outside() {
        let stage = mapped_stage(|e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model/X", Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &path("/Model/X").unwrap(),
                FieldKey::Active.as_str(),
                vt::Value::Bool(false),
            );
            sdf::PrimSpec::new(e.data_mut(), "/Model/X/Y", Specifier::Def, "").unwrap();
        });
        let sub = stage.layer("model_sub.usda").unwrap().expect("sublayer");
        let _guard = sub.try_borrow().unwrap();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/X/Y").unwrap())
            .unwrap();
        assert!(matches!(editor.apply(), Err(NamespaceEditError::DestinationExists(_))));
    }

    /// Through a mapped target, a borrow of a target-stack layer the batch
    /// leaves as it is does not stop the batch, and one of a layer the fixup
    /// rewrites does.
    #[test]
    fn mapped_guard_layers() {
        let stage = mapped_stage(|e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model/Other", Specifier::Def, "").unwrap();
        });
        let sub = stage.layer("model_sub.usda").unwrap().expect("sublayer");
        let guard = sub.try_borrow().unwrap();
        rename_ref_a(&stage).apply().unwrap();
        assert!(valid(&stage, "/Ref/Renamed"));
        drop(guard);

        let stage = mapped_stage(rel_to_a);
        let sub = stage.layer("model_sub.usda").unwrap().expect("sublayer");
        let _guard = sub.try_borrow().unwrap();
        assert!(is_busy(&rename_ref_a(&stage).apply()));
    }

    /// A `/Ref` referencing `model.usda`'s `/Model`, with the root layer also
    /// authoring local overrides for the prims named in `overrides` (so each
    /// composes from both the root and the arc). The edit target is left on the
    /// reference arc, writing into `model.usda`.
    fn arc_overridden_stage(overrides: &[&str]) -> Stage {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            for name in overrides {
                sdf::PrimSpec::over(e.data_mut(), format!("/Ref/{name}").as_str()).unwrap();
            }
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/A", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();
        stage
    }

    /// A mapped move onto a destination occupied only by content composed from
    /// another layer (not the target's overlay) is rejected: authoring the move
    /// into the arc source would merge with the root-layer override at the
    /// destination rather than collide.
    #[test]
    fn mapped_dest_composed_elsewhere() {
        let stage = arc_overridden_stage(&["B"]);
        assert!(valid(&stage, "/Ref/B"));
        // The target layer holds no `/Model/B` spec, so only the composed-stage
        // occupancy check catches the collision.
        assert!(
            !stage
                .layer("model.usda")
                .unwrap()
                .unwrap()
                .borrow()
                .data()
                .has_spec(&path("/Model/B").unwrap())
        );
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/B").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::DestinationExists(_))
        ));
    }

    /// A mapped move of a source that composes from both the root override and
    /// the arc is rejected: the root opinion sits in the consuming root stack,
    /// which the arc target does not own, so editing the arc source alone leaves
    /// it behind and no relocate in the target's stack can suppress it.
    #[test]
    fn mapped_source_multi_layer() {
        let stage = arc_overridden_stage(&["A"]);
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::RequiresRelocate(_))
        ));
    }

    /// A mapped delete of a source that composes from both the root override and
    /// the arc is rejected for the same reason: deleting the arc source spec
    /// alone leaves the prim composed from the root override, in a stack the arc
    /// target cannot author into.
    #[test]
    fn mapped_delete_multi_layer() {
        let stage = arc_overridden_stage(&["A"]);
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_prim(path("/Ref/A").unwrap()).unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::RequiresRelocate(_))
        ));
    }

    #[test]
    fn rejects_relative_path() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(sdf::Path::new("A").unwrap(), path("/B").unwrap())
            .unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::InvalidSource(_))));
    }

    #[test]
    fn invalid_batch_atomic() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        // A feasible move followed by an infeasible one: the batch is rejected
        // before anything is authored, so the first move never lands.
        editor
            .move_prim(path("/A").unwrap(), path("/B").unwrap())
            .unwrap()
            .move_prim(path("/Nope").unwrap(), path("/X").unwrap())
            .unwrap();
        assert!(editor.apply().is_err());
        assert!(valid(&stage, "/A"));
        assert!(!valid(&stage, "/B"));
    }

    #[test]
    fn rejects_pseudo_root() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_prim(sdf::Path::abs_root()).unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::PseudoRoot)));
    }

    #[test]
    fn layers_to_edit_lists() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_prim(path("/A").unwrap()).unwrap();
        let layers = editor.layers_to_edit().unwrap();
        assert_eq!(layers, vec![stage.root_layer().identifier().to_string()]);
    }

    #[test]
    fn layers_to_edit_rejects() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/B", Specifier::Def, "").unwrap();
            e.set_relocates(vec![
                (path("/A/X").unwrap(), path("/B/Y").unwrap()),
                (path("/C/Y").unwrap(), path("/D/Y").unwrap()),
            ])
            .unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());
        let mut editor = NamespaceEditor::new(&stage);
        editor.move_prim(path("/B").unwrap(), path("/D").unwrap()).unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
        assert!(matches!(
            editor.layers_to_edit(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
    }

    /// A pre-existing `(/Ref/Orig, /Ref/Geom)` relocate brings referenced content
    /// to `/Ref/Geom`; moving `/Ref/Geom -> /Ref/Final` retargets that live pair
    /// to `(/Ref/Orig, /Ref/Final)` rather than chaining, preserving the original
    /// source `/Ref/Orig`.
    #[test]
    fn relocate_fold_existing() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            // Pre-existing relocate bringing the referenced /Ref/Orig to /Ref/Geom.
            e.set_relocates(vec![(path("/Ref/Orig").unwrap(), path("/Ref/Geom").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Orig", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());

        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Final").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let relocates = layer_relocates(&stage.root_layer());
        // Moving the live target /Ref/Geom retargets the existing pair to
        // (/Ref/Orig, /Ref/Final); the original source /Ref/Orig is preserved and
        // no transient (/Ref/Geom, /Ref/Final) pair is authored.
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Orig").unwrap() && t == &path("/Ref/Final").unwrap()),
            "expected (/Ref/Orig, /Ref/Final) in {relocates:?}"
        );
        assert!(
            !relocates.iter().any(|(s, _)| s == &path("/Ref/Geom").unwrap()),
            "transient /Ref/Geom source must be dropped: {relocates:?}"
        );
        let targets: Vec<_> = relocates
            .iter()
            .filter(|(_, t)| !t.is_empty())
            .map(|(_, t)| t)
            .collect();
        assert_eq!(
            targets.len(),
            targets.iter().collect::<HashSet<_>>().len(),
            "duplicate destinations: {relocates:?}"
        );
    }

    /// A pre-existing relocate whose destination is a child of a deleted cross-arc
    /// prim collapses to the delete sentinel — its target re-roots onto the empty
    /// path rather than becoming a truncated path like `/Sub`.
    #[test]
    fn fold_delete_child() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            // Pre-existing relocate with a child of /Ref/Geom as its destination.
            e.set_relocates(vec![(path("/Ref/B").unwrap(), path("/Ref/Geom/Sub").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom/Sub", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());

        NamespaceEditor::new(&stage)
            .delete_prim(path("/Ref/Geom").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let relocates = layer_relocates(&stage.root_layer());
        // Deleting /Ref/Geom re-roots (/Ref/B, /Ref/Geom/Sub) onto the sentinel.
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/B").unwrap() && t.is_empty()),
            "expected (/Ref/B, '') in {relocates:?}"
        );
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Geom").unwrap() && t.is_empty()),
            "expected (/Ref/Geom, '') in {relocates:?}"
        );
    }

    /// Move a cross-arc prim then delete it in the same batch: the second edit
    /// must also produce a relocate.
    #[test]
    fn chain_move_delete() {
        let stage = referenced_stage();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .delete_prim(path("/Ref/Renamed").unwrap())
            .unwrap();
        editor.apply().unwrap();

        let relocates = layer_relocates(&stage.root_layer());
        // The chain collapses to a single delete on the original cross-arc
        // source: (/Ref/Geom, '').
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Geom").unwrap() && t.is_empty()),
            "expected (/Ref/Geom, '') in {relocates:?}"
        );
        assert!(!valid(&stage, "/Ref/Geom"));
        assert!(!valid(&stage, "/Ref/Renamed"));
    }

    /// Move a cross-arc prim, then move the result again in the same batch:
    /// both edits must produce relocates, and the first must be folded through
    /// the second so the list contains no chain.
    #[test]
    fn chain_two_moves() {
        let stage = referenced_stage();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .move_prim(path("/Ref/Renamed").unwrap(), path("/Ref/Final").unwrap())
            .unwrap();
        editor.apply().unwrap();

        let relocates = layer_relocates(&stage.root_layer());
        // The two-hop chain collapses into a single pair targeting the final
        // destination: (/Ref/Geom, /Ref/Final).
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Geom").unwrap() && t == &path("/Ref/Final").unwrap()),
            "expected (/Ref/Geom, /Ref/Final) in {relocates:?}"
        );
        // No path appears as both a source and a target (no chains).
        let sources: HashSet<_> = relocates.iter().map(|(s, _)| s).collect();
        let targets: HashSet<_> = relocates.iter().map(|(_, t)| t).collect();
        assert!(
            sources.intersection(&targets).next().is_none(),
            "chain found in {relocates:?}"
        );
        assert!(valid(&stage, "/Ref/Final"));
        assert!(!valid(&stage, "/Ref/Geom"));
        assert!(!valid(&stage, "/Ref/Renamed"));
    }

    /// A delete that targets a path only produced by a *later* edit in the
    /// same batch is rejected: the earlier edit must not be validated against
    /// a path that does not yet exist when it runs.
    #[test]
    fn rejects_premature_delete() {
        // edit 0: Delete(/Ref/Renamed) — /Ref/Renamed does not exist yet
        // edit 1: Move(/Ref/Geom → /Ref/Renamed) — would have created it
        let stage = referenced_stage();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .delete_prim(path("/Ref/Renamed").unwrap())
            .unwrap()
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::SourceNotFound(_))));
    }

    /// Two separate applies form a chain across an already-authored relocate:
    /// move `/Ref/Geom → /Ref/Renamed`, commit, then move `/Ref/Renamed →
    /// /Ref/Final`. The second batch must fold through the committed pair onto
    /// the genuine origin `/Ref/Geom`, not keep the transient `/Ref/Renamed`
    /// source, so the prim ends up composed at `/Ref/Final`.
    #[test]
    fn relocate_fold_sequential() {
        let stage = referenced_stage();
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Renamed").unwrap(), path("/Ref/Final").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let relocates = layer_relocates(&stage.root_layer());
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Geom").unwrap() && t == &path("/Ref/Final").unwrap()),
            "expected (/Ref/Geom, /Ref/Final) in {relocates:?}"
        );
        assert!(
            !relocates.iter().any(|(s, _)| s == &path("/Ref/Renamed").unwrap()),
            "transient /Ref/Renamed source must be dropped: {relocates:?}"
        );
        assert!(valid(&stage, "/Ref/Final"));
        assert!(!valid(&stage, "/Ref/Geom"));
        assert!(!valid(&stage, "/Ref/Renamed"));
    }

    /// Move a cross-arc prim, then in the same batch move a descendant that
    /// only exists under the relocated subtree: the descendant has no local
    /// spec, so it must be recognized as cross-arc and earn its own relocate
    /// authored in the relocated parent's namespace.
    #[test]
    fn chain_move_descendant() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom/Sub", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());

        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .move_prim(path("/Ref/Renamed/Sub").unwrap(), path("/Ref/Renamed/Sub2").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let relocates = layer_relocates(&stage.root_layer());
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Renamed/Sub").unwrap() && t == &path("/Ref/Renamed/Sub2").unwrap()),
            "expected (/Ref/Renamed/Sub, /Ref/Renamed/Sub2) in {relocates:?}"
        );
        assert!(valid(&stage, "/Ref/Renamed/Sub2"));
        assert!(!valid(&stage, "/Ref/Renamed/Sub"));
        assert!(!valid(&stage, "/Ref/Geom"));
    }

    /// A later move whose source descends from a moved cross-arc root but names
    /// no real prim (a typo under the relocated subtree) is rejected as
    /// `SourceNotFound` rather than gaining a phantom relocate.
    #[test]
    fn rejects_missing_descendant() {
        let stage = referenced_stage(); // /Ref/Geom has no children
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .move_prim(
                path("/Ref/Renamed/Missing").unwrap(),
                path("/Ref/Renamed/Other").unwrap(),
            )
            .unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::SourceNotFound(_))));
    }

    /// A property under a moved cross-arc root cannot be relocated (relocates
    /// are prim-only), so a cross-arc property move is rejected and authors no
    /// relocate.
    #[test]
    fn rejects_property_descendant() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/Model/Geom.attr", "double", Variability::Varying, false).unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Renamed").unwrap())
            .unwrap()
            .move_property(path("/Ref/Renamed.attr").unwrap(), path("/Ref/Renamed.attr2").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::PropertyAcrossArc(_))
        ));
        assert!(
            !layer_relocates(&stage.root_layer())
                .iter()
                .any(|(s, _)| s.is_property()),
            "no property relocate must be authored"
        );
    }

    /// A property with an opinion across a reference cannot be moved or deleted
    /// through its local overrides alone, and is refused as C++ refuses it.
    #[test]
    fn rejects_property_across_arc() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            sdf::PrimSpec::new(e.data_mut(), "/Ref/Geom", Specifier::Over, "").unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/Ref/Geom.attr", "double", Variability::Varying, false).unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/Model/Geom.attr", "double", Variability::Varying, false).unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_property(path("/Ref/Geom.attr").unwrap(), path("/Ref/Geom.attr2").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::PropertyAcrossArc(_))
        ));
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_property(path("/Ref/Geom.attr").unwrap()).unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::PropertyAcrossArc(_))
        ));
    }

    /// A `references` opinion on `prim` in the layer `asset` names, or in the
    /// authoring layer when `asset` is empty.
    fn reference(asset: &str, prim: &str) -> vt::Value {
        vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
            asset_path: asset.into(),
            prim_path: path(prim).unwrap(),
            ..Default::default()
        }]))
    }

    /// A stage over one root layer parsed from `text`.
    fn usda_stage(text: &str) -> Stage {
        let data = usda::parser::Parser::new(text).parse().expect("parse usda");
        let layer = sdf::Layer::new("root.usda", Box::new(sdf::Data::from_specs(data)));
        Stage::builder().make_stage(vec![layer], 0, pcp::Diagnostics::default())
    }

    /// A stage whose `/Model` inherits the local class `/_class`. `/Model`
    /// authors `x`, and the class authors each of `class_attrs`.
    fn class_stage(class_attrs: &[&str]) -> Stage {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/_class", Specifier::Class, "").unwrap();
            for name in class_attrs {
                let attr = path("/_class").unwrap().append_property(*name).unwrap();
                sdf::AttributeSpec::new(e.data_mut(), attr, "double", Variability::Varying, false).unwrap();
            }
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &path("/Model").unwrap(),
                FieldKey::InheritPaths.as_str(),
                vt::Value::PathListOp(sdf::PathListOp::prepended([path("/_class").unwrap()])),
            );
            sdf::AttributeSpec::new(e.data_mut(), "/Model.x", "double", Variability::Varying, false).unwrap();
        });
        Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default())
    }

    /// A property whose class opinion an earlier edit in the batch deleted is
    /// left with its local spec alone, and deletes with it.
    #[test]
    fn property_arc_site_deleted() {
        let stage = class_stage(&["x"]);
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_property(path("/Model.x").unwrap()).unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::PropertyAcrossArc(_))
        ));
        NamespaceEditor::new(&stage)
            .delete_property(path("/_class.x").unwrap())
            .unwrap()
            .delete_property(path("/Model.x").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert!(!stage.has_spec(&path("/Model.x").unwrap()).unwrap());
    }

    /// A class property an earlier edit in the batch renamed onto the edited
    /// property's name is an opinion across the arc.
    #[test]
    fn property_arc_site_moved() {
        let stage = class_stage(&["y"]);
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_property(path("/_class.y").unwrap(), path("/_class.x").unwrap())
            .unwrap()
            .delete_property(path("/Model.x").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::PropertyAcrossArc(_))
        ));
    }

    /// A class an earlier edit in the batch renamed still holds its opinion on
    /// the property, at its new path.
    #[test]
    fn property_arc_site_renamed() {
        let stage = class_stage(&["x"]);
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/_class").unwrap(), path("/_renamed").unwrap())
            .unwrap()
            .delete_property(path("/Model.x").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::PropertyAcrossArc(_))
        ));
    }

    /// A property an earlier edit in the batch renamed is looked for across
    /// the arc under its new name.
    #[test]
    fn property_arc_name_follows() {
        let stage = class_stage(&["a"]);
        NamespaceEditor::new(&stage)
            .move_property(path("/Model.x").unwrap(), path("/Model.y").unwrap())
            .unwrap()
            .move_property(path("/_class.a").unwrap(), path("/_class.x").unwrap())
            .unwrap()
            .delete_property(path("/Model.y").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert!(!stage.has_spec(&path("/Model.y").unwrap()).unwrap());
    }

    /// A property an earlier edit in the batch moved onto another prim is
    /// checked against that prim's arcs.
    #[test]
    fn property_arc_prim_follows() {
        let stage = class_stage(&["y"]);
        stage.define_prim("/A").unwrap();
        stage.create_attribute("/A.z", "double").unwrap();
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .delete_property(path("/Model.x").unwrap())
            .unwrap()
            .move_property(path("/A.z").unwrap(), path("/Model.z").unwrap())
            .unwrap()
            .move_property(path("/_class.y").unwrap(), path("/_class.z").unwrap())
            .unwrap()
            .delete_property(path("/Model.z").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::PropertyAcrossArc(_))
        ));
    }

    /// Deleting the prim an internal reference targets drops what arrives
    /// through it, so a later edit in the batch moves the local property alone.
    #[test]
    fn property_arc_site_severed() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Source", Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &path("/Source").unwrap(),
                FieldKey::References.as_str(),
                reference("ext.usda", "/X"),
            );
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &path("/Model").unwrap(),
                FieldKey::References.as_str(),
                reference("", "/Source"),
            );
            sdf::AttributeSpec::new(e.data_mut(), "/Model.attr", "double", Variability::Varying, false).unwrap();
        });
        let mut ext = sdf::Layer::new_in_memory("ext.usda");
        edit_layer(&mut ext, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/X", Specifier::Def, "").unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/X.attr", "double", Variability::Varying, false).unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, ext], 0, pcp::Diagnostics::default());
        NamespaceEditor::new(&stage)
            .delete_prim(path("/Source").unwrap())
            .unwrap()
            .delete_property(path("/Model.attr").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert!(!stage.has_spec(&path("/Model.attr").unwrap()).unwrap());
    }

    /// Through a reference edit target, a property with an opinion across an
    /// arc below the target is refused.
    #[test]
    fn arc_target_property_below() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Ref", Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &path("/Ref").unwrap(),
                FieldKey::References.as_str(),
                reference("model.usda", "/Model"),
            );
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &path("/Model/Geom").unwrap(),
                FieldKey::References.as_str(),
                reference("inner.usda", "/Inner"),
            );
            sdf::AttributeSpec::new(e.data_mut(), "/Model/Geom.attr", "double", Variability::Varying, false).unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/Model/Geom.own", "double", Variability::Varying, false).unwrap();
        });
        let mut inner = sdf::Layer::new_in_memory("inner.usda");
        edit_layer(&mut inner, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Inner", Specifier::Def, "").unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/Inner.attr", "double", Variability::Varying, false).unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model, inner], 0, pcp::Diagnostics::default());
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();

        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_property(path("/Ref/Geom.attr").unwrap(), path("/Ref/Geom.attr2").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::PropertyAcrossArc(_))
        ));
        // A property the target's own stack alone authors moves directly.
        NamespaceEditor::new(&stage)
            .move_property(path("/Ref/Geom.own").unwrap(), path("/Ref/Geom.own2").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        let model = stage.layer("model.usda").unwrap().expect("model layer").borrow();
        assert!(model.data().has_spec(&path("/Model/Geom.own2").unwrap()));
    }

    /// A property authored only inside the variant a target writes moves there,
    /// whatever prim spec sits outside the variant.
    #[test]
    fn variant_property_rename() {
        let text = r#"#usda 1.0
            def "Prim" (
                variants = { string set = "sel" }
                variantSets = "set"
            ) {
                def "child" {}
                variantSet "set" = {
                    "sel" {
                        def "child" {
                            double out
                        }
                    }
                }
            }
"#;
        let stage = usda_stage(text);
        let root = stage.root_layer().identifier().to_string();
        stage
            .set_edit_target(EditTarget::for_local_direct_variant(root, path("/Prim{set=sel}").unwrap()).unwrap())
            .unwrap();
        stage.attribute("/Prim/child.out").unwrap().is_defined().unwrap();
        let heard = Rc::new(Cell::new(Vec::new()));
        let sink = Rc::clone(&heard);
        let _subscription = stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &usd::ObjectsChanged<'_>| {
            sink.set(change.renamed_properties.to_vec());
        }));
        NamespaceEditor::new(&stage)
            .move_property(path("/Prim/child.out").unwrap(), path("/Prim/child.renamed").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        let layer = stage.root_layer().borrow();
        assert!(layer.data().has_spec(&path("/Prim{set=sel}child.renamed").unwrap()));
        // The notice names the property at its stage path, the variant
        // selection stripped.
        assert_eq!(
            heard.take(),
            [(path("/Prim/child.out").unwrap(), tf::Token::from("renamed"))]
        );
    }

    /// A rename of a property in a layer two layer stacks share names it at
    /// each prim reading it, through either stack, whichever names the edit:
    /// `model.usda` is a sublayer of the root and the asset `/Ref`
    /// references, so renaming `/Model.x` names `/Ref.x` too, and renaming
    /// `/Ref.x` through the reference names `/Model.x` (C++ gathering the
    /// dependents of each layer holding the spec). Neither old name composes
    /// after the edit.
    #[test]
    fn renamed_shared_layer() {
        let shared = || {
            let mut root = sdf::Layer::new_in_memory("root.usda");
            edit_layer(&mut root, |e| {
                e.data_mut().set_field(
                    &sdf::Path::abs_root(),
                    FieldKey::SubLayers.as_str(),
                    vt::Value::StringVec(vec!["model.usda".into()].into()),
                );
                sdf::PrimSpec::new(e.data_mut(), "/Ref", Specifier::Def, "").unwrap();
                e.data_mut().set_field(
                    &path("/Ref").unwrap(),
                    FieldKey::References.as_str(),
                    vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                        asset_path: "model.usda".into(),
                        prim_path: path("/Model").unwrap(),
                        ..Default::default()
                    }])),
                );
            });
            let mut model = sdf::Layer::new_in_memory("model.usda");
            edit_layer(&mut model, |e| {
                sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "").unwrap();
                sdf::AttributeSpec::new(e.data_mut(), "/Model.x", "double", Variability::Varying, false).unwrap();
            });
            let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
            for attr in ["/Model.x", "/Ref.x"] {
                assert!(stage.has_spec(&path(attr).unwrap()).unwrap());
            }
            stage
        };
        let renamed = |stage: &Stage, src: &str, dst: &str| {
            let heard = Rc::new(Cell::new(Vec::new()));
            let sink = Rc::clone(&heard);
            let _subscription = stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &usd::ObjectsChanged<'_>| {
                sink.set(change.renamed_properties.to_vec());
            }));
            NamespaceEditor::new(stage)
                .move_property(path(src).unwrap(), path(dst).unwrap())
                .unwrap()
                .apply()
                .unwrap();
            let heard = heard.take();
            for (old, _) in &heard {
                assert!(!stage.has_spec(old).unwrap(), "{old} still composes");
            }
            heard
                .iter()
                .map(|(old, name)| format!("{old}:{name}"))
                .collect::<Vec<_>>()
        };
        assert_eq!(renamed(&shared(), "/Model.x", "/Model.z"), ["/Model.x:z", "/Ref.x:z"]);
        let stage = shared();
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();
        assert_eq!(renamed(&stage, "/Ref.x", "/Ref.z"), ["/Model.x:z", "/Ref.x:z"]);
    }

    /// A rename names a prim reading the property only once the stage has
    /// composed it, as C++ names the dependents its cache holds, and composes
    /// none to name them: `/Ref` references `/N`, and renaming `/N/C.x`
    /// names `/Ref/C.x` only after `/Ref/C` was read.
    #[test]
    fn renamed_cached_only() {
        let renamed = |read_child: bool| {
            let stage = usda_stage(
                r#"#usda 1.0
def "N" {
    def "C" {
        double x
    }
}
def "Ref" (
    references = </N>
) {
}
"#,
            );
            assert!(stage.has_spec(&path("/N/C.x").unwrap()).unwrap());
            assert!(stage.has_spec(&path("/Ref").unwrap()).unwrap());
            if read_child {
                assert!(stage.has_spec(&path("/Ref/C.x").unwrap()).unwrap());
            }
            let heard = Rc::new(Cell::new(Vec::new()));
            let sink = Rc::clone(&heard);
            let _subscription = stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &usd::ObjectsChanged<'_>| {
                sink.set(change.renamed_properties.to_vec());
            }));
            NamespaceEditor::new(&stage)
                .move_property(path("/N/C.x").unwrap(), path("/N/C.z").unwrap())
                .unwrap()
                .apply()
                .unwrap();
            heard
                .take()
                .iter()
                .map(|(old, name)| format!("{old}:{name}"))
                .collect::<Vec<_>>()
        };
        assert_eq!(renamed(false), ["/N/C.x:z"]);
        assert_eq!(renamed(true), ["/N/C.x:z", "/Ref/C.x:z"]);
    }

    /// A batch traces each moved property through the prim moves and
    /// deletions around it, naming the properties it leaves on the prim they
    /// started on under another name.
    #[test]
    fn renamed_through_prims() {
        let mv = |src: &str, dst: &str| NamespaceEdit::Move {
            src: path(src).unwrap(),
            dst: path(dst).unwrap(),
            kind: if src.contains('.') {
                ObjectKind::Property
            } else {
                ObjectKind::Prim
            },
        };
        let delete = |at: &str| NamespaceEdit::Delete {
            path: path(at).unwrap(),
            kind: ObjectKind::Prim,
        };
        let names = |edits: &[NamespaceEdit]| -> Vec<String> {
            let mut named: Vec<String> = renamed_in_place(edits)
                .iter()
                .map(|(old, name)| format!("{old}:{name}"))
                .collect();
            named.sort();
            named
        };
        // Moved away and back with its prim.
        assert_eq!(names(&[mv("/N", "/M"), mv("/M.x", "/M.z"), mv("/M", "/N")]), ["/N.x:z"]);
        // Carried to another prim.
        assert!(names(&[mv("/N.x", "/N.z"), mv("/N", "/M")]).is_empty());
        // Beneath a moved parent, then the parent back.
        assert_eq!(
            names(&[
                mv("/P", "/Q"),
                mv("/Q/C.x", "/Q/C.z"),
                mv("/Q", "/P"),
                mv("/O.y", "/O.w")
            ]),
            ["/O.y:w", "/P/C.x:z"]
        );
        // Its prim deleted.
        assert!(names(&[mv("/P/C.x", "/P/C.z"), delete("/P")]).is_empty());
        // A sibling prim's deletion leaves it.
        assert_eq!(names(&[mv("/P/C.x", "/P/C.z"), delete("/P/D")]), ["/P/C.x:z"]);
    }

    /// A rename names a prim reading the property only when the stage's
    /// population reaches it, as C++ 26.08 names one `GetPropertyAtPath`
    /// finds: an inactive prim reading it is named, one beneath an inactive
    /// prim or outside the population mask is not, though the stage composed
    /// each. One that reads the property from a spec the edit leaves is
    /// named too, as C++ 26.08 names `/R.x` when `/R` references `/A` and
    /// `/B` and only `/A.x` is renamed: `/Own` holds its own `x`.
    #[test]
    fn renamed_population() {
        let text = r#"#usda 1.0
def "N" {
    double x
}
def "Off" (
    active = false
    references = </N>
) {
}
def "H" (
    active = false
) {
    def "R" (
        references = </N>
    ) {
    }
}
def "Own" (
    references = </N>
) {
    double x = 5
}
def "Out" (
    references = </N>
) {
}
"#;
        let data = usda::parser::Parser::new(text).parse().expect("parse usda");
        let layer = sdf::Layer::new("root.usda", Box::new(sdf::Data::from_specs(data)));
        let stage = Stage::builder()
            .mask(usd::StagePopulationMask::new(["/N", "/Off", "/H", "/Own"]).unwrap())
            .make_stage(vec![layer], 0, pcp::Diagnostics::default());
        for prim in ["/N", "/Off", "/H/R", "/Own", "/Out"] {
            stage.prim_index(prim).unwrap().graph().unwrap();
        }
        let heard = Rc::new(Cell::new(Vec::new()));
        let sink = Rc::clone(&heard);
        let _subscription = stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &usd::ObjectsChanged<'_>| {
            sink.set(change.renamed_properties.to_vec());
        }));
        NamespaceEditor::new(&stage)
            .move_property(path("/N.x").unwrap(), path("/N.z").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        let heard: Vec<String> = heard.take().iter().map(|(old, name)| format!("{old}:{name}")).collect();
        assert_eq!(heard, ["/N.x:z", "/Off.x:z", "/Own.x:z"]);
    }

    /// A relational attribute is not a property the editor moves.
    #[test]
    fn rejects_relational_attribute() {
        let stage = sample();
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_property(path("/A.rel[/B].x").unwrap()).unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::InvalidSource(_))));
        // Nor is a path through a variant selection.
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_property(path("/A{set=sel}.out").unwrap()).unwrap();
        assert!(matches!(editor.can_apply(), Err(NamespaceEditError::InvalidSource(_))));
    }

    fn nested_ref_stage(children: &[&str]) -> Stage {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
            for c in children {
                sdf::PrimSpec::new(e.data_mut(), format!("/Model/Geom/{c}").as_str(), Specifier::Def, "").unwrap();
            }
        });
        Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default())
    }

    /// Moving a descendant onto a destination occupied by a referenced sibling
    /// inside a relocated subtree collides: `/A/Other` composes from the moved
    /// `/Ref/Geom/Other`, so the second move must report `DestinationExists`.
    #[test]
    fn occupied_in_relocated() {
        let stage = nested_ref_stage(&["Sub", "Other"]);
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/A").unwrap())
            .unwrap()
            .move_prim(path("/A/Sub").unwrap(), path("/A/Other").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::DestinationExists(_))
        ));
    }

    /// After a child is relocated out of a cross-arc subtree, moving the parent
    /// root again must carry the child's relocate source with it: move
    /// `/Ref/Geom -> /A`, `/A/Sub -> /B`, then `/A -> /C` leaves the child pair
    /// sourced at `/C/Sub`, so `/B` is still created.
    #[test]
    fn child_source_follows_parent() {
        let stage = nested_ref_stage(&["Sub"]);
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/A").unwrap())
            .unwrap()
            .move_prim(path("/A/Sub").unwrap(), path("/B").unwrap())
            .unwrap()
            .move_prim(path("/A").unwrap(), path("/C").unwrap())
            .unwrap();
        editor.apply().unwrap();

        let relocates = layer_relocates(&stage.root_layer());
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/C/Sub").unwrap() && t == &path("/B").unwrap()),
            "expected (/C/Sub, /B) in {relocates:?}"
        );
        assert!(valid(&stage, "/C"));
        assert!(valid(&stage, "/B"));
        assert!(!valid(&stage, "/A"));
        assert!(!valid(&stage, "/C/Sub"));
    }

    /// Deleting a cross-arc parent after a descendant was relocated out of it
    /// cannot be represented: preserving `/B` would need a child relocate source
    /// under the deleted parent source, which Pcp rejects. The batch must fail
    /// explicitly rather than author a dead `(/A/Sub, /B)` pair that silently
    /// drops `/B`.
    #[test]
    fn delete_orphans_moved_child() {
        let stage = nested_ref_stage(&["Sub"]);
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/A").unwrap())
            .unwrap()
            .move_prim(path("/A/Sub").unwrap(), path("/B").unwrap())
            .unwrap()
            .delete_prim(path("/A").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
    }

    /// A destination vacated by earlier moves is free for a later move. With
    /// `move /Ref/A -> /Ref/B`, `move /Ref/B -> /Ref/C`, then `move /Ref/X ->
    /// /Ref/B`, the slot `/Ref/B` is transient (its occupant moved on to
    /// `/Ref/C`), so the third move must succeed rather than report
    /// `DestinationExists` just because `/Ref/B` held composed content earlier in
    /// the batch. The relocates collapse to the chain-free `(/Ref/A, /Ref/C)` and
    /// `(/Ref/X, /Ref/B)`.
    #[test]
    fn move_into_vacated_dst() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/A", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/X", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());

        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/A").unwrap(), path("/Ref/B").unwrap())
            .unwrap()
            .move_prim(path("/Ref/B").unwrap(), path("/Ref/C").unwrap())
            .unwrap()
            .move_prim(path("/Ref/X").unwrap(), path("/Ref/B").unwrap())
            .unwrap();
        editor.apply().unwrap();

        assert!(valid(&stage, "/Ref/C"));
        assert!(valid(&stage, "/Ref/B"));
        assert!(!valid(&stage, "/Ref/A"));
        assert!(!valid(&stage, "/Ref/X"));
    }

    /// Renaming a prim that carries its own reference moves the local spec (which
    /// carries the arc); the reference is rooted at the prim itself, not an
    /// ancestor, so no relocate is needed and the rename is not rejected.
    #[test]
    fn rename_referenced_prim() {
        let stage = referenced_stage();
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref").unwrap(), path("/Ref2").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert!(valid(&stage, "/Ref2/Geom"));
        assert!(!valid(&stage, "/Ref"));
        assert!(
            layer_relocates(&stage.root_layer()).is_empty(),
            "rename should author no relocate"
        );
    }

    /// Moving a property onto a destination occupied only by a referenced
    /// composed property collides: `/Ref.attr` composes from `/Model.attr`, so
    /// the move must report `DestinationExists` rather than overlay it.
    #[test]
    fn move_onto_composed_property() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            sdf::PrimSpec::new(e.data_mut(), "/Src", Specifier::Def, "").unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/Src.attr", "double", Variability::Varying, false).unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::AttributeSpec::new(e.data_mut(), "/Model.attr", "double", Variability::Varying, false).unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        // /Ref.attr composes from the referenced /Model.attr (no local spec).
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_property(path("/Src.attr").unwrap(), path("/Ref.attr").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::DestinationExists(_))
        ));
    }

    /// Moving an already-relocated prim back to its original source folds the
    /// relocate to a no-op; the edit-target metadata must be cleared rather than
    /// left holding the stale pair.
    #[test]
    fn fold_relocate_to_empty() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            e.set_relocates(vec![(path("/Ref/Orig").unwrap(), path("/Ref/Geom").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Orig", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Ref/Geom"));
        // Move the relocated prim back to its original source: the relocate folds
        // to a no-op and the metadata must be cleared.
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Orig").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        let relocates = layer_relocates(&stage.root_layer());
        assert!(relocates.is_empty(), "stale relocate left authored: {relocates:?}");
        assert!(valid(&stage, "/Ref/Orig"), "prim should be back at /Ref/Orig");
        assert!(!valid(&stage, "/Ref/Geom"), "prim should no longer be at /Ref/Geom");
    }

    /// A purely local move of a prim that hosts a relocate target carries the
    /// relocate with it: with `(/Ref/Geom, /Local/Geom)` authored, moving the
    /// local `/Local` to `/Moved` retargets the relocate to `(/Ref/Geom,
    /// /Moved/Geom)` so the relocated prim follows the namespace edit.
    #[test]
    fn local_retarget_relocate() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            sdf::PrimSpec::new(e.data_mut(), "/Local", Specifier::Def, "").unwrap();
            // /Ref/Geom is relocated under the local prim /Local.
            e.set_relocates(vec![(path("/Ref/Geom").unwrap(), path("/Local/Geom").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Local/Geom"));
        // A purely local move of /Local must carry the relocate target with it.
        NamespaceEditor::new(&stage)
            .move_prim(path("/Local").unwrap(), path("/Moved").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        let relocates = layer_relocates(&stage.root_layer());
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Geom").unwrap() && t == &path("/Moved/Geom").unwrap()),
            "relocate target should follow the local move: {relocates:?}"
        );
        assert!(
            valid(&stage, "/Moved/Geom"),
            "relocated prim should follow to /Moved/Geom"
        );
        assert!(!valid(&stage, "/Local/Geom"));
    }

    /// A purely local rename that neither creates nor changes a relocate must
    /// succeed even when the layer already holds a structurally-invalid relocate
    /// that Pcp drops as a recoverable error; the batch is not blamed for the
    /// pre-existing pair.
    #[test]
    fn local_keeps_invalid() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Local", Specifier::Def, "").unwrap();
            // A pre-existing structurally-invalid relocate (root-prim source) that
            // Pcp drops as a recoverable error. The batch below does not touch it.
            e.set_relocates(vec![(path("/B").unwrap(), path("/C").unwrap())])
                .unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());
        NamespaceEditor::new(&stage)
            .move_prim(path("/Local").unwrap(), path("/Moved").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert!(valid(&stage, "/Moved"));
        assert!(!valid(&stage, "/Local"));
    }

    #[test]
    fn invalid_seed_resurrection() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/A/X", Specifier::Def, "").unwrap();
            e.set_relocates(vec![(path("/A/X").unwrap(), path("/A").unwrap())])
                .unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());
        let mut editor = NamespaceEditor::new(&stage);
        editor.move_prim(path("/A").unwrap(), path("/C").unwrap()).unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
        assert!(valid(&stage, "/A"));
        assert!(!valid(&stage, "/C"));
        assert_eq!(
            layer_relocates(&stage.root_layer()),
            vec![(path("/A/X").unwrap(), path("/A").unwrap())]
        );
    }

    /// A relocate authored on a sublayer (not the edit target) folds with a move
    /// of the relocated prim: moving `/Ref/Geom` to `/Ref/Final` lets fixup
    /// remap the sublayer pair to `(/Ref/Orig, /Ref/Final)` and authors no
    /// conflicting duplicate on the root, so the prim ends up at `/Ref/Final`.
    #[test]
    fn relocate_in_sublayer_folds() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.data_mut().set_field(
                &sdf::Path::abs_root(),
                FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["sub.usda".into()].into()),
            );
            reference_model(e);
        });
        let mut sub = sdf::Layer::new_in_memory("sub.usda");
        edit_layer(&mut sub, |e| {
            // The relocate lives on the sublayer, not the edit target (root).
            e.set_relocates(vec![(path("/Ref/Orig").unwrap(), path("/Ref/Geom").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Orig", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, sub, model], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Ref/Geom"), "sublayer relocate should compose");
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Final").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert!(valid(&stage, "/Ref/Final"), "relocated prim should move to /Ref/Final");
        assert!(!valid(&stage, "/Ref/Geom"));
        // No conflicting duplicate authored on the root edit target.
        let relocates = layer_relocates(&stage.root_layer());
        assert!(relocates.is_empty(), "root should author no relocate: {relocates:?}");
    }

    /// The synthesized relocate must be validated against the whole local stack,
    /// not the edit target alone: a sublayer pair `(/Ref/C, /Ref/D)` makes the
    /// new root pair `(/Ref/X, /Ref/C)` a target-is-source chain that Pcp drops,
    /// so the batch is rejected rather than silently failing to compose.
    #[test]
    fn rejects_cross_layer_conflict() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.data_mut().set_field(
                &sdf::Path::abs_root(),
                FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["sub.usda".into()].into()),
            );
            reference_model(e);
        });
        let mut sub = sdf::Layer::new_in_memory("sub.usda");
        edit_layer(&mut sub, |e| {
            e.set_relocates(vec![(path("/Ref/C").unwrap(), path("/Ref/D").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/X", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, sub, model], 0, pcp::Diagnostics::default());
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/X").unwrap(), path("/Ref/C").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
    }

    /// A structurally-invalid pre-existing relocate is dropped by Pcp before
    /// conflict detection, so it must not block a newly synthesized pair: with an
    /// invalid `(/B, /C)` authored, moving referenced `/Ref/X` to `/B` (whose
    /// target coincides with the invalid pair's source) still succeeds.
    #[test]
    fn new_ignores_invalid() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            // Invalid: a root prim cannot be a relocate source. Pcp drops it.
            e.set_relocates(vec![(path("/B").unwrap(), path("/C").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/X", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/X").unwrap(), path("/B").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert!(valid(&stage, "/B"));
        assert!(!valid(&stage, "/Ref/X"));
    }

    /// A structurally-invalid seed relocate is metadata only: Pcp ignores it, so
    /// the namespace editor must not evolve it as a live relocate even when its
    /// target overlaps the edited path. Moving the referenced `/Ref/Geom` authors
    /// a new valid pair and leaves the invalid old pair unchanged.
    #[test]
    fn invalid_seed_stays_inert() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            e.set_relocates(vec![(path("/A").unwrap(), path("/Ref/Geom").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Geom").unwrap(), path("/Final").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let relocates = layer_relocates(&stage.root_layer());
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/A").unwrap() && t == &path("/Ref/Geom").unwrap()),
            "invalid old pair should remain unchanged: {relocates:?}"
        );
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Geom").unwrap() && t == &path("/Final").unwrap()),
            "valid move pair should be authored: {relocates:?}"
        );
        assert!(valid(&stage, "/Final"));
        assert!(!valid(&stage, "/Ref/Geom"));
    }

    /// A pre-existing relocate dropped only by a conflict must follow namespace
    /// moves with the conflicting pair. If it stayed at the old target while the
    /// conflicting pair moved away, Pcp would start applying it and hide
    /// `/Other/X`.
    #[test]
    fn inactive_conflict_reprojects() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/World", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Other", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Other/X", Specifier::Def, "").unwrap();
            e.set_relocates(vec![
                (path("/World/A").unwrap(), path("/World/C").unwrap()),
                (path("/Other/X").unwrap(), path("/World/A/B").unwrap()),
            ])
            .unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Other/X"));

        NamespaceEditor::new(&stage)
            .move_prim(path("/World").unwrap(), path("/Scene").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let relocates = layer_relocates(&stage.root_layer());
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Scene/A").unwrap() && t == &path("/Scene/C").unwrap()),
            "conflicting pair target should follow /World -> /Scene: {relocates:?}"
        );
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/Other/X").unwrap() && t == &path("/Scene/A/B").unwrap()),
            "dropped pair target should follow /World -> /Scene: {relocates:?}"
        );
        assert!(valid(&stage, "/Other/X"));
    }

    /// A weaker duplicate-source relocate is ignored by Pcp extraction. Its
    /// target must not make a cross-arc move look like a continuation of a live
    /// relocate; the move still needs its own pair.
    #[test]
    fn duplicate_source_inert() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.data_mut().set_field(
                &sdf::Path::abs_root(),
                FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["sub.usda".into()].into()),
            );
            reference_model(e);
            e.set_relocates(vec![(path("/Ref/Orig").unwrap(), path("/Ref/Strong").unwrap())])
                .unwrap();
        });
        let mut sub = sdf::Layer::new_in_memory("sub.usda");
        edit_layer(&mut sub, |e| {
            e.set_relocates(vec![(path("/Ref/Orig").unwrap(), path("/Ref/Geom").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Orig", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, sub, model], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Ref/Strong"));
        assert!(valid(&stage, "/Ref/Geom"));

        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref/Geom").unwrap(), path("/Final").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let root_relocates = layer_relocates(&stage.root_layer());
        assert!(
            root_relocates
                .iter()
                .any(|(s, t)| s == &path("/Ref/Geom").unwrap() && t == &path("/Final").unwrap()),
            "move pair should be authored: {root_relocates:?}"
        );
        assert!(valid(&stage, "/Final"));
        assert!(!valid(&stage, "/Ref/Geom"));
    }

    /// Fresh relocates authored on a stronger edit target must validate at that
    /// layer's strength, ahead of weaker sublayer pairs with the same source.
    #[test]
    fn edit_target_strength() {
        let root = pcp::LayerId::from_raw(0);
        let sub = pcp::LayerId::from_raw(1);
        let source = path("/Ref/X").unwrap();
        let weak_target = path("/Ref/T").unwrap();
        let move_target = path("/Final").unwrap();
        let mut seeds = HashMap::new();
        seeds.insert(sub, vec![(source.clone(), weak_target.clone())]);

        let mut move_plan = RelocateStackPlan::new(&[root, sub], &seeds, root);
        move_plan.record_move(&source, &move_target, true).unwrap();
        let combined = move_plan.combined();
        assert_eq!(combined[0].pair, (source.clone(), move_target));
        assert!(combined[0].fresh);
        let pairs: sdf::RelocateList = combined.iter().map(|r| r.pair.clone()).collect();
        let status = pcp::analyze_relocate_occurrences(&pairs);
        assert_eq!(pcp::first_unrepresentable_relocate(&combined, &status), None);

        let mut delete_plan = RelocateStackPlan::new(&[root, sub], &seeds, root);
        delete_plan.record_delete(&source, true).unwrap();
        let combined = delete_plan.combined();
        assert_eq!(combined[0].pair, (source, sdf::Path::default()));
        assert!(combined[0].fresh);
        let pairs: sdf::RelocateList = combined.iter().map(|r| r.pair.clone()).collect();
        let status = pcp::analyze_relocate_occurrences(&pairs);
        assert_eq!(pcp::first_unrepresentable_relocate(&combined, &status), None);
    }

    #[test]
    fn rejects_deleted_source() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            sdf::PrimSpec::new(e.data_mut(), "/Local", Specifier::Def, "").unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom/Sub", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());

        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/A").unwrap())
            .unwrap()
            .delete_prim(path("/A/Sub").unwrap())
            .unwrap()
            .move_prim(path("/Local").unwrap(), path("/A/Sub").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
        assert!(valid(&stage, "/Local"));
        assert!(!valid(&stage, "/A"));
    }

    /// Deleting a prim relocated by a sublayer empties that sublayer pair (its
    /// target collapses to the delete sentinel) so the prim stops composing,
    /// rather than leaving the pair pointing at a now-deleted path.
    #[test]
    fn delete_sublayer_relocate_target() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.data_mut().set_field(
                &sdf::Path::abs_root(),
                FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["sub.usda".into()].into()),
            );
            reference_model(e);
        });
        let mut sub = sdf::Layer::new_in_memory("sub.usda");
        edit_layer(&mut sub, |e| {
            e.set_relocates(vec![(path("/Ref/Orig").unwrap(), path("/Ref/Geom").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Orig", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, sub, model], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Ref/Geom"));
        NamespaceEditor::new(&stage)
            .delete_prim(path("/Ref/Geom").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert!(
            !valid(&stage, "/Ref/Geom"),
            "deleted relocated prim should no longer compose"
        );
    }

    fn sublayer_relocate_stage(relocate: (&str, &str), model_children: &[&str]) -> Stage {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.data_mut().set_field(
                &sdf::Path::abs_root(),
                FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["sub.usda".into()].into()),
            );
            reference_model(e);
            sdf::PrimSpec::new(e.data_mut(), "/Local", Specifier::Def, "").unwrap();
        });
        let mut sub = sdf::Layer::new_in_memory("sub.usda");
        edit_layer(&mut sub, |e| {
            e.set_relocates(vec![(path(relocate.0).unwrap(), path(relocate.1).unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            for c in model_children {
                sdf::PrimSpec::new(e.data_mut(), format!("/Model/{c}").as_str(), Specifier::Def, "").unwrap();
            }
        });
        Stage::builder().make_stage(vec![root, sub, model], 0, pcp::Diagnostics::default())
    }

    /// Deleting a prim whose relocated child (described by a sublayer pair) was
    /// moved out of the deleted subtree earlier in the batch is rejected, like
    /// the edit-target orphan case: no valid relocate set keeps the moved child
    /// while deleting its parent.
    #[test]
    fn delete_orphans_sublayer_child() {
        let stage = sublayer_relocate_stage(("/Ref/Orig", "/Ref/Geom"), &["Orig"]);
        assert!(valid(&stage, "/Ref/Geom"));
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/B").unwrap())
            .unwrap()
            .delete_prim(path("/Ref").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
    }

    /// A relocate target on a sublayer that an earlier edit moved is recognized
    /// by a later edit: moving local `/Local -> /Moved` carries the sublayer pair
    /// `(/Ref/Orig, /Local/Geom)` to `/Moved/Geom`, and the subsequent move of
    /// `/Moved/Geom -> /Final` retargets that same pair instead of synthesizing a
    /// conflicting duplicate.
    #[test]
    fn sublayer_target_reprojects() {
        let stage = sublayer_relocate_stage(("/Ref/Orig", "/Local/Geom"), &["Orig"]);
        assert!(valid(&stage, "/Local/Geom"));
        NamespaceEditor::new(&stage)
            .move_prim(path("/Local").unwrap(), path("/Moved").unwrap())
            .unwrap()
            .move_prim(path("/Moved/Geom").unwrap(), path("/Final").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert!(valid(&stage, "/Final"));
        assert!(!valid(&stage, "/Moved/Geom"));
    }

    /// A sublayer two sublayers share is named once.
    #[test]
    fn shared_sublayer_once() {
        let (_dir, stage) = usd::stage::tests::scene(&[
            ("root.usda", "(\n    subLayers = [@./a.usda@, @./b.usda@]\n)"),
            ("a.usda", "(\n    subLayers = [@./common.usda@]\n)"),
            ("b.usda", "(\n    subLayers = [@./common.usda@]\n)"),
            ("common.usda", "def \"A\" {}"),
        ])
        .unwrap();
        let layers = rename_a(&stage).layers_to_edit().unwrap();
        assert_eq!(layers.len(), 1, "got {layers:?}");
        assert!(layers[0].ends_with("common.usda"), "got {layers:?}");
    }

    /// A borrow of a sublayer the batch writes only for its relocates stops
    /// the batch with `Busy`; released, the batch moves the relocated prim.
    #[test]
    fn guard_relocate_layer_busy() {
        let stage = sublayer_relocate_stage(("/Ref/Orig", "/Local/Geom"), &["Orig"]);
        let sub = stage.layer("sub.usda").unwrap().expect("sublayer");
        let move_geom = || {
            let mut editor = NamespaceEditor::new(&stage);
            editor
                .move_prim(path("/Local/Geom").unwrap(), path("/Final").unwrap())
                .unwrap();
            editor
        };
        let guard = sub.try_borrow().unwrap();
        assert!(is_busy(&move_geom().apply()));
        drop(guard);
        move_geom().apply().unwrap();
        assert!(valid(&stage, "/Final"));
    }

    /// Renaming a prim that owns a subroot reference (`@model@</Model/Geom>`)
    /// moves the local spec that carries the reference; the arc is authored at
    /// the prim itself, so no relocate is needed and the rename is not rejected.
    #[test]
    fn rename_subroot_referenced_prim() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Ref", Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &path("/Ref").unwrap(),
                FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    asset_path: "model.usda".into(),
                    prim_path: path("/Model/Geom").unwrap(),
                    ..Default::default()
                }])),
            );
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "Xform").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        NamespaceEditor::new(&stage)
            .move_prim(path("/Ref").unwrap(), path("/Ref2").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert!(valid(&stage, "/Ref2"));
        assert!(!valid(&stage, "/Ref"));
        assert!(
            layer_relocates(&stage.root_layer()).is_empty(),
            "rename should author no relocate"
        );
    }

    /// Spec-level `relocates` metadata is ordinary embedded-path data (it is not
    /// owned by the relocate stack plan, which handles only layer-level
    /// `layerRelocates`), so moving the prim that holds it reprojects its paths
    /// like any other field.
    #[test]
    fn move_reprojects_spec_relocates() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &path("/A").unwrap(),
                FieldKey::Relocates.as_str(),
                vt::Value::Relocates(vec![(path("/A/X").unwrap(), path("/A/Y").unwrap())]),
            );
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());
        NamespaceEditor::new(&stage)
            .move_prim(path("/A").unwrap(), path("/Moved").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let value = stage
            .root_layer()
            .borrow()
            .data()
            .try_field(&path("/Moved").unwrap(), FieldKey::Relocates.as_str())
            .unwrap()
            .expect("spec-level relocates should move with the prim")
            .into_owned();
        let relocates = value.try_as_relocates().expect("relocates value");
        assert_eq!(
            relocates,
            vec![(path("/Moved/X").unwrap(), path("/Moved/Y").unwrap())],
            "spec-level relocate paths should reproject onto the moved prim"
        );
    }

    /// A pre-existing relocate the batch does not touch is left as authored, even
    /// a structurally-invalid no-op `source == target`: an unrelated local move
    /// must not rewrite a layer's existing relocate metadata away.
    #[test]
    fn untouched_noop_relocate_preserved() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "").unwrap();
            e.set_relocates(vec![(path("/X/Keep").unwrap(), path("/X/Keep").unwrap())])
                .unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());
        NamespaceEditor::new(&stage)
            .move_prim(path("/A").unwrap(), path("/Moved").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        let relocates = layer_relocates(&stage.root_layer());
        assert!(
            relocates
                .iter()
                .any(|(s, t)| s == &path("/X/Keep").unwrap() && t == &path("/X/Keep").unwrap()),
            "untouched no-op relocate must be preserved: {relocates:?}"
        );
    }

    #[test]
    fn moved_noop_preserved() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/A/X", Specifier::Def, "").unwrap();
            e.set_relocates(vec![(path("/A/X").unwrap(), path("/A/X").unwrap())])
                .unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root], 0, pcp::Diagnostics::default());
        NamespaceEditor::new(&stage)
            .move_prim(path("/A").unwrap(), path("/B").unwrap())
            .unwrap()
            .apply()
            .unwrap();
        assert_eq!(
            layer_relocates(&stage.root_layer()),
            vec![(path("/B/X").unwrap(), path("/B/X").unwrap())],
            "moved no-op relocate metadata follows the namespace edit"
        );
    }

    /// A layer included more than once in the root stack has one authored
    /// relocate list. Seeding the relocate plan must not duplicate that layer's
    /// entries and write doubled metadata during an unrelated edit.
    #[test]
    fn duplicate_sublayer_seed() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            e.data_mut().set_field(
                &sdf::Path::abs_root(),
                FieldKey::SubLayers.as_str(),
                vt::Value::StringVec(vec!["sub.usda".into(), "sub.usda".into()].into()),
            );
            sdf::PrimSpec::new(e.data_mut(), "/A", Specifier::Def, "").unwrap();
        });
        let mut sub = sdf::Layer::new_in_memory("sub.usda");
        edit_layer(&mut sub, |e| {
            e.set_relocates(vec![(path("/Ref/Orig").unwrap(), path("/Ref/Geom").unwrap())])
                .unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, sub], 0, pcp::Diagnostics::default());

        NamespaceEditor::new(&stage)
            .move_prim(path("/A").unwrap(), path("/Moved").unwrap())
            .unwrap()
            .apply()
            .unwrap();

        let relocates = layer_relocates(&stage.layer("sub.usda").unwrap().expect("sub layer"));
        assert_eq!(
            relocates,
            vec![(path("/Ref/Orig").unwrap(), path("/Ref/Geom").unwrap())],
            "unrelated edit must not duplicate repeated sublayer relocates"
        );
    }

    /// `layers_to_edit` reports a sublayer whose relocate the batch would rewrite:
    /// moving a prim relocated by `sub.usda` mutates that sublayer, even though no
    /// source spec lives there, so the preflight must name it.
    #[test]
    fn layers_to_edit_relocates() {
        let stage = sublayer_relocate_stage(("/Ref/Orig", "/Ref/Geom"), &["Orig"]);
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Final").unwrap())
            .unwrap();
        let layers = editor.layers_to_edit().unwrap();
        assert!(
            layers.iter().any(|id| id == "sub.usda"),
            "sublayer whose relocate is rewritten should be reported: {layers:?}"
        );
    }

    fn relocate_target_masking_stage(geom: Option<Specifier>) -> Stage {
        // /Ref references a model with Orig and, given `geom`, Geom; a
        // relocate /Ref/Orig -> /Ref/Geom puts Orig's content at /Ref/Geom,
        // masking the referenced /Ref/Geom.
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            e.set_relocates(vec![(path("/Ref/Orig").unwrap(), path("/Ref/Geom").unwrap())])
                .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Orig", Specifier::Def, "").unwrap();
            if let Some(specifier) = geom {
                sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", specifier, "").unwrap();
            }
        });
        Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default())
    }

    /// Moving a relocate target that masks its own referenced content is
    /// rejected: retargeting the relocate would reveal the masked `/Ref/Geom`,
    /// so the move cannot be cleanly expressed and must not silently leave both
    /// `/Final` and `/Ref/Geom` composed.
    #[test]
    fn rejects_masking_move() {
        let stage = relocate_target_masking_stage(Some(Specifier::Def));
        assert!(valid(&stage, "/Ref/Geom"));
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/Final").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
    }

    /// Whether `/Ref/Geom` can move to `/Final` on `stage`.
    fn masking_move_ok(stage: &Stage) -> bool {
        let mut editor = NamespaceEditor::new(stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/Final").unwrap())
            .unwrap();
        editor.can_apply().is_ok()
    }

    /// The masking follows the masked spec on an open stage: removing the
    /// empty `/Model/Geom` over lets the move through, and authoring it back
    /// rejects the move again.
    #[test]
    fn masking_follows_spec() {
        let stage = relocate_target_masking_stage(Some(Specifier::Over));
        assert!(valid(&stage, "/Ref/Geom"));
        assert!(!masking_move_ok(&stage));
        let model = stage.layer("model.usda").unwrap().expect("model layer");
        model
            .edit(|e| {
                e.remove_spec(&path("/Model/Geom").unwrap())?;
                Ok(())
            })
            .unwrap();
        assert!(masking_move_ok(&stage), "nothing is masked once the spec is gone");
        model
            .edit(|e| {
                sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Over, "")?;
                Ok(())
            })
            .unwrap();
        assert!(!masking_move_ok(&stage), "the spec authored back is masked again");
    }

    /// Deleting a relocate target that masks its own referenced content is
    /// rejected for the same reason: emptying the relocate would reveal the
    /// masked `/Ref/Geom` rather than removing it.
    #[test]
    fn rejects_masking_delete() {
        let stage = relocate_target_masking_stage(Some(Specifier::Def));
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_prim(path("/Ref/Geom").unwrap()).unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
    }

    /// A mapped (arc) target enforces the same masking rejection as the local
    /// stack: when the target stack relocates `/Model/Orig -> /Model/Geom` over a
    /// deeper-arc `/Model/Geom`, moving `/Ref/Geom` would retarget the relocate
    /// and reveal the masked deeper content at the old path, so it is rejected
    /// rather than leaving both prims composed.
    #[test]
    fn mapped_rejects_masking() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, reference_model);
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            // /Model brings Orig and Geom across a deeper reference, then relocates
            // Orig onto Geom, masking the deeper-arc Geom.
            e.data_mut().set_field(
                &path("/Model").unwrap(),
                FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    asset_path: "deep.usda".into(),
                    prim_path: path("/Deep").unwrap(),
                    ..Default::default()
                }])),
            );
            e.set_relocates(vec![(path("/Model/Orig").unwrap(), path("/Model/Geom").unwrap())])
                .unwrap();
        });
        let mut deep = sdf::Layer::new_in_memory("deep.usda");
        edit_layer(&mut deep, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Deep", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Deep/Orig", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Deep/Geom", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model, deep], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Ref/Geom"));
        let target = stage
            .edit_target_for_node(&path("/Ref").unwrap(), EditTargetArc::Reference)
            .unwrap();
        stage.set_edit_target(target).unwrap();

        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/Ref/Final").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
    }

    /// /Ref references a model with Geom, A, B; the root authors two relocates
    /// onto the same target (/Ref/A -> /Ref/Geom, /Ref/B -> /Ref/Geom), so both
    /// are conflict-dropped and /Ref/Geom composes directly from the reference.
    /// Moving /Ref/Geom would author /Ref/Geom -> /Dst, whose source is the target
    /// of those dropped relocates; Pcp would drop the fresh pair too, so the batch
    /// is rejected.
    #[test]
    fn rejects_dropped_conflict() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            e.set_relocates(vec![
                (path("/Ref/A").unwrap(), path("/Ref/Geom").unwrap()),
                (path("/Ref/B").unwrap(), path("/Ref/Geom").unwrap()),
            ])
            .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/A", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/B", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Ref/Geom"));
        let mut editor = NamespaceEditor::new(&stage);
        editor
            .move_prim(path("/Ref/Geom").unwrap(), path("/Dst").unwrap())
            .unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
    }

    /// The root authors a target-is-source chain (/Ref/X -> /Ref/Geom, /Ref/Geom
    /// -> /Ref/Y); both are conflict-dropped and /Ref/Geom composes directly.
    /// Deleting /Ref/Geom cannot be represented: the deletion pair (/Ref/Geom,'')
    /// is a duplicate source of the inert (/Ref/Geom,/Ref/Y) and source-is-target
    /// with (/Ref/X,/Ref/Geom), so it would be dropped — the batch is rejected
    /// rather than silently leaving /Ref/Geom composed.
    #[test]
    fn delete_over_dropped_chain() {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            reference_model(e);
            e.set_relocates(vec![
                (path("/Ref/X").unwrap(), path("/Ref/Geom").unwrap()),
                (path("/Ref/Geom").unwrap(), path("/Ref/Y").unwrap()),
            ])
            .unwrap();
        });
        let mut model = sdf::Layer::new_in_memory("model.usda");
        edit_layer(&mut model, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Model", Specifier::Def, "Xform").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/Geom", Specifier::Def, "").unwrap();
            sdf::PrimSpec::new(e.data_mut(), "/Model/X", Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, model], 0, pcp::Diagnostics::default());
        assert!(valid(&stage, "/Ref/Geom"));
        let mut editor = NamespaceEditor::new(&stage);
        editor.delete_prim(path("/Ref/Geom").unwrap()).unwrap();
        assert!(matches!(
            editor.can_apply(),
            Err(NamespaceEditError::UnrepresentableRelocateBatch(_))
        ));
    }

    /// A stage over `root.usda`, which defines `/A` and sublayers `sub.usda`
    /// holding `sub`, and a handle to that sublayer. The directory holds the
    /// files for as long as the stage reads them.
    fn guarded_stage(sub: &str) -> (TempDir, Stage, sdf::LayerHandle) {
        let root = "(\n    subLayers = [@./sub.usda@]\n)\ndef \"A\" {}";
        let (dir, stage) = usd::stage::tests::scene(&[("root.usda", root), ("sub.usda", sub)]).unwrap();
        let sub = sublayer(&stage);
        (dir, stage, sub)
    }

    /// The stage's `sub.usda` sublayer.
    fn sublayer(stage: &Stage) -> sdf::LayerHandle {
        let sub = stage
            .layer_stack()
            .into_iter()
            .find(|id| id.ends_with("sub.usda"))
            .unwrap();
        stage.layer(&sub).unwrap().expect("the sublayer is loaded")
    }

    /// Whether `layer` holds a spec at `p`.
    fn authored(layer: &sdf::LayerHandle, p: &str) -> bool {
        layer.borrow().data().has_spec(&path(p).unwrap())
    }

    /// The batch renaming `/A` to `/B`.
    fn rename_a(stage: &Stage) -> NamespaceEditor {
        let mut editor = NamespaceEditor::new(stage);
        editor
            .rename_prim(&stage.prim(path("/A").unwrap()).unwrap(), "B")
            .unwrap();
        editor
    }

    fn is_busy(result: &Result<(), NamespaceEditError>) -> bool {
        matches!(
            result,
            Err(NamespaceEditError::Stage(StageAuthoringError::Registry(
                sdf::LayerError::Busy
            )))
        )
    }

    /// A borrow of a stack layer the batch neither writes nor validates against
    /// does not stop it.
    #[test]
    fn guard_untouched_layer() {
        let (_dir, stage, sub) = guarded_stage("def \"Unrelated\" {}");
        let guard = sub.try_borrow().unwrap();
        let mut editor = rename_a(&stage);
        editor.can_apply().unwrap();
        editor.apply().unwrap();
        assert!(valid(&stage, "/B"));
        assert!(guard.prim("/Unrelated").unwrap().is_some(), "the guard still reads");
    }

    /// A borrow of a layer holding the source stops the batch with `Busy`,
    /// changing nothing.
    #[test]
    fn guard_source_layer_busy() {
        let (_dir, stage, sub) = guarded_stage("over \"A\" {}");
        let guard = sub.try_borrow().unwrap();
        let mut editor = rename_a(&stage);
        assert!(is_busy(&editor.can_apply()));
        assert!(is_busy(&editor.apply()));
        drop(guard);
        assert!(valid(&stage, "/A"), "nothing moved");
    }

    /// A borrow of a layer the fixup alone rewrites, holding a relationship
    /// into the source, stops the batch with `Busy`.
    #[test]
    fn guard_fixup_layer_busy() {
        let (_dir, stage, sub) = guarded_stage("def \"Other\" {\n    rel r = </A>\n}");
        let guard = sub.try_borrow().unwrap();
        assert!(is_busy(&rename_a(&stage).apply()));
        drop(guard);
        rename_a(&stage).apply().unwrap();
        assert_eq!(rel_targets(&stage, "/Other.r"), vec!["/B"]);
    }

    /// A spec at the destination in a layer the batch does not write blocks
    /// the move, where the stage composes nothing there (beneath an inactive
    /// prim), and a borrow of that layer does not turn it into `Busy`.
    #[test]
    fn dst_in_other_layer() {
        let (_dir, stage, sub) = guarded_stage("def \"X\" (\n    active = false\n) {\n    def \"Y\" {}\n}");
        let _guard = sub.try_borrow().unwrap();
        let mut editor = NamespaceEditor::new(&stage);
        editor.move_prim(path("/A").unwrap(), path("/X/Y").unwrap()).unwrap();
        assert!(matches!(
            editor.apply(),
            Err(NamespaceEditError::DestinationExists(dst)) if dst == path("/X/Y").unwrap()
        ));
    }
}
