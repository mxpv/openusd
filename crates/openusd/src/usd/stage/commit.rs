//! Committing the stage's edits: routing a write to its target layer,
//! the transaction it runs in, and the attribution its notice carries.

use std::cell::RefCell;
use std::rc::Rc;

use crate::usd::composition::{self, PendingEdit};
use crate::usd::sink::{Interests, PendingChange, Provenance, Renamed, ReplayId, TxnObserver};
use crate::{Result, pcp, sdf, tf};

use super::edit_target::maps_prim_to_self;
use super::{Stage, StageAuthoringError, TargetLayer, WeakStage};

impl Stage {
    /// Map `scene_path` through the current edit target, borrow the target's
    /// layer, and hand both the layer and the mapped spec path to `f`, then
    /// drive cache invalidation from the [`sdf::ChangeList`] the closure
    /// returns.
    ///
    /// The closure receives the spec (layer-namespace) path; under a local
    /// target this equals `scene_path`, under a variant target it carries the
    /// `{set=sel}` segment. The closure must author at, and record its
    /// `ChangeList` against, that spec path — `did_change` consumes paths in
    /// layer namespace.
    ///
    /// Callers must drop any typed spec view inside the closure — the closure
    /// can't return a borrow from `&mut layer`. The returned [`sdf::ChangeList`]
    /// describes what was authored; an empty list means "no mutation
    /// happened" and skips invalidation.
    ///
    /// On an authoring error [`Layer::edit`](sdf::Layer::edit) has already rolled
    /// the layer back — the staged edits vanish and the backend is untouched — so
    /// the cache stays valid and no invalidation is needed.
    pub(in crate::usd) fn with_target_layer_at<F>(
        &self,
        scene_path: &sdf::Path,
        f: F,
    ) -> Result<bool, StageAuthoringError>
    where
        F: FnOnce(&mut sdf::LayerEdit<'_>, sdf::Path) -> Result<(), StageAuthoringError>,
    {
        let (layer, spec_path) = self.target_spec_path(scene_path)?;
        self.validate_edit_prim(scene_path, &layer)?;
        self.edit_target_layer(layer, spec_path, f)
    }

    /// The edit target's layer and the spec path `scene_path` maps to on
    /// it, checked as [`with_target_layer_at`](Self::with_target_layer_at)
    /// checks them: what an authoring call that commits several
    /// transactions holds for all of them, so a sink that retargets the
    /// stage between two of them does not move the later ones
    /// ([`with_pinned_layer`](Self::with_pinned_layer)).
    pub(in crate::usd) fn pin_target(&self, scene_path: &sdf::Path) -> Result<Pin, StageAuthoringError> {
        let (layer, spec_path) = self.target_spec_path(scene_path)?;
        let target = self.edit_target.borrow();
        let maps_to_self = maps_prim_to_self(target.map_function(), scene_path);
        let mapping = target.map_function().clone();
        Ok(Pin {
            scene_path: scene_path.clone(),
            layer,
            spec_path,
            maps_to_self,
            mapping,
        })
    }

    /// Runs `edit`, the transactions it commits recorded as one edit
    /// ([`TxnObserver::open_group`]): one undo step, though each is
    /// delivered on its own.
    pub(in crate::usd) fn grouped<T>(&self, edit: impl FnOnce(u64) -> T) -> T {
        let group = self.groups.get() + 1;
        self.groups.set(group);
        let observers = self.observers.borrow().snapshot();
        for observer in &observers {
            observer.open_group(group);
        }
        let _close = CloseGroup(observers, group);
        edit(group)
    }

    /// Takes back what a stamp on `pin` for `group` created, the edit it
    /// began having failed: `undo` removes it in a transaction of the
    /// group's own and says whether it took all of it back. Only then is the
    /// group forgotten ([`TxnObserver::discard_group`]), so the failed edit
    /// leaves neither the layer nor the undo history changed. What it could
    /// not take back, a later edit having built on it, stays recorded with
    /// the group as one step.
    pub(in crate::usd) fn unstamp<F>(&self, pin: &Pin, group: u64, undo: F)
    where
        F: FnOnce(&mut sdf::LayerEdit<'_>) -> Result<bool, StageAuthoringError>,
    {
        let mapping = Some(&pin.mapping).filter(|_| composition::CompositionHooks::wants_notice(self));
        let mut whole = false;
        let removed = self.edit_layer_mapped(&pin.layer, mapping, Some(group), (), |layer, ()| {
            whole = undo(layer)?;
            Ok(())
        });
        if removed.is_ok() && whole {
            for observer in self.observers.borrow().snapshot() {
                observer.discard_group(group);
            }
        }
    }

    /// [`with_target_layer_at`](Self::with_target_layer_at) on the target
    /// [`pin_target`](Self::pin_target) pinned: its layer, spec path and
    /// mapping. The scene path is checked again against the stage as it now
    /// stands, which a sink of an earlier transaction may have changed.
    pub(in crate::usd) fn with_pinned_layer<F>(&self, pin: &Pin, group: u64, f: F) -> Result<bool, StageAuthoringError>
    where
        F: FnOnce(&mut sdf::LayerEdit<'_>, sdf::Path) -> Result<(), StageAuthoringError>,
    {
        self.validate_edit_prim_as(&pin.scene_path, &pin.layer, pin.maps_to_self)?;
        self.edit_layer_mapped(
            &pin.layer,
            Some(&pin.mapping).filter(|_| composition::CompositionHooks::wants_notice(self)),
            Some(group),
            pin.spec_path.clone(),
            f,
        )
    }

    /// [`with_target_layer_at`](Self::with_target_layer_at) for several paths
    /// at once: map each through the current edit target, borrow the target's
    /// layer, and hand it and the mapped spec paths — in the order the scene
    /// paths were given — to `f`.
    ///
    /// The edit target names one layer whatever path it maps, so the whole
    /// batch is one layer transaction, one change list, and one invalidation
    /// pass. An empty batch borrows nothing and reports no change.
    pub(in crate::usd) fn with_target_layer_at_each<F>(
        &self,
        scene_paths: &[sdf::Path],
        f: F,
    ) -> Result<bool, StageAuthoringError>
    where
        F: FnOnce(&mut sdf::LayerEdit<'_>, Vec<sdf::Path>) -> Result<(), StageAuthoringError>,
    {
        if scene_paths.is_empty() {
            return Ok(false);
        }
        let layer = self.edit_target.borrow().target_layer().clone();
        let mut spec_paths = Vec::with_capacity(scene_paths.len());
        // Properties of one prim are validated once between them: the check is
        // a composed query up the prim's ancestors, and a batch is usually
        // several properties of the same prim.
        let mut validated: Option<sdf::Path> = None;
        for scene_path in scene_paths {
            let prim = scene_path.prim_path();
            if validated.as_ref() != Some(&prim) {
                self.validate_edit_prim(scene_path, &layer)?;
                validated = Some(prim);
            }
            spec_paths.push(self.target_spec_path(scene_path)?.1);
        }
        self.edit_target_layer(layer, spec_paths, f)
    }

    /// Borrow the edit target's `layer`, hand it and `authored` — whatever
    /// the closure needs to say where it writes — to `f`,
    /// then drive cache invalidation from the closure's change list: the
    /// transaction behind [`with_target_layer_at`](Self::with_target_layer_at),
    /// once the target mapping and the instancing validation are done.
    pub(super) fn edit_target_layer<P, F>(
        &self,
        layer: TargetLayer,
        authored: P,
        f: F,
    ) -> Result<bool, StageAuthoringError>
    where
        F: FnOnce(&mut sdf::LayerEdit<'_>, P) -> Result<(), StageAuthoringError>,
    {
        // The target is read under a short borrow released before the layer
        // borrow below. The mapping is cloned out (rather than borrowed across
        // the authoring call) because the sinks it ultimately feeds can
        // re-author and re-target the stage; clone it only when a sink is
        // installed to consume it, keeping the common no-sink authoring path
        // allocation-free.
        let notify = composition::CompositionHooks::wants_notice(self);
        let mapping = notify.then(|| self.edit_target.borrow().map_function().clone());
        self.edit_layer_mapped(&layer, mapping.as_ref(), None, authored, f)
    }

    /// [`edit_target_layer`](Self::edit_target_layer) under `mapping`, the
    /// edit target's mapping the notice translates the edit's paths by
    /// (`None` with no one to tell), the transaction committed for `group`
    /// when one is given ([`grouped`](Self::grouped)).
    fn edit_layer_mapped<P, F>(
        &self,
        layer: &TargetLayer,
        mapping: Option<&pcp::MapFunction>,
        group: Option<u64>,
        authored: P,
        f: F,
    ) -> Result<bool, StageAuthoringError>
    where
        F: FnOnce(&mut sdf::LayerEdit<'_>, P) -> Result<(), StageAuthoringError>,
    {
        let edited = {
            let layers = self.composition.authoring_graph();
            let layer_id = layer.find(&layers)?;
            self.commit_layer(&layers, layer_id, mapping, group, |layer| f(layer, authored))
        };
        let edited = edited.map(|committed| self.composition.deliver(committed, self));
        self.composition.end_edit(self);
        edited
    }

    /// Stage a batch across `layer_ids` as one atomic transaction, then drive
    /// cache invalidation from the change lists it records — or, for a dry run
    /// (`commit = false`), stage and discard without committing or firing any
    /// sink. The shared transaction core behind
    /// [`author_on_layer`](Self::author_on_layer) (single-layer),
    /// [`batch_edit`](Self::batch_edit) and the namespace editor's batch, which
    /// commits for
    /// [`NamespaceEditor::apply`](crate::usd::NamespaceEditor::apply) and
    /// dry-runs for [`can_apply`](crate::usd::NamespaceEditor::can_apply), both
    /// sharing `f` so an error surfaces identically.
    ///
    /// `mapping` is the edit target's namespace mapping, recorded with a committed
    /// edit so the composed change keeps full path precision; a non-identity
    /// mapping publishes [`Provenance::EditTarget`] so the edit is attributed to
    /// its variant or arc target. `None` (or an identity mapping) authors at
    /// stage-namespace paths verbatim. `f` receives the realized layer ids (those
    /// `layer_ids` with a live layer, dropping any that vanished) paired in order
    /// with their [`sdf::LayerEdit`]s. The closure's error type is free (any
    /// `E: From<sdf::sink::Error>`) so the caller can surface its own validation
    /// errors through the same transaction. Returns whether the transaction
    /// changed anything: the commit's change flag, or `false` for a dry run.
    ///
    /// A commit may enter with edits already queued, appends its own
    /// transaction to that queue, and drains everything afterwards — including
    /// when the transaction itself failed, so a failed commit can still deliver
    /// the notifications its predecessors earned. A dry run neither queues nor
    /// drains, so a caller whose validation reads composed state settles before
    /// calling; and its rollback discards each layer's whole staged overlay, not
    /// only what the dry run wrote, so the batch assumes its layers carry no
    /// uncommitted direct edits.
    pub(in crate::usd) fn author_layers_txn<E>(
        &self,
        layer_ids: &[pcp::LayerId],
        mapping: Option<&pcp::MapFunction>,
        commit: bool,
        renamed: Option<Renamed>,
        f: impl FnOnce(&[pcp::LayerId], &mut [sdf::LayerEdit<'_>]) -> Result<(), E>,
    ) -> Result<bool, E>
    where
        E: From<sdf::sink::Error> + From<sdf::LayerError>,
    {
        if commit {
            let committed = self.commit_layers_txn(layer_ids, mapping, None, renamed, f);
            return self.deliver_edit(committed);
        }
        // A dry run validates against composed state, so it takes the settled
        // borrow, whose backstop catches a caller that stopped settling first.
        let graph = self.composition.settled_graph();
        let (ids, handles): (Vec<pcp::LayerId>, Vec<&sdf::LayerHandle>) = graph.handles(layer_ids).into_iter().unzip();
        graph.store().dry_run(&handles, |edits| f(&ids, edits)).map(|()| false)
    }

    /// The commit half of [`author_layers_txn`](Self::author_layers_txn):
    /// commits `f` over `layer_ids` as one transaction and returns the landed
    /// commit undelivered, for [`deliver_edit`](Self::deliver_edit). An undo
    /// replaying one of its revert's transactions passes `replay`, and learns
    /// that the transaction landed before its `after_commit` sinks hear of it.
    /// A namespace edit passes the properties it `renamed`, each by its old
    /// stage path and its new name.
    pub(in crate::usd) fn commit_layers_txn<E>(
        &self,
        layer_ids: &[pcp::LayerId],
        mapping: Option<&pcp::MapFunction>,
        replay: Option<ReplayId>,
        renamed: Option<Renamed>,
        f: impl FnOnce(&[pcp::LayerId], &mut [sdf::LayerEdit<'_>]) -> Result<(), E>,
    ) -> Result<sdf::Committed, E>
    where
        E: From<sdf::sink::Error> + From<sdf::LayerError>,
    {
        // A commit may arrive with edits queued and appends to them.
        let graph = self.composition.authoring_graph();
        // The realized ids, aligned with the edits below: `handles` drops any
        // id with no live layer, so the closure keys on these rather than the
        // requested `layer_ids` to stay paired with each `LayerEdit`.
        let (ids, handles): (Vec<pcp::LayerId>, Vec<&sdf::LayerHandle>) = graph.handles(layer_ids).into_iter().unzip();
        let attribution = Attribution {
            replay,
            renamed,
            ..Attribution::default()
        };
        self.commit_attributed(graph.store(), &handles, mapping, attribution, |edits| f(&ids, edits))
    }

    /// The delivery half of [`author_layers_txn`](Self::author_layers_txn):
    /// delivers what `committed` landed and ends the edit, draining even when
    /// the commit failed, so a failed commit still delivers what its
    /// predecessors earned. Returns whether the transaction changed anything.
    pub(in crate::usd) fn deliver_edit<E>(&self, committed: Result<sdf::Committed, E>) -> Result<bool, E> {
        let changed = committed.map(|committed| self.composition.deliver(committed, self));
        self.composition.end_edit(self);
        changed
    }

    /// Run `f` as one committed atomic transaction on the single layer
    /// `layer_id`. The [`StageAuthoringError`]-typed, single-layer convenience
    /// over [`author_layers_txn`](Self::author_layers_txn) shared by
    /// [`with_root_layer`](Self::with_root_layer),
    /// [`with_stage_metadata_layer`](Self::with_stage_metadata_layer), and
    /// [`apply_diff`](Stage::apply_diff). A multi-edit replay that fails midway
    /// rolls back wholesale, leaving the layer and cache untouched.
    pub(in crate::usd) fn author_on_layer<F>(
        &self,
        layer_id: pcp::LayerId,
        mapping: Option<&pcp::MapFunction>,
        f: F,
    ) -> Result<(), StageAuthoringError>
    where
        F: FnOnce(&mut sdf::LayerEdit<'_>) -> Result<(), sdf::AuthoringError>,
    {
        self.author_layers_txn(&[layer_id], mapping, true, None, |_ids, edits| {
            let edit = edits
                .first_mut()
                .expect("the caller resolved `layer_id` against this graph, so it is live");
            f(edit).map_err(StageAuthoringError::from)
        })
        .map(|_changed| ())
    }

    /// Run `f` as one atomic [`Layer::edit`](sdf::Layer::edit) on the layer
    /// `layer` names: commit it and hand back the landed commit, for the caller
    /// to [`deliver`](composition::StageComposition::deliver) once it releases
    /// the graph, or roll the layer back on error (`f`'s authoring error, or a
    /// sink veto).
    ///
    /// Committing queues the edit, through the stage's recorder (subscribed
    /// when its layer interned), on
    /// [`StageComposition`](crate::usd::composition::StageComposition)'s
    /// pending queue for [`process_pending`](Self::process_pending) to
    /// recompose. A [`before_commit`](sdf::LayerSink::before_commit) rejection
    /// surfaces as [`StageAuthoringError::Rejected`]. `mapping` is the edit
    /// target's namespace mapping (see
    /// [`commit_attributed`](Self::commit_attributed)).
    pub(super) fn commit_layer<F>(
        &self,
        layers: &pcp::LayerGraph,
        layer: pcp::LayerId,
        mapping: Option<&pcp::MapFunction>,
        group: Option<u64>,
        f: F,
    ) -> Result<sdf::Committed, StageAuthoringError>
    where
        F: FnOnce(&mut sdf::LayerEdit<'_>) -> Result<(), StageAuthoringError>,
    {
        // The stage's own closure error rides through the layer transaction, so
        // a stage-only failure inside it rolls the layer back like a layer one.
        let attribution = Attribution {
            group,
            ..Attribution::default()
        };
        self.commit_attributed(layers.store(), &[layers.handle(layer)], mapping, attribution, |edits| {
            f(&mut edits[0])
        })
    }

    /// Commit `f` over `handles` as one transaction, publishing its
    /// `attribution` in
    /// [`edit_attribution`](super::StageInner::edit_attribution) for the
    /// stage's recorder to tag the queued edit with. Only a remapping arc or
    /// variant target (a non-identity `mapping`) publishes one,
    /// [`Provenance::EditTarget`]; an identity-mapped or unmapped target
    /// authors at the layer's own paths and publishes none, for the drain to
    /// resolve from local-layer membership ([`Provenance::LocalStack`] for a
    /// local layer, [`Provenance::DirectLayerEdit`] for a non-local one).
    ///
    /// The [`provenance`](Attribution::provenance) is `mapping`'s, and the
    /// rest the caller's: an undo replaying one of its revert's transactions
    /// passes its `replay`, which the transaction carries
    /// ([`PendingChange::replay`]).
    ///
    /// The stage's recorder queues the edit as it lands. The caller delivers
    /// the landed commit's notifications
    /// ([`StageComposition::deliver`](composition::StageComposition::deliver))
    /// once it releases the graph. The layers' sinks can then read the stage.
    fn commit_attributed<E: From<sdf::sink::Error> + From<sdf::LayerError>>(
        &self,
        store: &sdf::LayerStore,
        handles: &[&sdf::LayerHandle],
        mapping: Option<&pcp::MapFunction>,
        attribution: Attribution,
        f: impl FnOnce(&mut [sdf::LayerEdit<'_>]) -> Result<(), E>,
    ) -> Result<sdf::Committed, E> {
        let txn = sdf::TxnContext::new(Some(self.editor));
        let generation = txn.id.get();
        let _published = Published {
            table: &self.edit_attribution,
            generation,
        };
        let attribution = Attribution {
            provenance: mapping
                .filter(|m| !m.is_identity())
                .map(|mapping| Rc::new(Provenance::EditTarget(mapping.clone()))),
            ..attribution
        };
        if attribution.provenance.is_some()
            || attribution.replay.is_some()
            || attribution.group.is_some()
            || attribution.renamed.is_some()
        {
            self.edit_attribution.insert(generation, attribution);
        }
        store.commit(handles, txn, f)
    }

    /// The layer ids of the root (local) layer stack, strongest first — the
    /// layers a namespace edit may author into to move or delete a composed
    /// object. Each layer is listed once, a sublayer two of the stack's
    /// sublayers share included.
    pub(in crate::usd) fn root_stack_layer_ids(&self) -> Vec<pcp::LayerId> {
        self.layers().distinct_members(pcp::LayerStackId::ROOT)
    }

    /// Fan out the staged pre-commit edit to the layer `layer` to the stage's
    /// transaction observers' [`capture`](TxnObserver::capture) and then the
    /// installed [`StageSink`](crate::usd::StageSink)s'
    /// [`before_commit`](crate::usd::StageSink::before_commit), bridging the
    /// layer's [`sdf::PendingCommit`] to the stage-tier [`PendingChange`]. Called
    /// by the layer's [`StageRecorder`] from inside the commit seam, while the
    /// layers are borrowed for the edit — so it reads only the observers and
    /// [`sinks`](super::StageInner::sinks), never the graph or cache. A no-op
    /// when neither is installed. `mapping` is the edit target's, for a stage
    /// edit through a remapping target.
    fn forward_before_commit(
        &self,
        commit: &sdf::PendingCommit<'_>,
        layer: pcp::LayerId,
        own: bool,
        replay: Option<ReplayId>,
        group: Option<u64>,
        mapping: Option<&pcp::MapFunction>,
    ) {
        let observers = self.observers.borrow().snapshot();
        if self.listeners.get().sinks == 0 && observers.is_empty() {
            return;
        }
        let change = commit.change;
        let pending = PendingChange {
            layer_identifier: change.layer_identifier,
            base: change.base,
            overlay: change.overlay,
            staged: change.staged,
            change_list: change.change_list,
            mapping,
            generation: change.generation,
            own,
            replay,
            group,
            footprint: commit.footprint,
        };
        // Observers capture first, so no sink's order or panic reaches them.
        for observer in observers {
            observer.capture(self, &pending, layer);
        }
        self.each_sink(Interests::empty(), |sink| sink.before_commit(self, &pending));
    }
}

/// What a stage-authored transaction publishes for the stage's recorder
/// ([`StageInner::edit_attribution`](super::StageInner::edit_attribution)),
/// which shares it with each layer's recording as the transaction prepares.
#[derive(Clone, Default)]
pub(super) struct Attribution {
    /// The [`Provenance`] of an edit through a remapping target.
    provenance: Option<Rc<Provenance>>,
    /// The undo revert the transaction replays, when it is one of its
    /// replays.
    replay: Option<ReplayId>,
    /// The group of one stage edit the transaction commits for
    /// ([`Stage::grouped`]).
    group: Option<u64>,
    /// The properties a namespace edit renamed in place, each by its old
    /// stage path and its new name ([`ObjectsChanged::renamed_properties`]).
    ///
    /// [`ObjectsChanged::renamed_properties`]: crate::usd::ObjectsChanged::renamed_properties
    renamed: Option<Renamed>,
}

/// The [`Attribution`] a transaction published, withdrawn as the commit
/// returns.
struct Published<'a> {
    table: &'a TxnTable<Attribution>,
    generation: u64,
}

impl Drop for Published<'_> {
    fn drop(&mut self) {
        self.table.withdraw(self.generation);
    }
}

/// Values keyed by the transaction that recorded them, for the stage's
/// recorder to read while the transaction prepares.
pub(super) struct TxnTable<T>(RefCell<Vec<(u64, T)>>);

impl<T> Default for TxnTable<T> {
    fn default() -> Self {
        Self(RefCell::new(Vec::new()))
    }
}

impl<T> TxnTable<T> {
    /// Record `value` for the transaction `generation`.
    fn insert(&self, generation: u64, value: T) {
        self.0.borrow_mut().push((generation, value));
    }

    /// Run `f` on the value the transaction `generation` recorded, if any.
    fn with<R>(&self, generation: u64, f: impl FnOnce(Option<&T>) -> R) -> R {
        let entries = self.0.borrow();
        f(entries
            .iter()
            .find(|(entry, _)| *entry == generation)
            .map(|(_, value)| value))
    }

    /// Drop the value the transaction `generation` recorded.
    fn withdraw(&self, generation: u64) {
        self.0.borrow_mut().retain(|(entry, _)| *entry != generation);
    }
}

/// The [`sdf::Subscriber`] a [`Stage`] subscribes to every layer it holds. It
/// hands each staged edit of the layer to the stage's
/// [`StageSink`](crate::usd::StageSink)s before it commits, and records the
/// commit into
/// [`StageComposition`](crate::usd::composition::StageComposition)'s pending
/// queue as it lands, before any sink's `after_commit` runs. A read made from a
/// sink's callback therefore composes with every edit committed so far. It
/// reaches the stage through a [`WeakStage`] and forms no reference cycle (the
/// stage holds the layer, which holds this subscriber). The layer's node in the
/// stage's graph holds its subscription.
pub(super) struct StageRecorder {
    stage: WeakStage,
    layer_id: pcp::LayerId,
}

impl StageRecorder {
    /// The recorder of the transactions on the layer `layer_id` names in
    /// `stage`.
    pub(super) fn new(stage: WeakStage, layer_id: pcp::LayerId) -> Self {
        Self { stage, layer_id }
    }
}

impl sdf::Subscriber for StageRecorder {
    fn prepare(&self, commit: &sdf::PendingCommit<'_>) -> Option<Box<dyn sdf::Prepared>> {
        // Composition classification runs after the commit, by which point the
        // pre-edit values are gone, and it needs the prior `defaultPrim` to fan
        // a `defaultPrim` edit out the way C++ `PcpChanges` does. Only a commit
        // that staged something on the pseudo-root can have touched the field,
        // and the overlay answers that in one probe — the change list is a flat
        // vector, so scanning it would cost a walk per commit. A pseudo-root
        // edit that left `defaultPrim` alone reads a value nothing consumes,
        // which is cheaper than finding out. An absent field, an unreadable
        // one, and a non-token value all record `None`: no prior prim, the
        // conservative fanout.
        let change = commit.change;
        let stage = self.stage.upgrade()?;
        // A poisoned stage composes nothing more, so it neither records nor
        // tells its sinks of an edit to one of its layers.
        if stage.composition.is_poisoned() {
            return None;
        }
        let own = commit.txn.origin == Some(stage.editor);
        let prior_default_prim = change
            .overlay
            .keys()
            .any(sdf::Path::is_abs_root)
            .then(|| sdf::PseudoRootSpecRef::get(change.base)?.default_prim())
            .flatten();
        // A stage edit's provenance travels with its recording from here.
        let generation = commit.txn.id.get();
        let Attribution {
            provenance,
            replay,
            group,
            renamed,
        } = own
            .then(|| {
                stage
                    .edit_attribution
                    .with(generation, |attribution| attribution.cloned())
            })
            .flatten()
            .unwrap_or_default();
        // Made before the stage's sinks see the edit: a sink that panics drops
        // it unlanded, and the stage reports the transaction aborted.
        let recording = Box::new(StageRecording {
            stage: self.stage.clone(),
            layer_id: self.layer_id,
            prior_default_prim,
            own,
            replay,
            provenance,
            renamed,
            generation,
            landed: false,
        });
        let mapping = recording.provenance.as_deref().and_then(Provenance::mapping);
        stage.forward_before_commit(commit, self.layer_id, own, replay, group, mapping);
        Some(recording)
    }
}

/// One commit a [`StageRecorder`] prepared, queued on the stage when it lands.
/// Dropped without landing, it records the transaction as aborted, for the
/// stage's sinks to hear of at the next delivery.
struct StageRecording {
    stage: WeakStage,
    layer_id: pcp::LayerId,
    /// The layer's `defaultPrim` token before the commit.
    prior_default_prim: Option<tf::Token>,
    /// Whether the stage made the edit itself.
    own: bool,
    /// The undo revert the edit replays, when it is one of its replays.
    replay: Option<ReplayId>,
    /// The [`Provenance`] the stage published for its own edit.
    provenance: Option<Rc<Provenance>>,
    /// The properties the stage's own namespace edit renamed in place.
    renamed: Option<Renamed>,
    /// The transaction the commit belongs to.
    generation: u64,
    /// Whether the commit landed.
    landed: bool,
}

impl sdf::Prepared for StageRecording {
    fn commit(mut self: Box<Self>, record: &sdf::CommitRecord) -> Option<Rc<dyn sdf::LayerSink>> {
        self.landed = true;
        let stage = self.stage.upgrade()?;
        stage.composition.record_pending(PendingEdit {
            generation: self.generation,
            own: self.own,
            replay: self.replay,
            layer: self.layer_id,
            changes: record.changes.clone(),
            provenance: self.provenance.take(),
            renamed: self.renamed.take(),
            prior_default_prim: self.prior_default_prim.take(),
            footprint: (!stage.observers.borrow().is_empty()).then(|| Rc::clone(&record.footprint)),
        });
        Some(Rc::new(StageDelivery(self.stage.clone())))
    }
}

/// The sink a [`StageRecording`] hands its transaction, so the registry's
/// dispatch delivers the stage's notices for an edit made through any stage
/// or handle on the registry, after the edited layer's own sinks.
struct StageDelivery(WeakStage);

impl sdf::LayerSink for StageDelivery {
    fn after_commit(&self, _change: &sdf::CommittedLayerChange<'_>) {
        // An edit made through a handle, which reaches the stage only here,
        // ends at a boundary too.
        if let Some(stage) = self.0.upgrade() {
            stage.composition.end_edit(&stage);
        }
    }
}

impl Drop for StageRecording {
    fn drop(&mut self) {
        if !self.landed
            && let Some(stage) = self.stage.upgrade()
        {
            stage.composition.record_aborted(self.generation);
        }
    }
}

/// Closes the group [`Stage::grouped`] opened when dropped, an early return
/// or a panic included.
struct CloseGroup(Vec<Rc<dyn TxnObserver>>, u64);

impl Drop for CloseGroup {
    fn drop(&mut self) {
        // The observers that opened the group: one installed meanwhile, by
        // a sink, never did.
        for observer in &self.0 {
            observer.close_group(self.1);
        }
    }
}

/// An edit target pinned for an authoring call that commits several
/// transactions ([`Stage::pin_target`]): each authors where the first did,
/// and is reported through the same mapping.
pub(in crate::usd) struct Pin {
    /// The scene path authored at.
    scene_path: sdf::Path,
    /// The target's layer.
    layer: TargetLayer,
    /// The spec path the scene path maps to on that layer.
    spec_path: sdf::Path,
    /// Whether the target maps the prim authored on to itself.
    maps_to_self: bool,
    /// The target's mapping, which the notices translate by.
    mapping: pcp::MapFunction,
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::fs;

    use crate::usd::sink::StageSink;
    use crate::usd::stage::tests::{MakeStage, clip_fixture, clip_x, edit_layer, layer_named};
    use crate::{usd, vt};

    use super::*;

    /// A sublayer an edit names, opened by that transaction's demand
    /// resolution, reports what its join recomposes in the transaction's
    /// own notice: here the anchor whose clip found the layer missing. The
    /// referenced stack's change resyncs the prim that uses it.
    #[test]
    fn demand_join_in_commit() -> Result<()> {
        struct Commits(Rc<RefCell<Vec<Vec<sdf::Path>>>>);
        impl StageSink for Commits {
            fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
                if let usd::Cause::Commit(_) = change.cause {
                    self.0.borrow_mut().push(change.resynced.to_vec());
                }
            }
        }
        let dir = tempfile::tempdir()?;
        let root = clip_fixture(dir.path(), "late.usda")?;
        fs::write(
            dir.path().join("root.usda"),
            format!(
                "{}def \"B\" (references = @./ref.usda@</R>) {{}}\n",
                fs::read_to_string(&root)?
            ),
        )?;
        fs::write(dir.path().join("ref.usda"), "#usda 1.0\ndef \"R\" {}\n")?;
        let stage = Stage::open(&root)?;
        assert!(stage.prim("/B")?.is_valid()?);
        assert_eq!(clip_x(&stage)?, None);
        fs::copy(dir.path().join("clip.usda"), dir.path().join("late.usda"))?;
        let heard = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Commits(Rc::clone(&heard)))?;

        stage.edit_layer(&layer_named(&stage, "ref.usda"), |e| {
            e.pseudo_root_mut().unwrap().set_sublayers(["./late.usda"]);
            Ok(())
        })?;
        assert_eq!(*heard.borrow(), [vec![sdf::path("/A")?, sdf::path("/B")?]]);
        assert_eq!(clip_x(&stage)?, Some(5.0));
        Ok(())
    }

    /// The stage tags each committed edit with its origin: a stage edit on a
    /// local layer reports [`Provenance::LocalStack`], while a direct edit to a
    /// non-local (referenced) layer reports [`Provenance::DirectLayerEdit`].
    #[test]
    fn provenance_local_vs_direct() -> Result<()> {
        let mut root = sdf::Layer::new_in_memory("root.usda");
        edit_layer(&mut root, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/P", sdf::Specifier::Def, "").unwrap();
            e.data_mut().set_field(
                &sdf::path("/P").unwrap(),
                sdf::FieldKey::References.as_str(),
                vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                    asset_path: "target.usda".into(),
                    prim_path: sdf::path("/Target").unwrap(),
                    ..Default::default()
                }])),
            );
        });
        let mut target = sdf::Layer::new_in_memory("target.usda");
        edit_layer(&mut target, |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Target", sdf::Specifier::Def, "").unwrap();
        });
        let stage = Stage::builder().make_stage(vec![root, target], 0, pcp::Diagnostics::default());

        let seen: Rc<Cell<Option<&'static str>>> = Rc::new(Cell::new(None));
        let _sink = {
            let seen = seen.clone();
            stage.add_sink(move |_: &Stage, change: &crate::usd::CommittedChange<'_>| {
                seen.set(Some(match change.provenance {
                    Provenance::LocalStack => "local",
                    Provenance::EditTarget(_) => "target",
                    Provenance::DirectLayerEdit => "direct",
                }));
            })?
        };

        stage.define_prim("/Q")?;
        assert_eq!(seen.get(), Some("local"), "a local stage edit reports LocalStack");

        {
            let target = stage.layer("target.usda")?.expect("target layer");
            target.edit(|e| {
                sdf::PrimSpec::new(e.data_mut(), "/Target/Child", sdf::Specifier::Def, "").unwrap();
                Ok(())
            })?;
        }
        stage.process_pending();
        assert_eq!(
            seen.get(),
            Some("direct"),
            "a direct non-local edit reports DirectLayerEdit"
        );

        // A variant edit target remaps its paths, so its commit reports the
        // target's mapping.
        stage.set_edit_target(usd::EditTarget::for_local_direct_variant(
            "root.usda",
            sdf::path("/Q{set=sel}")?,
        )?)?;
        stage.create_attribute("/Q.v", sdf::ValueTypeName::FLOAT)?;
        assert_eq!(seen.get(), Some("target"), "a variant edit reports EditTarget");
        Ok(())
    }
}
