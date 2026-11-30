//! Stage-tier change sinks: observers of a [`Stage`]'s composed-scene changes.
//!
//! A [`StageSink`] is the high tier of the two-level change pipeline. The low
//! tier is [`sdf::LayerSink`], fired at each layer's commit seam. The stage
//! subscribes to every layer it holds and records each committed edit as it
//! lands, so it can recompose and, once composition is invalidated, deliver a
//! composed [`CommittedChange`] to every `StageSink`.
//! Higher-level features (change notification, undo/redo, replay, validation)
//! are built as sinks; `Stage` installs none by default, so the no-sink path
//! costs nothing extra.
//!
//! Install with [`Stage::add_sink`](super::Stage::add_sink), which returns a
//! [`Subscription`] that keeps the sink installed while it lives. A sink
//! states what it asks the stage to build ([`StageSink::interests`]).
//! Installing, and [`Subscription::detach`], fail with `Busy`, changing
//! nothing, where what is pending cannot be delivered first: inside an edit
//! of the stage's layers, from user code (a resolver, a file format) the
//! stage's composition runs, and from a sink's callback. A plain
//! `Fn(&Stage, &CommittedChange)` closure is itself a `StageSink`, so
//! `add_sink` takes either a full sink type or a quick closure observer.

use std::cell::Cell;
use std::collections::HashSet;
use std::fmt;
use std::mem;
use std::rc::Rc;
use std::slice;
use std::sync::atomic::{AtomicU64, Ordering};

use bitflags::bitflags;

use super::stage::{Stage, WeakStage};

use crate::{pcp, sdf, tf};

/// An observer of a [`Stage`]'s composed-scene changes and lifecycle events.
///
/// Every event method defaults to doing nothing, so a sink implements only the
/// events it cares about. [`interests`](Self::interests) defaults to
/// [`Interests::default`]. Sinks fire in installation order, after composition has been
/// invalidated and all stage borrows are released — so a sink may read (or
/// further author) the `stage`, and end any sink's [`Subscription`], but not
/// install a sink from within a callback.
///
/// Notices arrive in commit order: each transaction's
/// [`after_commit`](Self::after_commit), then what settling its snapshot
/// found ([`recomposed`](Self::recomposed)). A mutation's own notice (load
/// rules, muting, retried loads) comes ahead of the edits its settling
/// reconciled. Nothing is delivered while a read, an edit of a layer or a
/// mutation runs: what reads find waits for the next drained edit, the
/// next mutation (ahead of its own notice) or [`Stage::flush`], and an edit
/// a sink makes is heard after the notices being delivered.
///
/// Each notice names the prototypes its operation created
/// ([`CommittedChange::resynced`]): the ones an edit, a load or a mutation
/// composed as it settled, and, in [`recomposed`](Self::recomposed), the
/// ones reads composed. The stage composes on demand, so a resynced
/// subtree nothing has read since names no prototype under it. A sink
/// whose [`interests`](Self::interests) hold [`Interests::PROTOTYPES`] is
/// told every prototype a resync creates beneath it.
pub trait StageSink {
    /// Observe a committed edit in composed (stage) namespace, after composition
    /// has been invalidated and the stage's borrows released — so the callback
    /// may read or re-author the `stage`.
    ///
    /// This is the composed counterpart to [`sdf::LayerSink::after_commit`]:
    /// where a layer sink sees one layer's raw [`ChangeList`](sdf::ChangeList) in
    /// that layer's own namespace the instant it commits, a stage sink sees the
    /// resulting change to the composed scene — the resynced, changed-info, and
    /// asset-path-resynced prim paths in stage namespace, after PCP has
    /// invalidated the affected indices.
    ///
    /// The two are bridged by the stage's subscription to each layer it holds:
    /// each layer commit records its edit, and the recorded edits are processed
    /// together in one recompose. So an authoring operation that touches
    /// several layers at once — a batched namespace edit spanning the local
    /// layer stack — fires this once with the union of every layer's effect on
    /// the composed scene, not once per layer, with each layer's own record
    /// ([`CommittedChange::layer_changes`]).
    fn after_commit(&self, stage: &Stage, change: &CommittedChange<'_>) {
        let _ = (stage, change);
    }

    /// What this sink asks the stage to build for it ([`Interests`]). The
    /// stage asks once, when the sink is installed.
    fn interests(&self) -> Interests {
        Interests::default()
    }

    /// Inspect a staged edit to one of the stage's layers before it commits,
    /// while the layer's pristine pre-edit values are still readable.
    ///
    /// The stage-tier counterpart to [`sdf::LayerSink::before_commit`], fired
    /// once per edited layer inside the layer's commit seam. It carries the
    /// layer's [`base`](PendingChange::base) — the values as they stood before
    /// this transaction — which is what lets a sink derive an inverse (undo)
    /// record here; after the commit drains, those values are gone. Every
    /// `before_commit` of one atomic transaction fires (in phase order, before
    /// any [`after_commit`](Self::after_commit)) sharing one
    /// [`generation`](PendingChange::generation). A transaction that a panic
    /// stops after this, in this sink or a later one, fires no `after_commit`;
    /// the sink hears of it through [`aborted`](Self::aborted) instead.
    ///
    /// The layer graph is mid-edit for the duration, so a `before_commit` sink
    /// must derive only from the values `change` carries — it must not re-enter
    /// authoring or read composed state on `stage`. Unlike
    /// [`sdf::LayerSink::before_commit`] this cannot veto: it observes.
    fn before_commit(&self, stage: &Stage, change: &PendingChange<'_>) {
        let _ = (stage, change);
    }

    /// Observe that the transaction `generation`, whose
    /// [`before_commit`](Self::before_commit) this sink may have seen, did not
    /// land. It arrives in transaction order with the
    /// [`after_commit`](Self::after_commit) notices, and lets a sink drop what
    /// it captured for the transaction.
    fn aborted(&self, stage: &Stage, generation: u64) {
        let _ = (stage, generation);
    }

    /// Observe an edit-target change (C++ `UsdNotice::StageEditTargetChanged`).
    fn edit_target_changed(&self, stage: &Stage) {
        let _ = stage;
    }

    /// Observe a layer mute/unmute (C++ `UsdNotice::LayerMutingChanged`, which
    /// C++ pairs with the `ObjectsChanged` its recompose sends).
    ///
    /// `resynced` names what the toggle invalidated, as subtrees: the cached
    /// indices dropped, the prototype roots retired with them and their
    /// instances, what the
    /// loads settling them ran dropped, and the anchors whose value clips
    /// read a layer those loads joined. Unlike
    /// [`load_rules_changed`](Self::load_rules_changed) it may be empty, since
    /// muting an identifier that resolves to nothing loaded still toggles the
    /// muted set, and the toggle is reported either way.
    fn layer_muting_changed(&self, stage: &Stage, layer: &str, muted: bool, resynced: Resynced<'_>) {
        let _ = (stage, layer, muted, resynced);
    }

    /// Observe a payload load/unload change (C++ `UsdNotice::ObjectsChanged`
    /// fired by `Load`/`Unload`/`LoadAndUnload`/`SetLoadRules`).
    ///
    /// `resynced` names, as subtrees, the paths whose own payload inclusion
    /// [`Stage::load`]/[`Stage::unload`]/[`Stage::load_and_unload`]/
    /// [`Stage::set_load_rules`] changed, with an ancestor whose own payload
    /// it includes or leaves out, the prototype roots retired with them and
    /// their instances;
    /// and, as prims, the ancestors whose loaded state flipped with no
    /// payload to recompose. Loading `/world/element_0` on a stage that loads
    /// nothing names `/world/element_0` as a subtree and, when `/world` has
    /// no payload of its own, `/world` as a prim, leaving `/world/element_1`
    /// out. What the
    /// loads settling the change ran dropped joins the subtrees, with the
    /// anchors whose value clips read a layer they joined.
    /// Never empty, since a no-op edit fires no notification at all.
    fn load_rules_changed(&self, stage: &Stage, resynced: Resynced<'_>) {
        let _ = (stage, resynced);
    }

    /// Observe the loads the stage tried again: at [`Stage::retry_loads`],
    /// or once a reload reached its layers, through [`Stage::reload`] or a
    /// layer handle (C++ `UsdNotice::ObjectsChanged` fired by `Reload` for an
    /// asset that may now load, treating every reported path as a full
    /// resync).
    ///
    /// `resynced` names, as subtrees, the prims that recompose with a
    /// reference, payload or sublayer that failed to load, with what the
    /// loads settling them ran dropped and the anchors whose value clips
    /// read a layer the retry joined. Never empty, since a retry that
    /// resyncs nothing fires no notification.
    fn loads_retried(&self, stage: &Stage, resynced: Resynced<'_>) {
        let _ = (stage, resynced);
    }

    /// Observe what composition found that no other notice carries: as
    /// subtrees, the prims dropped by the layer loads a read, an authoring
    /// call or a drain's settling ran (a joined layer that relocates, a
    /// failed load recorded), and the anchors whose value clips now read a
    /// layer they found missing before, for the values they source below
    /// them. A [`flush`](Stage::flush) delivers it too.
    /// A drain of edits to the stage's layers reports what its snapshot
    /// found, with what was found outside a drain since the last one, after
    /// the snapshot's transaction notices and less what those resynced: a
    /// read delivers nothing. A change of [`Stage::set_interpolation`]
    /// delivers the absolute root, as C++ `UsdStage::SetInterpolationType`
    /// resyncs it. Never empty.
    fn recomposed(&self, stage: &Stage, resynced: Resynced<'_>) {
        let _ = (stage, resynced);
    }
}

/// The installation of a [`StageSink`] on a [`Stage`], from
/// [`Stage::add_sink`]: the counterpart of the C++ `TfNotice::Key` a
/// listener registration returns, which `TfNotice::Revoke` ends. The sink
/// stays installed while this lives, and this ends as it drops.
///
/// Dropping it ends the subscription at once, wherever it drops: from a
/// sink's callback, the sink hears nothing more, even later in the fan-out
/// under way, and the stage stops building what only it asked for
/// ([`Interests`]). The drop delivers nothing and calls no sink. The stage
/// lets the sink itself go at its next boundary (at once, when dropped
/// outside the stage's edits and deliveries), so the sink's own drop never
/// runs inside one. [`detach`](Self::detach) first delivers what is pending.
///
/// It holds the stage weakly: a subscription does not keep its stage alive,
/// and one that outlives it ends nothing.
#[must_use = "the sink is removed when its subscription drops"]
pub struct Subscription {
    /// The stage the sink is installed on.
    stage: WeakStage,
    /// Whether the subscription is active, shared with the stage's entry.
    active: Rc<Cell<bool>>,
    /// What the sink asked for, which the stage stops counting as it ends.
    interests: Interests,
}

impl Subscription {
    /// The subscription of a sink installed on `stage` asking for
    /// `interests`, whose entry shares `active`.
    pub(super) fn new(stage: WeakStage, active: Rc<Cell<bool>>, interests: Interests) -> Self {
        Self {
            stage,
            active,
            interests,
        }
    }

    /// Delivers what is pending to the stage's sinks, this one included, then
    /// ends the subscription: the sink hears everything that happened while
    /// it was installed ([`Stage::flush`]).
    ///
    /// Fails with [`sdf::LayerError::Busy`] where the stage cannot deliver
    /// first, as [`Stage::add_sink`] does, and returns the subscription,
    /// still active, for a later try. A poisoned stage delivers nothing, and
    /// a dropped stage has nothing to deliver: both detach at once.
    pub fn detach(self) -> Result<(), (Self, crate::Error)> {
        if let Some(stage) = self.stage.upgrade()
            && self.active.get()
            && let Err(error) = stage.flush_sinks()
        {
            return Err((self, error));
        }
        Ok(())
    }
}

impl Drop for Subscription {
    fn drop(&mut self) {
        if !self.active.replace(false) {
            return;
        }
        if let Some(stage) = self.stage.upgrade() {
            stage.count_sinks(|listeners| listeners.leave(self.interests));
        }
    }
}

impl fmt::Debug for Subscription {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Subscription")
            .field("active", &self.active.get())
            .field("interests", &self.interests)
            .finish_non_exhaustive()
    }
}

bitflags! {
    /// What a [`StageSink`] asks its stage to build
    /// ([`StageSink::interests`]).
    ///
    /// The stage builds a part of its notices while a sink installed on it
    /// asks for that part, and lends each notice to every sink: interests
    /// decide what is built, not which callbacks a sink receives.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Interests: u8 {
        /// The transaction record of each edit: its layers' change lists
        /// ([`CommittedChange::layer_changes`]) and its
        /// [`provenance`](CommittedChange::provenance), with the mapping of
        /// the edit target it was authored through. The stage builds it
        /// while any sink is installed. A sink asking for this alone leaves
        /// the composed report unbuilt.
        const TRANSACTIONS = 1 << 0;
        /// The composed report of each edit: the
        /// [`objects`](CommittedChange::objects) of a [`CommittedChange`]
        /// and the path sets derived from them
        /// ([`resynced`](CommittedChange::resynced),
        /// [`changed_info_only`](CommittedChange::changed_info_only) and
        /// [`asset_paths_resynced`](CommittedChange::asset_paths_resynced)),
        /// which are empty while no sink asks for it.
        const OBJECTS = 1 << 1;
        /// Every prototype a resync creates named in the composed report,
        /// which this includes, and not only the ones the stage's operations
        /// reach. A prototype that existed before, and that an instance in
        /// the subtree joins, is not named again.
        ///
        /// While a sink asks for it, the stage composes a change's resynced
        /// subtrees whole, and may load, when the change settles, as C++
        /// `UsdStage::_RecomposePrims` recomposes them. A resync of `/`, from
        /// a root layer stack or muting edit, then composes the whole
        /// populated stage, which on a large stage costs as much as composing
        /// it from scratch.
        const PROTOTYPES = 1 << 2 | Self::OBJECTS.bits();
    }
}

/// The transaction record and the composed report: everything but
/// [`Interests::PROTOTYPES`].
impl Default for Interests {
    fn default() -> Self {
        Self::TRANSACTIONS | Self::OBJECTS
    }
}

/// Where a committed edit originated, which says how the layer-namespace
/// paths of its [`layer_changes`](CommittedChange::layer_changes) relate to
/// stage namespace. The composed report is in stage namespace whatever the
/// provenance ([`CommittedChange`]).
///
/// Distinguishing the three cases removes the ambiguity of a bare "no mapping"
/// signal: a local edit and a direct non-local edit both carry no mapping, but
/// the first authors stage paths, the second the edited layer's own.
#[derive(Debug, Clone)]
pub enum Provenance {
    /// An edit to layers of the local (root) layer stack: stage authoring
    /// through the root edit target, a [`Stage::batch_edit`](super::Stage::batch_edit)
    /// of local layers, or a direct [`Stage::layer`](super::Stage::layer)
    /// edit to a local layer. The local layer stack shares the stage's
    /// namespace, so its paths are composed (stage) paths, but for the
    /// variant selections a spec path carries.
    LocalStack,
    /// Stage authoring through an edit target that remaps paths — a reference,
    /// payload, or variant arc. The carried mapping translates the authored
    /// (layer-namespace) paths to composed stage namespace. This is keyed on the
    /// mapping, not on locality: a variant edit target authors into a local layer
    /// yet still remaps (`/Prim{set=sel}child` to `/Prim/child`), so it is
    /// `EditTarget` too; an identity-mapped target needs no translation and is
    /// instead [`LocalStack`](Self::LocalStack) or [`DirectLayerEdit`](Self::DirectLayerEdit).
    EditTarget(pcp::MapFunction),
    /// An edit reaching a non-local (referenced or payload) layer through no
    /// edit target: a direct [`Stage::layer`](super::Stage::layer)
    /// edit, or a [`Stage::batch_edit`](super::Stage::batch_edit) or reload
    /// that includes one. No mapping translates it ([`mapping`](Self::mapping)
    /// is `None`): a non-local layer's authored paths are in that layer's own
    /// namespace, and reach the stage only through the composition
    /// dependencies on them.
    DirectLayerEdit,
}

impl Provenance {
    /// The namespace mapping that carries this edit's authored paths to
    /// composed stage namespace, or `None` when it carries none — either
    /// because they are already stage paths ([`LocalStack`](Self::LocalStack))
    /// or because they are in the edited layer's own namespace
    /// ([`DirectLayerEdit`](Self::DirectLayerEdit)).
    pub fn mapping(&self) -> Option<&pcp::MapFunction> {
        match self {
            Provenance::EditTarget(m) => Some(m),
            Provenance::LocalStack | Provenance::DirectLayerEdit => None,
        }
    }
}

/// A committed edit handed to [`StageSink::after_commit`] (the data the former
/// `ObjectsChanged` notice carried).
///
/// A flat, borrowed view valid only for the callback. Clone what must outlive it
/// ([`sdf::ChangeList`] is [`Clone`]).
///
/// Its [`objects`](Self::objects) and the path sets derived from them are the
/// composed report, built only while a sink installed on the stage asks for
/// [`Interests::OBJECTS`] and empty otherwise; the rest is the transaction
/// record.
///
/// Every path of the composed report is a composed stage path, whatever the
/// [`provenance`](Self::provenance): each is a prim or property the edit
/// reaches through the stage's composition dependencies, or the edited path
/// itself where the stage's root layer stack holds the edited layer and the
/// path names no variant selection (C++ `UsdStage::_ProcessPendingChanges`).
/// A path an edit authors in a referenced layer is not one unless something
/// on the stage composes it, and then it is named where that composes.
///
/// A stage path beneath an instance whose prototype the stage holds is named
/// in that prototype's `/__Prototype_N` namespace, where the prim it stands
/// for composes (C++ `UsdStage` remaps its changes to prototypes the same
/// way).
pub struct CommittedChange<'a> {
    /// The composed report, one row per stage path: how the change covers
    /// the object there and which of the edit's entries reached it.
    pub objects: ObjectChanges<'a>,
    /// The paths a consumer must re-resolve outright (C++ `ResyncedPaths`):
    /// the [`objects`](Self::objects) covered by a
    /// [`SubtreeResync`](ObjectCoverage::SubtreeResync), an
    /// [`ExactPrimRefresh`](ObjectCoverage::ExactPrimRefresh) or a
    /// [`PropertyResync`](ObjectCoverage::PropertyResync), sorted.
    ///
    /// A prim path is one to rebuild: from that prim down when its index and
    /// namespace descendants were dropped, or C++ `UsdStage` would recompose
    /// it for notification, keeping its index: its children reordered, or its
    /// `typeName`, `apiSchemas`, `kind`, `specifier`, `active` or clip metadata
    /// edited; the prim alone when a spec of it appeared or vanished. The
    /// absolute root is here for the same edits at `/`, its root prims
    /// reordered, or the stage's root or session layer editing
    /// `fallbackPrimTypes`. A *property* path is one whose spec appeared or
    /// vanished: the owning prim composes exactly as it did, but the property
    /// itself is a different object than it was, so a handle to it must be
    /// re-resolved rather than re-read.
    ///
    /// The prims the transaction's own layer loads dropped are here too;
    /// what settling the drain's work finds reaches
    /// [`StageSink::recomposed`]. The `/__Prototype_N` roots the change's
    /// settling composed are here as well, as C++ names each prototype
    /// `Usd_InstanceCache` adds or gives a new source; when several
    /// transactions settle together, as edits that queue while the stage
    /// cannot reconcile do, those roots reach [`StageSink::recomposed`]
    /// instead. Settling composes the whole of each resynced subtree only
    /// while a sink asks for it ([`Interests::PROTOTYPES`]), and
    /// otherwise recomposes what reads had composed there. A prototype
    /// root is a namespace of its own, so one stands beside a resynced `/`.
    ///
    /// No path lies beneath a subtree resync: a resynced `/foo` appears
    /// without `/foo/bar`.
    pub resynced: &'a [sdf::Path],
    /// The paths that changed only in field or target info, without
    /// restructuring composition (C++ `ChangedInfoOnlyPaths`): the
    /// [`objects`](Self::objects) covered by [`Info`](ObjectCoverage::Info),
    /// sorted. Disjoint from [`resynced`](Self::resynced), and none lies
    /// beneath a subtree resync.
    pub changed_info_only: &'a [sdf::Path],
    /// The subtrees that may resolve `asset` values to a different location
    /// even though no authored value changed — an `expressionVariables` edit
    /// re-pointed a value-time `` `${VAR}` `` expression (C++
    /// `ObjectsChanged::GetResolvedAssetPathsResyncedPaths`): the
    /// [`objects`](Self::objects) whose
    /// [`asset_subtree`](PathChange::asset_subtree) is set, sorted. Minimal in
    /// ancestors, and none lies at or beneath a subtree resync, which already
    /// implies re-reading everything beneath it. An instance's shared
    /// composition is named by its `/__Prototype_N` path, the key it composes
    /// under (C++ reports prototype paths the same way); a proxy reaches it
    /// through its instance root, which is named in its own right, or through
    /// [`Prim::prototype`](super::Prim::prototype).
    pub asset_paths_resynced: &'a [sdf::Path],
    /// The layer the edit landed on: the edit target's, or the first a
    /// [`batch_edit`](super::Stage::batch_edit) names. Its
    /// [`location`](sdf::LayerKey::location) tells it apart from another
    /// layer sharing its identifier.
    pub layer: &'a sdf::LayerKey,
    /// The raw change record per edited layer, in commit order: each layer by
    /// value and the change index keyed in that layer's own namespace. A
    /// transaction that edits several layers (a batch or namespace edit)
    /// lists each. An [`EntryId`] names one of their entries.
    pub layer_changes: &'a [(sdf::LayerKey, sdf::ChangeList)],
    /// Where this edit originated (see [`Provenance`]).
    pub provenance: &'a Provenance,
    /// The id of the atomic transaction this change is for, matching the
    /// [`generation`](PendingChange::generation) its layers carried at
    /// [`before_commit`](StageSink::before_commit). Each committed transaction
    /// delivers its own `after_commit`, so a sink can correlate a transaction's
    /// pre-commit and post-commit events by it.
    pub generation: u64,
    /// Whether this stage made the edit (see [`is_own`](Self::is_own)).
    pub(crate) own: bool,
    /// The undo revert this edit replays, when it is one of a revert's
    /// replays (see [`PendingChange::replay`]).
    pub(crate) replay: Option<ReplayId>,
}

impl<'a> CommittedChange<'a> {
    /// Whether this stage made the edit, through its authoring methods or
    /// [`Stage::edit_layer`](super::Stage::edit_layer). An edit made through a
    /// [`sdf::LayerHandle`], or by another stage holding the layer, is not.
    pub fn is_own(&self) -> bool {
        self.own
    }

    /// The fields the edit's entries authored at the stage path `path` (C++
    /// `GetChangedFields`): those of every entry reaching
    /// [`objects`](Self::objects)' row at `path`
    /// ([`PathChange::changed_fields`]), sorted and each once. None for a
    /// path no row names, a strict descendant of a subtree resync among
    /// them, or with no composed report built.
    ///
    /// To tell a field that appeared or disappeared from one re-authored in
    /// place, read [`sdf::ChangeEntry::presence_changed`] off the entry
    /// [`ObjectChanges::resolve_entry`] names.
    pub fn changed_fields(&self, path: &sdf::Path) -> impl Iterator<Item = &'a tf::Token> + use<'a> {
        self.objects.get(path).into_iter().flat_map(|row| row.changed_fields())
    }
}

/// How a [`CommittedChange`] covers the composed object at one stage path,
/// weakest first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObjectCoverage {
    /// The object changed in field or target info only (C++
    /// `ChangedInfoOnlyPaths`).
    Info,
    /// The property's spec appeared or vanished, so a handle to it must be
    /// re-resolved; its prim composes as it did.
    PropertyResync,
    /// The prim alone recomposed: a spec of it appeared or vanished, or its
    /// index was rebuilt, and nothing beneath it is implied.
    ExactPrimRefresh,
    /// The prim and everything beneath it must be re-read; no other row lies
    /// beneath it in its namespace.
    SubtreeResync,
}

/// One entry of a [`CommittedChange`]'s
/// [`layer_changes`](CommittedChange::layer_changes): the record it is in and
/// its place there.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EntryId {
    /// The record's index in [`CommittedChange::layer_changes`].
    pub record: usize,
    /// The entry's index in that record's [`sdf::ChangeList::entries`].
    pub entry: usize,
}

/// The composed report of a [`CommittedChange`]: one row per stage path,
/// sorted by path ([`PathChange`]). The default reports nothing.
#[derive(Clone, Copy, Default)]
pub struct ObjectChanges<'a> {
    /// The rows, sorted by path.
    rows: &'a [Row],
    /// The records the rows' contributors index.
    layer_changes: &'a [(sdf::LayerKey, sdf::ChangeList)],
}

impl<'a> ObjectChanges<'a> {
    /// The rows, in path order.
    pub fn iter(&self) -> impl Iterator<Item = PathChange<'a>> + use<'a> {
        let layer_changes = self.layer_changes;
        self.rows.iter().map(move |row| PathChange { row, layer_changes })
    }

    /// The row at `path`, if the change reports it.
    pub fn get(&self, path: &sdf::Path) -> Option<PathChange<'a>> {
        let at = self.rows.binary_search_by(|row| row.path.cmp(path)).ok()?;
        Some(PathChange {
            row: &self.rows[at],
            layer_changes: self.layer_changes,
        })
    }

    /// The number of rows.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Whether the change reports no stage path.
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// The layer, the authored path and the entry `id` names, or `None` for
    /// an id naming none of [`layer_changes`](CommittedChange::layer_changes).
    pub fn resolve_entry(&self, id: EntryId) -> Option<(&'a sdf::LayerKey, &'a sdf::Path, &'a sdf::ChangeEntry)> {
        resolve(self.layer_changes, id)
    }
}

/// One row of [`ObjectChanges`]: a stage path, how the change covers it,
/// and the entries that reached it.
#[derive(Clone, Copy)]
pub struct PathChange<'a> {
    /// The row.
    row: &'a Row,
    /// The records its contributors index.
    layer_changes: &'a [(sdf::LayerKey, sdf::ChangeList)],
}

impl<'a> PathChange<'a> {
    /// The stage path.
    pub fn path(&self) -> &'a sdf::Path {
        &self.row.path
    }

    /// How the change covers the object at the path, or `None` for a row
    /// that only [resolves assets anew](Self::asset_subtree).
    pub fn coverage(&self) -> Option<ObjectCoverage> {
        self.row.object
    }

    /// Whether `asset` values in the subtree at the path may resolve
    /// elsewhere though no authored value changed
    /// ([`CommittedChange::asset_paths_resynced`]). Independent of
    /// [`coverage`](Self::coverage): an info change and an asset subtree can
    /// share a path.
    pub fn asset_subtree(&self) -> bool {
        self.row.asset_subtree
    }

    /// The entries of the edit that reached the path, sorted and each once.
    /// Empty for a path a structural outcome put here with no entry of its
    /// own: a layer-stack or `defaultPrim` change, a load, a prototype root.
    pub fn contributors(&self) -> &'a [EntryId] {
        self.row.contributors.as_slice()
    }

    /// The fields the [`contributors`](Self::contributors) authored, sorted
    /// and each once (C++ `GetChangedFields`), gathered as they are read.
    pub fn changed_fields(&self) -> impl Iterator<Item = &'a tf::Token> + use<'a> {
        let layer_changes = self.layer_changes;
        let fields = move |id: &EntryId| {
            resolve(layer_changes, *id)
                .into_iter()
                .flat_map(|(_, _, entry)| entry.info_changed())
        };
        // One entry's fields are sorted and distinct already; several are
        // gathered to sort them together.
        let (one, many) = match self.contributors() {
            [id] => (Some(fields(id)), Vec::new()),
            ids => {
                let mut all: Vec<&tf::Token> = ids.iter().flat_map(fields).collect();
                all.sort();
                all.dedup();
                (None, all)
            }
        };
        one.into_iter().flatten().chain(many)
    }
}

/// A staged, not-yet-committed edit to one of the stage's layers, handed to
/// [`StageSink::before_commit`] — the stage-tier view of one layer's
/// [`sdf::PendingLayerChange`].
///
/// A borrowed view valid only for the callback. It carries the layer's pre-edit
/// [`base`](Self::base) and the derived [`change_list`](Self::change_list); a
/// sink pairs them to derive the inverse of the edit (the old value of each
/// touched field, the whole state of each removed spec) without committing.
pub struct PendingChange<'a> {
    /// Canonical identifier of the layer being edited.
    pub layer_identifier: &'a str,
    /// The layer's values as they stood before this transaction (the overlay's
    /// base). Reading a field here yields its pre-edit value; a field or spec
    /// absent here was created by this edit.
    pub base: &'a dyn sdf::AbstractData,
    /// The change index derived for this layer's staged edit, keyed in the
    /// layer's own namespace — which specs and fields the edit touched.
    pub change_list: &'a sdf::ChangeList,
    /// The edit target's namespace mapping (layer namespace to composed stage
    /// namespace), or `None` for a local or identity-mapped edit whose paths are
    /// already stage paths. Carried onto a derived [`Diff`](super::Diff), whose
    /// replay authors through it again.
    pub mapping: Option<&'a pcp::MapFunction>,
    /// The id of the atomic transaction this edit belongs to: shared by every
    /// layer the transaction edits, distinct from the next transaction's, and
    /// monotonically increasing. It equals the
    /// [`generation`](CommittedChange::generation) the matching
    /// [`after_commit`](StageSink::after_commit) carries, so a sink can group a
    /// transaction's per-layer pre-commit events and correlate them with its
    /// commit.
    pub generation: u64,
    /// Whether this stage is making the edit (see [`is_own`](Self::is_own)).
    pub(crate) own: bool,
    /// The undo revert this edit replays, when it is one of a revert's
    /// replays: the revert's own undo stage skips it, and every other
    /// observer sees an own edit like any other.
    pub(crate) replay: Option<ReplayId>,
    /// The group of one stage edit the transaction commits for
    /// ([`TxnObserver::open_group`]): never one a sink's edit, made as a
    /// notice of the group's is delivered, commits for.
    pub(crate) group: Option<u64>,
}

impl PendingChange<'_> {
    /// Whether this stage is making the edit, through its authoring methods
    /// or [`Stage::edit_layer`](super::Stage::edit_layer). An edit made
    /// through a [`sdf::LayerHandle`], or by another stage holding the layer,
    /// is not.
    pub fn is_own(&self) -> bool {
        self.own
    }
}

/// The identity of one undo revert, which every transaction it replays
/// carries, so the undo stage running it tells its own replays from the
/// other edits of the stage, a sink's made while it replays among them.
/// Unique process-wide.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ReplayId(u64);

impl ReplayId {
    /// A fresh identity.
    pub(crate) fn next() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}

/// A crate-internal observer of a stage's transaction outcomes, told as each
/// transaction is reconciled, before its notices are delivered. It is current
/// even while a delivery is pending. It runs no user code. It reads
/// the stage's layers as they stand when the transaction reconciles (through
/// `Stage::current_view`): a stage edit reconciles as its authoring call
/// ends, before the next edit, while edits made through a layer handle and
/// drained together are read as the last of them left the layers.
pub(crate) trait TxnObserver {
    /// One layer of a transaction is about to commit, with the pre-edit data
    /// still readable: `change` is the staged edit to the layer `layer`. Runs
    /// with the layer's registry borrowed, ahead of the stage's sinks.
    fn capture(&self, stage: &Stage, change: &PendingChange<'_>, layer: pcp::LayerId) {
        let _ = (stage, change, layer);
    }

    /// The transaction `change` reports landed, which touched each layer in
    /// `footprints` with its footprint.
    fn committed(&self, stage: &Stage, change: &CommittedChange<'_>, footprints: &[(pcp::LayerId, Rc<sdf::Footprint>)]);

    /// Opens the group `group`: the transactions the stage commits for it
    /// ([`PendingChange::group`]), until the matching
    /// [`close_group`](Self::close_group), make one edit its caller asked
    /// for, though each is delivered on its own. What a sink commits
    /// meanwhile is not the group's.
    fn open_group(&self, group: u64) {
        let _ = group;
    }

    /// Ends the group `group` [`open_group`](Self::open_group) began.
    fn close_group(&self, group: u64) {
        let _ = group;
    }

    /// Forgets the group `group` and what it committed: the edit it was
    /// failed, and the stage put back what its transactions changed, with a
    /// transaction of the group's own.
    fn discard_group(&self, group: u64) {
        let _ = group;
    }

    /// The transaction `generation` began committing and did not land.
    fn aborted(&self, generation: u64) {
        let _ = generation;
    }

    /// The layers in `layers` are about to leave the stage's graph, so an
    /// edit to one no longer reaches the stage, or were reloaded from their
    /// assets: what the observer recorded of them is stale. Runs between two
    /// borrows of the stage's composition and touches only the observer's
    /// own state.
    fn departed(&self, layers: &HashSet<pcp::LayerId>) {
        let _ = layers;
    }

    /// Adds to `layers` the layers what the observer recorded still names,
    /// which the reclaim an edit ends with keeps (an undo step's layers).
    fn held_layers(&self, layers: &mut HashSet<pcp::LayerId>) {
        let _ = layers;
    }
}

/// A bare closure is a [`StageSink`] that only observes committed edits — the
/// ergonomic "just watch changes" case, installed straight through
/// [`Stage::add_sink`](super::Stage::add_sink) with no wrapper type. `Fn` (not
/// `FnMut`) because a sink is invoked through a shared `&self`; capture
/// interior-mutable state (a `Cell`/`RefCell`) to accumulate.
impl<F: Fn(&Stage, &CommittedChange<'_>)> StageSink for F {
    fn after_commit(&self, stage: &Stage, change: &CommittedChange<'_>) {
        self(stage, change);
    }
}

/// The paths a stage notice reports, apart by what an observer re-reads:
/// each of [`subtrees`](Self::subtrees) with everything beneath it, each of
/// [`prims`](Self::prims) alone.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Resynced<'a> {
    /// Subtree resyncs, minimal in ancestors. A `/__Prototype_N` root the
    /// change composed is a namespace of its own, so it stands beside a
    /// resynced `/`.
    pub subtrees: &'a [sdf::Path],
    /// Prims recomposed in place, none of them at or under a subtree resync.
    pub prims: &'a [sdf::Path],
}

/// The owned paths behind a [`Resynced`], normalized once they are all in.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(super) struct ResyncPaths {
    /// Subtree resyncs ([`Resynced::subtrees`]).
    pub(super) subtrees: Vec<sdf::Path>,
    /// Prims recomposed in place ([`Resynced::prims`]).
    pub(super) prims: Vec<sdf::Path>,
}

impl ResyncPaths {
    /// The subtree resyncs `paths` name, normalized.
    pub(super) fn from_subtrees(mut paths: Vec<sdf::Path>) -> Self {
        let _ = keep_ancestors(&mut paths, true);
        Self {
            subtrees: paths,
            prims: Vec::new(),
        }
    }

    /// Keeps [`subtrees`](Self::subtrees) minimal in ancestors and drops a
    /// prim a subtree covers.
    pub(super) fn normalize(&mut self) {
        let covering = keep_ancestors(&mut self.subtrees, true);
        self.prims.sort();
        self.prims.dedup();
        self.prims.retain(|prim| !covering.covers(prim));
    }

    /// Borrows the paths for a sink.
    pub(super) fn view(&self) -> Resynced<'_> {
        Resynced {
            subtrees: &self.subtrees,
            prims: &self.prims,
        }
    }
}

/// The owned transaction record behind a [`CommittedChange`]: what every
/// observer of a transaction reads, built while any sink or observer is
/// installed, whether or not a composed report ([`Payload`]) is.
pub(super) struct TxnRecord {
    /// Each edited layer's change list, in commit order
    /// ([`CommittedChange::layer_changes`]).
    pub(super) layer_changes: Vec<(sdf::LayerKey, sdf::ChangeList)>,
    /// Where the edit originated ([`CommittedChange::provenance`]).
    pub(super) provenance: Provenance,
    /// The transaction's id ([`CommittedChange::generation`]).
    pub(super) generation: u64,
    /// Whether the stage made the edit ([`CommittedChange::is_own`]).
    pub(super) own: bool,
    /// The undo revert the transaction replays, when it is one of its
    /// replays.
    pub(super) replay: Option<ReplayId>,
}

impl TxnRecord {
    /// Borrows the record as a [`CommittedChange`], with `payload`'s
    /// composed report, or an empty one when none was built.
    pub(super) fn committed_change<'a>(&'a self, payload: Option<&'a Payload>) -> CommittedChange<'a> {
        let (rows, resynced, changed_info_only, asset_paths_resynced): (&[_], &[_], &[_], &[_]) = match payload {
            Some(payload) => (
                &payload.rows,
                &payload.resynced,
                &payload.changed_info_only,
                &payload.asset_paths_resynced,
            ),
            None => (&[], &[], &[], &[]),
        };
        CommittedChange {
            objects: ObjectChanges {
                rows,
                layer_changes: &self.layer_changes,
            },
            resynced,
            changed_info_only,
            asset_paths_resynced,
            layer: self.layer_changes.first().map_or(&NO_LAYER, |(layer, _)| layer),
            layer_changes: &self.layer_changes,
            provenance: &self.provenance,
            generation: self.generation,
            own: self.own,
            replay: self.replay,
        }
    }
}

/// The composed report of one [`CommittedChange`]: its rows, and the path
/// sets derived from them, in stage namespace.
///
/// A `CommittedChange` is a borrowed view valid only for the `after_commit`
/// call, so the rows it points at must outlive it. The stage takes a
/// `Payload` from the classified [`pcp::Changes`] before applying them,
/// [finishes](Self::finish) it with what applying found, then lends it out
/// through [`TxnRecord::committed_change`]. The stage builds one only while
/// a sink asks for [`Interests::OBJECTS`].
pub(super) struct Payload {
    /// The entries' projections, until [`finish`](Self::finish) folds them
    /// into [`rows`](Self::rows).
    projections: Vec<pcp::Projection>,
    /// The spec tier's sites that are stage paths, until
    /// [`finish`](Self::finish) decides each.
    spec_sites: Vec<sdf::Path>,
    /// The stage paths the significant tier restructures, until
    /// [`finish`](Self::finish) folds them into [`rows`](Self::rows).
    restructured: Vec<sdf::Path>,
    /// One row per reported stage path, sorted by path and reduced
    /// ([`reduce`](Self::reduce)).
    rows: Vec<Row>,
    /// [`CommittedChange::resynced`], derived from the rows.
    resynced: Vec<sdf::Path>,
    /// [`CommittedChange::changed_info_only`], derived from the rows.
    changed_info_only: Vec<sdf::Path>,
    /// [`CommittedChange::asset_paths_resynced`], derived from the rows.
    asset_paths_resynced: Vec<sdf::Path>,
}

/// One reported stage path ([`PathChange`]).
#[derive(Debug, Clone)]
struct Row {
    /// The stage path.
    path: sdf::Path,
    /// How the change covers the object there ([`PathChange::coverage`]).
    object: Option<ObjectCoverage>,
    /// Whether the subtree resolves assets anew
    /// ([`PathChange::asset_subtree`]).
    asset_subtree: bool,
    /// The entries that reached the path ([`PathChange::contributors`]).
    contributors: Contributors,
}

/// The entries that reached one row, sorted and each once, with no heap
/// storage for one entry or none.
#[derive(Debug, Clone, Default)]
enum Contributors {
    /// No entry: a structural outcome put the row here.
    #[default]
    None,
    /// One entry.
    One(EntryId),
    /// Several entries.
    Many(Vec<EntryId>),
}

impl Contributors {
    /// The entries, sorted.
    fn as_slice(&self) -> &[EntryId] {
        match self {
            Contributors::None => &[],
            Contributors::One(id) => slice::from_ref(id),
            Contributors::Many(ids) => ids,
        }
    }

    /// Adds `other`'s entries.
    fn merge(&mut self, other: Contributors) {
        let merged = match (mem::take(self), other) {
            (Contributors::None, other) | (other, Contributors::None) => other,
            (Contributors::One(a), Contributors::One(b)) if a == b => Contributors::One(a),
            (mine, other) => {
                let mut ids: Vec<EntryId> = mine.as_slice().iter().chain(other.as_slice()).copied().collect();
                ids.sort();
                ids.dedup();
                Contributors::Many(ids)
            }
        };
        *self = merged;
    }
}

/// The layer a change that edited none names.
static NO_LAYER: sdf::LayerKey = sdf::LayerKey {
    identifier: String::new(),
    location: String::new(),
};

/// The subtrees a set of resyncs stands for, answering whether a path lies
/// in one. In composed stage namespace the pseudo-root stands for the stage
/// namespace alone: a `/__Prototype_N` root is a namespace of its own,
/// which no stage path holds, so it is named beside a resynced `/`, as C++
/// `UsdStage::_RecomposePrims` keeps each prototype it names beside the
/// pseudo-root. A layer's own namespace has no such namespaces, and `/`
/// holds every path in it, which is the default.
#[derive(Debug, Default, Clone)]
pub(super) struct Covering {
    /// Whether the pseudo-root is among the subtrees.
    root: bool,
    /// Whether the paths are composed stage paths, whose pseudo-root stops
    /// at the prototype namespaces.
    composed: bool,
    /// The subtrees below the pseudo-root, prototype namespaces included.
    below: sdf::Covering,
}

impl Covering {
    /// An empty covering of composed stage paths.
    pub(super) fn composed() -> Self {
        Self {
            composed: true,
            ..Self::default()
        }
    }

    /// Adds `path`, which stands for its subtree.
    pub(super) fn insert(&mut self, path: sdf::Path) {
        match path.is_abs_root() {
            true => self.root = true,
            false => self.below.insert(path),
        }
    }

    /// Whether the pseudo-root, when among the subtrees, holds `path`.
    fn under_root(&self, path: &sdf::Path) -> bool {
        self.root && !(self.composed && pcp::is_prototype_namespace(path))
    }

    /// Whether `path` lies at or beneath one of the subtrees.
    pub(super) fn covers(&self, path: &sdf::Path) -> bool {
        self.under_root(path) || self.below.covers(path)
    }

    /// Whether `path` lies strictly beneath one of the subtrees.
    fn covers_below(&self, path: &sdf::Path) -> bool {
        (self.under_root(path) && !path.is_abs_root()) || self.below.covers_below(path)
    }
}

impl Payload {
    /// Takes the composed report's projections out of `changes`, the edit's
    /// classified invalidation plan, before applying it consumes them.
    ///
    /// The rows are built in [`finish`](Self::finish), which every payload
    /// must pass through before it is reported, since only applying the plan
    /// says what the spec tier refreshed and what the layer-stack tier
    /// resynced.
    pub(super) fn new(changes: &mut pcp::Changes) -> Self {
        let reported = mem::take(&mut changes.cache.reported);
        Self {
            projections: reported.projections,
            spec_sites: reported.spec_sites,
            restructured: changes.cache.significant_stage.iter().cloned().collect(),
            rows: Vec::new(),
            resynced: Vec::new(),
            changed_info_only: Vec::new(),
            asset_paths_resynced: Vec::new(),
        }
    }

    /// Builds the rows from the projections and the layer-stack tier's
    /// [`pcp::ApplyOutcome`], the finalizer every payload passes through
    /// before it is reported. The outcome arrives here rather than at
    /// construction because only the apply phase knows it: a vars edit whose
    /// rebuild changed no composed set publishes nothing at all (see
    /// [`pcp::Changes::apply`]).
    ///
    /// Each entry's projection is a row carrying the entry, and the paths
    /// the significant tier restructures and the outcome's resyncs are
    /// subtree rows with no entry of their own (C++ `UsdStage` adding PCP's
    /// structural resyncs beside each entry's `_AddAffectedStagePaths`). A
    /// spec site the rescan refreshed in place changed info; any other
    /// gained or lost its spec. `found` is what resolving the sublayers the
    /// recompose demanded discovered: it joins the subtree resyncs.
    ///
    /// `remap` names each stage path as the notice reports it, or drops it
    /// ([`pcp::IndexCache::notice_path`]): a path beneath an instance in its
    /// prototype's namespace, with the entries that reached it.
    pub(super) fn finish(
        &mut self,
        outcome: pcp::ApplyOutcome,
        found: Vec<sdf::Path>,
        remap: impl Fn(&sdf::Path) -> Option<sdf::Path>,
    ) {
        let pcp::ApplyOutcome {
            resynced,
            resynced_prims,
            refreshed_prims,
            asset_paths_resynced,
            ..
        } = outcome;
        let refreshed: HashSet<&sdf::Path> = refreshed_prims.iter().collect();
        let spec_sites = mem::take(&mut self.spec_sites).into_iter().map(|site| {
            let coverage = match refreshed.contains(&site) {
                true => ObjectCoverage::Info,
                false => ObjectCoverage::ExactPrimRefresh,
            };
            (site, Some(coverage), false, Contributors::None)
        });
        let projections = mem::take(&mut self.projections).into_iter().map(|projection| {
            let coverage = match projection.report {
                pcp::Report::Info => ObjectCoverage::Info,
                pcp::Report::Property => ObjectCoverage::PropertyResync,
                pcp::Report::Subtree => ObjectCoverage::SubtreeResync,
            };
            let (record, entry) = projection.entry;
            let id = EntryId { record, entry };
            (projection.path, Some(coverage), false, Contributors::One(id))
        });
        let subtrees = mem::take(&mut self.restructured)
            .into_iter()
            .chain(resynced)
            .chain(found);
        let with = |coverage| move |path: sdf::Path| (path, Some(coverage), false, Contributors::None);
        let raw: Vec<_> = projections
            .chain(spec_sites)
            .chain(subtrees.map(with(ObjectCoverage::SubtreeResync)))
            .chain(resynced_prims.into_iter().map(with(ObjectCoverage::ExactPrimRefresh)))
            .chain(refreshed_prims.iter().cloned().map(with(ObjectCoverage::Info)))
            .chain(
                asset_paths_resynced
                    .into_iter()
                    .map(|path| (path, None, true, Contributors::None)),
            )
            .collect();
        self.rows = raw
            .into_iter()
            .filter_map(|(path, object, asset_subtree, contributors)| {
                Some(Row {
                    path: remap(&path)?,
                    object,
                    asset_subtree,
                    contributors,
                })
            })
            .collect();
        self.reduce();
    }

    /// Sorts the rows, merges those of one path, and drops what a coverage
    /// already reports (C++ `UsdStage::_ProcessPendingChanges` normalizing
    /// `recomposeChanges` against `otherInfoChanges` and
    /// `assetPathResyncChanges`).
    ///
    /// At one path the strongest coverage wins and the entries of every row
    /// there are kept. A subtree resync stands for everything beneath it in
    /// its namespace, objects and assets both, and for its own asset bit; an
    /// asset subtree stands for the asset bits beneath it alone. A prototype
    /// root is a namespace of its own ([`Covering`]). Then the derived path
    /// sets are built again.
    fn reduce(&mut self) {
        self.rows.sort_by(|a, b| a.path.cmp(&b.path));
        let mut merged: Vec<Row> = Vec::with_capacity(self.rows.len());
        for row in mem::take(&mut self.rows) {
            match merged.last_mut() {
                Some(last) if last.path == row.path => {
                    last.object = last.object.max(row.object);
                    last.asset_subtree |= row.asset_subtree;
                    last.contributors.merge(row.contributors);
                }
                _ => merged.push(row),
            }
        }
        // A path sorts before every path it prefixes, so each covering
        // ancestor is seen before its descendants.
        let mut subtrees = Covering::composed();
        let mut assets = Covering::composed();
        merged.retain_mut(|row| {
            if subtrees.covers_below(&row.path) {
                return false;
            }
            if row.object == Some(ObjectCoverage::SubtreeResync) {
                subtrees.insert(row.path.clone());
                row.asset_subtree = false;
            }
            if row.asset_subtree {
                match assets.covers_below(&row.path) {
                    true => row.asset_subtree = false,
                    false => assets.insert(row.path.clone()),
                }
            }
            row.object.is_some() || row.asset_subtree
        });
        self.rows = merged;
        let paths = |keep: fn(&Row) -> bool| -> Vec<sdf::Path> {
            self.rows
                .iter()
                .filter(|row| keep(row))
                .map(|row| row.path.clone())
                .collect()
        };
        self.resynced = paths(|row| row.object > Some(ObjectCoverage::Info));
        self.changed_info_only = paths(|row| row.object == Some(ObjectCoverage::Info));
        self.asset_paths_resynced = paths(|row| row.asset_subtree);
    }

    /// The subtrees the finished payload resyncs, each standing for
    /// everything beneath it.
    pub(super) fn covering(&self) -> impl Iterator<Item = &sdf::Path> {
        self.rows
            .iter()
            .filter(|row| row.object == Some(ObjectCoverage::SubtreeResync))
            .map(|row| &row.path)
    }

    /// The prims the finished payload resyncs, apart by what stands for its
    /// subtree.
    pub(super) fn walk(&self) -> ResyncPaths {
        // Each subtree whole, and a prim recomposed alone: a spec of it
        // appeared or vanished, and nothing beneath it is implied.
        let prims = |coverage| {
            self.rows
                .iter()
                .filter(move |row| row.object == Some(coverage) && (row.path.is_abs_root() || row.path.is_prim()))
                .map(|row| row.path.clone())
                .collect()
        };
        ResyncPaths {
            subtrees: prims(ObjectCoverage::SubtreeResync),
            prims: prims(ObjectCoverage::ExactPrimRefresh),
        }
    }

    /// Adds `prototypes`, the `/__Prototype_N` roots the change composed, to
    /// the finished payload as subtree resyncs with no entry of their own,
    /// which stand for what the payload reports beneath them.
    pub(super) fn add_resynced(&mut self, prototypes: Vec<sdf::Path>) {
        self.rows.extend(prototypes.into_iter().map(|path| Row {
            path,
            object: Some(ObjectCoverage::SubtreeResync),
            asset_subtree: false,
            contributors: Contributors::None,
        }));
        self.reduce();
    }

    /// Drops the rows `hidden` names, those in the namespace of a prototype
    /// no sink has been told of: a dependency reaches them as it reaches any
    /// other prim.
    pub(super) fn hide(&mut self, hidden: impl Fn(&sdf::Path) -> bool) {
        self.rows.retain(|row| !hidden(&row.path));
        self.reduce();
    }
}

/// The layer, path and entry `id` names in `layer_changes`.
fn resolve(
    layer_changes: &[(sdf::LayerKey, sdf::ChangeList)],
    id: EntryId,
) -> Option<(&sdf::LayerKey, &sdf::Path, &sdf::ChangeEntry)> {
    let (layer, changes) = layer_changes.get(id.record)?;
    let (path, entry) = changes.entries().get(id.entry)?;
    Some((layer, path, entry))
}

/// Orders a path set and reduces it to its ancestors, dropping every entry a
/// shallower entry already stands for (C++ `_RemoveDescendentEntries`).
/// Duplicates fall out with them, since a path covers its own copy. The
/// result is sorted, and returned as a [`Covering`] too, of composed stage
/// paths when `composed`, else of a layer's own.
fn keep_ancestors(paths: &mut Vec<sdf::Path>, composed: bool) -> Covering {
    let mut kept = Covering {
        composed,
        ..Covering::default()
    };
    // A path sorts before every path it prefixes, so each ancestor is kept
    // before any of its descendants is tested.
    paths.sort();
    paths.retain(|path| {
        let covered = kept.covers(path);
        if !covered {
            kept.insert(path.clone());
        }
        !covered
    });
    kept
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(s: &str) -> sdf::Path {
        sdf::Path::new(s).expect("valid path")
    }

    fn paths(paths: &[&str]) -> Vec<sdf::Path> {
        paths.iter().map(|s| p(s)).collect()
    }

    /// Builds a payload whose significant tier restructures `subtrees` and
    /// whose entries project as `projections` (path, report, entry ordinal
    /// in record 0), then folds `outcome` in.
    fn shaped(subtrees: &[&str], projections: &[(&str, pcp::Report, usize)], outcome: pcp::ApplyOutcome) -> Payload {
        let mut changes = pcp::Changes::reporting();
        changes.cache.significant_stage.extend(paths(subtrees));
        changes.cache.reported.projections = projections
            .iter()
            .map(|&(path, report, entry)| pcp::Projection {
                path: p(path),
                report,
                entry: (0, entry),
            })
            .collect();
        let mut payload = Payload::new(&mut changes);
        payload.finish(outcome, Vec::new(), |path| Some(path.clone()));
        payload
    }

    /// The rows as `(path, coverage, asset bit)`.
    fn rows(payload: &Payload) -> Vec<(String, Option<ObjectCoverage>, bool)> {
        payload
            .rows
            .iter()
            .map(|row| (row.path.to_string(), row.object, row.asset_subtree))
            .collect()
    }

    /// A subtree resync stands for its whole subtree, so the rows are reduced
    /// to their ancestors and every path a resync covers — prim or property —
    /// drops off, leaving no field to read there.
    #[test]
    fn resync_subsumes_subtree() {
        let info = pcp::Report::Info;
        let payload = shaped(
            &["/A", "/A/B"],
            &[("/A/B", info, 0), ("/A.x", info, 1), ("/B.y", info, 2)],
            pcp::ApplyOutcome::default(),
        );
        assert_eq!(payload.resynced, paths(&["/A"]));
        assert_eq!(payload.changed_info_only, paths(&["/B.y"]));
    }

    /// At one path the strongest coverage wins and keeps the entries of the
    /// weaker: a structural subtree resync with no entry of its own carries
    /// the fields of the info projection landing there. An exact prim
    /// refresh covers only itself, so a property beneath it stays.
    #[test]
    fn tie_keeps_entries() {
        let outcome = pcp::ApplyOutcome {
            resynced_prims: paths(&["/C"]),
            ..pcp::ApplyOutcome::default()
        };
        let payload = shaped(
            &["/A"],
            &[
                ("/A", pcp::Report::Info, 0),
                ("/C", pcp::Report::Info, 1),
                ("/C/D.x", pcp::Report::Property, 2),
            ],
            outcome,
        );
        assert_eq!(
            rows(&payload),
            [
                ("/A".into(), Some(ObjectCoverage::SubtreeResync), false),
                ("/C".into(), Some(ObjectCoverage::ExactPrimRefresh), false),
                ("/C/D.x".into(), Some(ObjectCoverage::PropertyResync), false),
            ]
        );
        let contributors: Vec<&[EntryId]> = payload.rows.iter().map(|row| row.contributors.as_slice()).collect();
        assert_eq!(
            contributors,
            [
                &[EntryId { record: 0, entry: 0 }][..],
                &[EntryId { record: 0, entry: 1 }],
                &[EntryId { record: 0, entry: 2 }],
            ]
        );
        assert_eq!(payload.resynced, paths(&["/A", "/C", "/C/D.x"]));
    }

    /// A prototype root is a namespace of its own: a resynced `/` stands for
    /// the stage namespace and leaves `/__Prototype_N` beside it, while the
    /// prototype's own subtree folds into its root as any other.
    #[test]
    fn prototype_root_beside_root() {
        let resync = ResyncPaths::from_subtrees(paths(&["/__Prototype_1/A", "/A", "/", "/__Prototype_1"]));
        assert_eq!(resync.subtrees, paths(&["/", "/__Prototype_1"]));

        let outcome = pcp::ApplyOutcome {
            resynced: paths(&["/", "/__Prototype_1"]),
            ..pcp::ApplyOutcome::default()
        };
        let payload = shaped(&[], &[], outcome);
        assert_eq!(payload.resynced, paths(&["/", "/__Prototype_1"]));
        assert_eq!(payload.walk().subtrees, paths(&["/", "/__Prototype_1"]));

        // A layer's own namespace has no prototype namespaces: `/` holds a
        // prim of that name like any other.
        let mut subtrees = paths(&["/", "/__Prototype_1"]);
        let _ = keep_ancestors(&mut subtrees, false);
        assert_eq!(subtrees, paths(&["/"]));
    }

    /// A prototype root the change composed is a subtree resync with no
    /// entry of its own, which subsumes what the payload reported beneath
    /// it (C++ `UsdStage::_ComputeSubtreesToRecompose` adding each new or
    /// changed prototype to the paths it recomposes, stage.cpp:5171-5181).
    #[test]
    fn prototype_root_subsumes() {
        let payload = &mut shaped(
            &[],
            &[("/__Prototype_1/Local", pcp::Report::Info, 0)],
            pcp::ApplyOutcome::default(),
        );
        assert_eq!(payload.changed_info_only, paths(&["/__Prototype_1/Local"]));
        payload.add_resynced(paths(&["/__Prototype_1"]));
        assert_eq!(payload.resynced, paths(&["/__Prototype_1"]));
        assert!(payload.changed_info_only.is_empty());
        assert!(payload.rows[0].contributors.as_slice().is_empty());
    }

    /// The asset-path channel is minimized the same way and then yields to the
    /// resyncs, which already imply re-reading everything beneath them.
    #[test]
    fn asset_paths_yield_resync() {
        let outcome = pcp::ApplyOutcome {
            asset_paths_resynced: paths(&["/A/B", "/B", "/B/C"]),
            ..pcp::ApplyOutcome::default()
        };
        let payload = shaped(&["/A"], &[], outcome);
        assert_eq!(payload.asset_paths_resynced, paths(&["/B"]));

        let outcome = pcp::ApplyOutcome {
            resynced: paths(&["/"]),
            asset_paths_resynced: paths(&["/A", "/B"]),
            ..pcp::ApplyOutcome::default()
        };
        let payload = shaped(&[], &[], outcome);
        assert!(payload.asset_paths_resynced.is_empty());
    }

    /// An asset subtree suppresses only the asset bits beneath it, and shares
    /// a path with an info change, each kept as it is.
    #[test]
    fn asset_beside_info() {
        let outcome = pcp::ApplyOutcome {
            asset_paths_resynced: paths(&["/A", "/A/B"]),
            ..pcp::ApplyOutcome::default()
        };
        let info = pcp::Report::Info;
        let payload = shaped(&[], &[("/A", info, 0), ("/A/B", info, 1)], outcome);
        assert_eq!(
            rows(&payload),
            [
                ("/A".into(), Some(ObjectCoverage::Info), true),
                ("/A/B".into(), Some(ObjectCoverage::Info), false),
            ]
        );
        assert_eq!(payload.asset_paths_resynced, paths(&["/A"]));
    }

    /// The fields of every entry reaching a path are named, sorted and each
    /// once (C++ `ObjectsChanged::PathRange::const_iterator::GetChangedFields`
    /// sorting and uniquing the entries' `infoChanged`), and none when no
    /// composed report was built.
    #[test]
    fn changed_fields_across_layers() {
        let record = |fields: &[&str]| {
            let mut changes = sdf::ChangeList::new();
            for field in fields {
                changes.entry_mut(&p("/A")).note(field, sdf::FieldChange::Value);
            }
            changes
        };
        let key = |identifier: &str| sdf::LayerKey {
            identifier: identifier.into(),
            location: identifier.into(),
        };
        let record = TxnRecord {
            layer_changes: vec![
                (key("strong.usda"), record(&["comment", "kind"])),
                (key("weak.usda"), record(&["kind", "documentation"])),
            ],
            provenance: Provenance::LocalStack,
            generation: 0,
            own: true,
            replay: None,
        };
        let change = record.committed_change(None);
        assert_eq!(
            change.changed_fields(&p("/A")).count(),
            0,
            "no composed report was built"
        );
        assert!(change.resynced.is_empty());
        assert_eq!(change.layer.identifier, "strong.usda");

        let mut payload = shaped(&[], &[("/A", pcp::Report::Info, 0)], pcp::ApplyOutcome::default());
        payload.rows[0]
            .contributors
            .merge(Contributors::One(EntryId { record: 1, entry: 0 }));
        let change = record.committed_change(Some(&payload));
        let fields: Vec<&str> = change.changed_fields(&p("/A")).map(tf::Token::as_str).collect();
        assert_eq!(fields, ["comment", "documentation", "kind"]);
        let row = change.objects.get(&p("/A")).expect("a row at /A");
        assert_eq!(row.contributors().len(), 2);
        let (layer, path, _) = change.objects.resolve_entry(row.contributors()[1]).expect("an entry");
        assert_eq!((layer.identifier.as_str(), path.as_str()), ("weak.usda", "/A"));
    }
}
