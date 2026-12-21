//! Stage-tier change sinks: observers of a [`Stage`]'s composed-scene changes.
//!
//! A [`StageSink`] is the high tier of the two-level change pipeline. The low
//! tier is [`sdf::LayerSink`], fired at each layer's commit seam. The stage
//! subscribes to every layer it holds and records each committed edit as it
//! lands, so it can recompose and, once composition is invalidated, deliver
//! to every `StageSink` the transaction's record ([`CommittedChange`]) and
//! then what it changed in the composed scene ([`ObjectsChanged`]).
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
//! `add_sink` takes either a full sink type or a quick closure observer;
//! [`ObjectsSink`] wraps a closure observing composed changes.

use std::cell::{Cell, OnceCell};
use std::collections::HashSet;
use std::fmt;
use std::mem;
use std::rc::Rc;
use std::slice;
use std::sync::atomic::{AtomicU64, Ordering};

use bitflags::bitflags;

use super::composition::is_prototype_root;
use super::stage::{Stage, WeakStage};

use crate::{pcp, sdf, tf};

/// An observer of a [`Stage`]'s composed-scene changes and lifecycle events.
///
/// Every event method defaults to doing nothing, so a sink implements only the
/// events it cares about. [`interests`](Self::interests) defaults to
/// [`Interests::default`]. Sinks fire in installation order, after
/// composition has been invalidated and all stage borrows are released. A
/// sink may read (or further author) the `stage` and end any sink's
/// [`Subscription`], but not install a sink from within a callback.
///
/// A stage tells two things apart, as C++ sends a layer notice and a stage
/// notice: transactions, each edit of its layers as it landed
/// ([`before_commit`](Self::before_commit), then exactly one of
/// [`after_commit`](Self::after_commit) or [`aborted`](Self::aborted) per
/// transaction), and changes of the composed scene
/// ([`objects_changed`](Self::objects_changed)), each with its [`Cause`].
///
/// Notices arrive in commit order: each transaction's `after_commit`, to
/// every sink, then the composed change it made, to every sink asking for
/// it ([`Interests::OBJECTS`]), when it made one ([`Cause::Commit`]), then
/// what settling its snapshot found. A
/// mutation's own notice (load rules, muting, retried loads) comes ahead of
/// the edits its settling reconciled. Nothing is delivered while a read, an
/// edit of a layer or a mutation runs: what reads find waits for the next
/// drained edit, the next mutation (ahead of its own notice) or
/// [`Stage::flush`], and an edit a sink makes, from any callback, is heard
/// after the notices being delivered.
///
/// Each composed change names the prototypes its operation created
/// ([`ObjectsChanged::resynced`]): the ones an edit, a load or a mutation
/// composed as it settled, which a resynced `/` stands for. The ones a read
/// composed for the first time are labelled discoveries apart from the
/// changes ([`ObjectsChanged::discovered`]). The stage composes on demand,
/// so a resynced subtree nothing has read since names no prototype under
/// it. A sink whose [`interests`](Self::interests) hold
/// [`Interests::PROTOTYPES`] is told every prototype a resync creates
/// beneath it, by name or through a resynced `/`.
pub trait StageSink {
    /// Observe a committed transaction: the record of each layer it edited,
    /// after composition has been invalidated and the stage's borrows
    /// released — so the callback may read or re-author the `stage`.
    ///
    /// The stage-tier counterpart to [`sdf::LayerSink::after_commit`]: the
    /// stage subscribes to each layer it holds and records each commit, so an
    /// authoring operation that touches several layers at once — a batched
    /// namespace edit spanning the local layer stack — fires this once, with
    /// each layer's own record ([`CommittedChange::layer_changes`]). It fires
    /// for every transaction that landed, including one that changed nothing
    /// composed; what it changed follows in
    /// [`objects_changed`](Self::objects_changed), after every sink has heard
    /// this. A sink that unwinds out of it leaves the sinks after it to hear
    /// the record at the next delivery, still ahead of what follows it.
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

    /// Observe a layer mute/unmute (C++ `UsdNotice::LayerMutingChanged`).
    ///
    /// Delivered for every real toggle, even of an identifier that resolves
    /// to nothing loaded, ahead of the
    /// [`objects_changed`](Self::objects_changed) naming what the toggle
    /// recomposed ([`Cause::Mute`]), which is sent only when the toggle
    /// recomposed something.
    fn layer_muting_changed(&self, stage: &Stage, layer: &str, muted: bool) {
        let _ = (stage, layer, muted);
    }

    /// Observe a change of the composed scene (C++
    /// `UsdNotice::ObjectsChanged`): what a committed edit changed, after
    /// its [`after_commit`](Self::after_commit), a load-rules change, a
    /// retry of the failed loads, a mute, what settling transactions
    /// together composed, what reads found, an interpolation change. Its
    /// [`cause`](ObjectsChanged::cause) says which. Never empty. Delivered
    /// only to a sink asking for [`Interests::OBJECTS`], and built, of any
    /// cause, only while one is installed.
    fn objects_changed(&self, stage: &Stage, change: &ObjectsChanged<'_>) {
        let _ = (stage, change);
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
    /// everything first, as [`Stage::add_sink`] does, and returns the
    /// subscription, still active, for a later try. A stage poisoned before
    /// or during the delivery delivers nothing more, and a dropped stage has
    /// nothing to deliver: both detach at once.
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
            stage.count_sinks(self.interests, false);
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
    /// asks for that part. The transaction callbacks reach every sink;
    /// [`StageSink::objects_changed`] reaches only the sinks asking for
    /// [`OBJECTS`](Self::OBJECTS).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Interests: u8 {
        /// The transaction record of each edit: its layers' change lists
        /// ([`CommittedChange::layer_changes`]) and its
        /// [`provenance`](CommittedChange::provenance), with the mapping of
        /// the edit target it was authored through. The stage builds it
        /// while any sink is installed. A sink asking for this alone leaves
        /// the composed report unbuilt.
        const TRANSACTIONS = 1 << 0;
        /// The composed reports ([`ObjectsChanged`]) of every cause, an
        /// edit's and those of loads, mutes and reads alike, delivered only
        /// to the sinks asking for them. While no sink asks, the stage
        /// builds and queues none, and keeps nothing of what reads found.
        const OBJECTS = 1 << 1;
        /// Every prototype a resync creates named in the composed report,
        /// which this includes, and not only the ones the stage's operations
        /// reach. A prototype that existed before, and that an instance in
        /// the subtree joins, is not named again. A resynced `/` stands for
        /// every prototype: a report naming it names no prototype root
        /// beside it, but for a load or unload, and the sink reads the
        /// stage's prototypes again.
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
/// stage namespace. What the edit changed is in stage namespace whatever the
/// provenance ([`ObjectsChanged`]).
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

/// A committed transaction handed to [`StageSink::after_commit`]: the
/// record of each layer it edited, where it came from and who made it.
///
/// A flat, borrowed view valid only for the callback. Clone what must outlive it
/// ([`sdf::ChangeList`] is [`Clone`]). What the transaction changed in the
/// composed scene follows in [`StageSink::objects_changed`]
/// ([`Cause::Commit`]).
pub struct CommittedChange<'a> {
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

impl CommittedChange<'_> {
    /// Whether this stage made the edit, through its authoring methods or
    /// [`Stage::edit_layer`](super::Stage::edit_layer). An edit made through a
    /// [`sdf::LayerHandle`], or by another stage holding the layer, is not.
    pub fn is_own(&self) -> bool {
        self.own
    }
}

/// A change of the composed scene handed to [`StageSink::objects_changed`]
/// (C++ `UsdNotice::ObjectsChanged`): what changed, as rows of stage paths,
/// and why ([`cause`](Self::cause)).
///
/// A borrowed view valid only for the callback.
///
/// Every path is a composed stage path. For a [`Cause::Commit`], each is a
/// prim or property the edit reaches through the stage's composition
/// dependencies, or the edited path itself where the stage's root layer
/// stack holds the edited layer and the path names no variant selection
/// (C++ `UsdStage::_ProcessPendingChanges`), whatever the transaction's
/// [`Provenance`]. A path an edit authors in a referenced layer is not one
/// unless something on the stage composes it, and then it is named where
/// that composes.
///
/// A stage path beneath an instance whose prototype the stage holds is named
/// in that prototype's `/__Prototype_N` namespace, where the prim it stands
/// for composes (C++ `UsdStage` remaps its changes to prototypes the same
/// way). An instance's own info and properties are named at the instance,
/// and at its prototype root only where the change recomposes the root, or
/// where the prototype's canonical instance lies in another prototype.
pub struct ObjectsChanged<'a> {
    /// What changed the composed scene.
    pub cause: &'a Cause,
    /// The changed objects, one row per stage path: how the change covers
    /// the object there and which of the edit's entries reached it.
    pub objects: ObjectChanges<'a>,
    /// The paths a consumer must re-resolve outright (C++ `ResyncedPaths`):
    /// the [`objects`](Self::objects) whose coverage
    /// [is a resync](ObjectCoverage::is_resync), sorted. A
    /// [`LoadRule`](ObjectCoverage::LoadRule) row is in neither this nor
    /// [`changed_info_only`](Self::changed_info_only), as C++ names such a
    /// prim in neither.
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
    /// re-resolved rather than re-read. A property renamed in place is in
    /// neither this nor [`changed_info_only`](Self::changed_info_only) at its
    /// old name, as C++ names it in neither: its row there carries
    /// [`renamed`](PathChange::renamed) alone.
    ///
    /// A commit names the prims the transaction's own layer loads dropped
    /// too, and the `/__Prototype_N` roots its settling composed that no
    /// resynced `/` stands for, as C++ names each prototype
    /// `Usd_InstanceCache` adds or gives a new source;
    /// when several transactions settle together, as edits that queue while
    /// the stage cannot reconcile do, those roots reach a
    /// [`Cause::Settlement`] notice instead. Settling composes the whole of
    /// each resynced subtree only while a sink asks for it
    /// ([`Interests::PROTOTYPES`]), and otherwise recomposes what reads had
    /// composed there.
    ///
    /// A resynced `/` stands for every path, a `/__Prototype_N` root's and
    /// those beneath it included, as C++ `ObjectsChanged::ResyncedObject`
    /// finds it by path prefix. Only the [`Cause::LoadRules`] report of a load
    /// or unload names prototype roots beside a resynced `/`, as C++
    /// `UsdStage::LoadAndUnload` names each prototype it recomposed. A
    /// resynced `/` also stands for the prototype roots that settling or a
    /// read registers before its delivery, which finds them composed.
    ///
    /// No other path lies beneath a subtree resync: a resynced `/foo`
    /// appears without `/foo/bar`.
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
    /// implies re-reading everything beneath it. A path beneath an instance
    /// is named in its prototype's namespace, as C++ remaps it. The root of
    /// a prototype whose instances lie in the stage namespace is named at
    /// those instances, which are named in their own right; the root of a
    /// prototype nested in another is named as `/__Prototype_N`.
    pub asset_paths_resynced: &'a [sdf::Path],
    /// The `/__Prototype_N` roots a read composed and made public for the
    /// first time, sorted. A read made them, and a consumer that holds one
    /// already need not re-read it. The stage finds a prototype as a read
    /// reaches its first instance, where C++ `UsdStage` composes every
    /// prototype as it populates. Only a [`Cause::Found`] or
    /// [`Cause::Settlement`] notice names any, and none is among the
    /// [`objects`](Self::objects). A prototype an edit created, or gave a new
    /// source, is a [`resynced`](Self::resynced) row, or one a resynced `/`
    /// stands for.
    pub discovered: &'a [sdf::Path],
    /// The properties a [`NamespaceEditor`](super::NamespaceEditor) of this
    /// stage renamed in place, each by its stage path before the edit and its
    /// new name, sorted (C++ `ObjectsChanged::GetRenamedProperties`). The
    /// property the edit names is named, and so is the property of each prim
    /// on the stage reading it that the stage had composed, a prim in a
    /// prototype beneath the prototype's canonical instance. A batch names a
    /// property by the name it ends with, and none it ends where it started,
    /// removes, or moves to another prim.
    ///
    /// C++ also moves a reading prim's own opinion of the property to the new
    /// name. The editor leaves it, so such a prim's property, named here,
    /// still composes at its old name too.
    ///
    /// An edit through a layer or another stage renames none, though its rows
    /// name the rename ([`renamed`](PathChange::renamed)).
    pub renamed_properties: &'a [(sdf::Path, tf::Token)],
}

impl<'a> ObjectsChanged<'a> {
    /// The fields the change's entries authored at the stage path `path` (C++
    /// `GetChangedFields`): those of every entry reaching
    /// [`objects`](Self::objects)' row at `path`
    /// ([`PathChange::changed_fields`]), sorted and each once. None for a
    /// path no row names, a strict descendant of a subtree resync among
    /// them, or one a structural outcome alone put there.
    ///
    /// To tell a field that appeared or disappeared from one re-authored in
    /// place, read [`sdf::ChangeEntry::presence_changed`] off the entry
    /// [`ObjectChanges::resolve_entry`] names.
    pub fn changed_fields(&self, path: &sdf::Path) -> impl Iterator<Item = &'a tf::Token> + use<'a> {
        self.objects.get(path).into_iter().flat_map(|row| row.changed_fields())
    }
}

/// What changed the composed scene an [`ObjectsChanged`] reports.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cause {
    /// What the transaction with this id changed, delivered right after its
    /// [`StageSink::after_commit`]: what its entries reach, with the prims
    /// its own layer loads dropped and the prototypes its settling composed.
    /// Its rows' entries index that transaction's
    /// [`layer_changes`](CommittedChange::layer_changes).
    Commit(u64),
    /// What settling the transactions with these ids composed, together and
    /// against the layers as the last of them left them: the prims the
    /// loads it ran dropped and the prototypes it created, with what
    /// operations found since the last delivery ([`Found`](Self::Found)),
    /// its discoveries included. Empty for work several operations left
    /// together, or that outlived the operation that queued it.
    Settlement(Vec<u64>),
    /// [`Stage::load`], [`Stage::unload`], [`Stage::load_and_unload`] or
    /// [`Stage::set_load_rules`] changed the load rules (C++ `UsdStage::Load`
    /// and its siblings). Its [`SubtreeResync`](ObjectCoverage::SubtreeResync)
    /// rows are the paths whose own payload inclusion changed, with an
    /// ancestor whose own payload it includes or leaves out, the prototype
    /// roots retired with them and their instances, and what settling the
    /// change dropped; its [`LoadRule`](ObjectCoverage::LoadRule) rows are
    /// the ancestors the rules now include or exclude with no payload of
    /// their own to read them. Loading `/world/element_0` on a stage that
    /// loads nothing resyncs the subtree at `/world/element_0` and, when
    /// `/world` has no payload of its own, names `/world` alone as a
    /// [`LoadRule`](ObjectCoverage::LoadRule) row, leaving
    /// `/world/element_1` out.
    LoadRules,
    /// The stage tried its failed loads again: at [`Stage::retry_loads`], or
    /// once a reload reached its layers (C++ `UsdNotice::ObjectsChanged`
    /// fired by `Reload` for an asset that may now load). Its
    /// [`SubtreeResync`](ObjectCoverage::SubtreeResync) rows are the prims
    /// that recompose with a reference, payload or sublayer that failed to
    /// load, and what settling them dropped.
    LoadsRetried,
    /// The layer `layer` was muted or unmuted, which
    /// [`StageSink::layer_muting_changed`] told first. Its
    /// [`SubtreeResync`](ObjectCoverage::SubtreeResync) rows are the cached
    /// indices the toggle dropped, the prototype roots retired with them and
    /// their instances, and what settling them dropped.
    Mute {
        /// The canonical identifier of the layer toggled.
        layer: String,
        /// Whether it was muted.
        muted: bool,
    },
    /// What operations outside a drain found: the prims the layer loads a
    /// read ran dropped, the anchors whose value clips now read a layer they
    /// found missing before, and the prototypes the work a read left
    /// composed, all changes, and the prototypes reads composed themselves,
    /// discoveries ([`ObjectsChanged::discovered`]). Delivered by
    /// [`Stage::flush`], ahead of the edits pending, and ahead of a
    /// mutation's own notice; a drain of edits reports it with its
    /// [`Settlement`](Self::Settlement), behind them.
    Found,
    /// [`Stage::set_interpolation`] changed the interpolation mode, which
    /// resyncs the absolute root alone, as C++
    /// `UsdStage::SetInterpolationType` does. The resynced `/` stands for
    /// every prototype too ([`resynced`](ObjectsChanged::resynced)).
    Interpolation,
}

/// How an [`ObjectsChanged`] covers the composed object at one stage path,
/// weakest first. The order picks the strongest row at one path;
/// [`is_resync`](Self::is_resync) tells which coverages are resyncs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObjectCoverage {
    /// The object changed in field or target info only (C++
    /// `ChangedInfoOnlyPaths`).
    Info,
    /// The property's spec appeared or vanished, so a handle to it must be
    /// re-resolved; its prim composes as it did.
    PropertyResync,
    /// A load rules change ([`Cause::LoadRules`]) flipped whether the rules
    /// include the prim, which has no payload of its own to read them. It
    /// composes as it did and is [loaded](super::Prim::is_loaded) as before.
    /// What changed beneath it has rows of its own. C++ `UsdStage` names no
    /// such prim.
    LoadRule,
    /// The prim alone recomposed: a spec of it appeared or vanished, or its
    /// index was rebuilt, and nothing beneath it is implied.
    ExactPrimRefresh,
    /// The prim and everything beneath it must be re-read; no other row lies
    /// beneath it in its namespace.
    SubtreeResync,
}

impl ObjectCoverage {
    /// Whether the coverage is a resync (C++ `ResyncedPaths`):
    /// [`PropertyResync`](Self::PropertyResync),
    /// [`ExactPrimRefresh`](Self::ExactPrimRefresh) or
    /// [`SubtreeResync`](Self::SubtreeResync). [`LoadRule`](Self::LoadRule)
    /// sorts among them and is not one.
    pub fn is_resync(self) -> bool {
        matches!(
            self,
            Self::PropertyResync | Self::ExactPrimRefresh | Self::SubtreeResync
        )
    }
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

/// The composed report of an [`ObjectsChanged`]: one row per stage path,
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
    /// that only [resolves assets anew](Self::asset_subtree) or names a
    /// [rename](Self::renamed).
    pub fn coverage(&self) -> Option<ObjectCoverage> {
        self.row.object
    }

    /// Whether `asset` values in the subtree at the path may resolve
    /// elsewhere though no authored value changed
    /// ([`ObjectsChanged::asset_paths_resynced`]). Independent of
    /// [`coverage`](Self::coverage): an info change and an asset subtree can
    /// share a path.
    pub fn asset_subtree(&self) -> bool {
        self.row.asset_subtree
    }

    /// Whether the path is an end of a property renamed in place that the
    /// [`coverage`](Self::coverage) does not resync: info at the new name,
    /// and none at the old, or info where the edit created the property it
    /// renamed, as C++ `SdfChangeList::DidChangePropertyName` carries the old
    /// name's entry to the new one. A consumer that holds a property
    /// by its path re-resolves it at each such path, as it does a property
    /// resync. C++ `UsdStage` names no such path.
    pub fn renamed(&self) -> bool {
        self.row.renamed
    }

    /// The entries of the edit that reached the path, sorted and each once.
    /// Empty for a path a structural outcome put here with no entry of its
    /// own: a layer-stack or `defaultPrim` change, a load, a prototype root.
    pub fn contributors(&self) -> &'a [EntryId] {
        self.row.contributors.as_slice()
    }

    /// The fields the [`contributors`](Self::contributors) report as changed
    /// ([`sdf::ChangeEntry::reported_fields`]), sorted and each once (C++
    /// `GetChangedFields`), gathered as they are read. A prim whose composed
    /// variant options may have changed reports `variantChildren` too.
    pub fn changed_fields(&self) -> impl Iterator<Item = &'a tf::Token> + use<'a> {
        let layer_changes = self.layer_changes;
        let entry = move |id: &EntryId| resolve(layer_changes, *id).map(|(_, _, entry)| entry);
        let variant_children = self.row.variant_children.then_some(&VARIANT_CHILDREN);
        // One entry's fields are sorted and distinct already; several, or
        // one beside `variantChildren`, are gathered to sort them together.
        let (one, many) = match (self.contributors(), variant_children) {
            ([id], None) => (entry(id), Vec::new()),
            (ids, variant_children) => {
                let mut all: Vec<&tf::Token> = ids
                    .iter()
                    .filter_map(entry)
                    .flat_map(sdf::ChangeEntry::reported_fields)
                    .chain(variant_children)
                    .collect();
                all.sort();
                all.dedup();
                (None, all)
            }
        };
        one.into_iter().flat_map(sdf::ChangeEntry::reported_fields).chain(many)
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
    /// The staged changes keyed by path — the new values, as
    /// [`Patch`](sdf::Patch)es over [`base`](Self::base).
    pub overlay: &'a sdf::PathMap<sdf::Patch>,
    /// The layer as the edit leaves it: the [`overlay`](Self::overlay) read
    /// over the [`base`](Self::base).
    pub staged: &'a dyn sdf::AbstractData,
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
    /// The specs and fields the edit touches on the layer.
    pub(crate) footprint: &'a Rc<sdf::Footprint>,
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

/// A bare closure is a [`StageSink`] that only observes committed
/// transactions — the ergonomic "just watch edits" case, installed straight
/// through [`Stage::add_sink`](super::Stage::add_sink) with no wrapper type,
/// asking for [`Interests::TRANSACTIONS`] alone. `Fn` (not `FnMut`) because
/// a sink is invoked through a shared `&self`; capture interior-mutable
/// state (a `Cell`/`RefCell`) to accumulate. [`ObjectsSink`] wraps one
/// observing composed changes.
impl<F: Fn(&Stage, &CommittedChange<'_>)> StageSink for F {
    fn interests(&self) -> Interests {
        Interests::TRANSACTIONS
    }

    fn after_commit(&self, stage: &Stage, change: &CommittedChange<'_>) {
        self(stage, change);
    }
}

/// A closure that observes only composed changes, as a [`StageSink`]: its
/// [`objects_changed`](StageSink::objects_changed), whatever the
/// [`Cause`].
pub struct ObjectsSink<F>(pub F);

impl<F: Fn(&Stage, &ObjectsChanged<'_>)> StageSink for ObjectsSink<F> {
    fn objects_changed(&self, stage: &Stage, change: &ObjectsChanged<'_>) {
        (self.0)(stage, change);
    }
}

/// The properties a namespace edit renamed in place, each by its old stage
/// path and its new name, shared by the layers of its transaction
/// ([`ObjectsChanged::renamed_properties`]).
pub(super) type Renamed = Rc<[(sdf::Path, tf::Token)]>;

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
    /// Borrows the record as a [`CommittedChange`].
    pub(super) fn committed_change(&self) -> CommittedChange<'_> {
        CommittedChange {
            layer: self.layer_changes.first().map_or(&NO_LAYER, |(layer, _)| layer),
            layer_changes: &self.layer_changes,
            provenance: &self.provenance,
            generation: self.generation,
            own: self.own,
            replay: self.replay,
        }
    }
}

/// The composed report behind an [`ObjectsChanged`]: its rows, and the path
/// sets derived from them, in stage namespace.
///
/// An `ObjectsChanged` is a borrowed view valid only for the
/// `objects_changed` call, so the rows it points at must outlive it. For a
/// commit, the stage takes the path-sets the classified [`pcp::Changes`]
/// collected before applying them, [builds](Self::finish) a `Payload` from
/// them and what applying found, then lends it out through
/// [`objects_changed`](Self::objects_changed), building one only while a
/// sink asks for [`Interests::OBJECTS`]; any other cause's is
/// [`structural`](Self::structural).
#[derive(Default)]
pub(super) struct Payload {
    /// One row per reported stage path, sorted by path and reduced
    /// ([`reduce`](Self::reduce)).
    rows: Vec<Row>,
    /// [`ObjectsChanged::discovered`], sorted, none of them a row.
    discovered: Vec<sdf::Path>,
    /// [`ObjectsChanged::renamed_properties`], sorted.
    renamed_properties: Option<Renamed>,
    /// Whether a resynced `/` leaves the `/__Prototype_N` roots beside it
    /// ([`Covering::prototypes_apart`]).
    prototypes_apart: bool,
    /// The prims in a prototype's namespace a resynced `/` alone stands for in
    /// the rows of a [finished](Self::finish) report, which the stage still
    /// [walks](Self::walk): those standing for their subtree, then those
    /// recomposed alone, each reduced in its own namespace. A walk of `/`
    /// stops at the instances. `None` when there are none, once walked, and
    /// for a report the stage does not walk.
    prototype_walks: Option<Box<(Vec<sdf::Path>, Vec<sdf::Path>)>>,
    /// The path sets derived from the rows, built at the first read after
    /// the rows last changed ([`derived`](Self::derived)).
    derived: OnceCell<Derived>,
}

/// The path sets of an [`ObjectsChanged`] derived from a [`Payload`]'s rows.
#[derive(Debug, Default)]
struct Derived {
    /// [`ObjectsChanged::resynced`].
    resynced: Vec<sdf::Path>,
    /// [`ObjectsChanged::changed_info_only`].
    changed_info_only: Vec<sdf::Path>,
    /// [`ObjectsChanged::asset_paths_resynced`].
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
    /// Whether the prim's composed variant options may have changed, which
    /// [`PathChange::changed_fields`] reports as `variantChildren`
    /// ([`pcp::change::Source::VariantChildren`]).
    variant_children: bool,
    /// Whether a property renamed in place left the path or arrived at it
    /// ([`PathChange::renamed`]).
    renamed: bool,
}

impl Row {
    /// A row at `path` that a structural outcome put there, no entry
    /// reaching it, covered as `coverage` says.
    fn structural(path: sdf::Path, coverage: ObjectCoverage) -> Self {
        Self {
            object: Some(coverage),
            ..Self::bare(path)
        }
    }

    /// A row at `path` with no coverage and nothing on it, for a bit to
    /// set.
    fn bare(path: sdf::Path) -> Self {
        Self {
            path,
            object: None,
            asset_subtree: false,
            contributors: Contributors::None,
            variant_children: false,
            renamed: false,
        }
    }

    /// Drops the fields the row names: its contributors and its
    /// `variantChildren`.
    fn drop_fields(&mut self) {
        self.contributors = Contributors::None;
        self.variant_children = false;
    }

    /// Whether the change resyncs the object at the row
    /// ([`ObjectCoverage::is_resync`]).
    fn resyncs(&self) -> bool {
        self.object.is_some_and(ObjectCoverage::is_resync)
    }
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

    /// Appends `other`'s entries, which stay unsorted and may repeat until
    /// [`settle`](Self::settle).
    fn extend(&mut self, other: Contributors) {
        if matches!(other, Contributors::None) {
            return;
        }
        *self = match mem::take(self) {
            Contributors::None => other,
            Contributors::One(id) => {
                let mut ids = Vec::with_capacity(1 + other.as_slice().len());
                ids.push(id);
                ids.extend_from_slice(other.as_slice());
                Contributors::Many(ids)
            }
            Contributors::Many(mut ids) => {
                ids.extend_from_slice(other.as_slice());
                Contributors::Many(ids)
            }
        };
    }

    /// Sorts the entries and keeps each once.
    fn settle(&mut self) {
        if let Contributors::Many(ids) = self {
            ids.sort_unstable();
            ids.dedup();
            if let [id] = ids[..] {
                *self = Contributors::One(id);
            }
        }
    }
}

/// The field a prim whose composed variant options may have changed
/// reports ([`Row::variant_children`]).
static VARIANT_CHILDREN: tf::Token = tf::Token::new(sdf::ChildrenKey::VariantChildren.as_str());

/// The layer a change that edited none names.
static NO_LAYER: sdf::LayerKey = sdf::LayerKey {
    identifier: String::new(),
    location: String::new(),
};

/// The subtrees a set of composed stage resyncs stands for, answering
/// whether a path lies in one, by path prefix as C++
/// `UsdStage::_ProcessPendingChanges` prunes `recomposeChanges`: the
/// pseudo-root stands for every path, the `/__Prototype_N` namespaces
/// included, but for their roots when they are
/// [apart](Self::prototypes_apart).
#[derive(Debug, Default, Clone)]
pub(super) struct Covering {
    /// Whether the pseudo-root is among the subtrees.
    root: bool,
    /// Whether each `/__Prototype_N` root stands beside the pseudo-root, the
    /// paths beneath it not, as C++ `UsdStage::LoadAndUnload` sends each
    /// prototype `UsdStage::_RecomposePrims` names beside the pseudo-root,
    /// once it pruned what the pseudo-root holds.
    prototypes_apart: bool,
    /// The subtrees below the pseudo-root, prototype namespaces included.
    below: sdf::Covering,
    /// The paths named at a coverage that stands for no subtree
    /// ([`name`](Self::name)).
    named: sdf::PathSet,
}

impl Covering {
    /// Adds `path`, which stands for its subtree.
    pub(super) fn insert(&mut self, path: sdf::Path) {
        match path.is_abs_root() {
            true => self.root = true,
            false => self.below.insert(path),
        }
    }

    /// Whether the pseudo-root, when among the subtrees, holds `path`.
    fn under_root(&self, path: &sdf::Path) -> bool {
        self.root && !(self.prototypes_apart && is_prototype_root(path))
    }

    /// Whether `path` lies at or beneath one of the subtrees.
    pub(super) fn covers(&self, path: &sdf::Path) -> bool {
        self.under_root(path) || self.below.covers(path)
    }

    /// Adds `path`, named at a coverage that stands for itself alone.
    pub(super) fn name(&mut self, path: sdf::Path) {
        self.named.insert(path);
    }

    /// Whether `path` was [named](Self::name), or lies at or beneath one of
    /// the subtrees.
    pub(super) fn names(&self, path: &sdf::Path) -> bool {
        self.covers(path) || self.named.contains(path)
    }

    /// Whether `path` lies strictly beneath one of the subtrees.
    fn covers_below(&self, path: &sdf::Path) -> bool {
        (self.under_root(path) && !path.is_abs_root()) || self.below.covers_below(path)
    }
}

impl Payload {
    /// Builds the report of a commit from `reported`, the projections and
    /// spec sites its classified [`pcp::Changes`] collected, and `outcome`,
    /// what applying them found. The outcome is known only once the plan is
    /// applied: a vars edit whose rebuild changed no composed set publishes
    /// nothing at all (see [`pcp::Changes::apply`]).
    ///
    /// Each entry's projection is a row carrying the entry, a subtree resync
    /// where the entry is significant. The paths the significant tier
    /// restructures and the outcome's resyncs are subtree rows with no entry
    /// of their own (C++ `UsdStage` adding PCP's structural resyncs beside
    /// each entry's `_AddAffectedStagePaths`). A spec site the rescan
    /// refreshed in place, at its own path or at the prototype prim that
    /// answers for it, changed info; any other gained or lost its spec.
    /// `found` is what resolving the sublayers the recompose demanded
    /// discovered: it joins the subtree resyncs.
    ///
    /// `remap` names each stage path as the notice reports it, or drops it
    /// ([`pcp::IndexCache::notice_path`]): a path beneath an instance in its
    /// prototype's namespace, with the entries that reached it.
    ///
    /// `at_instances` names the prototype roots whose changes the instances
    /// sharing them report ([`pcp::IndexCache::names_at_instances`]). Such a
    /// root holds no asset value of its own, so no asset row names it, and no
    /// entry reaches it: C++ remaps only the paths strictly beneath an
    /// instance. Its info and property rows are left to the instances as
    /// [`Self::leave_to_instances`] decides.
    ///
    /// `walks` is whether the stage [walks](Self::walk) the report.
    pub(super) fn finish(
        reported: pcp::ReportedPaths,
        outcome: pcp::ApplyOutcome,
        found: Vec<sdf::Path>,
        walks: bool,
        remap: impl Fn(&sdf::Path) -> Option<sdf::Path>,
        at_instances: impl Fn(&sdf::Path) -> bool,
    ) -> Self {
        let pcp::ApplyOutcome {
            resynced,
            resynced_prims,
            refreshed_prims,
            asset_paths_resynced,
            ..
        } = outcome;
        let refreshed: HashSet<&sdf::Path> = refreshed_prims.iter().collect();
        let spec_sites = reported.spec_sites.into_iter().filter_map(|site| {
            // A site beneath an instance is decided by its index, cached at
            // the stage path or at the prototype prim that answers for it.
            let remapped = remap(&site);
            let info = refreshed.contains(&site) || remapped.as_ref().is_some_and(|prim| refreshed.contains(prim));
            let coverage = match info {
                true => ObjectCoverage::Info,
                false => ObjectCoverage::ExactPrimRefresh,
            };
            Some(Row::structural(remapped?, coverage))
        });
        let projections = reported.projections.into_iter().filter_map(|projection| {
            let coverage = match projection.report {
                pcp::Report::Info | pcp::Report::RenamedInfo => ObjectCoverage::Info,
                pcp::Report::Property => ObjectCoverage::PropertyResync,
                pcp::Report::Subtree => ObjectCoverage::SubtreeResync,
                // The name a rename left reports nothing; the row names the
                // property's path alone.
                pcp::Report::Renamed => {
                    return Some(Row {
                        renamed: true,
                        ..Row::bare(remap(&projection.path)?)
                    });
                }
            };
            let row = Row {
                renamed: projection.report == pcp::Report::RenamedInfo,
                ..Row::structural(remap(&projection.path)?, coverage)
            };
            Some(match projection.source {
                pcp::change::Source::Entry(record, entry) => Row {
                    contributors: Contributors::One(EntryId { record, entry }),
                    ..row
                },
                pcp::change::Source::VariantChildren => Row {
                    variant_children: true,
                    ..row
                },
            })
        });
        let with = |coverage| {
            let remap = &remap;
            move |path: sdf::Path| Some(Row::structural(remap(&path)?, coverage))
        };
        // Dropped before the rows reduce, where a root's asset row would
        // stand for those beneath it.
        let assets = asset_paths_resynced.into_iter().filter_map(|path| {
            Some(Row {
                asset_subtree: true,
                ..Row::bare(remap(&path).filter(|path| !at_instances(path))?)
            })
        });
        let mut payload = Self {
            rows: projections
                .chain(spec_sites)
                .chain(
                    resynced
                        .into_iter()
                        .chain(reported.restructured)
                        .chain(found)
                        .filter_map(with(ObjectCoverage::SubtreeResync)),
                )
                .chain(
                    resynced_prims
                        .into_iter()
                        .filter_map(with(ObjectCoverage::ExactPrimRefresh)),
                )
                .chain(refreshed_prims.iter().cloned().filter_map(with(ObjectCoverage::Info)))
                .chain(assets)
                .collect(),
            ..Self::default()
        };
        payload.reduce(walks);
        payload.leave_to_instances(at_instances);
        payload
    }

    /// A report of structural outcomes alone, no entry reaching any of
    /// them: each of `subtrees` with everything beneath it.
    pub(super) fn structural(subtrees: Vec<sdf::Path>) -> Self {
        Self::load_rules(subtrees, Vec::new(), false)
    }

    /// The report of a load rules change ([`Cause::LoadRules`]): each of
    /// `subtrees` with everything beneath it, and each of `ruled`, whose
    /// load rule alone changed ([`LoadRule`](ObjectCoverage::LoadRule)). A
    /// resynced `/` leaves the `/__Prototype_N` roots beside it when
    /// `prototypes_apart` ([`Covering::prototypes_apart`]).
    pub(super) fn load_rules(subtrees: Vec<sdf::Path>, ruled: Vec<sdf::Path>, prototypes_apart: bool) -> Self {
        let with = |coverage| move |path| Row::structural(path, coverage);
        let mut payload = Self {
            rows: subtrees
                .into_iter()
                .map(with(ObjectCoverage::SubtreeResync))
                .chain(ruled.into_iter().map(with(ObjectCoverage::LoadRule)))
                .collect(),
            prototypes_apart,
            ..Self::default()
        };
        payload.reduce(false);
        payload
    }

    /// Labels `roots`, the prototype roots reads composed for the first time,
    /// discoveries ([`ObjectsChanged::discovered`]), but for one the report
    /// names a change of already.
    pub(super) fn discover(&mut self, roots: Vec<sdf::Path>) {
        self.discovered.extend(roots);
        self.reduce(false);
    }

    /// Names the properties a namespace edit renamed in place, each by its
    /// old stage path and its new name.
    pub(super) fn rename_properties(&mut self, renamed: Renamed) {
        self.renamed_properties = Some(renamed);
    }

    /// Whether the report names no stage path.
    pub(super) fn is_empty(&self) -> bool {
        self.rows.is_empty() && self.discovered.is_empty()
    }

    /// Borrows the report for [`StageSink::objects_changed`], for `cause`,
    /// its rows' entries indexing `layer_changes`.
    pub(super) fn objects_changed<'a>(
        &'a self,
        cause: &'a Cause,
        layer_changes: &'a [(sdf::LayerKey, sdf::ChangeList)],
    ) -> ObjectsChanged<'a> {
        let derived = self.derived();
        ObjectsChanged {
            cause,
            objects: ObjectChanges {
                rows: &self.rows,
                layer_changes,
            },
            resynced: &derived.resynced,
            changed_info_only: &derived.changed_info_only,
            asset_paths_resynced: &derived.asset_paths_resynced,
            discovered: &self.discovered,
            renamed_properties: self.renamed_properties.as_deref().unwrap_or_default(),
        }
    }

    /// The path sets derived from the rows, built once per change to them.
    fn derived(&self) -> &Derived {
        self.derived.get_or_init(|| {
            let paths = |keep: fn(&Row) -> bool| -> Vec<sdf::Path> {
                self.rows
                    .iter()
                    .filter(|row| keep(row))
                    .map(|row| row.path.clone())
                    .collect()
            };
            Derived {
                resynced: paths(Row::resyncs),
                changed_info_only: paths(|row| row.object == Some(ObjectCoverage::Info)),
                asset_paths_resynced: paths(|row| row.asset_subtree),
            }
        })
    }

    /// Sorts the rows, merges those of one path, and drops what a coverage
    /// already reports (C++ `UsdStage::_ProcessPendingChanges` normalizing
    /// `recomposeChanges` against `otherInfoChanges` and
    /// `assetPathResyncChanges`).
    ///
    /// At one path the strongest coverage wins and the entries of every row
    /// there are kept. A subtree resync stands for every object beneath it
    /// ([`Covering`]), `/` for those in the prototypes but for their roots
    /// when they are [apart](Self::prototypes_apart), and for its own asset
    /// bit. With `walks`, the prims in a prototype's namespace `/` stands for
    /// are kept for the [walk](Self::walk). Asset bits
    /// reduce by plain prefix, after prototype paths are named (C++
    /// `_RemoveDescendentEntries` on `assetPathResyncChanges`,
    /// stage.cpp:4844): a subtree resync or an asset subtree stands for every
    /// asset bit beneath it, so `/` stands for those in the prototypes too.
    /// The derived path sets are built again at their next read.
    fn reduce(&mut self, walks: bool) {
        // The rows of one path merge to the same row in any order: the
        // strongest coverage, either asset bit, the contributors sorted.
        self.rows.sort_unstable_by(|a, b| a.path.cmp(&b.path));
        // Once `/` resyncs, C++ drops every info entry (stage.cpp:4831): a
        // row at `/` that does not resync itself names no entry, and an info
        // row elsewhere, in a prototype's namespace too, is no change.
        let root_rows = self.rows.partition_point(|row| row.path.is_abs_root());
        let (at_root, rest) = self.rows.split_at_mut(root_rows);
        if at_root
            .iter()
            .any(|row| row.object == Some(ObjectCoverage::SubtreeResync))
        {
            for row in at_root.iter_mut().filter(|row| !row.resyncs()) {
                row.drop_fields();
            }
            for row in rest.iter_mut().filter(|row| row.object == Some(ObjectCoverage::Info)) {
                row.object = None;
                row.drop_fields();
            }
        }
        self.rows.dedup_by(|row, last| {
            if row.path != last.path {
                return false;
            }
            last.object = last.object.max(row.object);
            last.asset_subtree |= row.asset_subtree;
            last.contributors.extend(mem::take(&mut row.contributors));
            last.variant_children |= row.variant_children;
            last.renamed |= row.renamed;
            true
        });
        // A path sorts before every path it prefixes, so each covering
        // ancestor is seen before its descendants.
        let mut subtrees = Covering {
            prototypes_apart: self.prototypes_apart,
            ..Covering::default()
        };
        let mut assets = sdf::Covering::default();
        let prototype_walks = &mut self.prototype_walks;
        self.rows.retain_mut(|row| {
            if subtrees.covers_below(&row.path) {
                // A resynced `/` alone stands for a prim in a prototype's
                // namespace, which the stage still walks. The walk of a
                // subtree, which sorts before its descendants, stands for
                // them.
                if walks
                    && subtrees.root
                    && let Some(coverage @ (ObjectCoverage::SubtreeResync | ObjectCoverage::ExactPrimRefresh)) =
                        row.object
                    && pcp::is_prototype_namespace(&row.path)
                    && row.path.is_prim()
                    && !subtrees.below.covers_below(&row.path)
                {
                    let (walk_subtrees, walk_prims) = &mut **prototype_walks.get_or_insert_default();
                    if !walk_subtrees.last().is_some_and(|walked| row.path.has_prefix(walked)) {
                        match coverage {
                            ObjectCoverage::SubtreeResync => walk_subtrees.push(row.path.clone()),
                            _ => walk_prims.push(row.path.clone()),
                        }
                    }
                }
                return false;
            }
            if row.object == Some(ObjectCoverage::SubtreeResync) {
                subtrees.insert(row.path.clone());
                assets.insert(row.path.clone());
                row.asset_subtree = false;
            }
            if row.asset_subtree {
                match assets.covers_below(&row.path) {
                    true => row.asset_subtree = false,
                    false => assets.insert(row.path.clone()),
                }
            }
            // The row's path is merged: its entries are all in.
            row.contributors.settle();
            // An end of a rename the coverage resyncs needs no flag of its
            // own.
            row.renamed &= !row.object.is_some_and(ObjectCoverage::is_resync);
            row.object.is_some() || row.asset_subtree || row.renamed
        });
        if self.rows.len() < self.rows.capacity() / 4 {
            self.rows.shrink_to_fit();
        }
        self.derived.take();
        // A root the report names a change of, or a resynced `/` stands for,
        // is no discovery.
        if subtrees.root && !subtrees.prototypes_apart {
            self.discovered.clear();
            return;
        }
        self.discovered.sort();
        self.discovered.dedup();
        let rows = &self.rows;
        self.discovered
            .retain(|root| rows.binary_search_by(|row| row.path.cmp(root)).is_err());
    }

    /// The paths the finished payload names a change of, at any coverage.
    pub(super) fn paths(&self) -> impl Iterator<Item = &sdf::Path> {
        self.rows.iter().map(|row| &row.path)
    }

    /// The `/__Prototype_N` roots the finished payload names a change of, at
    /// any coverage.
    pub(super) fn prototype_roots(&self) -> impl Iterator<Item = &sdf::Path> {
        self.paths().filter(|path| is_prototype_root(path))
    }

    /// The subtrees the finished payload resyncs, each standing for
    /// everything beneath it.
    pub(super) fn covering(&self) -> impl Iterator<Item = &sdf::Path> {
        self.rows
            .iter()
            .filter(|row| row.object == Some(ObjectCoverage::SubtreeResync))
            .map(|row| &row.path)
    }

    /// The prims the finished payload resyncs: those standing for their
    /// subtree, then those recomposed alone, the prims in a prototype's
    /// namespace a resynced `/` stood for in [`finish`](Self::finish)
    /// included. The first walk takes those: a second names the rows alone.
    pub(super) fn walk(&mut self) -> (Vec<sdf::Path>, Vec<sdf::Path>) {
        // Each subtree whole, and a prim recomposed alone: a spec of it
        // appeared or vanished, and nothing beneath it is implied.
        let prims = |coverage, walks: Vec<sdf::Path>| {
            self.rows
                .iter()
                .filter(move |row| row.object == Some(coverage) && (row.path.is_abs_root() || row.path.is_prim()))
                .map(|row| row.path.clone())
                .chain(walks)
                .collect()
        };
        let (subtrees, prims_alone) = self.prototype_walks.take().map(|walks| *walks).unwrap_or_default();
        (
            prims(ObjectCoverage::SubtreeResync, subtrees),
            prims(ObjectCoverage::ExactPrimRefresh, prims_alone),
        )
    }

    /// Adds `prototypes`, the `/__Prototype_N` roots the change composed, to
    /// the finished payload as subtree resyncs with no entry of their own,
    /// which stand for what the payload reports beneath them.
    pub(super) fn add_resynced(&mut self, prototypes: Vec<sdf::Path>) {
        let resync = |path| Row::structural(path, ObjectCoverage::SubtreeResync);
        self.rows.extend(prototypes.into_iter().map(resync));
        self.reduce(false);
    }

    /// Leaves a change of a prototype root's info or properties, at the rows
    /// `at_instances` names, to the instances that share the root, whose own
    /// rows name it ([`pcp::IndexCache::names_at_instances`]). The reduced
    /// coverage decides: a root the change recomposes keeps its row, and the
    /// entries that reached it are the instances', as C++ remaps only the
    /// paths strictly beneath an instance.
    fn leave_to_instances(&mut self, at_instances: impl Fn(&sdf::Path) -> bool) {
        let rows = self.rows.len();
        self.rows.retain_mut(|row| {
            if !at_instances(&row.path) {
                return true;
            }
            row.drop_fields();
            // The root holds no property of its own, the renamed ones
            // included.
            row.renamed = false;
            row.object
                .is_some_and(|coverage| coverage >= ObjectCoverage::ExactPrimRefresh)
        });
        if self.rows.len() != rows {
            self.derived.take();
        }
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

#[cfg(test)]
mod tests {
    use std::cell::RefCell;

    use super::*;

    fn p(s: &str) -> sdf::Path {
        sdf::Path::new(s).expect("valid path")
    }

    fn paths(paths: &[&str]) -> Vec<sdf::Path> {
        paths.iter().map(|s| p(s)).collect()
    }

    /// Builds a payload whose entries project as `projections` (path,
    /// report, entry ordinal in record 0), then folds `outcome` in with
    /// `subtrees` resynced beside its own, no entry reaching them.
    fn shaped(subtrees: &[&str], projections: &[(&str, pcp::Report, usize)], outcome: pcp::ApplyOutcome) -> Payload {
        shaped_at(subtrees, projections, outcome, |_| false)
    }

    /// [`shaped`], leaving the changes of the prototype roots `at_instances`
    /// names to their instances.
    fn shaped_at(
        subtrees: &[&str],
        projections: &[(&str, pcp::Report, usize)],
        mut outcome: pcp::ApplyOutcome,
        at_instances: impl Fn(&sdf::Path) -> bool,
    ) -> Payload {
        outcome.resynced.extend(paths(subtrees));
        let projections = projections
            .iter()
            .map(|&(path, report, entry)| projection(path, report, pcp::change::Source::Entry(0, entry)))
            .collect();
        finished(projections, outcome, at_instances)
    }

    /// A projection of `source` at `path`.
    fn projection(path: &str, report: pcp::Report, source: pcp::change::Source) -> pcp::change::Projection {
        pcp::change::Projection {
            path: p(path),
            report,
            source,
        }
    }

    /// The payload `projections` and `outcome` finish into, leaving the
    /// changes of the prototype roots `at_instances` names to their
    /// instances.
    fn finished(
        projections: Vec<pcp::change::Projection>,
        outcome: pcp::ApplyOutcome,
        at_instances: impl Fn(&sdf::Path) -> bool,
    ) -> Payload {
        let reported = pcp::ReportedPaths {
            projections,
            ..pcp::ReportedPaths::default()
        };
        Payload::finish(
            reported,
            outcome,
            Vec::new(),
            true,
            |path| Some(path.clone()),
            at_instances,
        )
    }

    /// The rows as `(path, coverage, asset bit)`.
    fn rows(payload: &Payload) -> Vec<(String, Option<ObjectCoverage>, bool)> {
        payload
            .rows
            .iter()
            .map(|row| (row.path.to_string(), row.object, row.asset_subtree))
            .collect()
    }

    /// A `variantChildren` projection is an info row with no entry, whose bit
    /// joins any other row at its path, a resync included, and goes with a
    /// row a subtree resync above it stands for, or that a resynced `/`
    /// drops.
    #[test]
    fn variant_row_fields() {
        use pcp::change::Source::{Entry, VariantChildren};
        let finish = |projections| finished(projections, pcp::ApplyOutcome::default(), |_| false);
        // The rows as `(path, coverage, contributor count, variantChildren)`.
        let bits = |payload: &Payload| -> Vec<(String, Option<ObjectCoverage>, usize, bool)> {
            payload
                .rows
                .iter()
                .map(|row| {
                    (
                        row.path.to_string(),
                        row.object,
                        row.contributors.as_slice().len(),
                        row.variant_children,
                    )
                })
                .collect()
        };
        let payload = finish(vec![
            projection("/A", pcp::Report::Info, VariantChildren),
            projection("/A", pcp::Report::Subtree, Entry(0, 0)),
            projection("/B", pcp::Report::Subtree, Entry(0, 1)),
            projection("/B/C", pcp::Report::Info, VariantChildren),
            projection("/D", pcp::Report::Info, VariantChildren),
        ]);
        assert_eq!(
            bits(&payload),
            [
                ("/A".to_owned(), Some(ObjectCoverage::SubtreeResync), 1, true),
                ("/B".to_owned(), Some(ObjectCoverage::SubtreeResync), 1, false),
                ("/D".to_owned(), Some(ObjectCoverage::Info), 0, true),
            ]
        );
        let payload = finish(vec![
            projection("/", pcp::Report::Subtree, Entry(0, 0)),
            projection("/A", pcp::Report::Info, VariantChildren),
        ]);
        assert_eq!(
            bits(&payload),
            [("/".to_owned(), Some(ObjectCoverage::SubtreeResync), 1, false)]
        );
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
        assert_eq!(payload.derived().resynced, paths(&["/A"]));
        assert_eq!(payload.derived().changed_info_only, paths(&["/B.y"]));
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
        assert_eq!(payload.derived().resynced, paths(&["/A", "/C", "/C/D.x"]));
    }

    /// The reduced coverage decides what a prototype root leaves to its
    /// instances: a root the change refreshes stays, its entry left to the
    /// instances, while an info projection at a root it does not, and a
    /// property of either, goes.
    #[test]
    fn root_left_to_instances() {
        let outcome = pcp::ApplyOutcome {
            resynced_prims: paths(&["/__Prototype_1"]),
            ..pcp::ApplyOutcome::default()
        };
        let info = pcp::Report::Info;
        let payload = shaped_at(
            &[],
            &[
                ("/__Prototype_1", info, 0),
                ("/__Prototype_1.x", info, 1),
                ("/__Prototype_2", info, 2),
                ("/__Prototype_2/C.y", info, 3),
            ],
            outcome,
            |path| path.prim_element_count() == 1,
        );
        assert_eq!(
            rows(&payload),
            [
                ("/__Prototype_1".into(), Some(ObjectCoverage::ExactPrimRefresh), false),
                ("/__Prototype_2/C.y".into(), Some(ObjectCoverage::Info), false),
            ]
        );
        assert!(payload.rows[0].contributors.as_slice().is_empty());
        assert_eq!(payload.derived().changed_info_only, paths(&["/__Prototype_2/C.y"]));
    }

    /// A prototype root its instances answer for is named by no asset row,
    /// and a path beneath it keeps its own, which the root's would have
    /// covered.
    #[test]
    fn root_assets_left_to_instances() {
        let outcome = pcp::ApplyOutcome {
            asset_paths_resynced: paths(&["/A", "/__Prototype_1", "/__Prototype_1/Inner"]),
            ..pcp::ApplyOutcome::default()
        };
        let payload = shaped_at(&[], &[], outcome, |path| path == &p("/__Prototype_1"));
        assert_eq!(
            rows(&payload),
            [("/A".into(), None, true), ("/__Prototype_1/Inner".into(), None, true),]
        );
    }

    /// A resynced `/` stands for the prototypes, their discoveries too, as a
    /// commit's or another structural report reduces its rows, while the
    /// report of a load or unload keeps `/__Prototype_N` beside it, the
    /// prototype's own subtree folding into its root as any other.
    #[test]
    fn prototype_root_under_root() {
        let resyncs = || paths(&["/__Prototype_1/A", "/A", "/", "/__Prototype_1"]);
        let mut structural = Payload::structural(resyncs());
        structural.discover(paths(&["/__Prototype_2"]));
        assert_eq!(structural.derived().resynced, paths(&["/"]));
        assert!(structural.discovered.is_empty());
        assert_eq!(
            Payload::load_rules(resyncs(), Vec::new(), false).derived().resynced,
            paths(&["/"])
        );
        let mut load = Payload::load_rules(resyncs(), Vec::new(), true);
        load.discover(paths(&["/__Prototype_2"]));
        assert_eq!(load.derived().resynced, paths(&["/", "/__Prototype_1"]));
        assert_eq!(load.discovered, paths(&["/__Prototype_2"]));
        // Beside `/`, a load names a prototype's root alone.
        let mut load = Payload::load_rules(paths(&["/", "/__Prototype_1/A", "/__Prototype_2"]), Vec::new(), true);
        assert_eq!(load.derived().resynced, paths(&["/", "/__Prototype_2"]));
        assert_eq!(load.walk().0, paths(&["/", "/__Prototype_2"]));

        // The prims `/` stands for in the prototypes are still walked, each
        // reduced in its own namespace, and only once.
        let outcome = pcp::ApplyOutcome {
            resynced: paths(&["/", "/__Prototype_1", "/__Prototype_1/A"]),
            resynced_prims: paths(&["/__Prototype_1/C", "/__Prototype_2/B"]),
            ..pcp::ApplyOutcome::default()
        };
        let mut payload = shaped(&[], &[], outcome);
        assert_eq!(payload.derived().resynced, paths(&["/"]));
        let walk = (paths(&["/", "/__Prototype_1"]), paths(&["/__Prototype_2/B"]));
        assert_eq!(payload.walk(), walk);
        payload.add_resynced(paths(&["/__Prototype_3"]));
        assert_eq!(payload.derived().resynced, paths(&["/"]));
        assert_eq!(payload.walk(), (paths(&["/"]), Vec::new()));
    }

    /// A discovery the report names a change of is a change: the label
    /// holds only the roots no row names, sorted and each once, and a
    /// report of discoveries alone is not empty.
    #[test]
    fn change_beats_discovery() {
        let roots = || paths(&["/__Prototype_2", "/__Prototype_1", "/__Prototype_2"]);
        let mut payload = Payload::structural(paths(&["/__Prototype_1"]));
        payload.discover(roots());
        assert_eq!(payload.derived().resynced, paths(&["/__Prototype_1"]));
        assert_eq!(payload.discovered, paths(&["/__Prototype_2"]));

        let mut payload = Payload::default();
        payload.discover(roots());
        assert!(!payload.is_empty());
    }

    /// A load rules report keeps a ruled prim alone and folds one a subtree
    /// covers into it. A ruled prim is in neither flat path set, as C++
    /// `UsdStage::LoadAndUnload` names only the paths it recomposes
    /// (stage.cpp:2671-2680). A resync at the same path wins over the rule.
    #[test]
    fn load_rules_ruled_prims() {
        let payload = Payload::load_rules(paths(&["/A", "/D"]), paths(&["/A/B", "/C", "/C", "/D"]), true);
        assert_eq!(
            rows(&payload),
            [
                ("/A".into(), Some(ObjectCoverage::SubtreeResync), false),
                ("/C".into(), Some(ObjectCoverage::LoadRule), false),
                ("/D".into(), Some(ObjectCoverage::SubtreeResync), false),
            ]
        );
        assert_eq!(payload.derived().resynced, paths(&["/A", "/D"]));
        assert!(payload.derived().changed_info_only.is_empty());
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
        assert_eq!(payload.derived().changed_info_only, paths(&["/__Prototype_1/Local"]));
        payload.add_resynced(paths(&["/__Prototype_1"]));
        assert_eq!(payload.derived().resynced, paths(&["/__Prototype_1"]));
        assert!(payload.derived().changed_info_only.is_empty());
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
        assert_eq!(payload.derived().asset_paths_resynced, paths(&["/B"]));

        let outcome = pcp::ApplyOutcome {
            resynced: paths(&["/"]),
            asset_paths_resynced: paths(&["/A", "/B"]),
            ..pcp::ApplyOutcome::default()
        };
        let payload = shaped(&[], &[], outcome);
        assert!(payload.derived().asset_paths_resynced.is_empty());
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
        assert_eq!(payload.derived().asset_paths_resynced, paths(&["/A"]));
    }

    /// The fields of every entry reaching a path are named, sorted and each
    /// once (C++ `ObjectsChanged::PathRange::const_iterator::GetChangedFields`
    /// sorting and uniquing the entries' `infoChanged`), and none for a
    /// path no row names.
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
        assert_eq!(record.committed_change().layer.identifier, "strong.usda");

        let mut payload = shaped(&[], &[("/A", pcp::Report::Info, 0)], pcp::ApplyOutcome::default());
        let contributors = &mut payload.rows[0].contributors;
        contributors.extend(Contributors::One(EntryId { record: 1, entry: 0 }));
        contributors.settle();
        let cause = Cause::Commit(record.generation);
        let change = payload.objects_changed(&cause, &record.layer_changes);
        assert_eq!(change.changed_fields(&p("/B")).count(), 0, "no row names /B");
        let fields: Vec<&str> = change.changed_fields(&p("/A")).map(tf::Token::as_str).collect();
        assert_eq!(fields, ["comment", "documentation", "kind"]);
        let row = change.objects.get(&p("/A")).expect("a row at /A");
        assert_eq!(row.contributors().len(), 2);
        let (layer, path, _) = change.objects.resolve_entry(row.contributors()[1]).expect("an entry");
        assert_eq!((layer.identifier.as_str(), path.as_str()), ("weak.usda", "/A"));
    }

    /// A variant created where a namespace move took one away is no
    /// replacement of it, so a write that recomposes its owner names no
    /// `variantChildren`, as C++ 26.08 reports it: `/C` renamed to `/T`,
    /// `/B` renamed to `/C`, then `/C{v=y}` added with a `kind`. C++ reports
    /// the renamed `/T` as info.
    #[test]
    fn variant_move_rows() {
        use crate::{usd, vt};
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        stage
            .root_layer()
            .edit(|e| {
                for (prim, variants) in [("/B", &["x"][..]), ("/C", &["x", "y"][..])] {
                    sdf::PrimSpec::new(e.data_mut(), prim, sdf::Specifier::Def, "")?;
                    for name in variants {
                        e.prim_mut(prim)?
                            .expect("the prim is authored")
                            .add_variant("v", name)?;
                    }
                }
                Ok(())
            })
            .unwrap();
        stage.traverse(usd::PrimPredicate::DEFAULT, |_| {}).unwrap();
        let heard = Rc::new(RefCell::new(Vec::new()));
        let sink = Rc::clone(&heard);
        let _subscription = stage.add_sink(ObjectsSink(move |_: &Stage, change: &ObjectsChanged<'_>| {
            for object in change.objects.iter() {
                let mark = match object.coverage() {
                    Some(coverage) if coverage.is_resync() => "R",
                    Some(_) => "I",
                    None => continue,
                };
                let fields: Vec<&str> = object.changed_fields().map(tf::Token::as_str).collect();
                sink.borrow_mut()
                    .push(format!("{mark}{}[{}]", object.path(), fields.join(",")));
            }
        }));
        stage
            .root_layer()
            .edit(|e| {
                sdf::move_spec(e.data_mut(), &p("/C"), &p("/T"))?;
                sdf::move_spec(e.data_mut(), &p("/B"), &p("/C"))?;
                e.prim_mut("/C")?.expect("the prim is authored").add_variant("v", "y")?;
                e.data_mut()
                    .set_field(&p("/C{v=y}"), "kind", vt::Value::Token("group".into()));
                Ok(())
            })
            .unwrap();
        let mut heard = heard.take();
        heard.sort();
        assert_eq!(heard.join(" "), "R/B[] R/C[] R/T[]");
    }

    /// A prim renamed in one edit reports as C++ 26.08 reports one renamed in
    /// an `SdfChangeBlock`: a prim the edit created leaves an empty info row
    /// at the name it was created at, and a spec the edit created beneath it
    /// keeps its row at the path it was created at. Each row reads as C++
    /// prints it, `R` for a resync and `I` for info, with its changed fields.
    #[test]
    fn prim_renames() {
        use crate::{usd, vt};

        #[derive(Debug)]
        enum Op {
            Move(&'static str, &'static str),
            Remove(&'static str),
            Define(&'static str),
            Typed(&'static str),
            Kind(&'static str),
            Attr(&'static str),
            Default(&'static str),
            Variant(&'static str, &'static str),
            Over(&'static str),
            Spec(&'static str, sdf::Specifier),
            Type(&'static str, &'static str),
        }
        use Op::*;

        let rows = |ops: &[Op]| -> String {
            let stage = Stage::builder().in_memory("root.usda").unwrap();
            stage
                .root_layer()
                .edit(|e| {
                    sdf::PrimSpec::new(e.data_mut(), "/N", sdf::Specifier::Def, "Xform")?;
                    e.data_mut()
                        .set_field(&p("/N"), "kind", vt::Value::Token("component".into()));
                    sdf::AttributeSpec::new(e.data_mut(), "/N.x", "double", sdf::Variability::Varying, true)?;
                    e.data_mut().set_field(&p("/N.x"), "default", vt::Value::Double(1.0));
                    sdf::PrimSpec::new(e.data_mut(), "/N/C", sdf::Specifier::Def, "Scope")?;
                    for prim in ["/X", "/Y"] {
                        sdf::PrimSpec::new(e.data_mut(), prim, sdf::Specifier::Def, "")?;
                    }
                    Ok(())
                })
                .unwrap();
            stage.traverse(usd::PrimPredicate::DEFAULT, |_| {}).unwrap();
            let heard = Rc::new(RefCell::new(Vec::new()));
            let sink = Rc::clone(&heard);
            let _subscription = stage.add_sink(ObjectsSink(move |_: &Stage, change: &ObjectsChanged<'_>| {
                for object in change.objects.iter() {
                    let mark = match object.coverage() {
                        Some(coverage) if coverage.is_resync() => "R",
                        Some(_) => "I",
                        None => continue,
                    };
                    let fields: Vec<&str> = object.changed_fields().map(tf::Token::as_str).collect();
                    sink.borrow_mut()
                        .push(format!("{mark}{}[{}]", object.path(), fields.join(",")));
                }
            }));
            stage
                .root_layer()
                .edit(|e| {
                    for op in ops {
                        match *op {
                            Move(src, dst) => {
                                sdf::move_spec(e.data_mut(), &p(src), &p(dst))?;
                            }
                            Remove(path) => {
                                e.remove_spec(&p(path))?;
                            }
                            Define(path) => {
                                sdf::PrimSpec::new(e.data_mut(), path, sdf::Specifier::Def, "")?;
                            }
                            Typed(path) => {
                                sdf::PrimSpec::new(e.data_mut(), path, sdf::Specifier::Def, "Xform")?;
                                e.data_mut()
                                    .set_field(&p(path), "kind", vt::Value::Token("group".into()));
                                for attr in ["x", "y"] {
                                    let attr = p(path).append_property(attr).unwrap();
                                    sdf::AttributeSpec::new(
                                        e.data_mut(),
                                        attr.clone(),
                                        "double",
                                        sdf::Variability::Varying,
                                        false,
                                    )?;
                                    e.data_mut().set_field(&attr, "default", vt::Value::Double(1.0));
                                }
                                let child = p(path).append_child("C").unwrap();
                                sdf::PrimSpec::new(e.data_mut(), child, sdf::Specifier::Def, "Scope")?;
                            }
                            Kind(path) => e
                                .data_mut()
                                .set_field(&p(path), "kind", vt::Value::Token("group".into())),
                            Attr(path) => {
                                sdf::AttributeSpec::new(
                                    e.data_mut(),
                                    path,
                                    "double",
                                    sdf::Variability::Varying,
                                    false,
                                )?;
                            }
                            Default(path) => e.data_mut().set_field(&p(path), "default", vt::Value::Double(8.0)),
                            Variant(prim, name) => {
                                e.prim_mut(prim)?
                                    .expect("the prim is authored")
                                    .add_variant("v", name)?;
                            }
                            Over(path) => {
                                sdf::PrimSpec::new(e.data_mut(), path, sdf::Specifier::Over, "")?;
                            }
                            Spec(path, specifier) => e
                                .prim_mut(path)?
                                .expect("the prim is authored")
                                .set_specifier(specifier),
                            Type(path, name) => e.prim_mut(path)?.expect("the prim is authored").set_type_name(name),
                        }
                    }
                    Ok(())
                })
                .unwrap();
            let mut heard = heard.take();
            heard.sort_by(|a, b| (a.starts_with('I'), a).cmp(&(b.starts_with('I'), b)));
            heard.join(" ")
        };
        let cases: &[(&[Op], &str)] = &[
            (&[Define("/V"), Move("/V", "/W")], "R/W[specifier] I/V[]"),
            (
                &[Define("/V"), Move("/V", "/W"), Move("/W", "/U")],
                "R/U[specifier] I/V[]",
            ),
            (&[Define("/V"), Move("/V", "/W"), Remove("/W")], "R/W[specifier] I/V[]"),
            (
                &[Kind("/N"), Define("/V"), Move("/V", "/W")],
                "R/N[kind] R/W[specifier] I/V[]",
            ),
            (&[Move("/N", "/T"), Move("/T", "/N")], "R/N[]"),
            (&[Move("/N.x", "/N.z"), Move("/N.z", "/N.x")], "I/N.x[]"),
            (
                &[Typed("/V"), Move("/V", "/W")],
                "R/V.x[default,typeName] R/V.y[default,typeName] R/V/C[specifier,typeName] \
                 R/W[kind,specifier,typeName] I/V[]",
            ),
            (
                &[Define("/V"), Define("/V/C"), Move("/V", "/W")],
                "R/V/C[specifier] R/W[specifier] I/V[]",
            ),
            (&[Define("/N/D"), Move("/N", "/T")], "R/N[] R/T[]"),
            (&[Define("/V"), Move("/V", "/W"), Move("/W", "/V")], "R/V[specifier]"),
            (&[Remove("/X"), Define("/X"), Move("/X", "/T")], "R/T[specifier] R/X[]"),
            (&[Define("/V"), Move("/V", "/X/V")], "R/V[specifier] R/X/V[]"),
            (
                &[Define("/V"), Define("/V/C"), Move("/V", "/W"), Remove("/W")],
                "R/V/C[specifier] R/W[specifier] I/V[]",
            ),
            (&[Kind("/N/C"), Move("/N", "/T")], "R/N[] R/T[]"),
            (
                &[Define("/V"), Define("/V/C"), Move("/V/C", "/V/D"), Move("/V", "/W")],
                "R/V/D[specifier] R/W[specifier] I/V/C[] I/V[]",
            ),
            (
                &[Define("/V"), Attr("/V.x"), Move("/V.x", "/V.y"), Move("/V", "/W")],
                "R/V.y[typeName] R/W[specifier] I/V.x[] I/V[]",
            ),
            (
                &[Move("/N", "/T"), Kind("/T/C"), Move("/T", "/U")],
                "R/N[] R/T/C[kind] R/U[]",
            ),
            (
                &[Move("/N", "/T"), Default("/T.x"), Move("/T", "/U")],
                "R/N[] R/U[] I/T.x[default]",
            ),
            (
                &[Move("/N", "/T"), Remove("/T/C"), Move("/T", "/U")],
                "R/N[] R/T/C[] R/U[]",
            ),
            (
                &[Move("/N", "/T"), Remove("/T.x"), Move("/T", "/U")],
                "R/N[] R/T.x[] R/U[]",
            ),
            (
                &[Move("/N", "/T"), Move("/T.x", "/T.z"), Move("/T", "/U")],
                "R/N[] R/U[] I/T.z[]",
            ),
            (
                &[Define("/V"), Move("/N/C", "/V/C"), Move("/V", "/W")],
                "R/N/C[] R/V/C[] R/W[specifier] I/V[]",
            ),
            (
                &[Define("/V"), Move("/N.x", "/V.x"), Move("/V", "/W")],
                "R/N.x[] R/V.x[] R/W[specifier] I/V[]",
            ),
            (
                &[
                    Define("/V"),
                    Define("/V/C"),
                    Move("/V", "/W"),
                    Move("/W", "/V"),
                    Move("/V", "/T"),
                ],
                "R/T[specifier] R/V/C[specifier]",
            ),
            (
                &[
                    Define("/V"),
                    Variant("/V", "a"),
                    Move("/V", "/W"),
                    Move("/W", "/V"),
                    Move("/V", "/T"),
                ],
                "R/T[specifier,variantSetChildren] I/V[variantChildren]",
            ),
            (
                &[
                    Define("/V"),
                    Define("/V/C"),
                    Remove("/V/C"),
                    Define("/V/D"),
                    Move("/V/D", "/V/C"),
                    Move("/V", "/W"),
                ],
                "R/V/C[specifier] R/W[specifier] I/V/D[] I/V[]",
            ),
            (
                &[
                    Define("/V"),
                    Define("/V/C"),
                    Remove("/V/C"),
                    Define("/V/C"),
                    Move("/V", "/W"),
                ],
                "R/V/C[specifier] R/W[specifier] I/V[]",
            ),
            (
                &[Define("/V"), Move("/V", "/W"), Move("/N", "/V"), Move("/V", "/T")],
                "R/N[] R/T[] R/W[specifier]",
            ),
            (
                &[Define("/V"), Define("/V/C"), Move("/V", "/X/V")],
                "R/V[specifier] R/X/V[]",
            ),
            (
                &[Define("/A"), Move("/A", "/B"), Define("/C"), Move("/C", "/D")],
                "R/B[specifier] R/D[specifier] I/A[] I/C[]",
            ),
            (
                &[Move("/N", "/T"), Define("/N"), Move("/N", "/U")],
                "R/N[] R/T[] R/U[specifier]",
            ),
            (
                &[Move("/N", "/T"), Define("/V"), Move("/V", "/N")],
                "R/N[specifier] R/T[] I/V[]",
            ),
            (
                &[Move("/N", "/X/N"), Kind("/X/N/C"), Move("/X/N", "/Y/N")],
                "R/N[] R/X/N[] R/Y/N[]",
            ),
            (
                &[Move("/N", "/T"), Move("/T/C", "/T/D"), Move("/T", "/U")],
                "R/N[] R/U[] I/T/D[]",
            ),
            (
                &[Move("/N", "/T"), Kind("/T/C"), Move("/T/C", "/T/D"), Move("/T", "/U")],
                "R/N[] R/T/D[kind] R/U[]",
            ),
            (
                &[Move("/N", "/T"), Move("/T/C", "/T/D"), Kind("/T/D"), Move("/T", "/U")],
                "R/N[] R/T/D[kind] R/U[]",
            ),
            (
                &[Over("/V"), Spec("/V", sdf::Specifier::Def), Move("/V", "/W")],
                "R/W[specifier] I/V[]",
            ),
            (
                &[Define("/V"), Spec("/V", sdf::Specifier::Over), Move("/V", "/W")],
                "R/W[specifier] I/V[]",
            ),
            (
                &[Over("/V"), Type("/V", "Xform"), Move("/V", "/W")],
                "R/W[typeName] I/V[]",
            ),
            (
                &[Over("/V"), Type("/V", "Xform"), Type("/V", ""), Move("/V", "/W")],
                "R/W[typeName] I/V[]",
            ),
            (&[Over("/V"), Move("/V", "/W")], "R/W[] I/V[]"),
            (&[Over("/V"), Move("/V", "/W"), Remove("/W")], "R/W[] I/V[]"),
            (
                &[Over("/V"), Move("/V", "/X/V"), Move("/X/V", "/X/W"), Remove("/X/W")],
                "R/V[] R/X/W[]",
            ),
            (
                &[Move("/N", "/X/T"), Move("/X/T", "/X/U"), Move("/X/U", "/X/V")],
                "R/N[] R/X/V[]",
            ),
            (
                &[Move("/N.x", "/X.q"), Move("/X.q", "/X.z"), Move("/X.z", "/X.w")],
                "R/N.x[] R/X.w[] I/X.q[]",
            ),
            (
                &[
                    Kind("/X"),
                    Remove("/X"),
                    Move("/N", "/X"),
                    Move("/X", "/T"),
                    Move("/Y", "/X"),
                    Move("/X", "/U"),
                ],
                "R/N[] R/T[] R/U[] R/X[kind] R/Y[]",
            ),
            (
                &[
                    Default("/N.x"),
                    Remove("/N"),
                    Define("/N"),
                    Attr("/N.x"),
                    Move("/N.x", "/N.z"),
                ],
                "R/N[specifier]",
            ),
            (
                &[
                    Default("/N.x"),
                    Remove("/N.x"),
                    Remove("/N"),
                    Define("/N"),
                    Attr("/N.x"),
                    Move("/N.x", "/N.z"),
                ],
                "R/N[specifier]",
            ),
        ];
        let failed: Vec<String> = cases
            .iter()
            .filter_map(|(ops, expected)| {
                let heard = rows(ops);
                (heard != *expected).then(|| format!("{ops:?}\n    heard    {heard}\n    expected {expected}"))
            })
            .collect();
        assert!(failed.is_empty(), "{}", failed.join("\n"));
    }

    /// A property renamed in place reports as C++ 26.08 reports one renamed
    /// in an `SdfChangeBlock`: info at its last name alone, with the writes
    /// its lifetime made, beside the resync of each property the edit added
    /// or removed at a name. A property the edit added leaves an empty info
    /// row at its first name, and one reparented resyncs both names. Each
    /// row reads as C++ prints it, `R` for a resync and `I` for info, with
    /// its changed fields.
    #[test]
    fn property_renames() {
        use crate::{usd, vt};

        #[derive(Debug)]
        enum Op {
            Move(&'static str, &'static str),
            Remove(&'static str),
            Create(&'static str),
            Set(&'static str),
        }
        use Op::*;

        // The rows C++ would print, and the paths a rename flags.
        let rows = |ops: &[Op]| -> (String, Vec<String>) {
            let stage = Stage::builder().in_memory("root.usda").unwrap();
            for prim in ["/N", "/X"] {
                stage.define_prim(prim).unwrap();
            }
            for (attr, value) in [("/N.x", 1.0), ("/N.y", 2.0), ("/X.a", 3.0), ("/X.x", 4.0)] {
                stage.create_attribute(attr, "double").unwrap().set(value).unwrap();
            }
            stage.create_relationship("/N.r").unwrap();
            stage.traverse(usd::PrimPredicate::DEFAULT, |_| {}).unwrap();
            let heard = Rc::new(RefCell::new(Vec::new()));
            let renamed = Rc::new(RefCell::new(Vec::new()));
            let (sink, flagged) = (Rc::clone(&heard), Rc::clone(&renamed));
            let _subscription = stage.add_sink(ObjectsSink(move |_: &Stage, change: &ObjectsChanged<'_>| {
                for object in change.objects.iter() {
                    if object.renamed() {
                        flagged.borrow_mut().push(object.path().to_string());
                    }
                    let mark = match object.coverage() {
                        Some(coverage) if coverage.is_resync() => "R",
                        Some(_) => "I",
                        None => continue,
                    };
                    let fields: Vec<&str> = object.changed_fields().map(tf::Token::as_str).collect();
                    sink.borrow_mut()
                        .push(format!("{mark}{}[{}]", object.path(), fields.join(",")));
                }
            }));
            stage
                .root_layer()
                .edit(|e| {
                    for op in ops {
                        match *op {
                            Move(src, dst) => {
                                sdf::move_spec(e.data_mut(), &p(src), &p(dst))?;
                            }
                            Remove(path) => {
                                e.remove_spec(&p(path))?;
                            }
                            Create(path) => {
                                sdf::AttributeSpec::new(
                                    e.data_mut(),
                                    path,
                                    "double",
                                    sdf::Variability::Varying,
                                    false,
                                )?;
                            }
                            Set(path) => e.data_mut().set_field(&p(path), "default", vt::Value::Double(9.0)),
                        }
                    }
                    Ok(())
                })
                .unwrap();
            let mut heard = heard.take();
            heard.sort_by(|a, b| (a.starts_with('I'), a).cmp(&(b.starts_with('I'), b)));
            (heard.join(" "), renamed.take())
        };
        let cases: &[(&[Op], &str)] = &[
            (&[Move("/N.x", "/N.z")], "I/N.z[]"),
            (&[Move("/N.x", "/N.z"), Move("/N.z", "/N.w")], "I/N.w[]"),
            (&[Move("/N.x", "/N.z"), Move("/N.z", "/N.x")], "I/N.x[]"),
            (
                &[Move("/N.x", "/N.t"), Move("/N.y", "/N.x"), Move("/N.t", "/N.y")],
                "I/N.x[] I/N.y[]",
            ),
            (&[Move("/N.x", "/N.z"), Move("/N.z", "/N.x"), Remove("/N.x")], "R/N.x[]"),
            (
                &[Move("/N.x", "/N.z"), Move("/N.y", "/N.x"), Remove("/N.x")],
                "R/N.x[] I/N.z[]",
            ),
            (
                &[
                    Move("/N.x", "/N.t"),
                    Move("/N.y", "/N.x"),
                    Move("/N.t", "/N.y"),
                    Remove("/N.x"),
                ],
                "R/N.x[] I/N.y[]",
            ),
            (
                &[Remove("/N.r"), Move("/X.a", "/N.r"), Move("/N.r", "/N.z")],
                "R/N.r[] R/N.z[] R/X.a[]",
            ),
            (
                &[Remove("/X.x"), Move("/N.x", "/X.x"), Move("/X.x", "/X.z")],
                "R/N.x[] R/X.x[] R/X.z[]",
            ),
            (&[Move("/N.x", "/N.z"), Move("/N.z", "/X.q")], "R/N.z[] R/X.q[]"),
            (&[Move("/N.x", "/N.z"), Remove("/N.z"), Move("/N.y", "/N.z")], "R/N.z[]"),
            (&[Move("/N.x", "/X.q"), Move("/X.q", "/X.z")], "R/N.x[] R/X.z[] I/X.q[]"),
            (&[Create("/N.z"), Move("/N.z", "/N.w")], "R/N.w[typeName] I/N.z[]"),
            (
                &[Create("/N.z"), Move("/N.z", "/N.w"), Move("/N.w", "/N.t")],
                "R/N.t[typeName] I/N.z[]",
            ),
            (&[Move("/N.x", "/N.z"), Remove("/N.z")], "R/N.z[]"),
            (
                &[Remove("/N.y"), Move("/N.x", "/N.y"), Move("/N.y", "/N.z")],
                "R/N.y[] I/N.z[]",
            ),
            (
                &[Set("/N.y"), Remove("/N.y"), Move("/N.x", "/N.y"), Move("/N.y", "/N.z")],
                "R/N.y[default] I/N.z[]",
            ),
            (
                &[
                    Set("/N.x"),
                    Move("/N.x", "/N.z"),
                    Remove("/N.z"),
                    Move("/N.y", "/N.z"),
                    Move("/N.z", "/N.w"),
                ],
                "R/N.z[default] I/N.w[]",
            ),
            (
                &[Move("/N.x", "/N.z"), Set("/N.z"), Move("/N.z", "/X.q")],
                "R/N.z[default] R/X.q[]",
            ),
            (&[Set("/N.x"), Move("/N.x", "/N.z")], "I/N.z[default]"),
            (&[Move("/N.x", "/N.z"), Create("/N.x")], "R/N.x[typeName] I/N.z[]"),
            (
                &[Move("/N.x", "/N.z"), Move("/X.a", "/N.x"), Move("/N.x", "/N.w")],
                "R/N.w[] R/X.a[] I/N.x[] I/N.z[]",
            ),
            (
                &[Move("/N.x", "/N.z"), Create("/N.x"), Move("/N.x", "/N.w")],
                "R/N.w[typeName] I/N.x[] I/N.z[]",
            ),
            (
                &[
                    Create("/N.z"),
                    Move("/N.z", "/N.w"),
                    Move("/N.x", "/N.z"),
                    Move("/N.z", "/N.t"),
                ],
                "R/N.w[typeName] I/N.t[]",
            ),
            (
                &[
                    Create("/N.z"),
                    Move("/N.z", "/N.w"),
                    Move("/N.w", "/N.z"),
                    Move("/N.z", "/N.t"),
                ],
                "R/N.t[typeName]",
            ),
            (
                &[
                    Move("/N.x", "/N.z"),
                    Move("/X.a", "/N.x"),
                    Move("/N.x", "/N.w"),
                    Move("/N.y", "/N.x"),
                    Move("/N.x", "/N.t"),
                ],
                "R/N.w[] R/X.a[] I/N.t[] I/N.z[]",
            ),
            (
                &[
                    Move("/N.x", "/N.z"),
                    Remove("/N.z"),
                    Move("/N.y", "/N.z"),
                    Move("/N.z", "/N.w"),
                ],
                "R/N.z[] I/N.w[]",
            ),
            (
                &[
                    Move("/N.x", "/N.z"),
                    Set("/N.z"),
                    Remove("/N.z"),
                    Move("/N.y", "/N.z"),
                    Move("/N.z", "/N.w"),
                ],
                "R/N.z[default] I/N.w[]",
            ),
            (
                &[
                    Move("/N.x", "/N.z"),
                    Set("/N.z"),
                    Remove("/N.z"),
                    Move("/N.y", "/N.z"),
                    Set("/N.z"),
                    Move("/N.z", "/N.w"),
                ],
                "R/N.z[default] I/N.w[default]",
            ),
            (
                &[Set("/N.x"), Remove("/N.x"), Create("/N.x"), Move("/N.x", "/N.z")],
                "R/N.x[default] R/N.z[typeName]",
            ),
            (
                &[
                    Set("/N.x"),
                    Remove("/N.x"),
                    Create("/N.x"),
                    Set("/N.x"),
                    Remove("/N.x"),
                    Create("/N.x"),
                    Move("/N.x", "/N.z"),
                ],
                "R/N.x[default,typeName] R/N.z[typeName]",
            ),
            (
                &[
                    Create("/N.z"),
                    Set("/N.z"),
                    Remove("/N.z"),
                    Move("/N.x", "/N.z"),
                    Move("/N.z", "/N.w"),
                ],
                "R/N.z[default,typeName] I/N.w[]",
            ),
            (
                &[Set("/N.x"), Remove("/N.x"), Create("/N.x"), Move("/N.x", "/X.q")],
                "R/N.x[default,typeName] R/X.q[]",
            ),
            (
                &[Move("/N.x", "/N.z"), Move("/N.z", "/N.x"), Set("/N.x")],
                "I/N.x[default]",
            ),
            (&[Move("/N.x", "/X.q"), Move("/X.q", "/N.x")], "R/N.x[] R/X.q[]"),
            (&[Move("/N.x", "/N.z"), Move("/N.r", "/N.x")], "I/N.x[] I/N.z[]"),
        ];
        let failed: Vec<String> = cases
            .iter()
            .filter_map(|(ops, expected)| {
                let (heard, _) = rows(ops);
                (heard != *expected).then(|| format!("{ops:?}\n    heard    {heard}\n    expected {expected}"))
            })
            .collect();
        assert!(failed.is_empty(), "{}", failed.join("\n"));
        // Each edit records the same change list whichever run of it a nested
        // overlay makes.
        let base = || {
            use sdf::AbstractData as _;
            let mut base = sdf::Data::rooted();
            for prim in ["/N", "/X"] {
                sdf::PrimSpec::new(&mut base, prim, sdf::Specifier::Def, "").unwrap();
            }
            for attr in ["/N.x", "/N.y", "/X.a", "/X.x"] {
                sdf::AttributeSpec::new(&mut base, attr, "double", sdf::Variability::Varying, true).unwrap();
                base.set_field(&p(attr), "default", vt::Value::Double(1.0));
            }
            sdf::RelationshipSpec::new(&mut base, "/N.r", sdf::Variability::Uniform, true).unwrap();
            base
        };
        for (ops, _) in cases {
            use sdf::change::tests::Step;
            let steps: Vec<Step> = ops
                .iter()
                .map(|op| match *op {
                    Move(src, dst) => Step::Move(src, dst),
                    Remove(path) => Step::Remove(path),
                    Create(path) => Step::Attr(path),
                    Set(path) => Step::Default(path),
                })
                .collect();
            sdf::change::tests::assert_splits(base, &steps);
        }
        // Both names of a rename in place are flagged, the old one with no
        // coverage of its own, and a reparent flags neither.
        assert_eq!(rows(&[Move("/N.x", "/N.z")]).1, ["/N.x", "/N.z"]);
        assert_eq!(
            rows(&[Move("/N.x", "/N.z"), Move("/N.z", "/N.w")]).1,
            ["/N.w", "/N.x", "/N.z"]
        );
        assert!(rows(&[Move("/N.x", "/X.q")]).1.is_empty());
    }

    /// Records each `(old path, new name)` pair `stage`'s notices rename, as
    /// `old:new`.
    fn listen_renames(stage: &Stage) -> (Rc<RefCell<Vec<String>>>, Subscription) {
        let heard = Rc::new(RefCell::new(Vec::new()));
        let sink = Rc::clone(&heard);
        let subscription = stage.add_sink(ObjectsSink(move |_: &Stage, change: &ObjectsChanged<'_>| {
            let pairs = change.renamed_properties.iter();
            sink.borrow_mut()
                .extend(pairs.map(|(path, name)| format!("{path}:{name}")));
        }));
        (heard, subscription.unwrap())
    }

    /// A namespace edit of the stage names each property it renames in
    /// place, by its old path and its new name, at the edited prim and at
    /// each composed prim reading it, as C++ 26.08 names them through
    /// `GetRenamedProperties`: a rename of `/N.x` to `z` names `/N.x` and
    /// `/Internal.x`, which references `/N`. A batch names the name a
    /// property ends with, and none for a property it ends where it started,
    /// removes, or moves to another prim, and names a prim reading it only
    /// when the batch leaves that prim where it is. An edit made through the
    /// layer, a reparent and an undo name none.
    #[test]
    fn renamed_properties() {
        use crate::usd;

        #[derive(Debug)]
        enum Op {
            Move(&'static str, &'static str),
            Delete(&'static str),
            MovePrim(&'static str, &'static str),
            DeletePrim(&'static str),
        }
        use Op::*;

        let stage_with = || {
            let stage = Stage::builder().in_memory("root.usda").unwrap();
            for prim in ["/N", "/X"] {
                stage.define_prim(prim).unwrap();
            }
            for (attr, value) in [("/N.x", 1.0), ("/N.y", 2.0)] {
                stage.create_attribute(attr, "double").unwrap().set(value).unwrap();
            }
            stage.create_relationship("/N.r").unwrap();
            let internal = stage.define_prim("/Internal").unwrap();
            internal
                .references()
                .add(sdf::Reference {
                    prim_path: p("/N"),
                    ..sdf::Reference::default()
                })
                .unwrap();
            stage.traverse(usd::PrimPredicate::DEFAULT, |_| {}).unwrap();
            stage
        };
        let renamed = |ops: &[Op]| -> Vec<String> {
            let stage = stage_with();
            let (heard, _subscription) = listen_renames(&stage);
            let mut editor = usd::NamespaceEditor::new(&stage);
            for op in ops {
                match *op {
                    Move(src, dst) => editor.move_property(src, dst).unwrap(),
                    Delete(path) => editor.delete_property(path).unwrap(),
                    MovePrim(src, dst) => editor.move_prim(src, dst).unwrap(),
                    DeletePrim(path) => editor.delete_prim(path).unwrap(),
                };
            }
            editor.apply().unwrap();
            heard.take()
        };
        assert_eq!(renamed(&[Move("/N.x", "/N.z")]), ["/Internal.x:z", "/N.x:z"]);
        assert_eq!(
            renamed(&[Move("/N.x", "/N.z"), Move("/N.z", "/N.w")]),
            ["/Internal.x:w", "/N.x:w"]
        );
        assert!(renamed(&[Move("/N.x", "/N.z"), Move("/N.z", "/N.x")]).is_empty());
        assert_eq!(
            renamed(&[Move("/N.x", "/N.t"), Move("/N.y", "/N.x"), Move("/N.t", "/N.y")]),
            ["/Internal.x:y", "/Internal.y:x", "/N.x:y", "/N.y:x"]
        );
        assert!(renamed(&[Move("/N.x", "/N.z"), Delete("/N.z")]).is_empty());
        assert!(renamed(&[Move("/N.x", "/X.q")]).is_empty());
        assert!(renamed(&[Move("/N.x", "/N.z"), Move("/N.z", "/X.q")]).is_empty());
        assert!(renamed(&[MovePrim("/X", "/Y"), Move("/N.x", "/N.z"), MovePrim("/N", "/M")]).is_empty());
        assert_eq!(
            renamed(&[MovePrim("/X", "/Y"), Move("/N.x", "/N.z")]),
            ["/Internal.x:z", "/N.x:z"]
        );
        assert_eq!(
            renamed(&[Move("/N.x", "/N.z"), MovePrim("/Internal", "/Other")]),
            ["/N.x:z"]
        );
        assert_eq!(renamed(&[Move("/N.x", "/N.z"), DeletePrim("/Internal")]), ["/N.x:z"]);
        assert_eq!(renamed(&[Move("/N.r", "/N.s")]), ["/Internal.r:s", "/N.r:s"]);

        // An edit through the layer, and the undo of an editor rename.
        let stage = stage_with();
        let (heard, _subscription) = listen_renames(&stage);
        stage
            .root_layer()
            .edit(|e| sdf::move_spec(e.data_mut(), &p("/N.x"), &p("/N.z")).map(|_| ()))
            .unwrap();
        assert!(heard.borrow().is_empty());
        let undo = usd::UndoStage::from(stage_with());
        let (heard, _subscription) = listen_renames(&undo);
        usd::NamespaceEditor::new(&undo)
            .move_property("/N.x", "/N.z")
            .unwrap()
            .apply()
            .unwrap();
        assert_eq!(heard.take(), ["/Internal.x:z", "/N.x:z"]);
        undo.undo().unwrap();
        assert!(heard.borrow().is_empty());
    }

    /// A property renamed in place beneath the prim two instances reference
    /// is named at the prim and at the instance serving the prototype, as
    /// C++ 26.08 names `/I/C.x` and `/N/C.x`, and not at the prototype.
    #[test]
    fn renamed_instance_properties() {
        use crate::usd;

        let stage = Stage::builder().in_memory("root.usda").unwrap();
        stage.define_prim("/N/C").unwrap();
        stage.create_attribute("/N/C.x", "double").unwrap().set(1.0).unwrap();
        for instance in ["/I1", "/I2"] {
            let prim = stage.define_prim(instance).unwrap();
            prim.references()
                .add(sdf::Reference {
                    prim_path: p("/N"),
                    ..sdf::Reference::default()
                })
                .unwrap();
            prim.set_instanceable(true).unwrap();
        }
        stage.traverse(usd::PrimPredicate::DEFAULT, |_| {}).unwrap();
        for path in ["/I1/C.x", "/I2/C.x"] {
            stage.attribute(path).unwrap().get::<f64>().unwrap();
        }
        let (heard, _subscription) = listen_renames(&stage);
        usd::NamespaceEditor::new(&stage)
            .move_property("/N/C.x", "/N/C.z")
            .unwrap()
            .apply()
            .unwrap();
        let heard = heard.take();
        assert_eq!(heard.len(), 2, "{heard:?}");
        assert_eq!(heard[1], "/N/C.x:z");
        assert!(["/I1/C.x:z", "/I2/C.x:z"].contains(&heard[0].as_str()), "{heard:?}");

        // A batch that deletes the instance serving the prototype names none
        // beneath it.
        let stage = Stage::builder().in_memory("root.usda").unwrap();
        stage.define_prim("/N/C").unwrap();
        stage.create_attribute("/N/C.x", "double").unwrap().set(1.0).unwrap();
        let instance = stage.define_prim("/I").unwrap();
        instance
            .references()
            .add(sdf::Reference {
                prim_path: p("/N"),
                ..sdf::Reference::default()
            })
            .unwrap();
        instance.set_instanceable(true).unwrap();
        stage.attribute("/I/C.x").unwrap().get::<f64>().unwrap();
        let (heard, _subscription) = listen_renames(&stage);
        usd::NamespaceEditor::new(&stage)
            .move_property("/N/C.x", "/N/C.z")
            .unwrap()
            .delete_prim("/I")
            .unwrap()
            .apply()
            .unwrap();
        assert_eq!(heard.take(), ["/N/C.x:z"]);
    }

    /// A property renamed in place in a layer two instances reference is
    /// named at each instance, the rename's ends flagged at both, and not at
    /// the prototype root, which holds no property of its own: C++ 26.08
    /// reports `I/I1.w[] I/I2.w[]`.
    #[test]
    fn instance_rename_rows() {
        use std::fs;
        use std::path::Path as FsPath;

        let dir = tempfile::tempdir().unwrap();
        fs::write(
            dir.path().join("t.usda"),
            "#usda 1.0\ndef \"K\" {\n    double z = 0\n}\n",
        )
        .unwrap();
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            "#usda 1.0\n\
             def \"I1\" (\n    instanceable = true\n    references = @./t.usda@</K>\n) {}\n\
             def \"I2\" (\n    instanceable = true\n    references = @./t.usda@</K>\n) {}\n",
        )
        .unwrap();
        let stage = Stage::open(root.to_str().unwrap()).unwrap();
        for path in ["/I1.z", "/I2.z", "/I1/C.y", "/I2/C.y"] {
            stage.attribute(path).unwrap().get::<f64>().unwrap();
        }
        let heard = Rc::new(RefCell::new(Vec::new()));
        let sink = Rc::clone(&heard);
        let _subscription = stage.add_sink(ObjectsSink(move |_: &Stage, change: &ObjectsChanged<'_>| {
            let rows = change.objects.iter();
            let rows = rows.map(|object| (object.path().to_string(), object.coverage(), object.renamed()));
            sink.borrow_mut().extend(rows);
        }));
        let target = stage
            .layer_identifiers()
            .into_iter()
            .find(|id| FsPath::new(id).ends_with("t.usda"))
            .unwrap();
        stage
            .edit_layer(&target, |e| {
                sdf::move_spec(e.data_mut(), &p("/K.z"), &p("/K.w"))?;
                Ok(())
            })
            .unwrap();
        let info = Some(ObjectCoverage::Info);
        assert_eq!(
            *heard.borrow(),
            [
                ("/I1.w".to_owned(), info, true),
                ("/I1.z".to_owned(), None, true),
                ("/I2.w".to_owned(), info, true),
                ("/I2.z".to_owned(), None, true),
            ]
        );
    }
}
