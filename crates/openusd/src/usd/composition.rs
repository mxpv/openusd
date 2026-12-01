//! The stage's composition: the layer graph, the indices composed from it, the
//! queue of edits awaiting a recompose, and the operations that drive them.
//!
//! A [`Stage`](super::Stage) delegates here rather than holding the three cells
//! itself, so that every `RefCell` borrow of them — and every operation whose
//! correctness depends on their borrow scopes — lives in one file. The named
//! accessors below govern what crosses the module boundary; inside, operations
//! scope their own borrows around the callbacks and loads they drive. `Stage`
//! keeps policy: edit targets, population masking, public handles, authoring,
//! and sink management. What composition needs back from it is
//! [`CompositionHooks`].
//!
//! A layer edit does not recompose inline. Each layer's recorder queues a
//! change list as the commit lands, while the layers are borrowed, and
//! reconciliation drains it later, so a read taken before that drain sees
//! stale composition.
//! Settled access is access entered through a `Stage` method that has completed
//! [`process_pending`](StageComposition::process_pending). The assertions
//! behind it are a backstop, not the definition: reconciliation empties the
//! queue before applying its snapshot, and the drain it runs is what marks
//! that window.
//!
//! Composition runs user code (a resolver, a file format) while it reads
//! layers and while it rebuilds their composition. A panic out of it leaves
//! the composition half-built, so it poisons the stage
//! ([`Poisoned`]), which composes nothing more.
//!
//! Authoring paths take the graph without a drain, through
//! [`authoring_graph`](StageComposition::authoring_graph) and its `_mut` twin: a
//! transaction resolving its target, or a sublayer-metadata edit whose own
//! commit queues the next edit. `grep authoring_graph` audits that escape — it
//! is confinement, naming, and a debug-build backstop rather than structural
//! enforcement, since choosing the wrong operation stays a caller's mistake to
//! make.

use std::cell::{Cell, LazyCell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::mem;
use std::ops::ControlFlow;
use std::rc::Rc;
use std::sync::Arc;
use std::thread;

use crate::{Result, ar, pcp, sdf, tf};

use super::sink::{Cause, Covering, Payload, Provenance, ReplayId, TxnRecord};
use super::stage::TargetLayer;

/// One transaction outcome awaiting reconciliation, in commit order.
pub(super) enum Pending {
    /// A layer edit that landed.
    Edit(PendingEdit),
    /// A transaction that began committing and did not land, by id: one entry
    /// per layer it reached.
    Aborted(u64),
    /// A change to the stage that no layer edit made.
    Stage(StageNotice),
}

/// One committed layer edit awaiting composed processing.
pub(super) struct PendingEdit {
    /// The transaction it committed under, so a drain groups a transaction's
    /// layers together.
    pub(super) generation: u64,
    /// The edited layer.
    pub(super) layer: pcp::LayerId,
    /// What the commit recorded.
    pub(super) changes: sdf::ChangeList,
    /// Whether the edit is the stage's own (see
    /// [`CommittedChange::is_own`](super::CommittedChange::is_own)).
    pub(super) own: bool,
    /// The undo revert the edit replays, when it is one of its replays.
    pub(super) replay: Option<ReplayId>,
    /// The [`Provenance`] a stage authoring method staged for this edit, or
    /// `None` for a direct edit, which resolves against local-layer membership
    /// when the queue drains.
    pub(super) provenance: Option<Rc<Provenance>>,
    /// The layer's `defaultPrim` before this commit, captured at the commit seam
    /// because the change record carries field names, not prior values. See
    /// [`pcp::LayerChanges::prior_default_prim`].
    pub(super) prior_default_prim: Option<tf::Token>,
    /// The specs and fields the edit touched, kept for the stage's
    /// transaction observers and `None` when it has none.
    pub(super) footprint: Option<Rc<sdf::Footprint>>,
}

/// One reconciled transaction, handed to [`CompositionHooks::deliver`] with
/// every composition borrow released.
///
/// Owns what [`CommittedChange`](super::CommittedChange) borrows, so delivery
/// outlives the drain that produced it; `Stage` turns it back into the borrowed
/// view through [`TxnRecord::committed_change`].
pub(super) struct CompositionNotice {
    /// The transaction record.
    pub(super) record: TxnRecord,
    /// The composed report, built only while a sink asks for it
    /// ([`CompositionHooks::wants_objects`]).
    pub(super) payload: Option<Payload>,
    /// Each edited layer's footprint, for the stage's transaction observers.
    pub(super) footprints: Vec<(pcp::LayerId, Rc<sdf::Footprint>)>,
}

/// What composition needs from the stage that owns it.
///
/// The coordinator drives graph and cache directly; these are the three things
/// it cannot reach — minting the weak handle the stage's layer observers hold,
/// knowing who listens and for what, and delivering to sinks, which re-enters
/// the stage.
pub(super) trait CompositionHooks {
    /// Subscribes the stage's recorder to a freshly interned layer's commits,
    /// returning the subscription for the layer's node to hold.
    ///
    /// Runs while the graph is borrowed mutably, which is safe because it only
    /// subscribes — it reads no composition state and re-enters nothing.
    /// [`deliver`](Self::deliver) is the hook that requires the borrows
    /// released.
    fn subscribe_layer(&self, id: pcp::LayerId, layer: &sdf::LayerHandle) -> sdf::Subscription;

    /// Whether a transaction record is worth building: a sink or an internal
    /// observer hears transactions. Checked once per transaction group, so
    /// the path with no listener stays allocation-free.
    fn wants_notice(&self) -> bool;

    /// Whether a composed report is worth building, a transaction's or one
    /// of any other cause: a sink asks for
    /// [`Interests::OBJECTS`](super::Interests::OBJECTS). With none, no
    /// composed report is built or queued, and what operations found is not
    /// kept.
    fn wants_objects(&self) -> bool {
        self.delivers()
    }

    /// Whether a delivered notice reaches anyone: a record an internal
    /// observer wanted is not queued for delivery when no sink is installed.
    fn delivers(&self) -> bool {
        self.wants_notice()
    }

    /// Delivers `outgoing` to the sinks from the one `next` names on,
    /// moving `next` past each before it hears the notice, so a sink that
    /// unwinds leaves the sinks after it to the next delivery. Called with
    /// no composition borrow held, so a sink may read the settled stage or
    /// author into it.
    fn deliver(&self, outgoing: &Outgoing, next: &Cell<u64>);

    /// Tells the stage's internal observers that `notice`'s transaction was
    /// reconciled. Called by the drain with its borrows released, before the
    /// next transaction reconciles; it runs no user code. The payload is the
    /// transaction's own: the prototypes its snapshot's settling composes
    /// ([`close_snapshot`](StageComposition::close_snapshot)) are not yet in
    /// it.
    fn observe(&self, notice: &CompositionNotice) {
        let _ = notice;
    }

    /// Tells the stage's internal observers that the transaction `generation`
    /// did not land. Called as [`observe`](Self::observe) is.
    fn observe_abort(&self, generation: u64) {
        let _ = generation;
    }

    /// Tells the stage's internal observers that the layers in `layers` are
    /// about to leave the graph, or were reloaded: history on them is stale.
    /// Runs no user code.
    fn departed(&self, layers: &HashSet<pcp::LayerId>) {
        let _ = layers;
    }

    /// Switches prototype completion
    /// ([`set_complete`](StageComposition::set_complete)) to what the
    /// stage's active sinks ask for, where it changed since and no
    /// operation is part-way. Called as a drain starts, so a subscription
    /// that ended while its edits were made stops what only it asked for
    /// before they settle.
    fn match_interests(&self) {}

    /// Lets go of the sinks whose subscriptions ended, where the stage is at
    /// a boundary that allows it, after
    /// [`match_interests`](Self::match_interests). Called at the end of each
    /// drain.
    fn reap_sinks(&self) {}

    /// The layers of the stage's edit target and of the targets its open
    /// edit contexts will restore, which a layer reclamation keeps.
    fn edit_target_layers(&self) -> Vec<TargetLayer> {
        Vec::new()
    }

    /// The layers the stage's observers' recorded history names
    /// ([`TxnObserver::held_layers`](super::sink::TxnObserver::held_layers)),
    /// which the reclaim an edit ends with keeps.
    fn held_layers(&self) -> HashSet<pcp::LayerId> {
        HashSet::new()
    }
}

/// One notice the outbox holds.
enum Notice {
    /// A transaction that landed.
    Committed(Rc<CompositionNotice>),
    /// A transaction that did not land, by id.
    Aborted(u64),
    /// A change to the stage that no layer edit made, with the generation
    /// of the commit a follow-up queued it behind ([`Anchor::Commit`]).
    Stage(Option<u64>, StageNotice),
    /// A notice going out, kept at the front of the outbox while it does,
    /// with the serial it went out under: a sink that unwinds leaves it
    /// there, to go on to the sinks after it at the next delivery
    /// ([`StageComposition::cursor`]).
    Outgoing(Outgoing, u64),
}

impl Notice {
    /// The notice as it goes out, in delivery order: a transaction's record,
    /// then its composed report when that names anything. `None` for a
    /// notice going out already.
    fn into_outgoing(self) -> Option<(Outgoing, Option<Outgoing>)> {
        Some(match self {
            Self::Committed(notice) => {
                let objects = notice.payload.as_ref().is_some_and(|payload| !payload.is_empty());
                let objects = objects.then(|| Outgoing::Objects(Rc::clone(&notice)));
                (Outgoing::Record(notice), objects)
            }
            Self::Aborted(generation) => (Outgoing::Aborted(generation), None),
            Self::Stage(anchor, notice) => (Outgoing::Stage(anchor, Rc::new(notice)), None),
            Self::Outgoing(..) => return None,
        })
    }
}

/// A notice as it goes out to the stage's sinks
/// ([`CompositionHooks::deliver`]).
#[derive(Clone)]
pub(super) enum Outgoing {
    /// A transaction's record.
    Record(Rc<CompositionNotice>),
    /// What a transaction changed in the composed scene, its non-empty
    /// payload, queued right behind its record as the record goes out.
    Objects(Rc<CompositionNotice>),
    /// A transaction that did not land, by id.
    Aborted(u64),
    /// A change to the stage that no layer edit made, with the generation
    /// of the commit a follow-up queued it behind.
    Stage(Option<u64>, Rc<StageNotice>),
}

impl Outgoing {
    /// The transaction the notice is about, for a record, its report or a
    /// follow-up queued behind it.
    fn generation(&self) -> Option<u64> {
        match self {
            Self::Record(notice) | Self::Objects(notice) => Some(notice.record.generation),
            Self::Stage(anchor, _) => *anchor,
            Self::Aborted(_) => None,
        }
    }
}

/// A change to the stage that no layer edit made, delivered in order with the
/// committed transactions.
pub(super) enum StageNotice {
    /// The edit target changed.
    EditTarget,
    /// The layer `layer` was muted or unmuted.
    Muting { layer: String, muted: bool },
    /// The composed scene changed for this cause, as the report says
    /// ([`StageSink::objects_changed`](super::StageSink::objects_changed)).
    Objects(Cause, Box<Payload>),
}

impl StageNotice {
    /// The notice of what `cause` resynced, each of `subtrees` with
    /// everything beneath it, and of `discovered`, the prototype roots reads
    /// composed.
    fn objects(cause: Cause, subtrees: Vec<sdf::Path>, discovered: Vec<sdf::Path>) -> Self {
        let mut payload = Payload::structural(subtrees);
        if !discovered.is_empty() {
            payload.discover(discovered);
        }
        Self::Objects(cause, Box::new(payload))
    }

    /// Whether a sink hears the notice: one asking for composed reports
    /// ([`CompositionHooks::wants_objects`]) for a report, any sink for the
    /// rest.
    fn reaches(&self, hooks: &dyn CompositionHooks) -> bool {
        match self {
            Self::Objects(..) => hooks.wants_objects(),
            Self::EditTarget | Self::Muting { .. } => hooks.delivers(),
        }
    }

    /// Whether the notice is a composed report that names nothing.
    fn is_empty(&self) -> bool {
        matches!(self, Self::Objects(_, payload) if payload.is_empty())
    }
}

/// Whether a [`fixpoint`](StageComposition::fixpoint)'s caller drained the
/// queue of recorded edits first, or runs inside the drain that took it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Settled {
    /// The queue was drained: a read, or a settlement a mutation runs. Edits
    /// the fixpoint's own loads queue are reconciled before its next pass.
    Required,
    /// A drain took the queue and is composing it. Edits the fixpoint's
    /// loads queue go to that drain, which applies them in commit order.
    Taken,
}

/// Why a [`fixpoint`](StageComposition::fixpoint) stopped without an answer.
#[derive(Debug)]
pub(super) enum Interrupted {
    /// Its loads ran user code (a resolver, a file format) that committed to
    /// a layer of the stage, queueing edits the drain it runs inside applies
    /// first.
    NewWork,
    /// The pass failed, the store or the composition was busy, or the stage
    /// is poisoned.
    Failed(pcp::QueryError),
}

/// What an owner's registrations ([`pcp::Owner`]) are reported in.
enum Target {
    /// A drain snapshot's: the commit's notice when it settled one
    /// transaction, its [`Cause::Settlement`] notice otherwise.
    Snapshot,
    /// A mutation's own notice.
    Mutation,
    /// What operations found ([`StageComposition::discover`]): a read's, or
    /// the work that survived the operation that queued it
    /// ([`CARRY`]), reported at the next boundary.
    Found,
    /// Nothing: registrations under temporary load rules. The work that
    /// only restores the population they left goes to [`SILENT`].
    Discard,
    /// A notice of this cause behind its anchor, once its work settles or
    /// the operation it ran inside returns: what a snapshot or a mutation
    /// left unsettled while an enclosing operation ran on, or what loads
    /// several owners demanded together caused.
    FollowUp(Anchor, Cause),
}

/// Where a follow-up's notice goes ([`Target::FollowUp`]).
#[derive(Debug, Clone, Copy)]
enum Anchor {
    /// Behind the commit of this generation.
    Commit(u64),
    /// Behind every notice queued.
    Back,
}

/// The owner of work a read left unsettled: what settling it registers is
/// reported as what reads discovered
/// ([`ObjectsChanged::discovered`](super::ObjectsChanged::discovered)).
/// Work any other owner holds outranks it in a claim, whatever path either
/// covers ([`pcp::Owner::LEAST`]).
const READ: pcp::Owner = pcp::Owner::LEAST;

/// The owner of work that survived the operation that queued it: what
/// settling it registers is reported with what operations found.
const CARRY: pcp::Owner = pcp::Owner::new(1);

/// The owner of work that only restores the population temporary load
/// rules left: what settling it registers is not reported, save a root no
/// sink was told of, which is reported with what operations found
/// ([`CARRY`]).
const SILENT: pcp::Owner = pcp::Owner::new(2);

/// What a panic interrupted when it poisoned the stage.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Poisoned {
    /// Applying the change of the transaction with this id, or loading what
    /// it demanded.
    Apply(u64),
    /// Composing around a transaction: a drain, a read, a layer load, or a
    /// mutation of the stage's composition.
    Compose,
}

impl Poisoned {
    /// The error a poisoned stage fails with.
    fn error(self) -> pcp::QueryError {
        pcp::QueryError::Poisoned(match self {
            Self::Apply(generation) => Some(generation),
            Self::Compose => None,
        })
    }
}

/// The reclamation skipped away from a boundary
/// ([`StageComposition::at_boundary`]): inside a delivery, made when the
/// drain it runs in ends, or while the store was held or the composition
/// borrowed, made at the next call that drains.
#[derive(Debug, Clone, Copy, Default)]
struct Deferred {
    /// A stack sweep.
    stacks: bool,
    /// A [`pcp::Reclaim::Unused`] reclaim.
    unused: bool,
    /// A [`pcp::Reclaim::Muted`] reclaim.
    muted: bool,
}

impl Deferred {
    /// Whether anything was skipped.
    fn any(self) -> bool {
        self.stacks || self.unused || self.muted
    }
}

/// The stage's composed state: the loaded layers, the indices composed from
/// them, and the edits recorded but not yet composed.
///
/// Each is its own cell so a borrow of one leaves the others free: composition
/// reads layer data while building into the cache, and the stage's recorder
/// appends to the queue as a commit lands, with the graph already borrowed.
pub(super) struct StageComposition {
    /// The loaded layers and their sublayer DAG.
    layers: sdf::HeldCell<pcp::LayerGraph>,
    /// The store holding the graph's layers, kept beside the graph's cell so a
    /// [`pcp::LayerView`] can borrow both for as long as it lives: a borrow of
    /// the graph cannot lend the graph's own store for that long.
    store: Rc<sdf::LayerStore>,
    /// Lazily-built composition cache of per-prim indices and contexts.
    cache: sdf::HeldCell<pcp::IndexCache>,
    /// Layer edits recorded by each layer's recorder (subscribed by
    /// [`intern_layer`](Self::intern_layer)) as their commits land, awaiting
    /// composed processing by [`process_pending`](Self::process_pending).
    ///
    /// Recording an edit and recomposing for it are deliberately split across
    /// this queue rather than recomposing straight from the recorder, because:
    ///
    /// - Borrows. The recorder runs inside the commit, with the layers' store
    ///   borrowed and, for a stage edit, [`layers`](Self::layers) too.
    ///   Recomposing needs both, plus [`cache`](Self::cache) — so the recorder
    ///   can only append to this independent cell, and the drain runs the
    ///   recompose once the borrows are released. A layer cannot recompose the
    ///   stage from the middle of its own mutation.
    /// - Batching. A multi-layer edit (a namespace edit across the local stack)
    ///   commits N layers, each recording one entry, so N records accumulate
    ///   and the drain drives one recompose for the whole batch instead of N.
    /// - One path for every editor. A direct edit through `Stage::layer`
    ///   reaches the same recorder with no stage borrow held, so it records
    ///   uniformly and the recompose happens on the next composed read
    ///   (drain-on-read). Stage-routed and raw layer edits flow through the
    ///   identical path.
    pending: RefCell<Vec<Pending>>,
    /// Notices the drain reconciled, and those a mutation queues behind them
    /// (a retry of the failed loads), delivered in order by
    /// [`deliver_notices`](Self::deliver_notices). A drain made from inside a
    /// delivery only reconciles: what it adds waits behind the notices already
    /// here.
    outbox: RefCell<VecDeque<Notice>>,
    /// The sink the notice going out at the front of the outbox goes on to
    /// ([`CompositionHooks::deliver`]). It is kept across a sink that
    /// unwinds, and reset once the notice leaves the front.
    cursor: Cell<u64>,
    /// The last serial a notice went out under ([`Notice::Outgoing`]).
    serials: Cell<u64>,
    /// What reads and other operations outside a drain found that no notice
    /// carries ([`discover`](Self::discover)): the next drain's snapshot
    /// reports it with its own findings.
    discovered: RefCell<Vec<sdf::Path>>,
    /// The prototype roots reads composed and made public for the first
    /// time, reported with what operations found as discoveries
    /// ([`ObjectsChanged::discovered`](super::ObjectsChanged::discovered)),
    /// not as changes.
    read_roots: RefCell<Vec<sdf::Path>>,
    /// Whether a sink is told of the prototypes composition registers
    /// ([`listen`](Self::listen)): owners are handed out and work is
    /// recorded for them only then.
    listening: Cell<bool>,
    /// The registration scopes open, innermost last
    /// ([`open_scope`](Self::open_scope)): each the owner of the work an
    /// operation queues, and of what settling it registers.
    scopes: RefCell<Vec<pcp::Owner>>,
    /// What each owner's registrations are reported in.
    targets: RefCell<HashMap<pcp::Owner, Target>>,
    /// The registrations taken from the cache that no notice names yet,
    /// each with the owner it is credited to.
    credited: RefCell<Vec<(sdf::Path, pcp::Owner)>>,
    /// The owners whose notice waits for their work to settle
    /// ([`settle_follow_ups`](Self::settle_follow_ups)).
    follow_ups: RefCell<Vec<pcp::Owner>>,
    /// The last owner id handed out, past [`CARRY`] and [`SILENT`].
    owners: Cell<u64>,
    /// The stack sweeps and layer reclaims skipped away from a boundary
    /// ([`at_boundary`](Self::at_boundary)).
    deferred: Cell<Deferred>,
    /// What a panic interrupted, when one left the composition half-built:
    /// it cannot be finished, so the stage composes nothing more.
    poisoned: Cell<Option<Poisoned>>,
    /// How many snapshots drains have reconciled, so a read can tell whether
    /// settling after it applied edits.
    snapshots: Cell<u64>,
    /// Whether layer reclaims are held ([`hold_reclaims`](Self::hold_reclaims)).
    reclaims_held: Cell<bool>,
    /// Whether settling is suspended, while a walk composes under load rules
    /// it swapped in for itself ([`suspend_settling`](Self::suspend_settling)).
    suspended: Cell<bool>,
    /// Whether a delivery is running.
    delivering: Cell<bool>,
    /// Whether a mutation is running ([`quiet`](Self::quiet)), which
    /// delivers nothing until it ends.
    quiet: Cell<bool>,
    /// The layer stacks callers keep from the stack sweep
    /// ([`pin_stack`](Self::pin_stack)), once per pin.
    pinned: RefCell<Vec<pcp::LayerStackId>>,
    /// Whether a drain is reconciling, so the composition is part-applied:
    /// user code its loads run (a resolver, a file format) that reaches the
    /// stage finds it busy.
    reconciling: Cell<bool>,
    /// Whether a layer load is running user code (a resolver, a file
    /// format). An edit that code commits stays queued, since a drain
    /// started from inside the load would apply it in the middle of the
    /// caller's loading round: a read reconciles it before its next pass,
    /// and any other caller leaves it to the next drain.
    loading: Cell<bool>,
    /// How many times the recorded load failures were forgotten
    /// ([`retries`](Self::retries)).
    retries: Cell<u64>,
}

impl StageComposition {
    /// Wraps a freshly built graph and cache.
    pub(super) fn new(layers: pcp::LayerGraph, cache: pcp::IndexCache) -> Self {
        let store = Rc::clone(layers.store());
        Self {
            layers: sdf::HeldCell::new(layers, Rc::clone(&store)),
            cache: sdf::HeldCell::new(cache, Rc::clone(&store)),
            store,
            pending: RefCell::new(Vec::new()),
            outbox: RefCell::default(),
            cursor: Cell::new(0),
            serials: Cell::new(0),
            discovered: RefCell::default(),
            read_roots: RefCell::default(),
            listening: Cell::new(false),
            scopes: RefCell::default(),
            targets: RefCell::default(),
            credited: RefCell::default(),
            follow_ups: RefCell::default(),
            owners: Cell::new(SILENT.id()),
            deferred: Cell::default(),
            poisoned: Cell::new(None),
            snapshots: Cell::new(0),
            suspended: Cell::new(false),
            reclaims_held: Cell::new(false),
            delivering: Cell::new(false),
            quiet: Cell::new(false),
            pinned: RefCell::default(),
            reconciling: Cell::new(false),
            loading: Cell::new(false),
            retries: Cell::new(0),
        }
    }

    // Edit-invariant operations: nothing a pending edit can change, so neither
    // a drain nor the index cache is involved.

    /// The registry every asset path resolves through.
    pub(super) fn layer_registry(&self) -> sdf::Held<'_, sdf::LayerRegistry> {
        sdf::Held::map(self.layers.borrow(), pcp::LayerGraph::layer_registry)
    }

    // Settled operations: the caller has already drained.

    /// The layer graph, for a caller that has completed `process_pending`.
    pub(super) fn settled_graph(&self) -> sdf::Held<'_, pcp::LayerGraph> {
        self.assert_settled();
        self.layers.borrow()
    }

    /// The layer graph with its layers' content as it stands, without a drain
    /// or a settledness check: for an observer reading the layers as a
    /// transaction reconciles. Panics while an edit of the stage's layers is in
    /// progress.
    pub(super) fn current_view(&self) -> pcp::LayerView<'_> {
        pcp::LayerView::of(self.layers.borrow(), &self.store)
            .expect("the stage's layers are not read from inside an edit of one of them")
    }

    /// The layer graph with its layers' content, for a caller that has
    /// completed `process_pending`. Fails with [`sdf::LayerError::Busy`]
    /// while an edit of the stage's layers is in progress.
    pub(super) fn settled_view(&self) -> Result<pcp::LayerView<'_>, sdf::LayerError> {
        pcp::LayerView::of(self.settled_graph(), &self.store)
    }

    /// Fails with [`sdf::LayerError::Busy`] while a composition read or an edit
    /// of one of the stage's layers holds them, before a caller loads one.
    pub(super) fn ensure_writable(&self) -> Result<(), sdf::LayerError> {
        self.store.ensure_writable()
    }

    /// Deliver a stage commit's notifications through the layers' store, once
    /// the caller released the graph, and return whether it changed anything.
    /// The commit reconciles first, unless something blocks the drain (see
    /// [`reconcile`](Self::reconcile)), which leaves it queued for the next.
    /// An observer then reads the layers as it left them, before a sink can
    /// commit again. A panic out of the drain poisons the stage, and the
    /// commit's own layer notifications are not delivered.
    pub(super) fn deliver(&self, committed: sdf::Committed, hooks: &dyn CompositionHooks) -> bool {
        // A blocked drain leaves the edits queued, which is all it can do.
        let _ = self.reconcile(true, hooks);
        self.store.deliver(committed)
    }

    /// The composition cache, for a caller that has completed `process_pending`.
    pub(super) fn settled_cache(&self) -> sdf::Held<'_, pcp::IndexCache> {
        self.assert_cache_settled(false);
        self.cache.borrow()
    }

    /// Every recoverable diagnostic the composed stage currently holds, in one
    /// list with no repeats.
    ///
    /// The graph and the cache each hold buckets with their own lifetimes, and
    /// one failure can sit in more than one of them — a sublayer the loader
    /// recorded once at open and the graph regenerates per stack. Folding them
    /// through one collection drops the repeat; since the two copies are equal,
    /// what the fold order decides is only where the survivor reads:
    ///
    /// 1. the graph's, replaced on every rebuild;
    /// 2. the cache's, in its own order — one-shot collection diagnostics,
    ///    then per-prim build diagnostics, then the transient query channel,
    ///    then settlement failures.
    ///
    /// Both borrows are taken here, beside the two cells, so no caller has
    /// to hold one across the other. The caller still owes the other half of
    /// the settled protocol — pending edits drained first — which
    /// [`assert_settled`](Self::assert_settled) checks.
    pub(super) fn settled_errors(&self) -> Vec<pcp::CompositionDiagnostic> {
        let graph = self.settled_graph();
        let mut held = graph.errors();
        held.extend(graph.retain_contributing(self.settled_cache().composition_errors()));
        held.into_vec()
    }

    /// The composition cache mutably, for a settled mutation that touches the
    /// cache alone (installing load rules).
    fn settled_cache_mut(&self) -> sdf::HeldMut<'_, pcp::IndexCache> {
        self.assert_cache_settled(true);
        self.cache.borrow_mut()
    }

    /// Runs one composed-query pass: the graph shared, the cache mutably.
    ///
    /// The arc demands the pass recorded are moved into `demands` before the
    /// borrows release, so the caller can open the demanded layers — which
    /// needs the graph mutably — and run another pass. `demands` is the
    /// caller's reused buffer, so a warmed-up load loop allocates nothing.
    fn query_pass<T>(
        &self,
        query: impl FnOnce(&pcp::LayerView<'_>, &mut pcp::IndexCache) -> Result<T, pcp::QueryError>,
        demands: &mut Vec<pcp::Demand>,
        clips: &mut Vec<String>,
    ) -> Result<T, pcp::QueryError> {
        let layers = self.layers.borrow();
        let view = layers.view()?;
        let mut cache = self.cache.borrow_mut();
        let reported = cache.query_diagnostic_count();
        let result = query(&view, &mut cache);
        cache.swap_pending_loads(demands);
        cache.swap_clip_loads(clips, reported);
        result
    }

    // Authoring access: the graph without a drain.

    /// Applies a change to graph and cache together, both mutably.
    ///
    /// `f` must be closed: no layer authoring, no stage sink, no layer loading,
    /// nothing that can re-enter the stage while both borrows are held. It is
    /// for self-contained work — `pcp::Changes::apply`, cache invalidation,
    /// stack mark-and-sweep. Notification and demand resolution belong after
    /// the call, once the borrows are gone. Establishing the phase is the
    /// caller's job: reconciliation applies a part-applied snapshot through
    /// here, while `apply_mute` drains first.
    fn update_pair<T>(&self, f: impl FnOnce(&mut pcp::LayerGraph, &mut pcp::IndexCache) -> T) -> T {
        let mut layers = self.layers.borrow_mut();
        let mut cache = self.cache.borrow_mut();
        let out = f(&mut layers, &mut cache);
        // A prim composed again tries the targets its dropped index failed
        // to load, as C++ opens a layer afresh at every index rebuild; the
        // other prims that recorded those failures, which compose again too,
        // reach the stage's sinks with the next drain.
        let others = cache.retry_dropped_failures(&mut layers);
        self.discovered.borrow_mut().extend(others);
        out
    }

    /// The layer graph for an authoring path that intentionally tolerates
    /// queued work: a transaction resolving its target, or a sublayer-metadata
    /// edit whose own commit is what queues the next edit. A drain here would
    /// recompose against a half-applied edit.
    pub(super) fn authoring_graph(&self) -> sdf::Held<'_, pcp::LayerGraph> {
        self.layers.borrow()
    }

    // The pending-edit queue.

    /// Appends a committed layer edit for the next drain. A poisoned stage,
    /// which drains nothing, records nothing.
    pub(super) fn record_pending(&self, edit: PendingEdit) {
        self.record(Pending::Edit(edit));
    }

    /// Queue `notice` behind the transactions already committed, and deliver
    /// them all unless a delivery is running, which delivers them in turn.
    pub(super) fn announce(&self, notice: StageNotice, hooks: &dyn CompositionHooks) {
        self.record(Pending::Stage(notice));
        self.process_pending(hooks);
    }

    /// Record that the transaction `generation` began committing to one of
    /// the stage's layers and did not land, for the next drain to report.
    pub(super) fn record_aborted(&self, generation: u64) {
        self.record(Pending::Aborted(generation));
    }

    /// Queues `pending` for the next drain, unless the stage is poisoned.
    fn record(&self, pending: Pending) {
        if self.poisoned.get().is_none() {
            self.pending.borrow_mut().push(pending);
        }
    }

    /// Whether the queue is empty, for the drain's fast path — the check a read
    /// on a clean stage pays before returning.
    pub(super) fn pending_is_empty(&self) -> bool {
        self.pending.borrow().is_empty()
    }

    /// Whether the composition answers for every recorded edit, and a read
    /// can compose against it: none is queued, neither a drain nor a layer
    /// load is part-way through, nothing borrows the composition for a build
    /// or a mute (user code one runs, a resolver resolving an anchor, reads
    /// it; a shared borrow of the layers is a reader holding a layer), and
    /// the stage is not poisoned.
    fn is_settled(&self) -> bool {
        !self.reconciling.get()
            && !self.loading.get()
            && !self.layers.is_borrowed_mut()
            && !self.cache.is_borrowed()
            && self.pending_is_empty()
            && self.poisoned.get().is_none()
    }

    /// [`process_pending`](Self::process_pending) for a fallible read. Fails
    /// with [`sdf::LayerError::Busy`] from inside a composition read or an edit
    /// of one of the stage's layers while edits of them are queued, which stay
    /// queued for the next drain, and from user code a layer load runs (a
    /// resolver, a file format), while the load or the drain it serves has the
    /// stage part-composed, or user code an index build or a mute runs (a
    /// resolver), while it borrows the composition. Fails with
    /// [`pcp::QueryError::Poisoned`] on a poisoned stage.
    pub(super) fn settle(&self, hooks: &dyn CompositionHooks) -> Result<(), pcp::QueryError> {
        self.process_pending(hooks);
        self.check_settled()
    }

    /// Fails with what makes the stage unreadable now: its poisoning, or
    /// the store or composition being held ([`is_settled`](Self::is_settled)).
    fn check_settled(&self) -> Result<(), pcp::QueryError> {
        if let Some(poisoned) = self.poisoned.get() {
            return Err(poisoned.error());
        }
        match self.is_settled() {
            true => Ok(()),
            false => Err(sdf::LayerError::Busy.into()),
        }
    }

    /// Marks a layer load as running user code until the returned guard
    /// drops, unless an enclosing load marked it already.
    fn begin_load(&self) -> Option<sdf::StopRunning<'_>> {
        (!self.loading.replace(true)).then(|| sdf::StopRunning(&self.loading))
    }

    /// Runs `step`, composition that runs user code (a resolver, a file
    /// format), poisoning the stage with `cause` when a panic leaves it
    /// before it returns. The innermost step a panic leaves names the cause.
    /// A layer the step frees drops once it has returned: a sink of the
    /// layer that panics then leaves the stage sound.
    fn guarded<T>(&self, cause: Poisoned, step: impl FnOnce() -> T) -> T {
        let _hold = self.store.hold();
        let mut guard = Unwind {
            poisoned: &self.poisoned,
            cause,
            armed: true,
        };
        let out = step();
        guard.armed = false;
        out
    }

    /// Whether the stage is not poisoned, for an operation that cannot fail:
    /// it panics on a poisoned stage, unless a panic is unwinding already,
    /// when the operation leaves the stage as it is.
    fn sound(&self) -> bool {
        let Some(poisoned) = self.poisoned.get() else {
            return true;
        };
        assert!(thread::panicking(), "{}", poisoned.error());
        false
    }

    /// Whether the stage is poisoned: it records no more edits of its layers.
    pub(super) fn is_poisoned(&self) -> bool {
        self.poisoned.get().is_some()
    }

    /// Takes the queued edits as an owned snapshot, leaving an empty queue.
    ///
    /// The snapshot is owned and the queue borrow is released before it
    /// returns, so what records while it is processed (a layer load's edits,
    /// or a sink's commits during the delivery that follows) lands on the
    /// emptied queue and belongs to the next snapshot, which is what lets
    /// [`process_pending`](Self::process_pending) repeat until the queue stays
    /// empty.
    fn take_pending(&self) -> Vec<Pending> {
        self.pending.take()
    }

    /// Drain the layer edits the stage's recorders queued and drive one
    /// composition recompose per snapshot, delivering the composed
    /// [`CommittedChange`](super::CommittedChange) to the stage sinks. The
    /// deferred counterpart to a layer commit: a recorder queues the edit as
    /// the commit lands, with the layers borrowed, and this runs once they are
    /// released — after each authoring call, and before any composed read. A
    /// no-op when nothing is pending, so a read on a clean stage costs only the
    /// empty check.
    ///
    /// Runs to quiescence: a sink may commit while it is delivered to, and
    /// the drain reconciles and delivers again until nothing is queued. A sink
    /// that commits on every notification never lets it return.
    ///
    /// The drain reconciles into the outbox, then delivers it. A drain made
    /// from inside a delivery (a sink authoring or reading the stage) only
    /// reconciles: its notices wait behind the ones being delivered. Every
    /// sink sees transactions in commit order, and a read inside a sink still
    /// composes with every committed edit. C++ `UsdStage` delivers a
    /// listener's nested edit within the outer notice instead, depth-first.
    ///
    /// A poisoned stage reconciles and delivers nothing: it drops what is
    /// queued.
    pub(super) fn process_pending(&self, hooks: &dyn CompositionHooks) {
        if self.poisoned.get().is_some() {
            self.pending.take();
            self.outbox.take();
            self.discovered.take();
            self.read_roots.take();
            self.deferred.take();
            hooks.reap_sinks();
            return;
        }
        // A mutation's scope delivers nothing, and neither does a drain
        // inside a delivery, which leaves the outbox to it: a read inside
        // either with notices queued has nothing to drain.
        if self.pending_is_empty() && (self.quiet.get() || self.delivering.get() || self.outbox.borrow().is_empty()) {
            // Reclamation a panic kept a delivery's drain from finishing
            // finishes at the next call.
            self.reclaim_deferred(hooks);
            hooks.reap_sinks();
            return;
        }
        // A layer freed while the drain or a delivery runs drops at the end,
        // once nothing is reconciling or delivering.
        let _hold = self.store.hold();
        loop {
            if self.reconcile(true, hooks).is_err() {
                break;
            }
            self.deliver_notices(hooks);
            // A sink can commit while it is delivered to, through a layer
            // handle, and its edit queues for another pass. A nested drain
            // leaves that pass to the delivery it runs inside, and a drain the
            // store blocks, before delivering anything, leaves it to a later one.
            if self.pending_is_empty() || self.delivering.get() {
                break;
            }
        }
        // The outermost drain ends at a boundary: the layers a mutation
        // inside its delivery left go now, and the sinks whose
        // subscriptions ended in it.
        self.reclaim_deferred(hooks);
        hooks.reap_sinks();
    }

    /// Makes the reclamation skipped away from a boundary, unless a drain
    /// this call runs inside, from a layer load, is part-way through. Each
    /// reclaim checks the rest of the boundary itself.
    fn reclaim_deferred(&self, hooks: &dyn CompositionHooks) {
        let deferred = self.deferred.get();
        if self.reconciling.get() || !deferred.any() {
            return;
        }
        self.reclaim_stale_stacks();
        if deferred.unused {
            self.reclaim_unused_layers(hooks, pcp::Reclaim::Unused);
        }
        if deferred.muted {
            self.reclaim_unused_layers(hooks, pcp::Reclaim::Muted);
        }
    }

    /// [`process_pending`](Self::process_pending) at the end of an edit of
    /// the stage's layers, then the reclaim of the layers it left unused:
    /// the boundary an edit ends at.
    pub(super) fn end_edit(&self, hooks: &dyn CompositionHooks) {
        self.process_pending(hooks);
        self.reclaim(hooks, pcp::Reclaim::Unused);
    }

    /// Holds layer reclaims until the returned guard drops, for a run of
    /// edits a departing layer must not interrupt (an undo replaying one
    /// step's transactions): what they leave unused is reclaimed after. A
    /// hold nested in another leaves it to the outer one to end.
    pub(super) fn hold_reclaims(&self) -> Option<sdf::StopRunning<'_>> {
        (!self.reclaims_held.replace(true)).then(|| sdf::StopRunning(&self.reclaims_held))
    }

    /// Opens a mutation's scope, until the returned guard drops: no notice
    /// is delivered in it, since a sink would see the mutation half-done,
    /// its load rules read but not yet installed, or a notice queued behind
    /// an edit committed after it. The layers it frees drop once it ends,
    /// outside every borrow it took, and the drop then delivers what the
    /// mutation queued ([`process_pending`](Self::process_pending)), on
    /// every way out of it.
    // TODO(perf): the hold keeps `LayerStore::insert`'s sweep from reusing
    // the slots of layers freed within the scope.
    pub(super) fn quiet<'a>(&'a self, hooks: &'a dyn CompositionHooks) -> Quiet<'a> {
        let hold = self.store.hold();
        Quiet {
            composition: self,
            hooks,
            quiet: (!self.quiet.replace(true)).then(|| sdf::StopRunning(&self.quiet)),
            hold: Some(hold),
        }
    }

    /// Whether layers may be reclaimed now: stacks may be swept
    /// ([`sweepable`](Self::sweepable)), no delivery runs, whose observers
    /// and sinks would hear a layer depart ahead of the notices queued
    /// before it, and no [hold](Self::hold_reclaims) is in place.
    fn at_boundary(&self) -> bool {
        !self.delivering.get() && !self.reclaims_held.get() && self.sweepable()
    }

    /// Whether no composition operation is part-way: no drain reconciles,
    /// no mutation or layer load runs, no registration scope is open, and
    /// nothing borrows the composition. A delivery is not an operation: its
    /// sinks' reads start their own.
    pub(super) fn is_idle(&self) -> bool {
        !self.quiet.get()
            && !self.reconciling.get()
            && !self.loading.get()
            && !self.layers.is_borrowed()
            && !self.cache.is_borrowed()
            && self.scopes.borrow().is_empty()
    }

    /// Whether the stage's sink set may change now: the composition is
    /// [idle](Self::is_idle), no delivery runs and no edit holds the layers'
    /// store.
    pub(super) fn at_sink_boundary(&self) -> bool {
        self.is_idle() && !self.delivering.get() && self.store.ensure_writable().is_ok()
    }

    /// Whether stacks may be swept now: no layer load is part-way through,
    /// nothing borrows the composition or holds the layers' store, and the
    /// stage is not poisoned. A drain sweeps between its phases, so one
    /// running is left to its caller to rule out.
    fn sweepable(&self) -> bool {
        !self.loading.get()
            && !self.layers.is_borrowed()
            && !self.cache.is_borrowed()
            && self.poisoned.get().is_none()
            && self.store.ensure_writable().is_ok()
    }

    /// The reconciling half of [`process_pending`](Self::process_pending):
    /// compose every recorded outcome and queue its notice, in commit order,
    /// running no user code but the layer loads composition demands.
    ///
    /// Fails with [`sdf::LayerError::Busy`] when blocked: by the store, by a
    /// drain or a layer load already running, or by a borrow of the
    /// composition. The drain's or the load's user code asked for this one,
    /// and what it queued waits for that drain, after its own snapshot, or
    /// for the load's caller; a borrow of the composition keeps it queued for
    /// the next drain. Fails with [`pcp::QueryError::Poisoned`] on a poisoned
    /// stage, which reconciles nothing; a panic out of the drain poisons it.
    ///
    /// With `outer`, a drain the stage's caller starts, it settles what it
    /// drops, and a reload among the edits it takes first retries the failed
    /// loads. A reload the drain's own loads commit later does not: such an
    /// edit is committed before the failure its load records.
    pub(super) fn reconcile(&self, outer: bool, hooks: &dyn CompositionHooks) -> Result<(), pcp::QueryError> {
        if let Some(poisoned) = self.poisoned.get() {
            return Err(poisoned.error());
        }
        if self.reconciling.get() || self.loading.get() || self.layers.is_borrowed() || self.cache.is_borrowed() {
            return Err(sdf::LayerError::Busy.into());
        }
        hooks.match_interests();
        // No layer is freed, and so no sink of one runs, while transactions
        // are applied: a freed layer's sink could commit and be reconciled
        // ahead of the snapshot.
        let _hold = self.store.hold();
        self.reconciling.set(true);
        let _reconciling = sdf::StopRunning(&self.reconciling);
        // A drain the stage's caller starts a settlement round; one a read's
        // loads need does not.
        if outer {
            self.begin_round();
        }
        self.guarded(Poisoned::Compose, || self.drain(outer, hooks))
    }

    /// Reconciles snapshots of the queue until it stays empty, for
    /// [`reconcile`](Self::reconcile).
    fn drain(&self, outer: bool, hooks: &dyn CompositionHooks) -> Result<(), pcp::QueryError> {
        // A drain the stage's caller starts settles what it drops. One a
        // read's loads need leaves that to the read, which settles after its
        // passes, so its parked demands stay the cache's through this drain.
        let settles = outer;
        let mut retry = outer;
        while !self.pending_is_empty() {
            // A drain reads, and may load, the stage's layers. From inside a
            // composition read or an edit of one of them it would find the
            // store held, so the edits stay queued for a later drain: a
            // fallible read then fails with `Busy` (`Stage::settle`), and a
            // settled access panics (`assert_settled`) before it answers from
            // stale composition.
            self.store.ensure_writable()?;
            let mut drained: VecDeque<Pending> = self.take_pending().into();
            self.snapshots.set(self.snapshots.get() + 1);
            let edited = drained.iter().any(|pending| matches!(pending, Pending::Edit(_)));
            // A reload reconsiders the recorded load failures, after its
            // transactions are applied (C++ `PcpCache::Reload`, its
            // `DidMaybeFixAsset`); another edit retries only what the prims
            // it composes again name ([`pcp::IndexCache::retry_dropped_failures`]),
            // and the failed sublayers after a `subLayers` or
            // `expressionVariables` edit (below).
            // Only the first snapshot of a drain the caller starts retries:
            // edits the drain's own loads commit do not.
            // A package that changed what it holds may hold an asset that
            // failed to load before, so it retries as a reload does.
            let reloaded = drained.iter().any(|pending| {
                matches!(pending, Pending::Edit(edit)
                    if edit.changes.did_reload_content() || edit.changes.did_change_package())
            });
            let retries = mem::take(&mut retry) && reloaded;
            // What operations found since the last drain is reported with
            // what this snapshot finds, after its transactions, less what
            // their notices cover, with what reads discovered.
            let mut found = self.discovered.take();
            let mut roots = self.read_roots.take();
            let mut covered = Covering::default();
            let mut retries_sublayers = false;
            // The snapshot owns the work its transactions queue, and the
            // transactions it settles together are these.
            let snapshot = self.open_scope(Target::Snapshot);
            let mut edits = Vec::new();
            while let Some(group) = next_group(&mut drained) {
                match group {
                    Group::Aborted(generation) => {
                        hooks.observe_abort(generation);
                        if hooks.delivers() {
                            self.enqueue(Notice::Aborted(generation));
                        }
                    }
                    Group::Stage(mut notice) if notice.reaches(hooks) => {
                        // What operations found, and the roots reads
                        // discovered, are told ahead of a notice naming
                        // every prototype, as a mutation tells them ahead of
                        // its own ([`mark`](Self::mark)), less what the
                        // notices before it name a change of. A prototype
                        // root found is kept, as at the snapshot's end.
                        if let StageNotice::Objects(Cause::Interpolation, _) = notice {
                            found.extend(self.discovered.take());
                            found.extend(self.take_credits(CARRY));
                            found.retain(|path| is_prototype_root(path) || !covered.covers(path));
                            roots.extend(self.read_roots.take());
                            roots.extend(self.take_credits(READ));
                            // A read still open registered its roots before
                            // the notice too: a sink is delivered to between
                            // the read's prims. Its scope stays open for what
                            // it registers next.
                            for reader in self.open_readers() {
                                roots.extend(self.take_credits(reader));
                            }
                            roots.retain(|root| !covered.names(root));
                            let found = mem::take(&mut found);
                            self.report(None, Cause::Found, found, mem::take(&mut roots), hooks);
                        }
                        self.name_prototypes(&mut notice);
                        self.enqueue(Notice::Stage(None, notice));
                    }
                    Group::Stage(_) => {}
                    // A panic applying a transaction poisons the stage,
                    // naming it.
                    Group::Edit(mut group) => {
                        let generation = group[0].generation;
                        edits.push(generation);
                        let apply = || self.apply_change_sets(&mut group, &mut covered, hooks);
                        retries_sublayers |= self.guarded(Poisoned::Apply(generation), apply);
                    }
                }
            }
            // The prims the snapshot dropped settle once its transactions
            // are all applied, so each composes against the layers as the
            // snapshot leaves them, before the stacks they held are swept.
            // Edits their loads commit go to the next snapshot, which settles
            // what is left after it.
            if settles {
                self.settle_work(Settled::Taken, hooks, &mut found);
            }
            // A retry sweeps first itself.
            if retries {
                self.retry(Settled::Taken, hooks);
            } else if edited {
                self.reclaim_stale_stacks();
                // Once the stacks the edits stranded are swept, a variable
                // edit tries the failed sublayer entries of those that
                // remain: it can select a repaired asset again.
                if retries_sublayers {
                    let (demands, forgotten) = self.layers.borrow_mut().retry_failed_sublayers();
                    // A prim whose arc to the same asset recorded its failure
                    // composes again too.
                    if !forgotten.is_empty() {
                        let dropped = self
                            .cache
                            .borrow_mut()
                            .drop_load_failed_indices(|asset| forgotten.contains(asset));
                        found.extend(dropped);
                    }
                    self.resolve_sublayer_demands(demands, hooks, &mut found);
                    if settles {
                        self.settle_work(Settled::Taken, hooks, &mut found);
                    }
                }
            }
            // A drain a read's loads need settles nothing, and leaves its
            // work to the settlement the read runs on with.
            if let Some(owner) = snapshot.close() {
                self.close_snapshot(owner, &edits, &mut covered, &mut found, hooks);
            }
            // What settling the snapshot's work found follows its notices,
            // with what its own composition found, less what they reported.
            // A prototype root is kept: what a read registered stays with
            // what the read found, a later edit covering it or not.
            found.extend(self.discovered.take());
            found.retain(|path| is_prototype_root(path) || !covered.covers(path));
            let cause = match edits.is_empty() {
                true => Cause::Found,
                false => Cause::Settlement(edits),
            };
            // A root the snapshot's notices name a change of, a retirement
            // among them, is told there, ahead of this notice: it is no
            // discovery after it.
            roots.extend(self.read_roots.take());
            roots.retain(|root| !covered.names(root));
            self.report(None, cause, found, roots, hooks);
            self.settle_follow_ups(hooks);
        }
        Ok(())
    }

    /// Opens a registration scope whose registrations are reported in
    /// `target`, while a sink listens ([`listen`](Self::listen)), and
    /// records the work queued from here on for its owner. `None` while no
    /// sink listens, or while the cache is borrowed, when the operation
    /// fails as busy before it composes anything.
    fn open_scope(&self, target: Target) -> Scope<'_> {
        let owner = (self.listening.get() && !self.cache.is_borrowed()).then(|| {
            let owner = self.new_owner(target);
            self.scopes.borrow_mut().push(owner);
            self.cache.borrow_mut().set_owner(Some(owner));
            owner
        });
        Scope {
            composition: self,
            owner,
        }
    }

    /// Abandons `owner`'s scope, which an early return or a panic left
    /// unclosed: its work, and the roots credited to it, go to the scope it
    /// was opened in, or to [`CARRY`] once none is open ([`READ`] for a
    /// read's), which report them.
    /// A temporary scope's rules end, and what it registered stays private
    /// ([`end_temporary`](Self::end_temporary)). Each borrow is only tried:
    /// a panic may have left one held, and this runs as it unwinds.
    fn abandon(&self, owner: pcp::Owner) {
        if !self.listening.get() {
            return;
        }
        let Ok(mut scopes) = self.scopes.try_borrow_mut() else {
            return;
        };
        scopes.retain(|open| *open != owner);
        let current = scopes.last().copied().unwrap_or(CARRY);
        drop(scopes);
        let target = self
            .targets
            .try_borrow_mut()
            .ok()
            .and_then(|mut targets| targets.remove(&owner));
        let temporary = matches!(target, Some(Target::Discard));
        let heir = match target {
            Some(Target::Discard) => SILENT,
            Some(Target::Found) if current == CARRY => READ,
            _ => current,
        };
        if self.cache.is_borrowed() {
            return;
        }
        let mut cache = self.cache.borrow_mut();
        if current == CARRY {
            cache.end_claims();
        }
        if temporary {
            cache.discard_notifications(owner);
            cache.set_private(None);
        }
        cache.set_owner(Some(current));
        cache.reown(owner, heir);
        if let Ok(mut credited) = self.credited.try_borrow_mut() {
            credited.extend(credits(cache.take_minted()));
            credited.retain(|(_, credit)| !(temporary && *credit == owner));
            for (_, credit) in credited.iter_mut() {
                if *credit == owner {
                    *credit = heir;
                }
            }
        }
    }

    /// Hands out an owner whose registrations are reported in `target`. A
    /// read's ([`Target::Found`]) ranks as [`READ`] does, below every other
    /// owner in a claim ([`pcp::Owner::least`]): an instance that work of a
    /// read and of an edit both cover is the edit's.
    fn new_owner(&self, target: Target) -> pcp::Owner {
        let id = self.owners.get() + 1;
        self.owners.set(id);
        let owner = match target {
            Target::Found => pcp::Owner::least(id),
            _ => pcp::Owner::new(id),
        };
        self.targets.borrow_mut().insert(owner, target);
        owner
    }

    /// Closes `owner`'s scope ([`open_scope`](Self::open_scope)), recording
    /// work for the scope it was opened in, or for [`CARRY`] once none is
    /// open. Returns the roots credited to it, and whether work it owns is
    /// left unsettled ([`leave`](Self::leave)).
    fn close_scope(&self, owner: pcp::Owner) -> (Vec<sdf::Path>, bool) {
        // The last sink left while the scope was open, and the scopes went
        // with it ([`forget_discovered`](Self::forget_discovered)).
        if !self.listening.get() {
            return (Vec::new(), false);
        }
        let (current, outermost) = {
            let mut scopes = self.scopes.borrow_mut();
            // The sinks were all removed and others installed while it was
            // open: the scope went with the first set.
            if !scopes.contains(&owner) {
                return (Vec::new(), false);
            }
            debug_assert_eq!(scopes.last(), Some(&owner), "a scope closes innermost first");
            scopes.retain(|open| *open != owner);
            (scopes.last().copied().unwrap_or(CARRY), scopes.is_empty())
        };
        let remaining = {
            let mut cache = self.cache.borrow_mut();
            cache.set_owner(Some(current));
            if outermost {
                cache.end_claims();
            }
            cache.has_work_of(owner)
        };
        let roots = self.take_credits(owner);
        self.targets.borrow_mut().remove(&owner);
        (roots, remaining)
    }

    /// Closes a drain snapshot's scope: the roots credited to it go to the
    /// commit's notice, and to each interpolation change queued behind it,
    /// when the snapshot settled one transaction, `edits` holding its
    /// generation alone, and to `found`, which its
    /// [`Cause::Settlement`] notice reports, when it settled several
    /// together against the layers as the last of them left them. What work
    /// that outlived its own operation registered goes to `found` too, and
    /// what work a read left registered to the roots reads discovered, while
    /// a sink asks for composed reports.
    fn close_snapshot(
        &self,
        owner: pcp::Owner,
        edits: &[u64],
        covered: &mut Covering,
        found: &mut Vec<sdf::Path>,
        hooks: &dyn CompositionHooks,
    ) {
        let (roots, remaining) = self.close_scope(owner);
        let single = match edits {
            [generation] => Some(*generation),
            _ => None,
        };
        let mut outbox = self.outbox.borrow_mut();
        let committed = single.filter(|_| !roots.is_empty()).and_then(|generation| {
            outbox.iter().position(|notice| {
                matches!(notice, Notice::Committed(notice)
                    if notice.record.generation == generation && notice.payload.is_some())
            })
        });
        match committed {
            Some(at) => {
                // What the commit names covers what settling found beneath.
                for root in &roots {
                    covered.insert(root.clone());
                }
                name_behind(&mut outbox, at + 1, || roots.clone());
                if let Some(Notice::Committed(notice)) = outbox.get_mut(at)
                    && let Some(payload) = Rc::get_mut(notice)
                        .expect("a queued commit is shared only once it goes out")
                        .payload
                        .as_mut()
                {
                    payload.add_resynced(roots);
                }
            }
            None => found.extend(roots),
        }
        drop(outbox);
        found.extend(self.take_credits(CARRY));
        self.keep_read(self.take_credits(READ), hooks);
        if remaining {
            let anchor = single.map_or(Anchor::Back, Anchor::Commit);
            self.leave(owner, anchor, Cause::Settlement(edits.to_vec()));
        }
    }

    /// The owners of the scopes reads opened that are still open
    /// ([`scoped_read`](Self::scoped_read)), outermost first.
    fn open_readers(&self) -> Vec<pcp::Owner> {
        let targets = self.targets.borrow();
        (self.scopes.borrow().iter())
            .filter(|owner| matches!(targets.get(owner), Some(Target::Found)))
            .copied()
            .collect()
    }

    /// Takes the roots the cache credited to `owner` since they were last
    /// taken.
    fn take_credits(&self, owner: pcp::Owner) -> Vec<sdf::Path> {
        let mut credited = self.credited.take();
        let minted = self.cache.borrow_mut().take_minted();
        credited.reserve(minted.len());
        credited.extend(credits(minted));
        let (taken, kept): (Vec<_>, Vec<_>) = credited.into_iter().partition(|(_, credit)| *credit == owner);
        self.credited.replace(kept);
        taken.into_iter().map(|(root, _)| root).collect()
    }

    /// Hands the work `owner` left unsettled on: to a follow-up of `cause`
    /// behind its notice at `anchor` while an enclosing operation runs on,
    /// which may settle it, and to [`CARRY`] once no scope is open.
    fn leave(&self, owner: pcp::Owner, anchor: Anchor, cause: Cause) {
        if self.scopes.borrow().is_empty() {
            self.cache.borrow_mut().reown(owner, CARRY);
            return;
        }
        let follow = self.new_owner(Target::FollowUp(anchor, cause));
        self.cache.borrow_mut().reown(owner, follow);
        self.follow_ups.borrow_mut().push(follow);
    }

    /// Queues the notice of each follow-up whose work settled, and, once no
    /// scope is open, of every follow-up, what is left of its work going to
    /// [`CARRY`]. What [`CARRY`] registered joins what operations found, and
    /// what [`READ`] registered the roots reads discovered, each while a sink
    /// asks for composed reports.
    fn settle_follow_ups(&self, hooks: &dyn CompositionHooks) {
        if !self.listening.get() {
            return;
        }
        let returned = self.scopes.borrow().is_empty();
        let follow_ups = self.follow_ups.take();
        let mut waiting = Vec::new();
        for follow in follow_ups {
            let remaining = self.cache.borrow().has_work_of(follow);
            if remaining && !returned {
                waiting.push(follow);
                continue;
            }
            if remaining {
                self.cache.borrow_mut().reown(follow, CARRY);
            }
            let roots = self.take_credits(follow);
            let (anchor, cause) = match self.targets.borrow_mut().remove(&follow) {
                Some(Target::FollowUp(anchor, cause)) => (anchor, cause),
                _ => (Anchor::Back, Cause::Settlement(Vec::new())),
            };
            if !roots.is_empty() && hooks.wants_objects() {
                self.insert_after(anchor, StageNotice::objects(cause, roots, Vec::new()));
            }
        }
        self.follow_ups.borrow_mut().extend(waiting);
        let carried = self.take_credits(CARRY);
        self.discover(carried, hooks);
        self.keep_read(self.take_credits(READ), hooks);
    }

    /// Queues `notice` behind `anchor` in the outbox.
    fn insert_after(&self, anchor: Anchor, notice: StageNotice) {
        if self.poisoned.get().is_some() {
            return;
        }
        let outbox = self.outbox.borrow();
        // A commit's notices, its record, its report and the follow-ups
        // queued behind it, whether still queued or going out, stand
        // together: the notice goes behind the last of them.
        let (at, generation) = match anchor {
            Anchor::Commit(generation) => {
                let at = outbox
                    .iter()
                    .rposition(|queued| match queued {
                        Notice::Committed(committed) => committed.record.generation == generation,
                        Notice::Stage(anchor, _) => *anchor == Some(generation),
                        Notice::Outgoing(outgoing, _) => outgoing.generation() == Some(generation),
                        Notice::Aborted(_) => false,
                    })
                    .map_or(outbox.len(), |at| at + 1);
                (at, Some(generation))
            }
            Anchor::Back => (outbox.len(), None),
        };
        drop(outbox);
        self.place(at, generation, notice);
    }

    /// Opens a scope for a walk under temporary load rules
    /// (`Stage::find_loadable`): every registration it makes is credited to
    /// it and kept private ([`pcp::IndexCache::set_private`]), and walks
    /// other owners queued wait until it ends
    /// ([`end_temporary`](Self::end_temporary)). The structural work an
    /// earlier such scope left to restore the population ([`SILENT`]) is the
    /// new scope's until it ends: settled under its rules, it registers
    /// privately too. The walks [`SILENT`] queued for the roots it made
    /// public stay its own.
    pub(super) fn begin_temporary(&self) -> Scope<'_> {
        let scope = self.open_scope(Target::Discard);
        if let Some(owner) = scope.owner {
            let mut cache = self.cache.borrow_mut();
            cache.set_private(Some(owner));
            cache.reown_structural(SILENT, owner);
        }
        scope
    }

    /// Ends `owner`'s temporary scope ([`begin_temporary`](Self::begin_temporary)),
    /// once the original rules are restored and what the swaps dropped has
    /// settled: its notification work is dropped, and the structural work
    /// it left goes to [`SILENT`], which restores the population and
    /// reports only the roots it makes public.
    pub(super) fn end_temporary(&self, scope: Scope<'_>, hooks: &dyn CompositionHooks) {
        let Some(owner) = scope.close() else {
            return;
        };
        {
            let mut cache = self.cache.borrow_mut();
            cache.discard_notifications(owner);
            cache.set_private(None);
        }
        let (_, remaining) = self.close_scope(owner);
        if remaining {
            self.cache.borrow_mut().reown(owner, SILENT);
        }
        self.settle_follow_ups(hooks);
    }

    /// Starts a settlement round, at a drain or a mutation the stage's caller
    /// makes: a prim whose settling failed before is tried again in it.
    fn begin_round(&self) {
        self.cache.borrow_mut().begin_round();
    }

    /// Settles the work set: each prim an invalidation dropped is composed
    /// again or shown to be gone ([`pcp::IndexCache::settle_pass`]), in the
    /// current round, loading what that demands. A store a composition read or
    /// an edit holds leaves the rest for a later settlement; a failure settling
    /// a prim is recorded on it. Does nothing while
    /// [suspended](Self::suspend_settling).
    ///
    /// Under [`Settled::Taken`] it stops for edits its loads commit
    /// ([`Interrupted::NewWork`]), which the drain it runs inside applies
    /// first. Under [`Settled::Required`] edits loads the caller ran before
    /// it committed are reconciled first. What its loads drop joins `found`.
    fn settle_work(&self, settled: Settled, hooks: &dyn CompositionHooks, found: &mut Vec<sdf::Path>) {
        if self.suspended.get() || !self.cache.borrow().has_work() {
            return;
        }
        if settled == Settled::Required && !self.pending_is_empty() && self.reconcile(false, hooks).is_err() {
            return;
        }
        // Edits its loads committed come first: the drain applies them, and
        // the snapshot after settles what is left.
        let settled_once = self.fixpoint(|view, cache| cache.settle_pass(view), settled, hooks, found);
        if matches!(settled_once, Err(Interrupted::NewWork)) {
            return;
        }
        // The prims and anchors settling composed again retry what they
        // failed to load: their failures are forgotten, and the prims a
        // retry dropped again settle once more, now opening their targets.
        let others = self.update_pair(|graph, cache| cache.retry_dropped_failures(graph));
        found.extend(others);
        if self.cache.borrow().has_work() {
            let _ = self.fixpoint(|view, cache| cache.settle_pass(view), settled, hooks, found);
        }
    }

    /// Settles the work set on a settled stage, for a caller whose own
    /// change dropped prims (a walk under rules it swapped), reporting what
    /// the settling's loads find.
    pub(super) fn settle_now(&self, hooks: &dyn CompositionHooks) {
        let mut found = Vec::new();
        self.guarded(Poisoned::Compose, || {
            self.settle_work(Settled::Required, hooks, &mut found);
        });
        self.discover(found, hooks);
    }

    /// Delivers what operations outside a drain found
    /// ([`discover`](Self::discover)) as a [`Cause::Found`] notice, ahead
    /// of the notices of the edits pending, which were committed after it:
    /// a boundary the stage's caller chooses. Inside a delivery the notice
    /// waits behind the ones being delivered.
    ///
    /// Fails with [`sdf::LayerError::Busy`], doing nothing, where it could not
    /// deliver everything: while a composition read or an edit holds the
    /// layers' store, a mutation, a drain or a layer load runs, or the
    /// composition is borrowed. Fails with [`pcp::QueryError::Poisoned`] on a
    /// poisoned stage, which delivers nothing.
    ///
    /// A sink can read during the delivery and find what the flush had
    /// already taken, so the flush runs again while anything is left: each
    /// pass delivers what the sinks found during the one before. A later pass
    /// that fails with `Busy` ends the flush with `Ok`, what is left waiting
    /// for the next delivery ([`has_undelivered`](Self::has_undelivered)
    /// still holds), and a pass that poisons the stage fails with
    /// [`pcp::QueryError::Poisoned`]. Called from a sink, it makes one pass,
    /// whose notice waits behind the ones being delivered.
    pub(super) fn flush(&self, hooks: &dyn CompositionHooks) -> Result<(), pcp::QueryError> {
        self.flush_pass(hooks)?;
        loop {
            if let Some(poisoned) = self.poisoned.get() {
                return Err(poisoned.error());
            }
            if self.delivering.get() || !self.has_undelivered() {
                return Ok(());
            }
            match self.flush_pass(hooks) {
                Err(error) if error.is_busy() => return Ok(()),
                result => result?,
            }
        }
    }

    /// One pass of [`flush`](Self::flush), failing where it does.
    fn flush_pass(&self, hooks: &dyn CompositionHooks) -> Result<(), pcp::QueryError> {
        if let Some(poisoned) = self.poisoned.get() {
            return Err(poisoned.error());
        }
        self.store.ensure_writable()?;
        if self.quiet.get()
            || self.reconciling.get()
            || self.loading.get()
            || self.layers.is_borrowed()
            || self.cache.is_borrowed()
        {
            return Err(sdf::LayerError::Busy.into());
        }
        // What operations found predates every edit queued, so its notice
        // goes ahead of theirs. The edits are reconciled first, so what
        // survived its operation settles against the layers they leave, in
        // a round of its own, and is reported with what was found.
        let at = self.outbox.borrow().len();
        let mut found = self.discovered.take();
        let mut roots = self.read_roots.take();
        found.extend(self.take_credits(CARRY));
        roots.extend(self.take_credits(READ));
        // The work operations left is the flush's from here on: what
        // settling it registers goes out in the flush's notice, settled by
        // the drain or after it, the work reads left as discoveries. That
        // work keeps the rank of [`READ`]'s, below every other owner's.
        let scope = self.open_scope(Target::Mutation);
        let reader = scope.owner.map(|owner| {
            let reader = self.new_owner(Target::Found);
            let mut cache = self.cache.borrow_mut();
            cache.reown(CARRY, owner);
            cache.reown(READ, reader);
            reader
        });
        if !self.pending_is_empty()
            && let Err(error) = self.reconcile(true, hooks)
        {
            // What was found waits for the next delivery, while a sink asks
            // for composed reports.
            roots.extend(reader.map(|reader| self.end_reader(reader)).unwrap_or_default());
            self.discover(found, hooks);
            self.keep_read(roots, hooks);
            return Err(error);
        }
        if self.listening.get() {
            self.begin_round();
            self.guarded(Poisoned::Compose, || {
                self.settle_work(Settled::Required, hooks, &mut found);
            });
        }
        if let Some(owner) = scope.close() {
            self.close_mutation(owner, &Cause::Found, &mut found);
        }
        if let Some(reader) = reader {
            roots.extend(self.end_reader(reader));
        }
        self.settle_follow_ups(hooks);
        found.extend(self.discovered.take());
        roots.extend(self.read_roots.take());
        if !(found.is_empty() && roots.is_empty()) && hooks.wants_objects() {
            self.queue_at(at, StageNotice::objects(Cause::Found, found, roots), hooks);
        }
        self.process_pending(hooks);
        Ok(())
    }

    /// Whether a [`flush`](Self::flush) has anything to deliver: an edit
    /// pending, or what reads or operations found since the last delivery.
    pub(super) fn has_undelivered(&self) -> bool {
        !self.pending_is_empty()
            || !self.discovered.borrow().is_empty()
            || !self.read_roots.borrow().is_empty()
            || self
                .credited
                .borrow()
                .iter()
                .any(|(_, owner)| [CARRY, READ].contains(owner))
    }

    /// Ends `reader`, the owner a [`flush`](Self::flush) holds the work
    /// reads left under while it settles: returns the roots credited to it,
    /// and hands what is left of its work back to [`READ`].
    fn end_reader(&self, reader: pcp::Owner) -> Vec<sdf::Path> {
        self.targets.borrow_mut().remove(&reader);
        let roots = self.take_credits(reader);
        let mut cache = self.cache.borrow_mut();
        if cache.has_work_of(reader) {
            cache.reown(reader, READ);
        }
        roots
    }

    /// Drops what operations found for no sink to hear, and the record of
    /// who the work is reported for: the last sink asking for composed
    /// reports left.
    pub(super) fn forget_discovered(&self) {
        self.discovered.take();
        self.read_roots.take();
        self.listening.set(false);
        self.scopes.take();
        self.targets.take();
        self.credited.take();
        self.follow_ups.take();
        self.cache.borrow_mut().forget_owners();
    }

    /// Records the work queued from here on for who it is reported for,
    /// and credits the prototypes settling it registers
    /// ([`pcp::IndexCache::set_owner`]): a sink asking for composed reports
    /// was installed.
    pub(super) fn listen(&self) {
        if !self.listening.replace(true) {
            self.cache.borrow_mut().set_owner(Some(CARRY));
        }
    }

    /// Sets whether settling a change composes its resynced subtrees for
    /// the prototypes they hold ([`pcp::IndexCache::set_complete`]): on
    /// while an installed sink asks for every one
    /// ([`Interests::PROTOTYPES`](crate::usd::Interests::PROTOTYPES)).
    /// Called while the composition is [idle](Self::is_idle), since
    /// switching it off drops the walks queued.
    pub(super) fn set_complete(&self, complete: bool) {
        let mut cache = self.cache.borrow_mut();
        if cache.is_complete() != complete {
            cache.set_complete(complete);
        }
    }

    /// Records `found`, what an operation outside a drain (a read, a
    /// mutation's own loads) dropped that no notice carries, for the next
    /// drain to report. Nothing is kept with no sink to tell.
    fn discover(&self, found: Vec<sdf::Path>, hooks: &dyn CompositionHooks) {
        if hooks.wants_objects() {
            self.discovered.borrow_mut().extend(found);
        }
    }

    /// Keeps `roots`, prototype roots reads composed, for the next notice to
    /// report as discoveries. Nothing is kept with no sink to tell.
    fn keep_read(&self, roots: Vec<sdf::Path>, hooks: &dyn CompositionHooks) {
        if hooks.wants_objects() {
            self.read_roots.borrow_mut().extend(roots);
        }
    }

    /// Queues what operations found ([`discover`](Self::discover)) as a
    /// [`Cause::Found`] notice behind every notice queued.
    fn report_discovered(&self, hooks: &dyn CompositionHooks) {
        let found = self.discovered.take();
        self.report(None, Cause::Found, found, self.read_roots.take(), hooks);
    }

    /// Queues the notice of `cause` naming `found`, the subtrees an
    /// operation resynced, and `discovered`, the prototype roots reads
    /// composed, at `mark` ([`queue_at`](Self::queue_at)), or behind every
    /// notice queued with none. Nothing is queued when it names nothing, or
    /// with no sink to tell.
    fn report(
        &self,
        mark: Option<usize>,
        cause: Cause,
        found: Vec<sdf::Path>,
        discovered: Vec<sdf::Path>,
        hooks: &dyn CompositionHooks,
    ) {
        if (found.is_empty() && discovered.is_empty()) || !hooks.wants_objects() {
            return;
        }
        let notice = StageNotice::objects(cause, found, discovered);
        match mark {
            Some(mark) => self.queue_at(mark, notice, hooks),
            None => self.enqueue(Notice::Stage(None, notice)),
        }
    }

    /// Queues `notice` behind every notice queued, but for a composed
    /// report left empty once what no sink may hear is dropped.
    fn enqueue(&self, notice: Notice) {
        match notice {
            Notice::Stage(anchor, notice) => {
                let at = self.outbox.borrow().len();
                self.place(at, anchor, notice);
            }
            notice => self.outbox.borrow_mut().push_back(notice),
        }
    }

    /// Queues `notice`, a change to the stage no layer edit made, at position
    /// `at` in the outbox, or at its back when `at` lies past it. `anchor` is
    /// the generation of the commit a follow-up queues it behind. What no
    /// sink may hear is dropped from the notice first, and a composed report
    /// left empty is not queued. Each interpolation change behind it names
    /// the prototype roots it names.
    fn place(&self, at: usize, anchor: Option<u64>, mut notice: StageNotice) {
        self.hide_private(&mut notice);
        if notice.is_empty() {
            return;
        }
        let mut outbox = self.outbox.borrow_mut();
        let at = at.min(outbox.len());
        name_behind(&mut outbox, at, || prototype_roots(&notice));
        outbox.insert(at, Notice::Stage(anchor, notice));
    }

    /// Names, beside the stage namespace an interpolation change resyncs,
    /// each prototype's: the roots registered once the transactions queued
    /// before it are applied. A prototype no sink has been told of is
    /// dropped as [`enqueue`](Self::enqueue) drops it. Runs in a drain,
    /// which [`reconcile`](Self::reconcile) starts only with the cache
    /// unborrowed and which holds no borrow of it between transactions.
    fn name_prototypes(&self, notice: &mut StageNotice) {
        let StageNotice::Objects(Cause::Interpolation, payload) = notice else {
            return;
        };
        debug_assert!(!self.cache.is_borrowed_mut(), "a drain names the prototypes");
        let mut subtrees = vec![sdf::Path::abs_root()];
        subtrees.extend(self.cache.borrow().prototypes());
        **payload = Payload::structural(subtrees);
    }

    /// Drops from `notice` the paths in the namespace of a prototype no
    /// sink has been told of ([`pcp::IndexCache::is_private`]).
    fn hide_private(&self, notice: &mut StageNotice) {
        let StageNotice::Objects(_, payload) = notice else {
            return;
        };
        if self.cache.is_borrowed_mut() {
            return;
        }
        let cache = self.cache.borrow();
        if cache.has_private() {
            payload.hide(|path| cache.is_private(path));
        }
    }

    /// Opens a mutation's notice: queues what operations found before it
    /// ([`discover`](Self::discover)) as a [`Cause::Found`] notice, and
    /// returns the outbox's length, the mark its own notice goes at
    /// ([`queue_at`](Self::queue_at)).
    fn mark(&self, hooks: &dyn CompositionHooks) -> usize {
        self.report_discovered(hooks);
        self.outbox.borrow().len()
    }

    /// Joins `joined`, a layer an edit just sublayered, to the stage, then
    /// delivers the edit's notifications: its sinks then compose the layer
    /// given here, not a copy read from its file. The anchors whose clip
    /// sets read it are reported.
    pub(super) fn join_edited(
        &self,
        joined: sdf::LoadedLayer,
        committed: sdf::Committed,
        hooks: &dyn CompositionHooks,
    ) {
        let mut found = Vec::new();
        self.intern_layer(joined, hooks, &mut found);
        self.discover(found, hooks);
        self.deliver(committed, hooks);
    }

    /// Suspends settling until the returned guard drops, for a walk that
    /// composes under load rules it swapped in for itself: the prims the swap
    /// dropped settle under the rules restored.
    /// A suspension nested in another leaves it to the outer one to end.
    pub(super) fn suspend_settling(&self) -> Option<sdf::StopRunning<'_>> {
        (!self.suspended.replace(true)).then(|| sdf::StopRunning(&self.suspended))
    }

    /// Retries the failed loads ([`retry`](Self::retry)) as a mutation of
    /// its own: an explicit retry, or a reload no edit reached.
    pub(super) fn retry_failed_loads(&self, hooks: &dyn CompositionHooks) {
        if !self.sound() {
            return;
        }
        self.begin_round();
        let _quiet = self.quiet(hooks);
        self.guarded(Poisoned::Compose, || self.retry(Settled::Required, hooks));
    }

    /// Forgets the recorded load failures (C++ `PcpChanges::DidMaybeFixAsset`
    /// and `DidMaybeFixSublayer`), so a target or sublayer that failed to load
    /// may load now: the prims whose indices reported one compose again, and
    /// each failed sublayer entry is demanded again, a repaired one loading
    /// and a still-broken one recording the same diagnostic. The stage's
    /// sinks hear what this resyncs, its settling included
    /// ([`Cause::LoadsRetried`]), at the next delivery.
    fn retry(&self, settled: Settled, hooks: &dyn CompositionHooks) {
        // A held store could open nothing, and the failures cleared here
        // would be retried no more.
        if self.store.ensure_writable().is_err() {
            return;
        }
        // The prims a retry drops are reported even when the memo was empty:
        // an edit the retry rides on may have forgotten their failures.
        self.layers.borrow_mut().clear_failed_loads();
        self.retries.set(self.retries.get() + 1);
        let mark = self.mark(hooks);
        // A retry inside a drain is that snapshot's own work.
        let scope = (settled == Settled::Required).then(|| self.open_scope(Target::Mutation));
        let mut again = self.cache.borrow_mut().drop_load_failed_indices(|_| true);
        // The sweep goes first: it retires a reclaimed stack's failure
        // diagnostics, so the requeue never demands a sublayer for a stack
        // nothing uses.
        self.reclaim_stale_stacks();
        let requeued = self.layers.borrow().requeue_failed_sublayers();
        self.resolve_sublayer_demands(requeued, hooks, &mut again);
        self.settle_work(settled, hooks, &mut again);
        // The stacks the settled prims released are swept too.
        self.reclaim_stale_stacks();
        again.extend(self.discovered.take());
        if let Some(owner) = scope.and_then(Scope::close) {
            self.close_mutation(owner, &Cause::LoadsRetried, &mut again);
        }
        self.report(Some(mark), Cause::LoadsRetried, again, Vec::new(), hooks);
        self.settle_follow_ups(hooks);
    }

    /// How many times the failed loads were retried
    /// ([`retry`](Self::retry)), so a caller can tell whether a drain
    /// retried them.
    pub(super) fn retries(&self) -> u64 {
        self.retries.get()
    }

    /// The delivering half of [`process_pending`](Self::process_pending): hand
    /// the outbox to the stage's sinks in order. A no-op while a delivery is
    /// running, which picks up what was added. A sink that panics leaves the
    /// notices after it for the next delivery: the notice it panicked in
    /// goes on to the sinks after it, then the rest. A transaction's composed
    /// report is queued right behind its record as the record goes out.
    ///
    /// Delivers nothing while an edit or a composition read holds the
    /// layers' store, where a sink could not edit them: the notices, and the
    /// cursor of one a panic left part-way out, wait for a later delivery.
    fn deliver_notices(&self, hooks: &dyn CompositionHooks) {
        if self.quiet.get() || self.store.ensure_writable().is_err() || self.delivering.replace(true) {
            return;
        }
        // A sink can drop a layer's last handle; the layer is freed once the
        // delivery is over. Declared before the running flag, so the flag is
        // cleared first and a drain a freed layer's sink starts delivers.
        let _hold = self.store.hold();
        let _running = sdf::StopRunning(&self.delivering);
        loop {
            // A sink that poisons the stage, catching the panic, ends the
            // delivery: a poisoned stage delivers nothing more.
            if self.poisoned.get().is_some() {
                self.outbox.take();
                self.cursor.set(0);
                break;
            }
            let mut outbox = self.outbox.borrow_mut();
            let (outgoing, serial) = match outbox.pop_front() {
                // A notice going out stays queued until every sink has heard
                // it.
                Some(Notice::Outgoing(outgoing, serial)) => {
                    outbox.push_front(Notice::Outgoing(outgoing.clone(), serial));
                    (outgoing, serial)
                }
                Some(notice) => {
                    let (first, then) = notice.into_outgoing().expect("a queued notice is not going out");
                    for outgoing in then.into_iter().chain([first]) {
                        self.serials.set(self.serials.get() + 1);
                        outbox.push_front(Notice::Outgoing(outgoing, self.serials.get()));
                    }
                    continue;
                }
                None => break,
            };
            drop(outbox);
            hooks.deliver(&outgoing, &self.cursor);
            let mut outbox = self.outbox.borrow_mut();
            // A sink that poisons the stage took the outbox with it. Nothing
            // queues ahead of a notice going out, and delivery does not nest,
            // so the cursor is this notice's until it leaves the front.
            if matches!(outbox.front(), Some(Notice::Outgoing(_, queued)) if *queued == serial) {
                outbox.pop_front();
                self.cursor.set(0);
            }
        }
    }

    /// Closes the scope of a mutation of `cause`, its roots joining `found`,
    /// what its notice reports. The work it left survives the mutation
    /// ([`leave`](Self::leave)).
    fn close_mutation(&self, owner: pcp::Owner, cause: &Cause, found: &mut Vec<sdf::Path>) {
        let (roots, remaining) = self.close_scope(owner);
        found.extend(roots);
        if remaining {
            self.leave(owner, Anchor::Back, cause.clone());
        }
    }

    /// Registers every prototype the stage's population holds: a walk from
    /// the pseudo-root into every prototype namespace it reaches
    /// ([`register_instances`](Self::register_instances)). What its loads
    /// drop, and the prototypes it mints, reach the stage's sinks at the
    /// next delivery. Returns the population epoch the answer holds at.
    pub(super) fn discover_prototypes(&self, hooks: &dyn CompositionHooks) -> Result<u64, pcp::QueryError> {
        self.scoped_read(hooks, |found| self.register_instances(hooks, found))
    }

    /// Runs `read`, which leaves what its loads drop in the vector it is
    /// handed, inside a scope of its own when no operation is open: what it
    /// registers goes out with what it found, at the next delivery. A read
    /// inside an operation is the operation's.
    fn scoped_read<T>(&self, hooks: &dyn CompositionHooks, read: impl FnOnce(&mut Vec<sdf::Path>) -> T) -> T {
        let outermost = self.scopes.borrow().is_empty();
        let scope = outermost.then(|| self.open_scope(Target::Found));
        let mut found = Vec::new();
        let result = read(&mut found);
        // The prototypes the read itself announced are its discoveries, and
        // so are those the work it left registers once it settles ([`READ`]).
        if let Some(owner) = scope.and_then(Scope::close) {
            let (roots, remaining) = self.close_scope(owner);
            if remaining {
                self.cache.borrow_mut().reown(owner, READ);
            }
            self.keep_read(roots, hooks);
            self.settle_follow_ups(hooks);
        }
        // A read delivers nothing.
        self.discover(found, hooks);
        result
    }

    /// Registers every instance the stage's population holds, walking from
    /// the pseudo-root, then through each prototype namespace it reaches
    /// for the instances nested in it. What its loads drop joins `found`.
    /// Returns the population epoch the answer holds at.
    ///
    /// The walk takes the steps stage traversal takes, so mask, activeness,
    /// and the stop at instances cannot drift from it: it reads only
    /// populated prims, so nothing below an inactive one is composed or
    /// loaded, and stops at each instance, whose subtree belongs to its
    /// prototype. The stage namespace is walked before any prototype
    /// namespace, and the namespaces in the order they were reached, so
    /// prototypes mint in the order the walk reaches their instances.
    ///
    /// Each prim is one settled read, against the cache, so a prim's own
    /// loads settle before its children are read, but the walk as a whole
    /// does not: a demand raised late can install a layer whose invalidation
    /// drops prototypes and child names the walk already consumed (a demanded
    /// layer that introduces relocates, or one whose own `${VAR}` sublayer
    /// resolves afterwards, both reach `IndexCache::invalidate_layers`). The
    /// walk restarts whenever the population epoch moved, so its answer is
    /// one coherent population. That terminates for the same reason the
    /// loader's own fixpoints do: a restart means a demanded layer was
    /// installed, and each pass settles at least one previously unsettled
    /// target, of which there are finitely many.
    ///
    /// Each namespace composes ahead of its walk, a level at a time, on the
    /// thread pool when it has threads to share them
    /// ([`pcp::IndexCache::prefetch`]); the walk then reads what composed.
    fn register_instances(
        &self,
        hooks: &dyn CompositionHooks,
        found: &mut Vec<sdf::Path>,
    ) -> Result<u64, pcp::QueryError> {
        loop {
            let epoch = self.cache.borrow().population_epoch();
            let mut seen = sdf::PathSet::default();
            let mut prototypes = Vec::new();
            let mut queue = VecDeque::from([sdf::Path::abs_root()]);
            // A prototype's namespace can hold further instances, each minting
            // a prototype to walk in turn; `seen` bounds the fixpoint however
            // the composition nests.
            while let Some(root) = queue.pop_front() {
                if tf::par::is_parallel() {
                    self.settle_pending(hooks)?;
                    self.read(
                        |g, c| {
                            c.prefetch(g, &root, pcp::Descent::POPULATED);
                            Ok(())
                        },
                        hooks,
                        found,
                    )?;
                }
                self.walk_instances(root, &mut prototypes, hooks, found)?;
                for prototype in prototypes.drain(..) {
                    if seen.insert(prototype.clone()) {
                        queue.push_back(prototype);
                    }
                }
            }
            if self.cache.borrow().population_epoch() == epoch {
                return Ok(epoch);
            }
        }
    }

    /// [`settle`](Self::settle) when edits are queued or notices wait
    /// outside a delivery, for a read of the walk: one a load of the walk
    /// committed reconciles before the next prim is read, notices a held
    /// store or a panicking sink left go out, and a read with neither does
    /// not start a settlement round. Either way a poisoned or busy stage
    /// fails the read, as [`settle`](Self::settle) does.
    fn settle_pending(&self, hooks: &dyn CompositionHooks) -> Result<(), pcp::QueryError> {
        let waiting = !(self.quiet.get() || self.delivering.get() || self.outbox.borrow().is_empty());
        if !self.pending_is_empty() || waiting {
            self.process_pending(hooks);
        }
        self.check_settled()
    }

    /// Registers every instance in the subtree at `root`, pushing the
    /// prototype root each resolves to onto `prototypes`: one namespace of
    /// [`register_instances`](Self::register_instances)'s walk.
    fn walk_instances(
        &self,
        root: sdf::Path,
        prototypes: &mut Vec<sdf::Path>,
        hooks: &dyn CompositionHooks,
        found: &mut Vec<sdf::Path>,
    ) -> Result<(), pcp::QueryError> {
        let mut stack = vec![root];
        while let Some(path) = stack.pop() {
            // One settled read per prim, straight against the cache, which
            // reads a prototype-namespace path like any other: the discovery
            // `Stage::resolve_prototype_path` runs for the stage's composed
            // handles is this walk.
            self.settle_pending(hooks)?;
            let step = self.read(
                |g, c| match c.prototype_of(g, &path)? {
                    Some(prototype) => Ok(Err(prototype)),
                    None => Ok(Ok(c.populated_children(g, &path)?)),
                },
                hooks,
                found,
            )?;
            match step {
                // An instance's subtree belongs to its prototype, so stop here.
                Err(prototype) => prototypes.push(prototype),
                // Reversed, as `traverse` does, so the walk visits children in
                // namespace order. A prim that is not populated has none.
                Ok(children) => {
                    for name in children.iter().rev() {
                        if let Ok(child) = path.append_child(name) {
                            stack.push(child);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Classify one transaction's committed [`sdf::ChangeList`]s — one per edited
    /// layer, the records of `group`, a group of the drain's snapshot — through
    /// a single [`pcp::Changes`] cycle and apply the resulting cache
    /// invalidation, queuing one [`CommittedChange`](super::CommittedChange)
    /// (tagged with the transaction's generation) for the stage's observers
    /// and sinks. The subtrees a sink hears it resync join `covered`.
    ///
    /// [`pcp::Changes::did_change`] classifies each layer's record against
    /// that layer, and the event carries each record as the layer committed
    /// it. The group's provenance says how the records' layer-namespace paths
    /// reach stage namespace.
    fn apply_change_sets(
        &self,
        group: &mut [PendingEdit],
        covered: &mut Covering,
        hooks: &dyn CompositionHooks,
    ) -> bool {
        let generation = group[0].generation;
        let own = group[0].own;
        let replay = group[0].replay;
        let footprints = group
            .iter_mut()
            .filter_map(|edit| Some((edit.layer, edit.footprint.take()?)))
            .collect();
        let provenance = self.resolve_group_provenance(group);
        let edits: Vec<pcp::LayerChanges<'_>> = group
            .iter()
            .map(|edit| pcp::LayerChanges {
                layer: edit.layer,
                changes: &edit.changes,
                prior_default_prim: edit.prior_default_prim.clone(),
            })
            .collect();
        // Classification collects the notice's path-sets only when a sink asks
        // for them; the invalidation half runs either way.
        let wants_notice = hooks.wants_notice();
        let wants_objects = wants_notice && hooks.wants_objects();
        // A reload that changed a layer's content brings it to a new baseline
        // its undo history was not recorded against, so that history is
        // dropped, as for a layer that leaves the stage. It goes before any
        // observer or sink hears of the reload. A reload that found the
        // content as it was leaves the history.
        let reloaded: HashSet<pcp::LayerId> = edits
            .iter()
            .filter(|edit| edit.changes.did_reload_content() && !edit.changes.entries().is_empty())
            .map(|edit| edit.layer)
            .collect();
        if !reloaded.is_empty() {
            hooks.departed(&reloaded);
        }
        let mut pcp_changes = match wants_objects {
            true => pcp::Changes::reporting(),
            false => pcp::Changes::new(),
        };
        {
            let cache = self.cache.borrow();
            let layers = self.layers.borrow();
            pcp_changes.did_change(&cache, &layers, &edits);
        }
        drop(edits);
        // Take the composed report's path-sets before `apply` consumes
        // `pcp_changes`, and only when a sink asks for them.
        let reported = wants_objects.then(|| mem::take(&mut pcp_changes.cache.reported));
        // The transaction record takes each layer's change list, which
        // classification has done with.
        let layer_changes: Vec<(sdf::LayerKey, sdf::ChangeList)> = match wants_notice {
            true => group
                .iter_mut()
                .map(|edit| (self.layer_key(edit.layer), mem::take(&mut edit.changes)))
                .collect(),
            false => Vec::new(),
        };

        // The change's removals name paths in its layers' own namespaces as
        // well as the stage's, so they queue no walk: the payload's resyncs,
        // which are stage paths, are walked below.
        let outcome = self.update_pair(|graph, cache| {
            let walking = cache.set_walking(false);
            let outcome = pcp_changes.apply(cache, graph);
            cache.set_walking(walking);
            outcome
        });
        // The recompose may have demanded sublayers — a `${VAR}` entry the
        // edited variables newly select, or a just-authored literal naming an
        // unloaded layer; open them before observers read the settled stage.
        // The prims their joins drop are this transaction's too.
        let mut found = Vec::new();
        self.resolve_recorded_demands(hooks, &mut found);
        // The layer-stack tier's paths are known only after `apply` ran — a
        // vars-only edit resyncs its dependents, and names the subtrees whose
        // asset values may re-resolve, exactly when the rebuild changed some
        // stack's composed variables — so they land on the payload here rather
        // than at the snapshot above.
        let retries_sublayers = outcome.retries_sublayers;
        let mut payload = reported.map(|reported| {
            let cache = self.cache.borrow();
            Payload::finish(
                reported,
                outcome,
                found,
                |path| cache.notice_path(path),
                |path| cache.names_at_instances(path),
            )
        });
        if let Some(payload) = payload.as_mut() {
            let mut cache = self.cache.borrow_mut();
            if cache.has_private() {
                payload.hide(|path| cache.is_private(path));
            }
            // The prims the change resynced are walked for the instances
            // they register, those whose specs it touched included.
            if cache.is_complete() {
                let (subtrees, prims) = payload.walk();
                cache.queue_resyncs(&subtrees, &prims);
            }
            drop(cache);
            for path in payload.covering() {
                covered.insert(path.clone());
            }
            // A prototype root named at any coverage, a retirement among
            // them, is no discovery after the commit.
            for root in payload.prototype_roots() {
                covered.name(root.clone());
            }
        }

        if !wants_notice {
            return retries_sublayers;
        }
        let notice = Rc::new(CompositionNotice {
            record: TxnRecord {
                layer_changes,
                provenance,
                generation,
                own,
                replay,
            },
            payload,
            footprints,
        });
        hooks.observe(&notice);
        if hooks.delivers() {
            self.enqueue(Notice::Committed(notice));
        }
        retries_sublayers
    }

    /// The [`Provenance`] for one transaction's group of recorded edits. A staged
    /// provenance (published by a stage authoring method) rides the first layer
    /// the transaction committed. A group with none resolves from local-layer
    /// membership: [`Provenance::LocalStack`] when every edited layer is in
    /// the root layer stack (its paths are stage paths), else
    /// [`Provenance::DirectLayerEdit`].
    fn resolve_group_provenance(&self, group: &mut [PendingEdit]) -> Provenance {
        // Every layer of the transaction shares its provenance: once all but
        // the first are dropped, the first is the only owner.
        let mut shared = None;
        for edit in group.iter_mut() {
            if let Some(provenance) = edit.provenance.take() {
                shared.get_or_insert(provenance);
            }
        }
        if let Some(provenance) = shared {
            return Rc::unwrap_or_clone(provenance);
        }
        let layers = self.layers.borrow();
        if group.iter().all(|edit| layers.in_root_stack(edit.layer)) {
            Provenance::LocalStack
        } else {
            Provenance::DirectLayerEdit
        }
    }

    /// Reclaims layer-stack instances nothing live references — no cached
    /// prim index, no pending demand, no eager graph root, no live
    /// descendant's variable-source ancestry, no [pin](Self::pin_stack) —
    /// see `LayerGraph::sweep_stacks`.
    /// The sweep runs when a stack lost its last cache owner
    /// (`IndexCache::ownership_lost`, unthresholded: a work-set entry that
    /// settles or retires stops owning its stacks, and the next edit seam
    /// collects and retires the orphans' diagnostics) or when registry
    /// creation churn
    /// passed the gate (`LayerGraph::sweep_ripe`, which amortizes re-keying
    /// mints and interner value churn).
    ///
    /// Called only at edit seams — a pending-edit drain, the end of an edit,
    /// a mute, a deliberate load-rules mutation — never inside the load
    /// path, and runs
    /// only when [sweepable](Self::sweepable), leaving the sweep to the next
    /// call otherwise. An edit
    /// strands an instance by re-keying its source or by dropping its last
    /// owning index, while [`load_demanded`](Self::load_demanded) holds
    /// freshly resolved handles that no cached index references yet, which a
    /// sweep there would reclaim out from under it;
    /// [`resolve_authoring_stack`](Self::resolve_authoring_stack) pins the
    /// stack it resolves.
    fn reclaim_stale_stacks(&self) {
        let skipped = !self.sweepable();
        self.deferred.set(Deferred {
            stacks: skipped,
            ..self.deferred.get()
        });
        if skipped {
            return;
        }
        self.update_pair(|graph, cache| {
            if !cache.ownership_lost() && !graph.sweep_ripe() {
                return;
            }
            let pinned = self.pinned.borrow();
            // A stack a pin keeps may have lost its last owner: the trigger
            // stays armed, so the first sweep after the pins end takes it.
            if pinned.is_empty() {
                cache.reset_ownership_lost();
            }
            let mut marks = pcp::StackMarks::default();
            cache.mark_live_stacks(&mut marks);
            for &stack in pinned.iter() {
                marks.mark(stack);
            }
            graph.sweep_stacks(marks);
        });
    }

    /// Keeps `stack` from the stack sweep until the returned guard drops, for
    /// a caller composing against a stack no cached index owns yet (one
    /// [`resolve_authoring_stack`](Self::resolve_authoring_stack) minted):
    /// a read it makes can sweep stacks.
    fn pin_stack(&self, stack: pcp::LayerStackId) -> StackPin<'_> {
        self.pinned.borrow_mut().push(stack);
        StackPin {
            pinned: &self.pinned,
            stack,
        }
    }

    /// Ends a mutation of the stage's composition: sweeps the stacks it
    /// stranded, then reclaims the layers `reclaim` names.
    fn reclaim(&self, hooks: &dyn CompositionHooks, reclaim: pcp::Reclaim) {
        self.reclaim_stale_stacks();
        self.reclaim_unused_layers(hooks, reclaim);
    }

    /// Drops the layers no live layer stack uses and nothing else keeps
    /// (`LayerGraph::unused_layers`) once an edit or a load-rules change has
    /// left them unused, or, with [`pcp::Reclaim::Muted`], once a mute has
    /// pruned them: each first reaches the stage's observers as
    /// [`departed`](CompositionHooks::departed), then leaves the graph, and
    /// the registry frees it unless something else holds it (C++ releases a
    /// payload's layer stacks, and with them its layers, as its prim indices
    /// go). A clip set on one is dropped, and a clip layer stays while a clip
    /// set a cached prim holds names it. Also kept is a layer with no file to
    /// read it from again, anonymous or built in memory.
    ///
    /// Kept besides are a layer with unsaved edits and the edit target's layer,
    /// the layers open edit contexts restore included, and a layer the stage's
    /// recorded history names ([`held_layers`](CompositionHooks::held_layers)),
    /// so a reclaim never costs an undo step. C++ frees a dirty layer nothing
    /// holds, holds the edit target's weakly, and leaves an undo step on a
    /// freed layer without effect. A prim an edit dropped and settlement has
    /// not decided (its settling failed, or a store a composition read or an
    /// edit held stopped it) keeps the stacks it used, and with them their
    /// layers.
    ///
    /// Away from a [boundary](Self::at_boundary) the reclaim waits for the
    /// end of the next drain that reaches one.
    fn reclaim_unused_layers(&self, hooks: &dyn CompositionHooks, reclaim: pcp::Reclaim) {
        // Away from a boundary the stack sweep that makes a layer unused was
        // skipped too, so the reclaim waits whether or not one is due yet.
        let mut deferred = self.deferred.get();
        let skipped = !self.at_boundary();
        match reclaim {
            pcp::Reclaim::Unused => deferred.unused = skipped,
            pcp::Reclaim::Muted => deferred.muted = skipped,
        }
        self.deferred.set(deferred);
        if skipped {
            return;
        }
        // A layer leaves only once its last stack has. One a pin kept (a save
        // not yet made, an edit target) leaves at the first boundary after the
        // pin lapses.
        // TODO(perf): the pins walk the recorded history; a count of the
        // layers it names, kept as steps come and go, would not.
        let pins = LazyCell::new(|| -> HashSet<pcp::LayerId> {
            let graph = self.layers.borrow();
            let targets = hooks.edit_target_layers();
            let mut pins: HashSet<pcp::LayerId> = targets.iter().filter_map(|layer| layer.id_in(&graph)).collect();
            pins.extend(hooks.held_layers());
            pins
        });
        // A clip or manifest layer that lost its last clip set, whoever
        // released it, may now leave.
        if self.cache.borrow_mut().take_clips_released() {
            self.layers.borrow_mut().mark_reclaim_due();
        }
        let due = {
            let graph = self.layers.borrow();
            graph.reclaim_due(reclaim) || (reclaim == pcp::Reclaim::Unused && graph.lapsed(&pins))
        };
        if !due {
            return;
        }
        // The pins borrow the graph, so they are taken before `update_pair`
        // borrows it mutably.
        let pins = LazyCell::force(&pins);
        // TODO(perf): every reclaim walks every stack's members and every
        // graph layer. `LayerStackRegistry::sweep` returning the layers whose
        // `using` entry emptied would make those the only candidates.
        let reclaimable = self.update_pair(|graph, cache| {
            let (mut kept, mut clips) = (HashSet::new(), HashSet::new());
            cache.mark_live_layers(graph, &mut kept, &mut clips);
            graph.unused_layers(kept, &clips, pins, reclaim)
        });
        let unused = &reclaimable.unused;
        if !unused.is_empty() {
            hooks.departed(unused);
        }
        // Removing the layers rebuilds the stacks that held them.
        let departed = self.guarded(Poisoned::Compose, || {
            self.update_pair(|graph, cache| {
                // A layer composition left that a clip still reads stays, for the
                // clip alone.
                let departed = graph.remove_layers(&reclaimable);
                cache.forget_layers(unused, &departed.spellings);
                departed
            })
        });
        // Freed with every composition borrow released: a freed layer's sinks
        // drop with it, and they may reach the stage.
        drop(departed);
        self.store.sweep();
    }

    /// Add `layer` to the stage's graph, returning its id and whether it newly
    /// joined (a duplicate identifier collapses onto the existing node). The
    /// seam by which a layer joins the stage: opening (`StageBuilder::assemble`),
    /// [`insert_layer`](super::Stage::insert_layer) and the load barrier go
    /// through it, and a clip layer through [`join_layer`](Self::join_layer),
    /// its first half. A freshly-added layer gets the stage's recorder,
    /// subscribed to its commits: it forwards each staged edit to the stage's
    /// sinks and queues the commit into [`StageComposition`]'s pending queue
    /// for [`process_pending`](Self::process_pending) to recompose, so every
    /// layer the stage holds reports its edits no matter who authors them.
    /// The layer's node holds the subscription, which ends when the layer
    /// leaves the graph.
    ///
    /// The anchors whose clip sets read the layer, which read it now, join
    /// `found` as subtrees: a clip set sources values below its anchor.
    fn intern_layer(
        &self,
        layer: sdf::LoadedLayer,
        hooks: &dyn CompositionHooks,
        found: &mut Vec<sdf::Path>,
    ) -> (pcp::LayerId, bool) {
        let (id, fresh, named) = self.join_layer(layer, false, hooks);
        let restaled = self
            .cache
            .borrow_mut()
            .invalidate_clip_sources(named.iter().map(String::as_str));
        found.extend(restaled);
        (id, fresh)
    }

    /// [`intern_layer`](Self::intern_layer) without invalidating the clip
    /// sets that read the layer, returning the identifiers to invalidate them
    /// by. A clip the query loop opens needs no invalidation. With `clip`, a
    /// layer new to the graph joins it for value clips only
    /// ([`LayerGraph::join_clip`](pcp::LayerGraph::join_clip)); without, a
    /// layer held for clips only joins composition too and is reported fresh.
    fn join_layer(
        &self,
        layer: sdf::LoadedLayer,
        clip: bool,
        hooks: &dyn CompositionHooks,
    ) -> (pcp::LayerId, bool, Vec<String>) {
        // Joining is a value-source change for a clip that named this identifier
        // while nothing was interned under it: the clip read nothing from it,
        // and now reads the graph's layer. No edit accompanies the join, so no
        // change round would otherwise reach the prims sourcing from it. A stage
        // with no clips never pays for the identifier, which every demand-loaded
        // layer would otherwise allocate.
        // A clip names the layer by the spelling it asked for, which also names
        // the layer when it joins as an alias of a held layer's other spelling.
        let mut layers = self.layers.borrow_mut();
        // A clip join names nothing to invalidate: its caller discards them.
        let clips = !clip && self.cache.borrow().has_clip_sources();
        let mut named = Vec::new();
        if clips && layers.id_of(&layer.identifier).is_none() {
            named.push(layer.identifier.clone());
        }
        let (id, fresh) = if clip {
            layers.join_clip(layer)
        } else {
            layers.ensure_layer(layer)
        };
        // A layer promoted from clips only is subscribed already, and the
        // clip sets that read it read it as it is.
        if fresh && !layers.is_subscribed(id) {
            let subscription = hooks.subscribe_layer(id, layers.handle(id));
            layers.subscribe(id, subscription);
            let own = layers.identifier(id);
            if clips && !named.iter().any(|requested| requested == own) {
                named.push(own.to_owned());
            }
        }
        (id, fresh, named)
    }

    /// Opens the clip and manifest layers value reads named, each alone (C++
    /// `SdfLayer::FindOrOpenRelativeToLayer`), and holds it in the graph for
    /// value clips only ([`LayerGraph::join_clip`](pcp::LayerGraph::join_clip)),
    /// so the next pass reads it from the graph and the stage hears its edits
    /// while it takes no part in composition. An arc or sublayer entry that
    /// names it later loads it into composition like any unloaded layer. One
    /// that does not resolve or cannot be read is marked failed, so the next
    /// pass reads nothing from it rather than asking again.
    ///
    /// Returns whether a layer joined or a failure was newly marked.
    fn load_clips(&self, clips: &[String], hooks: &dyn CompositionHooks, found: &mut Vec<sdf::Path>) -> bool {
        let _loading = self.begin_load();
        let registry = self.layers.borrow().layer_registry().clone();
        let mut progress = false;
        // The clips that failed to open on an earlier read and open now.
        let mut recovered = Vec::new();
        for identifier in clips {
            let failure = match registry.find_or_read(identifier, ar::ResolverContext::empty()) {
                Ok(Some(layer)) => {
                    if self.layers.borrow_mut().forget_load_failure(identifier) {
                        recovered.push(identifier.as_str());
                    }
                    self.join_layer(layer, true, hooks);
                    progress = true;
                    continue;
                }
                Ok(None) => self.unopened(identifier),
                // A borrow conflict is not the clip's failure: the next read
                // asks for it again.
                Err(sdf::layer_registry::LoadError::Layer(sdf::LayerError::Busy)) => continue,
                Err(error) => pcp::LoadFailure::Unreadable(Arc::new(error)),
            };
            progress |= self.record_load_failure(identifier, failure, found);
        }
        // The clip sets that name a clip opened for the first time need no
        // invalidation: the only pass that read it as still to open is the
        // one the query loop discards. One that read a recovered clip as
        // missing answered other reads with it, which now change. The anchors
        // join `found` as subtrees.
        if !recovered.is_empty() {
            let restaled = self.cache.borrow_mut().invalidate_clip_sources(recovered);
            found.extend(restaled);
        }
        progress
    }

    /// The failure an open of `asset_path` that found no layer records. When
    /// the raw asset still resolves, the layer-level resolution (a package's
    /// root layer, say) is what failed, and the failure is unreadable: it
    /// is terminal, where a resolvable asset whose failure was `Unresolved`
    /// would be opened again every pass.
    fn unopened(&self, asset_path: &str) -> pcp::LoadFailure {
        match self
            .layers
            .borrow()
            .layer_registry()
            .resolver()
            .resolve(asset_path, ar::ResolverContext::empty())
        {
            None => pcp::LoadFailure::Unresolved,
            Some(_) => pcp::LoadFailure::Unreadable(Arc::new(sdf::layer_registry::LoadError::Unresolved {
                asset_path: asset_path.to_owned(),
            })),
        }
    }

    /// Wires the layers in `joined`, which just joined composition (newly
    /// loaded, or promoted from clips only), into the graph's sublayer edges
    /// and relocates before any stack is composed against them. The cached
    /// prims that drops join `found`.
    fn wire_joined(&self, joined: &HashSet<pcp::LayerId>, found: &mut Vec<sdf::Path>) {
        let mut graph = self.layers.borrow_mut();
        // A layer joined, and an asset may have appeared: one recorded as
        // unresolved that the resolver now finds is forgotten, and the
        // indices that reported a failed target recompose and demand it.
        // The failure is looked up by the identifier it was recorded under,
        // which an asset that did not exist then need not share with the
        // one it has now.
        let resolvable = graph.forget_resolvable_failures();
        if !resolvable.is_empty() {
            let dropped = self
                .cache
                .borrow_mut()
                .drop_load_failed_indices(|asset| resolvable.contains(asset));
            found.extend(dropped);
        }
        let relocated = graph.wire_joined(joined);
        // A joined layer that introduces relocates restructures prims composed
        // against its stack; drop their cached indices so they recompose with
        // the relocates applied.
        if !relocated.is_empty() {
            found.extend(self.cache.borrow_mut().invalidate_layers(&graph, &relocated));
        }
    }

    /// Records that opening `asset_path` failed with `failure`, returning
    /// whether that is progress: a first failure, or one of another kind than
    /// the asset failed with before (a target that was missing and is now
    /// there but cannot be read). Re-marking an asset that failed the same way
    /// on an earlier pass must not keep the query loop running forever, and a
    /// read failure is never retried, so the kind changes at most once. The
    /// cached prims that drops join `found`.
    fn record_load_failure(&self, asset_path: &str, failure: pcp::LoadFailure, found: &mut Vec<sdf::Path>) -> bool {
        let mut graph = self.layers.borrow_mut();
        let prior = graph.load_failure(asset_path).map(mem::discriminant);
        let changed = prior != Some(mem::discriminant(&failure));
        graph.mark_load_failed(asset_path, failure);
        // The indices built since the earlier failure reported it; they
        // recompose to report this one.
        if changed && prior.is_some() {
            let dropped = self
                .cache
                .borrow_mut()
                .drop_load_failed_indices(|asset| asset == asset_path);
            found.extend(dropped);
        }
        changed
    }

    /// Opens the layers a composition pass demanded but that were not yet loaded.
    ///
    /// Each demanded asset path is opened together with its sublayer stack and
    /// interned through [`intern_layer`](Self::intern_layer), so the new layers join
    /// the graph with a change sink; the sublayer DAG is then rewired. A
    /// missing or unreadable sublayer of an on-demand target surfaces through
    /// the sublayer-demand pass below: the rewired stack demands the entry,
    /// whose failed open records the per-referrer, per-stack diagnostic the
    /// graph regenerates on each rebuild. A target that cannot be opened is
    /// marked failed with what went wrong, so the next composition pass
    /// reports it — [`MalformedLayer`](pcp::CompositionDiagnostic::MalformedLayer) for a
    /// read/parse failure, [`UnresolvedLayer`](pcp::CompositionDiagnostic::UnresolvedLayer)
    /// for a resolve failure — rather than demanding it again; otherwise the
    /// demanding prim's index would never cache.
    ///
    /// Returns whether the pass made progress — a layer joined or a target was
    /// newly marked failed — so the caller recomposes once more; a demanded path
    /// already loaded or already known unreadable is skipped. The cached
    /// prims the loads drop or restale join `found`.
    fn load_demanded(
        &self,
        pending: &[pcp::Demand],
        hooks: &dyn CompositionHooks,
        found: &mut Vec<sdf::Path>,
        mut large: Option<&mut sdf::LargeReads<'_, '_>>,
    ) -> bool {
        if pending.is_empty() {
            return false;
        }
        let _loading = self.begin_load();
        // One cache scope spans the pass. Every probe and load of a package
        // within it shares one open of that package.
        let _scope = ar::CacheScope::begin();
        // The targets this pass opens are read together, ahead of the loop
        // that opens each in turn. The read-ahead forgets what no load took
        // when the pass ends, or when a resolver panics during the read. A
        // large layer among them decodes on in the query's scope (`large`),
        // and its demand is left for a later pass, so the prims that do not
        // wait on it compose meanwhile. Which layers are left depends on what
        // the pass demands and on their sizes.
        let _ahead = {
            let graph = self.layers.borrow();
            let mut ahead = sdf::ReadAhead::new(graph.layer_registry().clone(), ar::ResolverContext::empty().clone());
            let mut unique = HashSet::new();
            let opened: Vec<&str> = pending
                .iter()
                .map(|demand| demand.asset_path.as_str())
                .filter(|path| {
                    graph.blocking_failure(path).is_none() && graph.composing_id(path).is_none() && unique.insert(*path)
                })
                .collect();
            ahead.read(opened.iter().copied(), &|id| graph.presence(id), large.as_deref_mut());
            ahead
        };
        self.open_demanded(pending, large.as_deref(), hooks, found)
    }

    /// Opens the targets `pending` demands, but those left decoding in
    /// `large`, and mints the layer stacks the demands resolve against.
    /// Returns whether it made progress.
    fn open_demanded(
        &self,
        pending: &[pcp::Demand],
        large: Option<&sdf::LargeReads<'_, '_>>,
        hooks: &dyn CompositionHooks,
        found: &mut Vec<sdf::Path>,
    ) -> bool {
        // The layers that join the graph this pass.
        let mut joined: HashSet<pcp::LayerId> = HashSet::new();
        let mut newly_failed = false;
        let mut newly_interned = false;
        // Whether a demanded identifier the graph did not name now names a layer:
        // one that joined, or one the registry held under another spelling.
        let mut resolved = false;
        // Whether an open ran for each demand this pass: the mint loop below
        // trusts such a demand's contextual selection to be loaded, while a
        // demand whose open decision was made against a target that joined only
        // mid-pass (its sublayer edges not yet wired) is re-checked there.
        let mut opened_this_pass = vec![false; pending.len()];
        for (demand, opened_flag) in pending.iter().zip(&mut opened_this_pass) {
            let asset_path = demand.asset_path.as_str();
            if large.is_some_and(|large| large.is_deferred(asset_path)) {
                continue;
            }
            // Whether the target needs opening, and `reload` whether it is a re-open
            // of an already-interned target reached by a new expression-variable
            // context with no contextual instance yet. A re-open (re)loads the
            // `${VAR}` sublayers the new context resolves — including ones nested
            // below a literal sublayer — that an earlier context's open left
            // unloaded. A target a prior open could not read is not retried, and
            // one that failed to resolve is retried only once the resolver can
            // find it — the asset has since appeared.
            let open = {
                let graph = self.layers.borrow();
                if graph.blocking_failure(asset_path).is_some() {
                    None
                } else {
                    match graph.composing_id(asset_path) {
                        None => Some(false),
                        Some(target) if graph.needs_contextual_open(target, demand.context) => Some(true),
                        Some(_) => None,
                    }
                }
            };
            if let Some(reload) = open {
                *opened_flag = true;
                // The shared graph borrow is dropped before `intern_layer` /
                // `mark_load_failed` take a mutable one. The arc anchored
                // `asset_path` to its canonical identifier, which opens as is.
                // Nested sublayer failures surface through the sublayer-demand
                // pass below, which regenerates each one's diagnostic per stack.
                let opened = {
                    let graph = self.layers.borrow();
                    graph.layer_registry().open_stack(
                        asset_path,
                        ar::ResolverContext::empty(),
                        graph.stack_variables(demand.context),
                        reload,
                        &|_| Ok(()),
                        &|id| graph.presence(id),
                    )
                };
                let failure = match opened {
                    Ok(Some(layers)) => {
                        for layer in layers {
                            let (id, fresh) = self.intern_layer(layer, hooks, found);
                            if fresh {
                                joined.insert(id);
                            }
                        }
                        resolved |= !reload;
                        None
                    }
                    Ok(None) => Some(self.unopened(asset_path)),
                    // A borrow conflict clears with the borrow: the demand stays for a later
                    // pass.
                    Err(sdf::layer_registry::LoadError::Layer(sdf::LayerError::Busy)) => None,
                    Err(err) => Some(pcp::LoadFailure::Unreadable(Arc::new(err))),
                };
                if let Some(failure) = failure {
                    newly_failed |= self.record_load_failure(asset_path, failure, found);
                }
            }
        }
        let grew = !joined.is_empty();
        if grew {
            self.wire_joined(&joined, found);
        }
        // Mint each demand's layer stack now that the edges are wired. The layer
        // graph applies the stack-selection policy idempotently, so a stack the
        // rebuild above already minted, or a context reached before, is left
        // unchanged. A demand whose layers were already loaded (a first-touch
        // context to a known target) lands here directly — interned without a
        // reload. One exception: a demand whose open decision ran against a
        // target that joined only this pass (two same-batch demands for one
        // not-yet-loaded target under different contexts) saw unwired sublayer
        // edges and may have skipped a contextual open it needs; interning it
        // now would permanently record a stack missing its context-selected
        // sublayers, so re-check against the wired graph and leave it for the
        // next pass, which re-demands and reopens correctly. A failed target is
        // exempt (nothing further can load) and interns whatever is present.
        {
            let mut graph = self.layers.borrow_mut();
            for (demand, &was_opened) in pending.iter().zip(&opened_this_pass) {
                let asset_path = demand.asset_path.as_str();
                if let Some(root) = graph.composing_id(asset_path) {
                    if !was_opened
                        && !graph.load_failed(asset_path)
                        && graph.needs_contextual_open(root, demand.context)
                    {
                        continue;
                    }
                    newly_interned |= graph.intern_external(root, demand.context).1;
                }
            }
        }
        // The recompute above and any fresh mint can demand sublayers — a
        // `${VAR}` entry whose selected layer nothing has loaded, including a
        // target's own self-selected sublayer under an empty inherited context;
        // open them under each demanding stack's composed variables.
        let sublayers_loaded = self.resolve_recorded_demands(hooks, found);
        grew || resolved || newly_failed || newly_interned || sublayers_loaded
    }

    /// Opens the sublayers a graph recompose or stack mint demanded — a
    /// `${VAR}`-selected (or newly authored literal) `subLayers` entry naming a
    /// layer not yet in the graph — to a fixed point, the sublayer counterpart
    /// of [`load_demanded`](Self::load_demanded).
    ///
    /// Each demand opens the entry's layer, with its own sublayer subtree,
    /// under the demanding stack's composed expression variables unchanged — a
    /// sublayer contributes no variables (C++ `PcpExpressionVariables`,
    /// `LayerRegistry::open_sublayer_tree`). The sublayer DAG is then rewired,
    /// the indices reading the affected stacks are dropped, and the loop
    /// continues on the demands the recompose re-derives — a nested `${VAR}`
    /// below a just-opened literal converges across rounds — until a round
    /// opens nothing. A demand whose layer another stack's demand interned
    /// this round schedules its own stack's recompose instead of an open; one
    /// whose `(identifier, stack)` pair was already attempted this call is
    /// skipped, and the attempted set grows monotonically while a failure is
    /// terminal until a retry clears the recorded load failures, so the loop
    /// terminates.
    ///
    /// A failed open is framed as this referrer's diagnostic and recorded in
    /// the demanding stack's regenerable bucket
    /// (`LayerGraph::record_sublayer_error`) — a known-failed identifier is
    /// not retried, but every referrer that demands it still gets its own
    /// diagnostic, matching open-time collection — and marked failed so later
    /// rebuilds regenerate the diagnostic instead of retrying. A failure
    /// nested inside an opened subtree surfaces next round, when the rewired
    /// stack re-derives the failing entry as its own demand.
    ///
    /// Returns whether any layer joined the graph. The cached prims the
    /// joins drop or restale join `found`.
    fn resolve_sublayer_demands(
        &self,
        mut demands: Vec<pcp::SublayerDemand>,
        hooks: &dyn CompositionHooks,
        found: &mut Vec<sdf::Path>,
    ) -> bool {
        let _loading = self.begin_load();
        // One cache scope spans the pass. Every probe and load of a package
        // within it shares one open of that package.
        let _scope = ar::CacheScope::begin();
        let mut attempted: HashSet<(String, pcp::LayerStackId)> = HashSet::new();
        let mut recomposed: HashSet<(pcp::LayerId, String)> = HashSet::new();
        let mut reported: HashSet<(String, pcp::LayerStackId, pcp::LayerId)> = HashSet::new();
        let mut loaded_any = false;
        while !demands.is_empty() {
            let mut opened_parents: HashSet<pcp::LayerId> = HashSet::new();
            for demand in demands.drain(..) {
                // Re-anchoring also refreshes the graph's resolution memo, so
                // the round's recompose resolves the entry the same way this
                // check just did.
                let open = {
                    let mut graph = self.layers.borrow_mut();
                    graph
                        .refresh_demanded_sublayer(demand.parent, &demand.evaluated)
                        .err()
                        .map(|identifier| (identifier, graph.identifier(demand.parent).to_string()))
                };
                let Some((identifier, parent_identifier)) = open else {
                    // The layer is interned — another demand this round loaded
                    // it — so the demanding stack needs the round's recompose
                    // to pick the member up. One recompose credit per entry:
                    // a recompose that could not resolve the member settles it
                    // for this call.
                    if recomposed.insert((demand.parent, demand.evaluated.clone())) {
                        opened_parents.insert(demand.parent);
                    }
                    continue;
                };
                {
                    // One diagnostic per (referrer, stack, canonical id): a
                    // second authored spelling of the same entry reports
                    // nothing more, matching open-time collection.
                    let mut graph = self.layers.borrow_mut();
                    if let Some(failure) = graph.load_failure(&identifier) {
                        if reported.insert((identifier.clone(), demand.stack, demand.parent)) {
                            let error = failure.sublayer_error(&demand.evaluated, &parent_identifier);
                            graph.record_sublayer_failure(&demand, error);
                        }
                        continue;
                    }
                }
                if !attempted.insert((identifier.clone(), demand.stack)) {
                    continue;
                }
                // The shared graph borrow is dropped before `intern_layer` /
                // `mark_load_failed` take a mutable one, as in `load_demanded`.
                let opened = {
                    let graph = self.layers.borrow();
                    graph.layer_registry().open_sublayer_tree(
                        &identifier,
                        ar::ResolverContext::empty(),
                        graph.stack_variables(demand.stack),
                        &|id| graph.presence(id),
                    )
                };
                let failure = match opened {
                    Ok(Some(layers)) => {
                        for layer in layers {
                            self.intern_layer(layer, hooks, found);
                        }
                        opened_parents.insert(demand.parent);
                        None
                    }
                    Ok(None) => Some(pcp::LoadFailure::Unresolved),
                    // A borrow conflict clears with the borrow: the demand stays for a later
                    // pass.
                    Err(sdf::layer_registry::LoadError::Layer(sdf::LayerError::Busy)) => None,
                    Err(err) => Some(pcp::LoadFailure::Unreadable(Arc::new(err))),
                };
                if let Some(load_failure) = failure {
                    let mut graph = self.layers.borrow_mut();
                    reported.insert((identifier.clone(), demand.stack, demand.parent));
                    let error = load_failure.sublayer_error(&demand.evaluated, &parent_identifier);
                    graph.record_sublayer_failure(&demand, error);
                    graph.mark_load_failed(&identifier, load_failure);
                }
            }
            if opened_parents.is_empty() {
                break;
            }
            loaded_any = true;
            // Rewire the DAG scoped to the parents whose subtrees grew — their
            // changed edges name every stack the new layers join — and drop the
            // indices reading an affected stack so they recompose against the
            // extended members. The recompose re-derives the pending demand set
            // for the next round.
            let mut graph = self.layers.borrow_mut();
            let affected = graph.recompute_sublayers(Some(&opened_parents)).affected;
            if !affected.is_empty() {
                found.extend(self.cache.borrow_mut().invalidate_layers(&graph, &affected));
            }
            demands = graph.take_sublayer_demands();
        }
        loaded_any
    }

    /// A layer named by value, read without draining, for the
    /// reconciliation pass: a drain there would run against a part-applied
    /// snapshot. Empty for a layer no longer in the graph.
    fn layer_key(&self, id: pcp::LayerId) -> sdf::LayerKey {
        self.layers.borrow().layer_key(id).unwrap_or_default()
    }

    /// Runs a composed query on a settled stage, driving on-demand layer
    /// loading to a fixpoint (see [`fixpoint`](Self::fixpoint)).
    pub(super) fn query<T>(
        &self,
        query: impl FnMut(&pcp::LayerView<'_>, &mut pcp::IndexCache) -> Result<T, pcp::QueryError>,
        hooks: &dyn CompositionHooks,
    ) -> Result<T, pcp::QueryError> {
        self.scoped_read(hooks, |found| self.read(query, hooks, found))
    }

    /// [`query`](Self::query), leaving what its loads drop in `found`.
    fn read<T>(
        &self,
        query: impl FnMut(&pcp::LayerView<'_>, &mut pcp::IndexCache) -> Result<T, pcp::QueryError>,
        hooks: &dyn CompositionHooks,
        found: &mut Vec<sdf::Path>,
    ) -> Result<T, pcp::QueryError> {
        // The passes build indices through the resolver, and the loads
        // between them run it too.
        let mut query = query;
        self.guarded(Poisoned::Compose, || {
            loop {
                let evictions = self.cache.borrow().evictions();
                let result = match self.fixpoint(&mut query, Settled::Required, hooks, found) {
                    Ok(answer) => Ok(answer),
                    Err(Interrupted::Failed(error)) => Err(error),
                    Err(Interrupted::NewWork) => unreachable!("a settled fixpoint reconciles new work itself"),
                };
                // The prims the read's own loads dropped (a joined layer that
                // relocates, a failure recorded) settle before it returns.
                // Work a drain or a mutation left, a prim whose settling
                // failed, waits for the next.
                if self.cache.borrow().evictions() == evictions {
                    return result;
                }
                let snapshots = self.snapshots.get();
                self.settle_work(Settled::Required, hooks, found);
                // Settling reconciled edits its loads committed, which can
                // change the answer: the query runs again.
                if self.snapshots.get() == snapshots {
                    return result;
                }
            }
        })
    }

    /// Runs `pass` to a fixpoint over on-demand layer loading.
    ///
    /// Each pass takes the graph shared and the cache mutably, mirroring how
    /// composition reads layer data while lazily building the index. A
    /// reference or payload arc to a not-yet-loaded layer records a demand
    /// instead of composing (the index is left uncached); after the pass the
    /// borrows are released, the demanded layers are opened, and the pass
    /// re-runs. A value read naming a clip or manifest layer the graph does
    /// not hold reads nothing from it that pass, and the layer is opened
    /// before the next. The loop ends when a pass demands nothing, or when a
    /// demanded layer cannot be opened, so loading makes no progress.
    /// Composition thus drives layer loading: an un-visited subtree never
    /// loads.
    ///
    /// Loading runs user code, which can commit to a layer of the stage.
    /// Under [`Settled::Required`] the edits it queued are reconciled before
    /// the next pass, so the answer never comes from stale composition; their
    /// notices wait for the next delivery, since a read delivers nothing.
    /// Under [`Settled::Taken`] the fixpoint stops with
    /// [`Interrupted::NewWork`], for the drain it runs inside to apply them
    /// in commit order. User code that commits on every load never lets a
    /// [`Settled::Required`] fixpoint return. A pass that fails, a store a
    /// composition read or an edit holds, or a reconcile that is blocked or
    /// finds the stage poisoned stops it with [`Interrupted::Failed`].
    pub(super) fn fixpoint<T>(
        &self,
        mut pass: impl FnMut(&pcp::LayerView<'_>, &mut pcp::IndexCache) -> Result<T, pcp::QueryError>,
        settled: Settled,
        hooks: &dyn CompositionHooks,
        found: &mut Vec<sdf::Path>,
    ) -> Result<T, Interrupted> {
        // Reused across passes: swapped with the cache's queue so neither
        // reallocates once warmed up.
        let mut pending: Vec<pcp::Demand> = Vec::new();
        let mut clips: Vec<String> = Vec::new();
        // A load's edit is reconciled before the next pass, so the first
        // pass is the one settledness is checked for.
        if settled == Settled::Required {
            self.assert_cache_settled(true);
        }
        // No layer is freed, and so no sink of one runs, until the passes
        // and the loads between them are over.
        let _hold = self.store.hold();
        let mut result = self.query_pass(&mut pass, &mut pending, &mut clips);
        if pending.is_empty() && clips.is_empty() {
            return result.map_err(Interrupted::Failed);
        }
        // The large layers the loads leave decoding, past the scope each
        // decodes in.
        let large = sdf::LargeLayers::default();
        // A cache from the first pass that demands a layer to the end of the
        // query. The loads and the passes that follow them share one open of
        // each package. A query whose first pass demands nothing has
        // returned above and begins no cache here; a settle pass begins one
        // of its own for the pass.
        let cache = ar::CacheScope::begin().handle();
        loop {
            // The loads and passes run in a scope of the thread pool the
            // large layers decode in (`rayon::in_place_scope`). The scope
            // closes, finishing their decodes, once the loads have nothing
            // else to open, and the loads of the next take them. Without the
            // `rayon` feature nothing decodes in it.
            let passes = |mut reads: sdf::LargeReads<'_, '_>| {
                // The query's cache, entered for the round: it is left before
                // the pool's scope waits for its decodes, which runs other
                // work of the pool on this thread.
                let _cache = ar::CacheScope::begin_shared(&cache);
                let mut result = result;
                loop {
                    // The pass left a reference/payload arc uncomposed, or a
                    // clip unread, pending these layers; open them and
                    // recompose. Each loader reports false once a pass neither
                    // loads a layer nor newly marks one failed, so the loop
                    // ends after an unopenable layer is marked failed and the
                    // following pass recomposes without it.
                    //
                    // Opening a layer adds it to the store, which a
                    // composition read or an edit of any layer of the stage's
                    // registry holds. The demands go back to the cache, for
                    // the next query to load; a clip read names its layer
                    // again.
                    if let Err(busy) = self.store.ensure_writable() {
                        self.cache.borrow_mut().swap_pending_loads(&mut pending);
                        return ControlFlow::Break(Err(Interrupted::Failed(busy.into())));
                    }
                    // What the loads invalidate is the work of the owners
                    // whose settlement demanded them.
                    let loaded = self.owning_loads(&pending, hooks, found, Some(&mut reads));
                    if settled == Settled::Taken && !self.pending_is_empty() {
                        return ControlFlow::Break(Err(Interrupted::NewWork));
                    }
                    let clipped = self.load_clips(&clips, hooks, found);
                    if !self.pending_is_empty() {
                        match settled {
                            Settled::Taken => return ControlFlow::Break(Err(Interrupted::NewWork)),
                            Settled::Required => {
                                // Reconciled without a delivery, which the
                                // next drain makes, and with the demands the
                                // cache's, so a sweep keeps the stacks this
                                // read's loads minted. A store a composition
                                // read or an edit holds keeps the edits
                                // queued, and the read fails as `settle`
                                // would.
                                self.cache.borrow_mut().swap_pending_loads(&mut pending);
                                let reconciled = self.reconcile(false, hooks);
                                self.cache.borrow_mut().swap_pending_loads(&mut pending);
                                if let Err(blocked) = reconciled {
                                    return ControlFlow::Break(Err(Interrupted::Failed(blocked)));
                                }
                            }
                        }
                    } else if !(loaded || clipped) {
                        if reads.is_waiting() {
                            return ControlFlow::Continue(result);
                        }
                        return ControlFlow::Break(result.map_err(Interrupted::Failed));
                    }
                    pending.clear();
                    clips.clear();
                    result = self.query_pass(&mut pass, &mut pending, &mut clips);
                    if pending.is_empty() && clips.is_empty() {
                        return ControlFlow::Break(result.map_err(Interrupted::Failed));
                    }
                }
            };
            #[cfg(feature = "rayon")]
            let flow = rayon::in_place_scope(|scope| passes(sdf::LargeReads::new(scope, &large)));
            #[cfg(not(feature = "rayon"))]
            let flow = passes(sdf::LargeReads::new(&large));
            match flow {
                ControlFlow::Break(done) => return done,
                ControlFlow::Continue(last) => result = last,
            }
        }
    }

    /// Loads the targets `pending` demands ([`load_demanded`](Self::load_demanded)),
    /// recording the work each load invalidates for the owners whose
    /// settlement demanded its target ([`pcp::Demand::owner`]): the one, or,
    /// for a target several demanded, a follow-up behind every notice,
    /// whose consequences are joint. A target no owner demanded loads for
    /// the owner current. Returns whether a load made progress. `large` is
    /// the query's scope of large decodes.
    fn owning_loads(
        &self,
        pending: &[pcp::Demand],
        hooks: &dyn CompositionHooks,
        found: &mut Vec<sdf::Path>,
        mut large: Option<&mut sdf::LargeReads<'_, '_>>,
    ) -> bool {
        if pending.iter().all(|demand| demand.owner.is_none()) {
            return self.load_demanded(pending, hooks, found, large);
        }
        // Every owner that demanded each target, then the demands of the
        // targets the same owners demanded, loaded together.
        let mut demanders: HashMap<(&str, pcp::LayerStackId), BTreeSet<pcp::Owner>> = HashMap::new();
        for demand in pending {
            let key = (demand.asset_path.as_str(), demand.context);
            demanders.entry(key).or_default().extend(demand.owner);
        }
        // Consecutive demands of the same owners load together, in the
        // order they were raised: the loads run, and the user code they run
        // commits, in composition order.
        let sets: Vec<&BTreeSet<pcp::Owner>> = pending
            .iter()
            .map(|demand| &demanders[&(demand.asset_path.as_str(), demand.context)])
            .collect();
        let mut loaded = false;
        let mut start = 0;
        let mut joints: Vec<(&BTreeSet<pcp::Owner>, pcp::Owner)> = Vec::new();
        for owners in sets.chunk_by(|a, b| a == b) {
            let demands = &pending[start..start + owners.len()];
            start += owners.len();
            let owners = owners[0];
            let owner = match owners.len() {
                0 => None,
                1 => owners.first().copied(),
                _ => {
                    let held = joints.iter().find(|(held, _)| *held == owners).map(|(_, joint)| *joint);
                    if held.is_none() {
                        let cause = Cause::Settlement(Vec::new());
                        let joint = self.new_owner(Target::FollowUp(Anchor::Back, cause));
                        self.follow_ups.borrow_mut().push(joint);
                        joints.push((owners, joint));
                    }
                    held.or(joints.last().map(|(_, joint)| *joint))
                }
            };
            let previous = owner.map(|owner| self.cache.borrow_mut().set_owner(Some(owner)));
            loaded |= self.load_demanded(demands, hooks, found, large.as_deref_mut());
            if let Some(previous) = previous {
                self.cache.borrow_mut().set_owner(previous);
            }
        }
        loaded
    }

    /// Applies a muted-set mutation and recomposes when it reports a change,
    /// then tells the stage's sinks: the canonical identifier whose muted
    /// state toggled (to `muted`) and the paths the toggle invalidated, ahead
    /// of what its settling reconciled. An unchanged set tells nothing.
    ///
    /// Drains first so the mute recomposes against a current graph and cache
    /// rather than stranding queued changes, then resolves any `${VAR}`
    /// sublayer the new selection newly exposed and reclaims the stacks a
    /// flipped variable source stranded — both with the borrows released.
    pub(super) fn apply_mute(
        &self,
        mutate: impl FnOnce(&mut pcp::LayerGraph) -> Option<pcp::MuteChange>,
        muted: bool,
        hooks: &dyn CompositionHooks,
    ) {
        // A mute rebuilds and may load the stage's layers, which a
        // composition read or an edit of one of them holds.
        assert!(
            self.store.ensure_writable().is_ok(),
            "a layer of the stage is muted from inside a composition read or an edit of its registry's layers"
        );
        self.process_pending(hooks);
        if !self.sound() {
            return;
        }
        // From inside a load or a drain the composition is part-built.
        self.assert_settled();
        let _quiet = self.quiet(hooks);
        self.begin_round();
        // The toggle's notice goes ahead of the edits its settling reconciles.
        let mark = self.mark(hooks);
        let scope = self.open_scope(Target::Mutation);
        let Some((changed, mut resynced, demands)) = self.guarded(Poisoned::Compose, || {
            self.update_pair(|graph, cache| {
                let change = mutate(graph)?;
                // The mutation already rebuilt the graph's sublayer stacks, relocates, and
                // cycle diagnostics; only the cache needs work. Removing a session variable
                // drops the root `${VAR}` sublayer it selected — the graph re-resolves the
                // already-interned layer out of the stack. Dropping the affected indices by
                // both the toggled layer's fanout and its canonical identifier reaches a
                // referrer that skipped this target while it was muted-and-never-loaded, so
                // unmuting recomposes it and the load barrier finally opens the target.
                let resynced = cache.invalidate_muting(&change);
                Some((change.changed, resynced, graph.take_sublayer_demands()))
            })
        }) else {
            if let Some(owner) = scope.close() {
                self.close_mutation(owner, &Cause::Settlement(Vec::new()), &mut Vec::new());
            }
            self.settle_follow_ups(hooks);
            return;
        };
        // An unmuted sublayer that left the graph while muted has no fanout to
        // name the prims it reaches: it joins again here, and the prims its
        // join dropped are the resyncs it adds.
        let mut found = self.guarded(Poisoned::Compose, || {
            let mut found = Vec::new();
            self.resolve_sublayer_demands(demands, hooks, &mut found);
            // The prims the mute dropped settle before the stacks they held
            // are swept.
            self.settle_work(Settled::Required, hooks, &mut found);
            found
        });
        found.append(&mut resynced);
        // A mute can flip a stack's variable source (its authored variables
        // stop contributing), stranding the old-keyed instance — the mute path
        // discards variable deltas, so the sweep is what reclaims it. Discarding
        // them costs no notice; `LayerGraph::recompose_for_mute` carries the
        // argument.
        self.reclaim(hooks, pcp::Reclaim::Muted);
        let cause = Cause::Mute {
            layer: changed.clone(),
            muted,
        };
        if let Some(owner) = scope.close() {
            self.close_mutation(owner, &cause, &mut found);
        }
        found.extend(self.discovered.take());
        // The toggle is told ahead of what it recomposed, which is told
        // only when it is anything.
        if hooks.wants_objects() {
            self.queue_at(mark, StageNotice::objects(cause, found, Vec::new()), hooks);
        }
        self.queue_at(mark, StageNotice::Muting { layer: changed, muted }, hooks);
        self.settle_follow_ups(hooks);
    }

    /// Queues `notice` for the stage's sinks at `mark`, the outbox's length
    /// when the operation it reports began: ahead of the notices of edits
    /// the operation itself reconciled. Nothing is queued with no sink to
    /// tell ([`StageNotice::reaches`]).
    fn queue_at(&self, mark: usize, notice: StageNotice, hooks: &dyn CompositionHooks) {
        // A poisoned stage dropped its outbox, and delivers nothing more.
        if !notice.reaches(hooks) || self.poisoned.get().is_some() {
            return;
        }
        // Nothing is delivered while the operation runs, a mutation
        // ([`quiet`](Self::quiet)) or a retry inside a drain, which
        // delivers once it has reconciled, so the outbox only grew since.
        debug_assert!(
            mark <= self.outbox.borrow().len(),
            "the outbox was delivered past the mark"
        );
        self.place(mark, None, notice);
    }

    /// Resolves the layer stack an edit target authors into, loading whatever
    /// the resolution demands.
    ///
    /// `authoring` is the target's captured stack identity, taken by value:
    /// loading re-enters the stage, so the caller must clone it out of the edit
    /// target rather than hold that borrow across this call. An arc target
    /// carries the exact stack it authors into by value identity, resolved
    /// against this graph. The walk is read-only and demand-driven: a chain
    /// layer not loaded here, or a contextual stack not yet composed, comes back
    /// as the demand the load barrier satisfies (opening any `${VAR}`-selected
    /// sublayers its context resolves before interning), and the walk re-runs.
    /// It ends when the identity resolves, or `Err` names the chain layer that
    /// could not be opened — authoring into a substitute stack would seed the
    /// relocate plan from the wrong members and expression variables.
    pub(super) fn resolve_authoring_stack(
        &self,
        target_layer: pcp::LayerId,
        authoring: Option<Box<pcp::StackIdentity>>,
        hooks: &dyn CompositionHooks,
    ) -> Result<StackPin<'_>, String> {
        if let Some(identity) = authoring {
            let mut found = Vec::new();
            let resolved = self.guarded(Poisoned::Compose, || {
                loop {
                    let demand = match self.layers.borrow().resolve_stack_identity(&identity) {
                        Ok(id) => return Ok(id),
                        Err(demand) => demand,
                    };
                    let layer = demand.asset_path.clone();
                    if !self.load_demanded(&[demand], hooks, &mut found, None) {
                        return Err(layer);
                    }
                }
            });
            self.discover(found, hooks);
            return resolved.map(|id| self.pin_stack(id));
        }
        // A target without a captured authoring stack (a local or variant
        // target) is inferred from layer membership: the root stack when
        // `target_layer` belongs to it, else the root-sourced stack rooted at
        // the layer itself — minted when the target was never composed in this
        // session rather than falling back to an unrelated stack (which would
        // seed the relocate plan from the wrong layers).
        self.process_pending(hooks);
        {
            let layers = self.settled_graph();
            if layers.in_root_stack(target_layer) {
                return Ok(self.pin_stack(pcp::LayerStackId::ROOT));
            }
        }
        let (id, demands) = {
            let mut graph = self.layers.borrow_mut();
            let id = graph.intern_external(target_layer, pcp::LayerStackId::ROOT).0;
            (id, graph.take_sublayer_demands())
        };
        // Pinned as it is minted: no cached index owns it yet.
        let pin = self.pin_stack(id);
        let mut found = Vec::new();
        self.guarded(Poisoned::Compose, || {
            self.resolve_sublayer_demands(demands, hooks, &mut found)
        });
        self.discover(found, hooks);
        Ok(pin)
    }

    /// Opens whatever sublayers the graph has recorded as demanded, reporting
    /// whether any layer joined. The single seam between a graph mutation and
    /// the `${VAR}` selections it newly exposed.
    fn resolve_recorded_demands(&self, hooks: &dyn CompositionHooks, found: &mut Vec<sdf::Path>) -> bool {
        let demands = self.layers.borrow_mut().take_sublayer_demands();
        self.resolve_sublayer_demands(demands, hooks, found)
    }

    /// Brings a freshly built stage's composition up: interns every collected
    /// layer, wires the sublayer DAG, seeds the muted set and the loader's
    /// recorded failures, and opens whatever the finalize recompose demanded, so
    /// the opened stage starts settled.
    ///
    /// `layers` arrives in strength order with the session layers first, so the
    /// root is the first non-session entry. A duplicate identifier (a dependency
    /// reached through both the session and root collections) collapses onto one
    /// node, which is why only fresh session layers count toward the session
    /// span and the root is captured at its original slot.
    pub(super) fn initialize(
        &self,
        layers: Vec<sdf::LoadedLayer>,
        session_layer_count: usize,
        muted: HashSet<String>,
        failures: Vec<pcp::LoadFailureSeed>,
        hooks: &dyn CompositionHooks,
    ) {
        // One cache scope spans the pass. Every probe and load of a package
        // within it shares one open of that package.
        let _scope = ar::CacheScope::begin();
        // Every layer joins through the one intern seam, which subscribes the
        // stage's recorder to it.
        let mut root = None;
        let mut session_count = 0;
        // A stage opening has no sink to tell what its loads find.
        let mut found = Vec::new();
        for (i, layer) in layers.into_iter().enumerate() {
            let (id, fresh) = self.intern_layer(layer, hooks, &mut found);
            if i == session_layer_count {
                root = Some(id);
            }
            if fresh && i < session_layer_count {
                session_count += 1;
            }
        }
        self.layers.borrow_mut().finalize(session_count, root);
        if !muted.is_empty() {
            // Seed the graph's muted set (it drops any root-layer request and
            // re-resolves identifiers on each later rebuild). The cache is still
            // empty (composition is lazy), so no cache invalidation is needed yet.
            // The raw collection diagnostics stay as the loader recorded them; the
            // muted ones are filtered out at report time (`Stage::composition_errors`)
            // against the current composed state, so an unmute restores a diagnostic
            // a muted branch had hidden.
            self.layers.borrow_mut().set_muted_identifiers(muted);
        }
        {
            let mut graph = self.layers.borrow_mut();
            for (asset_path, introduced_by, failure) in failures {
                if let Some(parent) = graph.id_of(&introduced_by)
                    && let Err(identifier) = graph.resolve_relative(&asset_path, parent)
                {
                    graph.mark_load_failed(&identifier, failure);
                }
            }
        }
        // Loading collected the initial `${VAR}` selections, but a composed
        // stack can still name an unloaded layer — an eager target's sublayer
        // selected by its own variables, or a selection open-time muting
        // exposed; drain the demands the finalize recompose recorded.
        self.resolve_recorded_demands(hooks, &mut found);
        // That drain re-derived the sublayer failures of every region — the
        // session region, the root region, and each target stack all re-resolve
        // per rebuild — as per-stack regenerable diagnostics; the loader's
        // one-shot copies of those would double-report and outlive a later fix,
        // so they are dropped.
        let superseded: Vec<pcp::CompositionDiagnostic> = {
            let graph = self.layers.borrow();
            graph
                .errors()
                .into_iter()
                .filter(|error| {
                    matches!(
                        error,
                        pcp::CompositionDiagnostic::UnresolvedSublayer { .. }
                            | pcp::CompositionDiagnostic::MalformedSublayer { .. }
                            | pcp::CompositionDiagnostic::InvalidExpression { .. }
                    )
                })
                .collect()
        };
        if !superseded.is_empty() {
            self.cache.borrow_mut().discard_collection_errors(&superseded);
        }
        // The open leaves out a layer muted by the identifier it opens under;
        // one muted by another spelling, its real path, was read, and leaves
        // the stage like one muted later.
        self.reclaim_unused_layers(hooks, pcp::Reclaim::Muted);
        // The opened stage starts settled: an edit the loads' user code
        // committed is reconciled.
        self.process_pending(hooks);
    }

    /// Reads the load rules, applies `edit`, installs the result, and reclaims
    /// the stacks the change stranded — the deliberate mutation entry.
    ///
    /// Then tells the stage's sinks what the change means, normalized,
    /// ahead of what its settling reconciled ([`Cause::LoadRules`]); a
    /// no-op edit tells nothing, and what its settling found waits for the
    /// next drain. An unload can leave payload-target stacks unreferenced
    /// for a long stretch, so this reclaims while the seam is quiet,
    /// whenever accumulated registry churn has ripened the trigger.
    /// `requested` names the paths a load or unload asked for, which the
    /// change resyncs ([`pcp::Requested`]).
    pub(super) fn install_load_rules(
        &self,
        edit: impl FnOnce(&mut pcp::LoadRules),
        requested: pcp::Requested,
        hooks: &dyn CompositionHooks,
    ) {
        // Drain before reading: a queued edit's notification may itself install
        // load rules, and `edit` is applied to whatever this read returns, so a
        // pre-drain snapshot would overwrite that change on the way back out.
        self.process_pending(hooks);
        if !self.sound() {
            return;
        }
        // A sink that changed the load rules from here on would see its
        // change overwritten by the install.
        let _quiet = self.quiet(hooks);
        self.begin_round();
        // The change's notice goes ahead of the edits that composing for it
        // reconciles, from its first composition on, which the change owns
        // the work of.
        let mark = self.mark(hooks);
        let scope = self.open_scope(Target::Mutation);
        let mut rules = self.settled_cache().load_rules().clone();
        edit(&mut rules);
        self.compose_flipped(&rules, hooks);
        let victims = self.swap_load_rules(rules, requested, hooks);
        // What the change reports is walked for the instances it registers,
        // the ancestors whose rule alone changed included.
        self.cache.borrow_mut().queue_resyncs(&victims.subtrees, &victims.ruled);
        // The prims the change dropped settle before the stacks they held are
        // swept: an unloaded payload's prims are retired, and a loaded one's
        // rebuilt.
        let mut found = Vec::new();
        self.guarded(Poisoned::Compose, || {
            self.settle_work(Settled::Required, hooks, &mut found);
        });
        self.reclaim(hooks, pcp::Reclaim::Unused);
        if let Some(owner) = scope.close() {
            self.close_mutation(owner, &Cause::LoadRules, &mut found);
        }
        found.extend(self.discovered.take());
        if victims.subtrees.is_empty() && victims.ruled.is_empty() {
            self.discover(found, hooks);
        } else if hooks.wants_objects() {
            found.extend(victims.subtrees);
            let payload = Payload::load_rules(found, victims.ruled);
            self.queue_at(mark, StageNotice::Objects(Cause::LoadRules, Box::new(payload)), hooks);
        }
        self.settle_follow_ups(hooks);
    }

    /// Composes the ancestors whose inclusion installing `rules` would flip,
    /// under the rules in force, so composing one loads nothing beneath it:
    /// the install then tells from its index whether a payload it composes
    /// reads the rule. One that fails to compose is taken to read it.
    fn compose_flipped(&self, rules: &pcp::LoadRules, hooks: &dyn CompositionHooks) {
        let flipped = self.settled_cache().flipped_ancestors(rules);
        if flipped.is_empty() {
            return;
        }
        let _ = self.query(
            |view, cache| {
                for path in &flipped {
                    let _ = cache.index(view, path);
                }
                Ok(())
            },
            hooks,
        );
    }

    /// Installs `rules` in place of the current table, with the paths
    /// `requested` names resynced beside its diff, returning what it dropped
    /// ([`pcp::RuleVictims`]).
    ///
    /// Drains first so the mutation recomposes against a current graph and
    /// cache, matching [`apply_mute`](Self::apply_mute). Reclaims nothing: this
    /// is also the transient swap behind the loadability walk, which must leave
    /// the payload-target stacks it composes untouched.
    pub(super) fn swap_load_rules(
        &self,
        rules: pcp::LoadRules,
        requested: pcp::Requested,
        hooks: &dyn CompositionHooks,
    ) -> pcp::RuleVictims {
        self.process_pending(hooks);
        if !self.sound() {
            return pcp::RuleVictims::default();
        }
        self.settled_cache_mut().set_load_rules(rules, requested)
    }

    /// Backstop for the settled operations: the queue being empty is necessary
    /// for settledness, not sufficient (see the module doc).
    /// Every case panics in every build: an access while a drain, a layer
    /// load or a mutable borrow of the graph has the composition part-built,
    /// or with edits queued, which would make the access stale. A shared
    /// borrow is one settled read nested in another.
    fn assert_settled(&self) {
        // A poisoned stage reached while a panic unwinds is read as it was
        // left: a second panic would abort.
        if !self.sound() {
            return;
        }
        assert!(
            !self.reconciling.get() && !self.loading.get(),
            "the stage is read by user code a layer load runs (a resolver, a file format), while it is part-composed"
        );
        assert!(
            !self.layers.is_borrowed_mut(),
            "the stage is read by user code its composition runs (a resolver), while it is part-composed"
        );
        if self.pending_is_empty() {
            return;
        }
        assert!(
            self.store.ensure_writable().is_ok(),
            "the stage is read from inside a composition read or an edit of its registry's layers, with edits queued"
        );
        panic!("settled composition access with edits still queued: drain through Stage::process_pending first");
    }

    /// [`assert_settled`](Self::assert_settled) for an access to the cache,
    /// shared or (with `write`) mutable: an index build holds it mutably,
    /// and a read of it shares it.
    fn assert_cache_settled(&self, write: bool) {
        self.assert_settled();
        // Reached while a panic unwinds, the poisoned stage is read as left.
        if self.poisoned.get().is_some() {
            return;
        }
        let held = match write {
            true => self.cache.is_borrowed(),
            false => self.cache.is_borrowed_mut(),
        };
        assert!(
            !held,
            "the stage is composed by user code its composition runs (a resolver), while it is part-composed"
        );
    }
}

/// A registration scope ([`StageComposition::open_scope`]), open while a
/// sink listens. Its close takes its owner, for the close that reports its
/// work; one dropped unclosed, by an early return or a panic, is abandoned
/// ([`StageComposition::abandon`]).
pub(super) struct Scope<'a> {
    /// The composition the scope is on.
    composition: &'a StageComposition,
    /// The scope's owner, `None` once closed or when no sink listened.
    owner: Option<pcp::Owner>,
}

impl Scope<'_> {
    /// Takes the scope's owner for its close.
    fn close(mut self) -> Option<pcp::Owner> {
        self.owner.take()
    }
}

impl Drop for Scope<'_> {
    fn drop(&mut self) {
        if let Some(owner) = self.owner.take() {
            self.composition.abandon(owner);
        }
    }
}

/// A mutation's scope ([`StageComposition::quiet`]).
#[must_use = "a mutation's scope delivers once it drops"]
pub(super) struct Quiet<'a> {
    /// The composition the scope is on.
    composition: &'a StageComposition,
    /// What delivers the notices the mutation queued, once it ends.
    hooks: &'a dyn CompositionHooks,
    /// Clears the composition's quiet flag, unless an enclosing scope set
    /// it.
    quiet: Option<sdf::StopRunning<'a>>,
    /// Defers the frees of layers the mutation leaves to its end.
    hold: Option<sdf::SweepHold<'a>>,
}

impl Drop for Quiet<'_> {
    fn drop(&mut self) {
        // The flag clears before the hold releases, so a sink of a freed
        // layer that reads the stage delivers.
        self.quiet.take();
        self.hold.take();
        // A panic unwinding runs no sink.
        if !thread::panicking() {
            self.composition.process_pending(self.hooks);
        }
    }
}

/// A layer stack kept from the stack sweep while it lives
/// ([`StageComposition::pin_stack`]).
#[must_use = "a stack is kept only while its pin lives"]
pub(super) struct StackPin<'a> {
    /// The composition's pins, which this one leaves as it drops.
    pinned: &'a RefCell<Vec<pcp::LayerStackId>>,
    /// The stack pinned.
    stack: pcp::LayerStackId,
}

impl StackPin<'_> {
    /// The stack pinned.
    pub(super) fn id(&self) -> pcp::LayerStackId {
        self.stack
    }
}

impl Drop for StackPin<'_> {
    fn drop(&mut self) {
        let mut pinned = self.pinned.borrow_mut();
        if let Some(at) = pinned.iter().position(|&stack| stack == self.stack) {
            pinned.swap_remove(at);
        }
    }
}

/// One transaction's entries, the next a drain reconciles.
enum Group {
    /// A transaction that did not land, by id.
    Aborted(u64),
    /// A change to the stage that no layer edit made.
    Stage(StageNotice),
    /// A transaction's layer edits, one per layer it committed.
    Edit(Vec<PendingEdit>),
}

/// Takes the next transaction's entries off a drain's snapshot. Entries
/// committed under one transaction id are contiguous — a transaction's layers
/// record together, and the id increases across transactions — so grouping by
/// adjacent equal id carves the queue into per-transaction groups. Each group
/// applies as its own composed change, so unrelated edits (a direct
/// commit through a `Stage::layer` handle, sitting pending when the next
/// stage edit lands) stay separate rather than merging into one event. An
/// aborted transaction leaves one entry per layer it reached, and reports
/// once, in its place among the commits.
fn next_group(queue: &mut VecDeque<Pending>) -> Option<Group> {
    Some(match queue.pop_front()? {
        Pending::Aborted(generation) => {
            let same = |next: &mut Pending| matches!(next, Pending::Aborted(g) if *g == generation);
            while queue.pop_front_if(same).is_some() {}
            Group::Aborted(generation)
        }
        Pending::Stage(notice) => Group::Stage(notice),
        Pending::Edit(edit) => {
            let generation = edit.generation;
            let same = |next: &mut Pending| matches!(next, Pending::Edit(edit) if edit.generation == generation);
            let mut group = vec![edit];
            while let Some(Pending::Edit(edit)) = queue.pop_front_if(same) {
                group.push(edit);
            }
            Group::Edit(group)
        }
    })
}

/// Whether `path` is a `/__Prototype_N` root, which a notice names beside
/// the stage paths it resyncs. A property of the root is not one.
pub(super) fn is_prototype_root(path: &sdf::Path) -> bool {
    pcp::is_prototype_namespace(path) && path.is_root_prim() && path.is_prim()
}

/// The roots `minted` credits, each with the owner it is reported for. A
/// root [`SILENT`] restored under its own identity is reported to no one:
/// the temporary rules that retired it told no one either. A root it minted
/// or made public was told to no sink, and is reported with what operations
/// found ([`CARRY`]).
fn credits(minted: Vec<pcp::Minted>) -> impl Iterator<Item = (sdf::Path, pcp::Owner)> {
    minted.into_iter().filter_map(|minted| match minted.owner {
        SILENT if minted.restored => None,
        SILENT => Some((minted.root, CARRY)),
        owner => Some((minted.root, owner)),
    })
}

/// The prototype roots `notice` names a change of.
fn prototype_roots(notice: &StageNotice) -> Vec<sdf::Path> {
    match notice {
        StageNotice::Objects(_, payload) => payload.prototype_roots().cloned().collect(),
        StageNotice::EditTarget | StageNotice::Muting { .. } => Vec::new(),
    }
}

/// Names `roots`, prototype roots a notice ahead of position `from` in the
/// outbox tells, in each interpolation change queued from there on: it
/// resyncs every prototype its sinks were told of
/// ([`StageComposition::name_prototypes`]). The roots are asked for only
/// where such a change is queued.
fn name_behind(outbox: &mut VecDeque<Notice>, from: usize, roots: impl FnOnce() -> Vec<sdf::Path>) {
    let interpolation =
        |notice: &Notice| matches!(notice, Notice::Stage(_, StageNotice::Objects(Cause::Interpolation, _)));
    if !outbox.range(from..).any(interpolation) {
        return;
    }
    let roots = roots();
    if roots.is_empty() {
        return;
    }
    for notice in outbox.range_mut(from..) {
        if let Notice::Stage(_, StageNotice::Objects(Cause::Interpolation, payload)) = notice {
            payload.add_resynced(roots.clone());
        }
    }
}

/// Poisons the stage when dropped armed: a panic left the step it guards
/// ([`StageComposition::guarded`]).
struct Unwind<'a> {
    /// The composition's poison, set as the guard drops armed.
    poisoned: &'a Cell<Option<Poisoned>>,
    /// What the guarded step was, named by the poison.
    cause: Poisoned,
    /// Whether the step is still running: disarmed once it returns.
    armed: bool,
}

impl Drop for Unwind<'_> {
    fn drop(&mut self) {
        if self.armed && self.poisoned.get().is_none() {
            self.poisoned.set(Some(self.cause));
        }
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::panic::{self, AssertUnwindSafe};

    use super::*;

    fn composition() -> StageComposition {
        StageComposition::new(
            pcp::LayerGraph::new(sdf::LayerRegistry::default()),
            pcp::IndexCache::new(
                pcp::VariantFallbackMap::new(),
                pcp::LoadRules::all(),
                pcp::PopulationMask::all(),
                pcp::Diagnostics::default(),
            ),
        )
    }

    fn edit() -> PendingEdit {
        PendingEdit {
            generation: 0,
            own: false,
            replay: None,
            layer: pcp::LayerId::from_raw(0),
            changes: sdf::ChangeList::new(),
            provenance: None,
            prior_default_prim: None,
            footprint: None,
        }
    }

    /// A read's scope ranks below every other owner in a claim, whatever
    /// the ids.
    #[test]
    fn read_scope_ranks_least() {
        let composition = composition();
        composition.listening.set(true);
        let read = composition.open_scope(Target::Found);
        let edit = composition.open_scope(Target::Mutation);
        let (read_owner, edit_owner) = (read.owner.expect("a sink listens"), edit.owner.expect("a sink listens"));
        for ranked in [edit_owner, CARRY, SILENT] {
            assert!(read_owner < ranked, "{read_owner:?} outranks {ranked:?}");
        }
        assert!(read_owner > READ, "the newer of two least owners wins");
    }

    /// An empty queue is settled, so the settled reads run.
    #[test]
    fn settled_access_when_empty() {
        let composition = composition();
        assert_eq!(composition.settled_graph().len(), 0);
        assert_eq!(composition.settled_cache().indexed_count(), 0);
    }

    /// A queued edit leaves the state unsettled, and the backstop says so.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "settled composition access with edits still queued")]
    fn settled_access_asserts_queued() {
        let composition = composition();
        composition.record_pending(edit());
        let _ = composition.settled_graph();
    }

    /// Draining the queue restores settled access.
    #[test]
    fn drain_restores_settled_access() {
        let composition = composition();
        composition.record_pending(edit());
        assert_eq!(composition.take_pending().len(), 1);
        assert_eq!(composition.settled_graph().len(), 0);
    }

    /// The snapshot is owned, so recording while it is being processed succeeds
    /// and the new edit lands in a fresh queue for the next drain.
    #[test]
    fn drain_snapshot_is_owned() {
        let composition = composition();
        composition.record_pending(edit());

        let snapshot = composition.take_pending();
        // Standing in for a sink authoring from `after_commit`.
        composition.record_pending(edit());
        assert_eq!(snapshot.len(), 1, "the snapshot is unaffected by the new edit");

        assert_eq!(composition.take_pending().len(), 1, "the new edit awaits its own drain");
        assert!(composition.take_pending().is_empty());
    }

    /// A subscriber that captures nothing, for hooks with no stage to record.
    struct Unobserved;

    impl sdf::Subscriber for Unobserved {
        fn prepare(&self, _commit: &sdf::PendingCommit<'_>) -> Option<Box<dyn sdf::Prepared>> {
            None
        }
    }

    /// A subscription to `layer` that records nothing.
    fn unobserved(layer: &sdf::LayerHandle) -> sdf::Subscription {
        layer
            .subscribe(Rc::new(Unobserved))
            .expect("the layer joins between edits")
    }

    /// Hooks that accept every notice, for exercising the operations that need
    /// a stage without one existing.
    struct StubHooks;

    impl CompositionHooks for StubHooks {
        fn subscribe_layer(&self, _id: pcp::LayerId, layer: &sdf::LayerHandle) -> sdf::Subscription {
            unobserved(layer)
        }

        fn wants_notice(&self) -> bool {
            true
        }

        fn deliver(&self, _outgoing: &Outgoing, _next: &Cell<u64>) {}
    }

    /// `swap_load_rules` drains before installing, so a queued edit is
    /// reconciled rather than stranded by the mutation.
    #[test]
    fn swap_rules_drains_first() {
        let composition = composition();
        composition.record_pending(edit());

        composition.swap_load_rules(pcp::LoadRules::none(), pcp::Requested::default(), &StubHooks);

        assert!(
            composition.pending_is_empty(),
            "the queued edit was reconciled by the swap's drain"
        );
        assert_eq!(
            composition
                .settled_cache()
                .load_rules()
                .effective_rule(&sdf::Path::abs_root()),
            pcp::Rule::None
        );
    }

    /// A rule change made from a notification fired during the install's own
    /// drain survives: the table is read after the drain, so the install does not
    /// overwrite it with a pre-drain snapshot.
    #[test]
    fn install_rules_keeps_reentrant_change() {
        struct RuleSetter<'a>(&'a StageComposition, Cell<bool>);
        impl CompositionHooks for RuleSetter<'_> {
            fn subscribe_layer(&self, _id: pcp::LayerId, layer: &sdf::LayerHandle) -> sdf::Subscription {
                unobserved(layer)
            }
            fn wants_notice(&self) -> bool {
                true
            }
            fn deliver(&self, outgoing: &Outgoing, _next: &Cell<u64>) {
                // Standing in for a sink installing load rules from `after_commit`.
                if matches!(outgoing, Outgoing::Record(_)) && !self.1.replace(true) {
                    self.0
                        .install_load_rules(|rules| *rules = pcp::LoadRules::none(), pcp::Requested::default(), self);
                }
            }
        }

        let composition = composition();
        composition.record_pending(edit());
        let hooks = RuleSetter(&composition, Cell::new(false));

        // A no-op batch: everything it installs comes from the table it read.
        composition.install_load_rules(|_| {}, pcp::Requested::default(), &hooks);

        assert_eq!(
            composition
                .settled_cache()
                .load_rules()
                .effective_rule(&sdf::Path::abs_root()),
            pcp::Rule::None,
            "the re-entrant rule change was not overwritten"
        );
    }

    /// `deliver` runs with no composition borrow held, so a sink may read the
    /// stage or author into it.
    #[test]
    fn notify_runs_unborrowed() {
        struct BorrowProbe<'a>(&'a StageComposition, Cell<bool>);
        impl CompositionHooks for BorrowProbe<'_> {
            fn subscribe_layer(&self, _id: pcp::LayerId, layer: &sdf::LayerHandle) -> sdf::Subscription {
                unobserved(layer)
            }
            fn wants_notice(&self) -> bool {
                true
            }
            fn deliver(&self, outgoing: &Outgoing, _next: &Cell<u64>) {
                if !matches!(outgoing, Outgoing::Record(_)) {
                    return;
                }
                // A mutable borrow of each cell succeeds only while neither is
                // borrowed.
                let free = panic::catch_unwind(AssertUnwindSafe(|| {
                    drop(self.0.layers.borrow_mut());
                    drop(self.0.cache.borrow_mut());
                }));
                self.1.set(free.is_ok());
            }
        }

        let composition = composition();
        let probe = BorrowProbe(&composition, Cell::new(false));
        composition.record_pending(edit());
        composition.process_pending(&probe);
        assert!(probe.1.get(), "deliver saw both cells free");
    }

    /// A query pass releases both borrows and hands back what it demanded, so
    /// the caller can take the graph mutably to open the demanded layers.
    #[test]
    fn query_pass_releases_borrows() {
        let composition = composition();
        let mut demands = Vec::new();
        let count = composition
            .query_pass(
                |layers, cache| Ok(layers.len() + cache.indexed_count()),
                &mut demands,
                &mut Vec::new(),
            )
            .expect("query runs");
        assert_eq!(count, 0);
        assert!(demands.is_empty(), "an empty stage demands nothing");
        // Both borrows are gone, so a mutable pair is available immediately.
        composition.update_pair(|layers, _| assert_eq!(layers.len(), 0));
    }

    /// Follow-ups queued behind one commit go out in the order they were
    /// queued, together behind its notice and ahead of the next commit's,
    /// and behind a follow-up of it already going out.
    #[test]
    fn follow_ups_fifo() {
        let committed = |generation| {
            Notice::Committed(Rc::new(CompositionNotice {
                record: TxnRecord {
                    layer_changes: Vec::new(),
                    provenance: Provenance::LocalStack,
                    generation,
                    own: false,
                    replay: None,
                },
                payload: None,
                footprints: Vec::new(),
            }))
        };
        let follow_up = |path: &str| {
            let path = sdf::path(path).expect("a valid path");
            StageNotice::objects(Cause::Settlement(vec![7]), vec![path], Vec::new())
        };
        let named = |generation: u64, notice: &StageNotice| match notice {
            StageNotice::Objects(_, payload) => {
                let paths: Vec<_> = payload.paths().map(ToString::to_string).collect();
                format!("{generation}:{}", paths.join(","))
            }
            _ => "other".to_owned(),
        };
        let order = |composition: &StageComposition| -> Vec<String> {
            composition
                .outbox
                .borrow()
                .iter()
                .map(|notice| match notice {
                    Notice::Committed(notice) => notice.record.generation.to_string(),
                    Notice::Stage(Some(generation), notice) => named(*generation, notice),
                    Notice::Outgoing(Outgoing::Stage(Some(generation), notice), _) => named(*generation, notice),
                    _ => "other".to_owned(),
                })
                .collect()
        };
        let queued = composition();
        queued.outbox.borrow_mut().extend([committed(7), committed(8)]);
        queued.insert_after(Anchor::Commit(7), follow_up("/A"));
        queued.insert_after(Anchor::Commit(7), follow_up("/B"));
        assert_eq!(order(&queued), ["7", "7:/A", "7:/B", "8"]);

        // Commit 7's record is out, and its first follow-up is going out as
        // a sink commits 8.
        let in_flight = composition();
        let outgoing = Outgoing::Stage(Some(7), Rc::new(follow_up("/A")));
        in_flight
            .outbox
            .borrow_mut()
            .extend([Notice::Outgoing(outgoing, 1), committed(8)]);
        in_flight.insert_after(Anchor::Commit(7), follow_up("/B"));
        assert_eq!(order(&in_flight), ["7:/A", "7:/B", "8"]);
    }

    /// A notice queued at a mark ahead of an interpolation change names the
    /// prototype roots it tells in that change.
    #[test]
    fn queue_at_names_roots() {
        let root = sdf::path("/__Prototype_1").expect("a valid path");
        let composition = composition();
        let interpolation = StageNotice::objects(Cause::Interpolation, vec![sdf::Path::abs_root()], Vec::new());
        composition
            .outbox
            .borrow_mut()
            .push_back(Notice::Stage(None, interpolation));
        let found = StageNotice::objects(Cause::Found, vec![root.clone()], Vec::new());
        composition.queue_at(0, found, &StubHooks);

        let outbox = composition.outbox.borrow();
        let Some(Notice::Stage(None, StageNotice::Objects(Cause::Interpolation, payload))) = outbox.get(1) else {
            panic!("the interpolation change stays behind the mark");
        };
        assert!(payload.paths().any(|path| *path == root), "the root is named");
    }

    /// A prototype root is the root prim alone: neither a property of it nor
    /// a prim beneath it.
    #[test]
    fn prototype_root_spellings() -> Result<()> {
        assert!(is_prototype_root(&sdf::path("/__Prototype_1")?));
        for path in ["/__Prototype_1.x", "/__Prototype_1/C", "/A"] {
            assert!(!is_prototype_root(&sdf::path(path)?), "{path}");
        }
        Ok(())
    }
}
