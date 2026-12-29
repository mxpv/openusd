//! Per-prim composition index storage and its dependency tracking — the Rust
//! analog of C++ `PcpCache`'s index map plus `Pcp_Dependencies`.
//!
//! [`IndexStore`] owns one composed [`PrimEntry`] per prim, keyed by composed
//! path, together with the reverse `(layer, site) → prim-index-path`
//! [`Dependencies`] map that drives surgical invalidation. The two are written
//! and dropped in lockstep — every insert registers dependencies and every
//! removal retracts them — so the store exposes only paired mutations, never
//! raw mutable access to either map. A removal records the dropped prim in the
//! work set, which keeps the stacks it owned until settlement rebuilds or
//! retires it. [`IndexCache`](super::index_cache::IndexCache) holds one and
//! coordinates the cross-cutting concerns (transient query errors, the
//! prototype registry, the value-clip cache) around the store's index and
//! dependency queries.

use std::collections::hash_map::Entry;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::iter;
use std::mem;
use std::slice;

use rustc_hash::FxHashMap;

use crate::sdf::{self, Path};
use crate::tf::{self, par::*};
use crate::vt;

use super::dependencies::{Dependencies, Registration};
use super::diagnostics::Diagnostics;
use super::instancing::{RetiredPrototype, is_prototype_root, project_cached_paths};
use super::layer_graph::{GraphState, LayerRead, LayerView};
use super::layer_stack::{LayerStackId, StackMarks};
use super::prim_index::{
    CompositionContext, DependencyMask, NodeRuns, PrimEntry, PrimIndex, TargetMemo, TargetMemoKey,
};
use super::{CompositionDiagnostic, LayerId, QueryError};

/// Per-prim composition index storage with dependency tracking. See the
/// [module docs](self).
#[derive(Default)]
pub(super) struct IndexStore {
    /// Per-prim composition records, keyed by composed path. A
    /// [`sdf::PathTable`] so [`remove_subtrees`](Self::remove_subtrees) erases
    /// an invalidated subtree by a namespace walk.
    entries: sdf::PathTable<PrimEntry>,
    /// Reverse `(layer, site) → prim-index-path` map for surgical invalidation,
    /// kept in lockstep with `entries`, but for the registrations
    /// [`unfiled`](Self::unfiled) holds.
    deps: Dependencies,
    /// While filing is deferred ([`defer_filing`](Self::defer_filing)), the
    /// registrations of the entries [`insert`](Self::insert) cached since
    /// the dependencies were last read or changed, which are filed together
    /// before they next are.
    unfiled: Option<Vec<(Path, Registration)>>,
    /// Sentinel returned by [`cached`](Self::cached) for a path left uncached
    /// because its build demanded a not-yet-loaded layer.
    empty_index: PrimIndex,
    /// Cache-owner counts: for each non-root layer stack, how many cached
    /// entries' arenas, and how many work-set entries, reference it.
    /// Incremented by [`insert`](Self::insert) and by each copy
    /// [`transfer_work`](Self::transfer_work) places, kept when a removal
    /// moves an entry into the work set, and decremented when a work-set
    /// entry settles or retires, so the key set is exactly the
    /// stacks the cache keeps alive — the mark set
    /// ([`mark_live_stacks`](Self::mark_live_stacks)) without walking any
    /// arena.
    stack_owners: HashMap<LayerStackId, usize>,
    /// Whether some stack lost its last cache owner since the last sweep —
    /// the signal that schedules a reclamation pass at the next edit seam,
    /// deliberately unthresholded: a work-set entry that settles or retires,
    /// releasing a stack's last owner, lets the sweep retire it (and its
    /// diagnostics) promptly.
    ownership_lost: bool,
    /// What each prim dropped alone read and handed its cached descendants,
    /// until [`take_settled`](Self::take_settled) takes it. The prim keeps a
    /// registration as long, so a change still reaches the descendants.
    handed: sdf::PathTable<Handed>,
    /// The prims settled since the last [`take_settled`](Self::take_settled).
    settled: Vec<Path>,
    /// Source of every [`PrimRevision`] this store hands out. Monotonic and
    /// never reset, so a value it minted is never minted again.
    next_revision: u64,
    /// The work set: each cached prim a removal dropped, by path, with the
    /// stacks its index owned, which stay counted as owned until the entry
    /// settles or retires.
    evicted: sdf::PathTable<Unsettled>,
    /// The prototypes an invalidation retired, with the instances that shared
    /// them, kept with the work set until settlement transfers their
    /// descendants' work.
    retired: Vec<RetiredPrototype>,
    /// Each retired record's position in [`retired`](Self::retired), by its
    /// root.
    retired_at: sdf::PathMap<usize>,
    /// The settlement round: a prim whose settling failed is not tried again
    /// in the round it failed in ([`begin_round`](Self::begin_round)).
    round: u64,
    /// How many prims removals have moved into the work set. Monotonic, so a
    /// caller can tell whether work was added since it last looked.
    evictions: u64,
    /// Who the work that removals and retirements queue is recorded for
    /// ([`set_owner`](Self::set_owner)): `None` while no one is told of it.
    owner: Option<Owner>,
    /// The walk work: each path whose instances settlement registers, for
    /// the owner the prototypes it composes are reported for
    /// ([`queue_walk`](Self::queue_walk)).
    walks: sdf::PathTable<WalkItem>,
    /// Whether a removal queues its paths to walk
    /// ([`set_walking`](Self::set_walking)): off while a change is applied,
    /// whose removals can name a layer's own paths.
    quiet_removals: bool,
    /// Whether walk work is queued at all
    /// ([`set_complete`](Self::set_complete)): on while someone is told every
    /// prototype a resynced subtree holds.
    complete: bool,
}

/// Who a unit of settlement work, and what settling it registers, is
/// reported for. The id is the stage's to hand out and to map to a notice:
/// `pcp` compares ids, which grow with the order they were handed out in,
/// and interprets only whether an owner is least ([`least`](Self::least)).
/// A least owner orders below every other.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Owner {
    /// Whether the owner outranks the least ones in a claim.
    ranked: bool,
    /// The stage's id for the owner.
    id: u64,
}

impl Owner {
    /// The least owner with the first id.
    pub(crate) const LEAST: Self = Self::least(0);

    /// The owner of what survived the operation that queued it, which no
    /// other operation answers for.
    pub(crate) const CARRY: Self = Self::new(1);

    /// The owner with `id` that outranks the least ones.
    pub(crate) const fn new(id: u64) -> Self {
        Self { ranked: true, id }
    }

    /// The owner with `id` that every other owner outranks in a claim
    /// ([`IndexStore::claim`]), whatever path either's work covers.
    pub(crate) const fn least(id: u64) -> Self {
        Self { ranked: false, id }
    }

    /// The stage's id for the owner.
    pub(crate) const fn id(self) -> u64 {
        self.id
    }

    /// Who a prim changed by settling this owner's work is reported for: a
    /// read's work reports what it registers as discoveries, and a change is
    /// none.
    pub(super) fn of_change(self) -> Self {
        if self.ranked { self } else { Self::CARRY }
    }

    /// Who owns work `held` owned once this owner's change reaches it: this
    /// owner, unless it is least and `held` is not.
    fn over(self, held: Option<Owner>) -> Owner {
        held.filter(|held| held.ranked && !self.ranked).unwrap_or(self)
    }
}

/// A path whose instances settlement registers
/// ([`IndexStore::queue_walk`]).
#[derive(Debug, Clone)]
pub(super) struct WalkItem {
    /// The walk of the prim itself.
    pub(super) here: Walk,
    /// The walk of the prim's descendants, when the item covers its subtree.
    pub(super) below: Option<Walk>,
    /// The round the walk last failed in.
    pub(super) failed_in: Option<u64>,
}

impl WalkItem {
    /// The owners the item's parts are walked for.
    fn owners(&self) -> impl Iterator<Item = Owner> {
        iter::once(self.here.owner).chain(self.below.map(|walk| walk.owner))
    }
}

/// Who one part of a [`WalkItem`] is walked for.
#[derive(Debug, Clone, Copy)]
pub(super) struct Walk {
    /// Whether an invalidation or a resync queued the walk, and not a walk
    /// of a parent's children or of a materialized namespace.
    pub(super) change: bool,
    /// Who the prototypes the walk registers are reported for.
    pub(super) owner: Owner,
}

impl Walk {
    /// The walk that keeps a path queued by both, by the precedence of a
    /// claim ([`IndexStore::claim`]): any other owner's outranks a least
    /// one's ([`Owner::least`]), then a change's outranks a walk's that only
    /// reaches the path, then the newer owner's.
    fn merge(self, other: Walk) -> Walk {
        let key = |walk: Walk| (walk.owner.ranked, walk.change, walk.owner);
        if key(other) > key(self) { other } else { self }
    }
}

/// What a dropped prim read and handed its children: its index and their
/// context.
pub(super) struct Handed {
    pub(super) index: PrimIndex,
    pub(super) context: CompositionContext,
    /// The stacks the index owns, still counted as owned.
    stacks: Box<[LayerStackId]>,
    /// The sites whose specs an edit added or removed that reached the prim,
    /// since the one that dropped it.
    pub(super) respecced: HashSet<(LayerId, Path)>,
    /// Whether the prim was built otherwise and dropped again since the
    /// descendants were last checked, so the index need be neither the one
    /// they compose from nor the one last reported.
    pub(super) outdated: bool,
    /// Who the drop was recorded for, whom a change of a descendant is
    /// reported for too.
    pub(super) owner: Option<Owner>,
}

impl Handed {
    /// Whether the prim was built as for `before`, an earlier drop of it: its
    /// descendants compose from either alike.
    fn is_built_as(&self, before: &Handed) -> bool {
        self.context == before.context && self.index.composes_as(&before.index)
    }

    /// Takes the place of `before`, an earlier drop of the prim, with what was
    /// recorded for it. Returns the stacks `before` owned, to be released.
    fn succeed(&mut self, before: Handed) -> Box<[LayerStackId]> {
        self.owner = self.owner.map(|owner| owner.over(before.owner)).or(before.owner);
        self.outdated |= before.outdated;
        self.respecced = before.respecced;
        before.stacks
    }
}

/// A cached prim a removal dropped, waiting in the work set.
#[derive(Debug)]
pub(super) struct Unsettled {
    /// The stacks the dropped index owned, still counted as owned.
    stacks: Box<[LayerStackId]>,
    /// The last attempt to settle the prim, when it failed: the error's
    /// text and the round it failed in.
    failure: Option<(String, u64)>,
    /// Who the prim's settlement is reported for.
    owner: Option<Owner>,
}

/// A composed prim as [`IndexStore::insert`] caches it: its index and what
/// the entry records beside it. Each is read off the index on the thread
/// that composed it, so caching the prim reads nothing more.
pub(super) struct Cacheable {
    /// The composed index.
    index: PrimIndex,
    /// The stacks the entry owns ([`owned_stacks`]).
    stacks: Box<[LayerStackId]>,
    /// The recoverable errors its build recorded.
    errors: Diagnostics,
    /// Its inconsistent-property-type conflicts.
    property_errors: Diagnostics,
}

impl Cacheable {
    /// The recoverable errors its build recorded.
    pub(super) fn errors(&self) -> &Diagnostics {
        &self.errors
    }

    /// `index` with the `errors` its build recorded and its
    /// `property_errors`, and the stacks it owns, read here.
    pub(super) fn new(index: PrimIndex, errors: Diagnostics, property_errors: Diagnostics) -> Self {
        Self {
            stacks: owned_stacks(&index).into_iter().collect(),
            index,
            errors,
            property_errors,
        }
    }

    /// The composed index.
    pub(super) fn index(&self) -> &PrimIndex {
        &self.index
    }
}

/// Validity token for a cached answer about one composed prim.
///
/// A cache that resolves something from a prim's composed state — today the
/// [`AttributeValueSource`](super::index_cache::AttributeValueSource) an
/// `AttributeQuery` replays — stamps the prim's revision beside it and rechecks
/// equality before reusing it. The answer is valid exactly while the two
/// compare equal: a rebuilt entry, an entry restaled by a value edit, and a
/// dropped entry (no token at all) each fail the check.
///
/// Values are minted only by [`IndexStore::mint_revision`], which owns the
/// counter behind them; the field is private to this module, so no production
/// seam can forge or reuse one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PrimRevision(u64);

impl PrimRevision {
    /// A revision for an entry assembled outside an [`IndexStore`], in a
    /// scratch build cache no cached answer reads. Zero is never minted, so it
    /// cannot collide with a stamp any cached answer holds.
    pub(super) fn placeholder() -> Self {
        Self(0)
    }

    /// The revision's number, unique to it.
    pub(crate) fn get(self) -> u64 {
        self.0
    }
}

/// One prim's value-tier invalidation: how far it reaches, and which resolved
/// target memos go with it.
///
/// The two travel together because they are found together — a target edit is a
/// value change on the same property — and because normalization must not
/// separate them: absorbing a work item into an ancestor's subtree carries its
/// memo keys along, where dropping the item would silently keep a stale memo.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(crate) struct ScopedInvalidation {
    /// How far from the recorded path the change reaches.
    pub scope: ValueScope,
    /// Whether the prim's composed property set may have changed, so the
    /// property-derived diagnostics recorded against it no longer describe it.
    /// Set by a property spec appearing or vanishing and by a change to a
    /// `propertyChildren` list; a value moving under an unchanged spec leaves
    /// the set alone.
    pub properties: bool,
    /// Whether the prim's composed child names may have changed, which drops
    /// the names memoized for it ([`PrimEntry::children`]).
    /// Set by a change to a `primChildren` list, a name gained or lost or the
    /// names reordered, and by a children reorder
    /// ([`sdf::ChangeFlags::REORDER_CHILDREN`]).
    pub children: bool,
    /// Resolved-target memos to drop — a `targetPaths` / `connectionPaths` edit
    /// changed a relationship or connection this prim composes in place, or one
    /// it reads through an arc. The prim's other relationships and connections
    /// keep their memos. The graph is intact, so the index survives; the next
    /// query recomposes the targets live.
    pub target_keys: BTreeSet<TargetMemoKey>,
    /// Whether the clip sets of the prims reached may resolve to other clips:
    /// clip metadata changed, or an expression variable an `asset` value
    /// reads.
    pub clips: bool,
}

/// What one change round's spec-tier refresh found across its sites
/// ([`IndexStore::refresh_specs`]), each cached prim in one of
/// [`refreshed`](Self::refreshed), [`rebuild`](Self::rebuild) and
/// [`dropped`](Self::dropped).
#[derive(Default)]
pub(super) struct SpecRescan {
    /// The indices refreshed in place, each with the fresh node runs
    /// [`IndexStore::splice_spec_stacks`] splices into its spec stack.
    pub(super) refreshed: sdf::PathMap<NodeRuns>,
    /// The indices an in-place refresh cannot make current, to drop.
    pub(super) rebuild: sdf::PathSet,
    /// The indices dropped without a resync, none of them in
    /// [`rebuild`](Self::rebuild): for a reference or payload target that
    /// started or stopped resolving, or a node the edit left to be culled
    /// ([`SpecRefresh::recompose`](crate::pcp::prim_index::SpecRefresh::recompose)).
    /// The prim composes as it did, unless its index gained its first opinion
    /// or lost its last, or settling it finds that it reads other specs. A
    /// prototype root is refreshed in place instead, as no build at its own
    /// path gives its index.
    pub(super) dropped: sdf::PathSet,
    /// The indices in which a node an arc introduced gained or lost its specs
    /// ([`SpecRefresh::arc_specs_changed`](crate::pcp::prim_index::SpecRefresh::arc_specs_changed)),
    /// whichever partition they landed in.
    pub(super) rekeyed: sdf::PathSet,
    /// The prims of [`rebuild`](Self::rebuild) whose instance key the round
    /// changed, `instanceable` composing to true. One that became an instance,
    /// or stopped being one, exchanges the prims beneath its own path for its
    /// prototype's, so its descendants drop with it.
    pub(super) instances: sdf::PathMap<InstanceState>,
    /// The prims an added spec reaches through an ancestor's dependency that
    /// have no index cached (C++ `DidChangeSpecs` finding no prim index, which
    /// it marks significant).
    pub(super) uncached: sdf::PathSet,
    /// The indices whose first opinion the round added or whose last it
    /// removed ([`PrimIndex::is_empty`](super::PrimIndex::is_empty) flipped),
    /// whichever partition they landed in: the prim appeared or vanished.
    pub(super) appeared: sdf::PathSet,
    /// The prototype roots an in-place refresh cannot make current whose key
    /// stands. Their indices stay, refreshed as
    /// [`refreshed`](Self::refreshed) records, and are reported as resynced.
    pub(super) kept: sdf::PathSet,
    /// Whether the rescan sorts the prims it reaches into
    /// [`spelled`](Self::spelled) and [`dependents`](Self::dependents), for a
    /// report of what it reached: both stay empty otherwise.
    pub(super) report: bool,
    /// The prims the rescan reached by being spelled like a site in a layer
    /// outside the stage's root layer stack, through their layer-agnostic
    /// self-registration. Such a prim is no dependent of that site.
    pub(super) spelled: sdf::PathSet,
    /// The prims the rescan reached as dependents of a site. A prim here is
    /// reported whatever else [`spelled`](Self::spelled) holds for it.
    pub(super) dependents: sdf::PathSet,
    /// Each prim a site reached, with the index of the site.
    pub(super) reached: Vec<(Path, usize)>,
    /// The index of the site being rescanned.
    pub(super) site: usize,
    /// The last layer [`in_root_stack`](Self::in_root_stack) was asked
    /// about, with its answer.
    pub(super) root_stack: Option<(LayerId, bool)>,
}

/// What a change round knows of a prim whose instance key it changed.
#[derive(Debug, Clone, Copy)]
pub(super) struct InstanceState {
    /// Whether the prim was an instance before the round.
    pub(super) before: bool,
    /// Whether a culled node of its key gained a spec, which makes it one.
    pub(super) filled: bool,
}

impl SpecRescan {
    /// Marks `prim`'s index, which an in-place refresh cannot make current, to
    /// rebuild. A prototype root whose key stands is [kept](Self::kept) with
    /// its refreshed `runs`: its index is a copy of an instance's, which no
    /// build at the root's own path gives.
    fn condemn(&mut self, prim: Path, runs: NodeRuns) {
        if is_prototype_root(&prim) && !self.rekeyed.contains(&prim) {
            self.kept.insert(prim.clone());
            self.refreshed.insert(prim, runs);
        } else {
            self.dropped.remove(&prim);
            self.rebuild.insert(prim);
        }
    }

    /// Whether `layer` is in the stage's root layer stack
    /// ([`LayerGraph::in_root_stack`](super::LayerGraph::in_root_stack)),
    /// remembered for the last layer asked: a round's sites come grouped by
    /// layer.
    fn in_root_stack(&mut self, graph: &LayerView<'_>, layer: LayerId) -> bool {
        match self.root_stack {
            Some((asked, answer)) if asked == layer => answer,
            _ => {
                let answer = graph.in_root_stack(layer);
                self.root_stack = Some((layer, answer));
                answer
            }
        }
    }
}

/// How far a value-tier invalidation reaches from the prim it is recorded at.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ValueScope {
    /// That prim alone: the change is at a site the prim reads exactly.
    #[default]
    Prim,
    /// The prim and every cached descendant. Ordered above
    /// [`Prim`](Self::Prim), so accumulating the two widens rather than
    /// narrows.
    Subtree,
}

#[cfg(test)]
impl IndexStore {
    /// Every cached entry's path and current stamp, for a test that measures
    /// how far an edit's restaling reached by diffing two snapshots.
    pub(super) fn revisions(&self) -> Vec<(Path, PrimRevision)> {
        self.entries
            .iter()
            .map(|(path, entry)| (path.clone(), entry.revision))
            .collect()
    }
}

impl IndexStore {
    /// Borrows the composed index at `path`, or `None` when no entry is cached.
    pub(super) fn index_at(&self, path: &Path) -> Option<&PrimIndex> {
        self.entries.get(path).map(|entry| &entry.index)
    }

    /// The child-propagation context cached at `path`, if any.
    pub(super) fn context_at(&self, path: &Path) -> Option<&CompositionContext> {
        self.entries.get(path).map(|entry| &entry.context)
    }

    /// Borrows the cached index at `path`, returning the empty index when the
    /// path is uncached — the transient demanded-layer case (see
    /// [`IndexCache::cached`](super::index_cache::IndexCache::cached)).
    pub(super) fn cached(&self, path: &Path) -> &PrimIndex {
        self.index_at(path).unwrap_or(&self.empty_index)
    }

    /// Whether a composed index is currently cached at `path`.
    pub(super) fn is_indexed(&self, path: &Path) -> bool {
        self.entries.contains_key(path)
    }

    /// Number of cached prim indices.
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    /// The whole per-prim table, for the builder and relocate evaluation to
    /// read already-composed indices keyed by stage path.
    pub(super) fn entries(&self) -> &sdf::PathTable<PrimEntry> {
        &self.entries
    }

    /// Read-only access to the dependency map for change-driven
    /// invalidation, which runs while filing is not deferred
    /// ([`defer_filing`](Self::defer_filing)).
    pub(super) fn dependencies(&self) -> &Dependencies {
        debug_assert!(self.unfiled.is_none(), "the dependencies read while filing is deferred");
        &self.deps
    }

    /// Every recoverable build error across all cached entries, in the path
    /// order of the prims that recorded them, for
    /// [`composition_errors`](super::IndexCache::composition_errors).
    pub(super) fn errors(&self) -> impl Iterator<Item = &CompositionDiagnostic> {
        let mut erring: Vec<(&Path, &PrimEntry)> = self
            .entries
            .iter()
            .filter(|(_, entry)| !entry.errors.is_empty() || !entry.property_errors.is_empty())
            .collect();
        erring.sort_unstable_by_key(|(path, _)| *path);
        erring
            .into_iter()
            .flat_map(|(_, entry)| entry.errors.iter().chain(entry.property_errors.iter()))
    }

    /// Marks every layer stack some cached prim index, or a work-set entry,
    /// owns — the key set of
    /// the maintained owner counts, so no arena is walked. The counts cover
    /// every arena node, inert and culled included, since query paths still
    /// dereference their stacks (the spec-tier refresh reads culled nodes, and
    /// a caller-held [`PrimIndex`] clone reaches every node); prototype
    /// indices are ordinary entries, counted the same way.
    pub(super) fn mark_live_stacks(&self, marks: &mut StackMarks) {
        for &stack in self.stack_owners.keys() {
            marks.mark(stack);
        }
    }

    /// Replaces a cached entry's property-derived diagnostics
    /// ([`PrimEntry::property_errors`]), when one is cached at `path`.
    ///
    /// Wholesale replacement, because these are recomputed from the prim's
    /// whole composed property set every time that set may have moved: a
    /// conflict the recomputation no longer finds is one the edit fixed. The
    /// ones the build found arrive with the entry ([`insert`](Self::insert)).
    pub(super) fn replace_property_errors(&mut self, path: &Path, diagnostics: Diagnostics) {
        if let Some(entry) = self.entries.get_mut(path) {
            entry.property_errors = diagnostics;
        }
    }

    /// Clears every entry's recorded build errors in place, keeping the indices
    /// — the test-only reset of accumulated diagnostics.
    #[cfg(test)]
    pub(super) fn clear_errors(&mut self) {
        for (_, entry) in self.entries.iter_mut() {
            entry.errors.clear();
            entry.property_errors.clear();
        }
    }

    /// Reserves room for `additional` more entries, for a batch of inserts
    /// to cache without growing the table between them.
    pub(super) fn reserve(&mut self, additional: usize) {
        self.entries.reserve(additional);
    }

    /// Defers the filing of what [`insert`](Self::insert) registers until
    /// the dependencies are next read or changed, or filing resumes
    /// ([`resume_filing`](Self::resume_filing)). The registrations of a run
    /// of inserts are then filed as one batch.
    pub(super) fn defer_filing(&mut self) {
        debug_assert!(self.unfiled.is_none(), "filing is deferred already");
        self.unfiled = Some(Vec::new());
    }

    /// Files the registrations [`defer_filing`](Self::defer_filing) held
    /// back, and files each later one as it is made.
    pub(super) fn resume_filing(&mut self) {
        if let Some(batch) = self.unfiled.take() {
            file_all(&mut self.deps, &self.entries, batch);
        }
    }

    /// The dependencies, with every registration filed.
    fn deps_mut(&mut self) -> &mut Dependencies {
        if let Some(batch) = &mut self.unfiled
            && !batch.is_empty()
        {
            file_all(&mut self.deps, &self.entries, mem::take(batch));
        }
        &mut self.deps
    }

    /// Caches `prim` at `path` with the `context` its children inherit,
    /// registering its dependencies: the `registration` derived from the
    /// index and its build ([`Registration::of`]), filed now or, while
    /// filing is deferred ([`defer_filing`](Self::defer_filing)), with the
    /// batch the store files next. Returns whether it settled a work-set
    /// entry at `path`.
    pub(super) fn insert(
        &mut self,
        path: &Path,
        prim: Cacheable,
        context: CompositionContext,
        mut registration: Registration,
    ) -> bool {
        // Owner counts pair one increment per entry with one decrement at its
        // removal; a silent overwrite would double-count.
        debug_assert!(!self.entries.contains_key(path), "insert over a cached entry");
        let Cacheable {
            index,
            stacks,
            errors,
            property_errors,
        } = prim;
        self.own_stacks(stacks);
        // A prim the work set held is rebuilt: the new entry counts its own
        // stacks, so the dropped index's stop being owned.
        let settled = self.settle(path);
        let revision = self.mint_revision();
        self.entries.insert(
            path.clone(),
            PrimEntry {
                index,
                context,
                errors,
                property_errors,
                resolved_targets: HashMap::new(),
                children: None,
                instanceable: None,
                revision,
                built: revision,
            },
        );
        if let Some(batch) = &mut self.unfiled {
            batch.push((path.clone(), registration));
        } else {
            complete(&self.entries, path, &mut registration);
            self.deps.add(path, registration);
            demote_below(&mut self.deps, &self.entries, slice::from_ref(path));
        }
        settled
    }

    /// Gives the entry of each prim of `rebuilt` the index of a rebuild that
    /// reads and hands down the same, with the erased nodes and the errors it
    /// records, and files its dependencies. The entries keep their revisions.
    pub(super) fn install_refreshed(&mut self, rebuilt: Vec<(Path, Cacheable, Registration)>) {
        if rebuilt.is_empty() {
            return;
        }
        self.deps_mut();
        let mut batch = Vec::with_capacity(rebuilt.len());
        for (path, prim, registration) in rebuilt {
            let Cacheable {
                index,
                stacks,
                errors,
                property_errors,
            } = prim;
            self.own_stacks(stacks);
            let entry = self.entries.get_mut(&path).expect("a refreshed prim is cached");
            let old = mem::replace(&mut entry.index, index);
            entry.errors = errors;
            entry.property_errors = property_errors;
            self.release_stacks(owned_stacks(&old));
            batch.push((path, registration));
        }
        file_all(&mut self.deps, &self.entries, batch);
    }

    /// The next unused [`PrimRevision`]. Every stamp comes from here, so two
    /// live entries never share one and a rebuilt entry never repeats its
    /// predecessor's.
    ///
    /// Overflow is checked rather than assumed away: the token's whole contract
    /// is that equality means identity, which a wrap would break.
    fn mint_revision(&mut self) -> PrimRevision {
        self.next_revision = self
            .next_revision
            .checked_add(1)
            .expect("prim revision counter exhausted");
        PrimRevision(self.next_revision)
    }

    /// The revision stamped on the entry at `path`, or `None` when none is
    /// cached — which no cached answer may validate against.
    pub(super) fn revision_at(&self, path: &Path) -> Option<PrimRevision> {
        self.entries.get(path).map(|entry| entry.revision)
    }

    /// The revision the index cached at `path` was built at, which a restale
    /// keeps, or `None` when none is cached.
    pub(super) fn built_at(&self, path: &Path) -> Option<PrimRevision> {
        self.entries.get(path).map(|entry| entry.built)
    }

    /// Stamps a fresh revision on the cached entry at `path`, dropping the
    /// resolved-target memos at `keys` with it, and its child names with
    /// `children` — the scoped restale, for a mutation that changed what the
    /// prim composes without changing its graph.
    ///
    /// A path with no cached entry is a no-op: nothing there holds an answer.
    pub(super) fn restale(&mut self, path: &Path, keys: &BTreeSet<TargetMemoKey>, children: bool) {
        // Minted only once the entry is known to be there: a dependency fanout
        // names plenty of paths nothing is cached at, and a value handed to no
        // entry is a counter step spent on nothing.
        if !self.entries.contains_key(path) {
            return;
        }
        let revision = self.mint_revision();
        if let Some(entry) = self.entries.get_mut(path) {
            entry.revision = revision;
            for key in keys {
                entry.resolved_targets.remove(key);
            }
            if children {
                entry.children = None;
            }
        }
    }

    /// [`restale`](Self::restale) for `prefix` and every cached descendant —
    /// the reach of a mutation that follows namespace, such as a clip set an
    /// ancestor introduced, or one whose exact composed path an arc's namespace
    /// mapping puts out of reach.
    //
    // TODO(perf): the paths are collected before the walk (a stamp needs `&mut`
    // on the table the iterator borrows), so each is cloned and looked up
    // again. The root prefix makes that the whole cache — every
    // `expressionVariables` edit takes that path, since a value-time `${VAR}`
    // names the root stack's every prim.
    pub(super) fn restale_subtree(&mut self, prefix: &Path, keys: &BTreeSet<TargetMemoKey>, children: bool) {
        let paths: Vec<Path> = self.entries.subtree(prefix).map(|(path, _)| path.clone()).collect();
        for path in paths {
            self.restale(&path, keys, children);
        }
    }

    /// The cached prims in `prefix`'s subtree, `prefix` included.
    pub(super) fn subtree_paths(&self, prefix: &Path) -> Vec<Path> {
        self.entries.subtree(prefix).map(|(path, _)| path.clone()).collect()
    }

    /// Records one more ownership of each of `stacks`.
    fn own_stacks(&mut self, stacks: impl IntoIterator<Item = LayerStackId>) {
        for stack in stacks {
            *self.stack_owners.entry(stack).or_default() += 1;
        }
    }

    /// Releases one ownership of each of `stacks`, flagging a reclamation
    /// pass when a stack loses its last cache owner.
    fn release_stacks(&mut self, stacks: impl IntoIterator<Item = LayerStackId>) {
        for stack in stacks {
            match self.stack_owners.entry(stack) {
                Entry::Occupied(mut count) => {
                    *count.get_mut() -= 1;
                    if *count.get() == 0 {
                        count.remove();
                        self.ownership_lost = true;
                    }
                }
                Entry::Vacant(_) => debug_assert!(false, "released a stack with no recorded owner"),
            }
        }
    }

    /// Drops the entry at each of `paths`, recording each in the work set and
    /// holding what it handed down.
    ///
    /// Each prim dropped is walked alone for the instances it registers, for
    /// the current owner ([`set_owner`](Self::set_owner)).
    pub(super) fn remove_all<'p>(&mut self, paths: impl IntoIterator<Item = &'p Path>) {
        // What waits to be filed is filed with each prim's parent still cached.
        self.deps_mut();
        let mut victims = Vec::new();
        for path in paths {
            if let Some(entry) = self.entries.remove(path) {
                let stacks: Box<[LayerStackId]> = owned_stacks(&entry.index).into_iter().collect();
                self.evict(path, stacks.clone());
                victims.push(path.clone());
                self.hold(path, entry, stacks);
            } else if let Some(owner) = self.owner
                && let Some(unsettled) = self.evicted.get_mut(path)
            {
                // Dropped again while it waits: the latest change owns it
                // ([`Owner::over`]).
                unsettled.owner = Some(owner.over(unsettled.owner));
                if let Some(handed) = self.handed.get_mut(path) {
                    handed.owner = Some(owner.over(handed.owner));
                }
            }
        }
        if let Some(owner) = self.owner.filter(|_| !self.quiet_removals) {
            for victim in &victims {
                self.queue_walk(victim.clone(), false, true, owner);
            }
        }
    }

    /// Holds what the dropped `entry` of `path`, which owns `stacks`, handed
    /// down, in place of what an earlier drop holds. The registration of the
    /// entry stays filed.
    fn hold(&mut self, path: &Path, entry: PrimEntry, stacks: Box<[LayerStackId]>) {
        self.own_stacks(stacks.iter().copied());
        let mut handed = Handed {
            index: entry.index,
            context: entry.context,
            stacks,
            respecced: HashSet::new(),
            outdated: false,
            owner: self.owner,
        };
        if let Some(before) = self.handed.remove(path) {
            let alike = handed.is_built_as(&before);
            self.release_stacks(handed.succeed(before));
            handed.outdated |= !alike;
        }
        self.handed.insert(path.clone(), handed);
    }

    /// Drops each of `prefixes` and every namespace descendant, retracting the
    /// removed entries' dependencies together and recording each in the work
    /// set.
    ///
    /// Each prefix's subtree is walked for the instances it registers, for
    /// the current owner ([`set_owner`](Self::set_owner)).
    pub(super) fn remove_subtrees<'p>(&mut self, prefixes: impl IntoIterator<Item = &'p Path>) {
        let mut victims = Vec::new();
        for prefix in prefixes {
            // `Path::has_prefix("")` returns `true` for every absolute path, so
            // a default-constructed `Path` would silently wipe the whole store
            // without any layer-stack rebuild — almost certainly a caller bug.
            // Catch it loudly in debug builds; the absolute root (`/`) is the
            // legitimate "blow everything" prefix.
            debug_assert!(
                !prefix.is_empty(),
                "remove_subtrees called with empty prefix — use Path::abs_root() to drop everything",
            );
            // What waits in the work set beneath the prefix is the latest
            // change's too, as a prim dropped again is.
            if let Some(owner) = self.owner {
                let waiting: Vec<Path> = self.evicted.subtree(prefix).map(|(path, _)| path.clone()).collect();
                for path in waiting {
                    if let Some(unsettled) = self.evicted.get_mut(&path) {
                        unsettled.owner = Some(owner.over(unsettled.owner));
                    }
                }
            }
            for (victim, entry) in self.entries.remove_subtree(prefix) {
                let stacks = owned_stacks(&entry.index).into_iter().collect();
                self.evict(&victim, stacks);
                victims.push(victim);
            }
            // A prim dropped before with descendants cached has none now.
            for (path, handed) in self.handed.remove_subtree(prefix) {
                self.release_stacks(handed.stacks);
                victims.push(path);
            }
            if let Some(owner) = self.owner.filter(|_| !self.quiet_removals) {
                self.queue_walk(prefix.clone(), true, true, owner);
            }
        }
        self.deps_mut().remove_all(&victims);
    }

    /// Records the dropped `path` in the work set with the `stacks` its index
    /// owned, which stay counted as owned. A path is never both cached
    /// and in the work set: an insert settles it, and
    /// [`transfer_work`](Self::transfer_work) places no copy on a cached
    /// path, so dropping it again finds no entry for it there.
    fn evict(&mut self, path: &Path, stacks: Box<[LayerStackId]>) {
        let unsettled = Unsettled {
            stacks,
            failure: None,
            owner: self.owner,
        };
        let held = self.evicted.insert(path.clone(), unsettled);
        debug_assert!(held.is_none(), "a path in the work set was dropped again");
        self.evictions += 1;
    }

    /// One [`CompositionDiagnostic::SettlementFailed`] per failed work-set
    /// entry.
    pub(super) fn settlement_failures(&self) -> impl Iterator<Item = CompositionDiagnostic> + '_ {
        let work = self.evicted.subtree(&Path::abs_root());
        work.filter_map(|(path, unsettled)| {
            let (reason, _) = unsettled.failure.as_ref()?;
            Some(CompositionDiagnostic::SettlementFailed {
                path: path.clone(),
                reason: reason.clone(),
            })
        })
    }

    /// Whether the work set holds a prim to settle, a retired prototype whose
    /// descendants' work to transfer, or a dropped prim whose cached children
    /// to check.
    pub(super) fn has_work(&self) -> bool {
        if !self.walks.is_empty() {
            return true;
        }
        !self.evicted.is_empty() || !self.retired.is_empty() || !self.handed.is_empty()
    }

    /// Whether some stack lost its last cache owner since the last sweep.
    pub(super) fn ownership_lost(&self) -> bool {
        self.ownership_lost
    }

    /// Clears the ownership-loss flag after a sweep consumed it.
    pub(super) fn reset_ownership_lost(&mut self) {
        self.ownership_lost = false;
    }

    /// The paths whose entry recorded a
    /// [`MalformedLayer`](CompositionDiagnostic::MalformedLayer) or
    /// [`UnresolvedLayer`](CompositionDiagnostic::UnresolvedLayer) build error
    /// — an arc to an unreadable target that may now be readable, so the index
    /// should be dropped and re-demanded. Such an index carries no dependency
    /// on the failed target, so an ordinary layer-stack invalidation misses it.
    /// Only a failure whose asset `failed` accepts counts.
    pub(super) fn paths_with_failed_layer(&self, failed: impl Fn(&str) -> bool) -> Vec<Path> {
        let failing = self
            .entries
            .iter()
            .filter(|(_, entry)| failed_assets(&entry.errors).any(&failed));
        failing.map(|(path, _)| path.clone()).collect()
    }

    /// The assets of the layers the entry at `path` recorded as failed to
    /// load.
    pub(super) fn failed_loads(&self, path: &Path) -> impl Iterator<Item = &str> {
        let entry = self.entries.get(path).into_iter();
        entry.flat_map(|entry| failed_assets(&entry.errors))
    }

    /// Spec-tier refresh (C++ `Pcp_RescanForSpecs`): for every cached index
    /// that reads `(layer, path)` — the local prim and each dependent, found
    /// through the reverse dependency map — recompute its `has_specs` flags in
    /// place from live layer data, then partition it into
    /// [`refreshed`](SpecRescan::refreshed) (the flags were flipped in place)
    /// or [`rebuild`](SpecRescan::rebuild) (the in-place refresh cannot make it
    /// current), recording what else it finds in `rescan`.
    ///
    /// An index needs a rebuild when the local prim holds no contributing node
    /// at the site (a prior "no spec here" result), when no node of a dependent
    /// provides an added spec, when a dependent had *culled* the site that the
    /// spec now fills in, or when a dependent holds fewer nodes there than its
    /// ancestors' nodes lead to. A prototype root is kept instead while its key
    /// stands ([`kept`](SpecRescan::kept)). A prim merely spelled like the site
    /// ([`spelled`](SpecRescan::spelled)) composes nothing from it, and needs
    /// no rebuild for it.
    ///
    /// The memoized spec stack is left stale: the refresh keeps each touched
    /// node's fresh run in `rescan`, and the caller splices them in once per
    /// index via [`splice_spec_stacks`](Self::splice_spec_stacks). An index
    /// reached by several of one round's sites therefore scans each of its
    /// nodes once, and rewrites its stack once.
    pub(super) fn refresh_specs(
        &mut self,
        graph: &LayerView<'_>,
        layer: LayerId,
        path: &Path,
        rescan: &mut SpecRescan,
    ) {
        let exact = self.deps_mut().exact_lookup(graph, layer, path);
        let added = graph.layer(layer).data().has_spec(path);
        // The prims reached through a site above this one: an ancestor's
        // registration names the prims reading this site through their
        // namespace ancestors, and the arcs a culled ancestor node erased.
        let mut above: Vec<(Path, LayerStackId, usize)> = Vec::new();
        let mut placed: FxHashMap<(Path, LayerStackId), usize> = FxHashMap::default();
        for (prim, stack, direct) in self.translated_sites(graph, layer, path, Ancestry::StrictlyAbove, added) {
            let at = *placed.entry((prim.clone(), stack)).or_insert(above.len());
            if at == above.len() {
                above.push((prim, stack, 0));
            }
            above[at].2 += usize::from(direct);
        }
        let reads = |entries: &sdf::PathTable<PrimEntry>, prim: &Path| {
            entries
                .get(prim)
                .is_some_and(|entry| entry.index.reads_site(prim, layer, path, graph))
        };
        let holding = above
            .iter()
            .map(|(prim, ..)| prim)
            .filter(|prim| reads(&self.entries, prim))
            .cloned();
        for prim in dedup_owned(exact.into_iter().chain(holding).collect()) {
            // The prim at the site's own spelling is a dependent of it only
            // where the site is a stage path (its layer in the root stack) or
            // the prim's graph reads it.
            let spelled = prim == *path && !rescan.in_root_stack(graph, layer) && !reads(&self.entries, &prim);
            if rescan.report {
                match spelled {
                    true => rescan.spelled.insert(prim.clone()),
                    false => rescan.dependents.insert(prim.clone()),
                };
            }
            rescan.reached.push((prim.clone(), rescan.site));
            let Some(index) = self.entries.get_mut(&prim).map(|entry| &mut entry.index) else {
                continue;
            };
            // An index this round already condemned recomposes from scratch, so
            // only its key is of interest. One dropped only quietly is judged
            // again, for a site that rebuilds it for more.
            let condemned = rescan.rebuild.contains(&prim);
            if condemned && is_prototype_root(&prim) && rescan.rekeyed.contains(&prim) {
                continue;
            }
            // Taken out so the refresh sees what earlier sites in this round
            // already scanned, and put back under the owned path. It goes back
            // even when no node was touched, since the entry is also what earns
            // the index its revision stamp and its report.
            let mut runs = rescan.refreshed.remove(&prim).unwrap_or_default();
            let was_empty = index.is_empty();
            let refresh =
                index.refresh_has_specs_at(layer, path, prim.prim_element_count() as u16, graph.shared(), &mut runs);
            if refresh.arc_specs_changed {
                rescan.rekeyed.insert(prim.clone());
            }
            // An instance whose key gains or loses a node is another instance
            // (C++ `Pcp_ChildNodeInstanceableChanged` marking it significant).
            // The node holds specs, or did, so the index is one, or was, where
            // its composed `instanceable` is true, which an inert spec leaves
            // as it was.
            let rekeys = refresh.arc_specs_changed
                && matches!(
                    index.resolve_plain(sdf::FieldKey::Instanceable.as_str(), graph.shared()),
                    Some(Ok(Some(vt::Value::Bool(true))))
                );
            if rekeys && !is_prototype_root(&prim) {
                let state = rescan.instances.entry(prim.clone()).or_insert(InstanceState {
                    before: refresh.was_instance,
                    filled: false,
                });
                state.filled |= refresh.fills_key;
            }
            if condemned {
                continue;
            }
            // Several sites of one round may each flip it, so the set keeps
            // the parity: whether the round as a whole moved it.
            if index.is_empty() != was_empty && !rescan.appeared.remove(&prim) {
                rescan.appeared.insert(prim.clone());
            }
            // The local prim is one of its own dependents (it reads its own
            // site). Rebuild it when it carries no contributing node there;
            // rebuild any index whose culled site the spec just filled in. A
            // prim merely spelled like the site composes nothing from it: the
            // nodes it holds there are inert and introduce no dependency.
            // A layer's own spec at a `/__Prototype_N` path is no site of the
            // prototype root there.
            let uncontributing = prim == *path && !spelled && !refresh.contributing && !is_prototype_root(&prim);
            // An added spec no node contributes rebuilds the prim too, as where
            // it holds only an inert one there (C++ `DidChangeSpecs`).
            let rebuilds = refresh.needs_rebuild
                || rekeys
                || uncontributing
                || (added && !spelled && index.node_providing_spec(graph, layer, path).is_none());
            let recomposes = refresh.recompose || rescan.dropped.contains(&prim);
            if rebuilds {
                rescan.condemn(prim, runs);
            } else if recomposes && !is_prototype_root(&prim) {
                rescan.dropped.insert(prim);
            } else {
                rescan.refreshed.insert(prim, runs);
            }
        }
        // A prim reached through an ancestor of the site can lack a node for
        // the spec just added, or hold fewer than its ancestors' nodes lead to:
        // the arc it would compose through was culled and erased, so the
        // descendant never deepened a node to here. Rebuild it to pick the spec
        // up (C++ `DidChangeSpecs` adding the prim to `didChangePrims`). A
        // removed one leaves the prim as it composed: it is recorded as
        // refreshed with no node runs, for its revision stamp and its report.
        for (prim, stack, nodes) in above {
            if rescan.report {
                rescan.dependents.insert(prim.clone());
            }
            rescan.reached.push((prim.clone(), rescan.site));
            if rescan.rebuild.contains(&prim) {
                continue;
            }
            let Some(entry) = self.entries.get(&prim) else {
                if added {
                    rescan.uncached.insert(prim);
                }
                continue;
            };
            if !added {
                if !entry.index.is_empty() && !rescan.dropped.contains(&prim) {
                    rescan.refreshed.entry(prim).or_default();
                }
            } else if entry.index.node_providing_spec(graph, layer, path).is_none()
                || entry.index.inherited_at(&prim, stack, path) < nodes
            {
                let runs = rescan.refreshed.remove(&prim).unwrap_or_default();
                rescan.condemn(prim, runs);
            }
        }
    }

    /// Splices each index's refreshed node runs into its memoized spec stack —
    /// what [`refresh_specs`](Self::refresh_specs) collected this change round,
    /// one call per index however many sites reached it — and returns the paths
    /// it consumed, for the caller's resync report. Every path here has a
    /// cached entry: [`refresh_specs`](Self::refresh_specs) records only
    /// indices it found, and the round's dropped set is disjoint from them.
    pub(super) fn splice_spec_stacks(&mut self, graph: &LayerView<'_>, refreshed: sdf::PathMap<NodeRuns>) -> Vec<Path> {
        let mut touched = Vec::with_capacity(refreshed.len());
        for (path, runs) in refreshed {
            debug_assert!(
                self.entries.contains_key(&path),
                "a refreshed index left the cache before its stack was spliced",
            );
            // Flipping `has_specs` changes what the prim composes, so the
            // refresh is a mutation like any rebuild: stamp it once here, where
            // the round reaches each affected index exactly once, rather than
            // per site. The entry above is what earns the token, keeping the
            // rule [`restale`](Self::restale) states: none is minted for
            // nothing.
            let revision = self.mint_revision();
            if let Some(entry) = self.entries.get_mut(&path) {
                entry.index.respec_nodes(runs);
                entry.revision = revision;
                entry.children = None;
                // The splice is a memo nothing downstream can re-derive on
                // read, so debug builds hold it against a full rebuild: this
                // seam owns both halves of that contract, the runs the refresh
                // accumulated and the index they were spliced into. Checked for
                // every touched index, including one the round spliced nothing
                // into, since a node the refresh should have matched and missed
                // shows up only as a stack that stayed put.
                debug_assert!(
                    entry.index.spec_stack_matches_rebuild(graph.shared()),
                    "spliced spec stack diverged from a full rebuild at {path}",
                );
            }
            touched.push(path);
        }
        touched
    }

    /// The composed prim paths a change at `(layer_id, site_path)` affects,
    /// through a dependency on that site or on an ancestor of it, each named in
    /// the namespace of the prim it affects.
    ///
    /// Only the composition graph's registrations answer: a prim merely
    /// cached at `/Source` registers itself on every layer, so that it stays
    /// findable when a spec is first authored at its path, and would
    /// otherwise answer a question about `/Source` in a layer it does not
    /// read.
    pub(super) fn graph_ancestor_lookup(&self, graph: &GraphState, layer_id: LayerId, site_path: &Path) -> Vec<Path> {
        let sites = self.translated_sites(graph, layer_id, site_path, Ancestry::AtOrAbove, false);
        dedup_owned(sites.into_iter().map(|(path, ..)| path).collect())
    }

    /// The composed paths a change at `(layer_id, site_path)` is reported at
    /// beside the path itself (C++ `_AddAffectedStagePaths`, which asks
    /// `PcpCache::FindSiteDependencies` with `recurseOnSite`).
    ///
    /// A dependent counts through a registration of its own
    /// ([`Dependencies::sites_on`]), at the site's prim or above it,
    /// which names the changed path in the dependent's namespace, or, for a
    /// prim site, beneath it, which names the registered site there
    /// ([`PrimIndex::project_dependency`]). A property site reaches no prim
    /// beneath its own.
    ///
    /// This is the report's narrower question: a dependent reading the site
    /// only through its ancestors is reached through them, so invalidation
    /// keeps to [`graph_ancestor_lookup`](Self::graph_ancestor_lookup) and
    /// [`Dependencies::subtree_lookup`].
    pub(super) fn affected_paths(&self, graph: &GraphState, layer_id: LayerId, site_path: &Path) -> Vec<Path> {
        let mut out = Vec::new();
        self.dependencies()
            .sites_on(graph, layer_id, site_path, |stack, site, deps, changed| {
                for dep in deps {
                    self.project_dependent(dep, &mut out, |index, out| {
                        index.project_dependency(stack, site, changed, DependencyMask::NonRoot, out);
                    });
                }
            });
        dedup_owned(out)
    }

    /// The composed paths that depend on any site of `stack` (C++
    /// `_AddAffectedStagePaths` for a layer stack, which asks
    /// `PcpCache::FindSiteDependencies` at `/` of the stack with
    /// `PcpDependencyTypeAnyNonVirtual`): each dependent's
    /// registration, named in its namespace, and for the root stack `/`
    /// itself, the root dependency.
    ///
    /// The root stack answers `/` alone, which covers every other path it
    /// would name, without walking the stage's registrations.
    pub(super) fn stack_affected_paths(&self, stack: LayerStackId) -> Vec<Path> {
        if stack == LayerStackId::ROOT {
            return vec![Path::abs_root()];
        }
        let mut out = Vec::new();
        for (site, deps) in self.dependencies().stack_sites(stack) {
            for dep in deps {
                self.project_dependent(dep, &mut out, |index, out| {
                    index.project_dependency(stack, site, site, DependencyMask::NonVirtual, out);
                });
            }
        }
        dedup_owned(out)
    }

    /// The index cached at `dep`, a prim the dependency table names.
    ///
    /// A dropped prim answers with the index held for it until it settles.
    ///
    /// # Panics
    ///
    /// When `dep` has neither: a broken invariant that would leave a read
    /// stale.
    pub(super) fn dependent_index(&self, dep: &Path) -> &PrimIndex {
        match self.entries.get(dep) {
            Some(entry) => &entry.index,
            None => {
                &self
                    .handed
                    .get(dep)
                    .unwrap_or_else(|| panic!("dependency on {dep} has no cached index"))
                    .index
            }
        }
    }

    /// Appends to `out` the paths `translate` gives for the index cached at
    /// `dep`, each named in the namespace of `dep`
    /// ([`project_cached_paths`]).
    fn project_dependent(&self, dep: &Path, out: &mut Vec<Path>, translate: impl FnOnce(&PrimIndex, &mut Vec<Path>)) {
        let index = self.dependent_index(dep);
        let start = out.len();
        translate(index, out);
        project_cached_paths(dep, index, &mut out[start..]);
    }

    /// The composed paths reached through a graph site *above* `site_path`,
    /// translated into each dependent's own namespace.
    ///
    /// The site itself is left to [`exact_lookup`](Dependencies::exact_lookup),
    /// whose dependents read the change at their own path.
    pub(super) fn translated_ancestor_dependents(
        &self,
        graph: &GraphState,
        layer_id: LayerId,
        site_path: &Path,
    ) -> Vec<Path> {
        let sites = self.translated_sites(graph, layer_id, site_path, Ancestry::StrictlyAbove, false);
        dedup_owned(sites.into_iter().map(|(path, ..)| path).collect())
    }

    /// Joins each registered `(site, dependent)` pair to the dependent's live
    /// index and translates `site_path` through the nodes that registered it —
    /// the port of C++ `PcpCache::FindSiteDependencies`, which likewise
    /// re-finds the node and maps through it rather than storing a map function
    /// per registration.
    ///
    /// One dependent can be reached through several of its own nodes — two
    /// references to the same prim — and each names its own composed path, so
    /// this yields a path per node rather than one per dependent.
    ///
    /// Each path comes with the layer stack the site was reached through, and
    /// whether the node it translates through is a direct dependency of the
    /// dependent, one no namespace ancestor of it handed down. Without
    /// `directness` that is `true` for each.
    fn translated_sites(
        &self,
        graph: &GraphState,
        layer_id: LayerId,
        site_path: &Path,
        reach: Ancestry,
        directness: bool,
    ) -> Vec<(Path, LayerStackId, bool)> {
        let mut out = Vec::new();
        let mut paths = Vec::new();
        let mut directs = Vec::new();
        // One scratch buffer serves the whole walk: a site typically names a
        // single node.
        let mut nodes = Vec::new();
        self.dependencies()
            .ancestor_sites(graph, layer_id, site_path, |stack, site, dep| {
                if reach == Ancestry::StrictlyAbove && site == site_path {
                    return;
                }
                self.project_dependent(dep, &mut paths, |index, out| {
                    index.dependency_nodes_at(dep, layer_id, site, graph, &mut nodes);
                    nodes.retain(|&node| index.node(node).layer_stack_id() == stack);
                    // A site is registered for a direct dependency there, so a
                    // lone node is one unless an erased one registered it.
                    let ambiguous = nodes.len() > 1 || !index.culled_dependencies().is_empty();
                    let direct = match directness && ambiguous {
                        true => index.direct_subtrees(),
                        false => Vec::new(),
                    };
                    for &node in &nodes {
                        if let Some(path) = index.translate_dependency_path(node, site_path) {
                            out.push(path);
                            directs.push(direct.is_empty() || direct[node.idx()]);
                        }
                    }
                    // A culled node the index erased registered its site too,
                    // and translates through what it recorded.
                    out.extend(
                        index.translate_culled(site_path, |culled| culled.site == *site && culled.layer_stack == stack),
                    );
                    directs.resize(out.len(), true);
                });
                debug_assert_eq!(paths.len(), directs.len());
                out.extend(
                    paths
                        .drain(..)
                        .zip(directs.drain(..))
                        .map(|(path, direct)| (path, stack, direct)),
                );
            });
        out
    }

    /// The [`TargetMemo`] resolved for `prim`'s property at `key`, or `None` on
    /// a miss. See [`PrimEntry::resolved_targets`].
    pub(super) fn target_memo(&self, prim: &Path, key: &TargetMemoKey) -> Option<&TargetMemo> {
        self.entries.get(prim).and_then(|entry| entry.resolved_targets.get(key))
    }

    /// Memoizes a [`TargetMemo`] for `prim`'s property at `key`. No-op when
    /// `prim` has no cached entry (its index was dropped mid-resolution).
    pub(super) fn set_target_memo(&mut self, prim: &Path, key: TargetMemoKey, memo: TargetMemo) {
        if let Some(entry) = self.entries.get_mut(prim) {
            entry.resolved_targets.insert(key, memo);
        }
    }

    /// The child names memoized for the cached entry at `prim`
    /// ([`PrimEntry::children`]), or `None` when none are.
    pub(super) fn child_names(&self, prim: &Path) -> Option<&[tf::Token]> {
        self.entries.get(prim)?.children.as_deref()
    }

    /// Memoizes `names` as the child names of the cached entry at `prim`
    /// ([`PrimEntry::children`]). No-op when `prim` has no cached entry.
    pub(super) fn set_child_names(&mut self, prim: &Path, names: Box<[tf::Token]>) {
        if let Some(entry) = self.entries.get_mut(prim) {
            entry.children = Some(names);
        }
    }

    /// [`PrimIndex::is_instanceable`] for the cached index at `prim`, answered
    /// once per entry revision ([`PrimEntry::instanceable`]). A path with no
    /// cached entry answers `false`, as the empty stand-in index
    /// [`cached`](Self::cached) returns would.
    pub(super) fn instanceable(&mut self, layers: LayerRead<'_>, prim: &Path) -> Result<bool, QueryError> {
        let Some(entry) = self.entries.get_mut(prim) else {
            return Ok(false);
        };
        if let Some((revision, instanceable)) = entry.instanceable
            && revision == entry.revision
        {
            return Ok(instanceable);
        }
        let instanceable = entry.index.is_instanceable(layers, prim.prim_element_count() as u16)?;
        entry.instanceable = Some((entry.revision, instanceable));
        Ok(instanceable)
    }

    /// Records `instanceable` as the [`instanceable`](Self::instanceable)
    /// answer for the entry at `prim`, at its current revision. The build that
    /// cached the entry has the answer already.
    pub(super) fn seed_instanceable(&mut self, prim: &Path, instanceable: bool) {
        if let Some(entry) = self.entries.get_mut(prim) {
            entry.instanceable = Some((entry.revision, instanceable));
        }
    }
}

/// The work set's settlement operations: what composing a dropped prim
/// again, or showing it gone, does to its entry.
impl IndexStore {
    /// Starts a settlement round, in which a prim whose settling failed
    /// before is tried again.
    pub(super) fn begin_round(&mut self) {
        self.round += 1;
    }

    /// The current settlement round.
    pub(super) fn round(&self) -> u64 {
        self.round
    }

    /// How many prims removals have moved into the work set so far.
    pub(super) fn evictions(&self) -> u64 {
        self.evictions
    }

    /// The work set's paths, parents before children, less those whose
    /// settling failed in the current round.
    pub(super) fn work(&self) -> Vec<Path> {
        let work = self.evicted.subtree(&Path::abs_root());
        work.filter(|(_, unsettled)| {
            unsettled
                .failure
                .as_ref()
                .is_none_or(|&(_, failed)| failed != self.round)
        })
        .map(|(path, _)| path.clone())
        .collect()
    }

    /// Whether the work set holds `path`.
    pub(super) fn is_unsettled(&self, path: &Path) -> bool {
        self.evicted.contains_key(path)
    }

    /// Records that settling `path` failed with `reason` in the current
    /// round. The prim keeps its stacks; one failure is kept per prim, the
    /// last.
    pub(super) fn fail(&mut self, path: &Path, reason: String) {
        let round = self.round;
        if let Some(unsettled) = self.evicted.get_mut(path) {
            unsettled.failure = Some((reason, round));
        }
    }

    /// Records the failure for every work-set entry at and beneath `root`:
    /// what settling them waits on failed.
    pub(super) fn fail_work(&mut self, root: &Path, reason: &str) {
        let work: Vec<Path> = self.evicted.subtree(root).map(|(path, _)| path.clone()).collect();
        for path in work {
            self.fail(&path, reason.to_owned());
        }
    }

    /// Settles `path`: its stacks stop being owned and it leaves the work
    /// set. Returns whether the work set held it.
    pub(super) fn settle(&mut self, path: &Path) -> bool {
        let Some(settled) = self.evicted.remove(path) else {
            return false;
        };
        self.release_stacks(settled.stacks.iter().copied());
        self.settled.push(path.clone());
        true
    }

    /// Retires `path`, which composes nothing or which the population does
    /// not reach: the cached entry there, built only to decide that, is
    /// dropped without entering the work set, and the work-set entries at
    /// and beneath it leave it. Their stacks stop being owned. Returns the
    /// work-set paths that left.
    pub(super) fn retire(&mut self, path: &Path) -> Vec<Path> {
        if let Some(entry) = self.entries.remove(path) {
            self.deps_mut().remove_all(slice::from_ref(path));
            self.release_stacks(owned_stacks(&entry.index));
            self.settled.push(path.clone());
        }
        let retired = self.evicted.remove_subtree(path);
        for (_, unsettled) in &retired {
            self.release_stacks(unsettled.stacks.iter().copied());
        }
        let retired: Vec<Path> = retired.into_iter().map(|(path, _)| path).collect();
        self.settled.extend(retired.iter().cloned());
        retired
    }

    /// Records with each prim dropped and not yet settled the sites of an edit
    /// that reached it: `reached` names a prim and the index of a site.
    pub(super) fn note_respecced(&mut self, sites: &[(LayerId, Path)], reached: Vec<(Path, usize)>) {
        for (prim, site) in reached {
            if let Some(handed) = self.handed.get_mut(&prim) {
                handed.respecced.insert(sites[site].clone());
            }
        }
    }

    /// The prims settled or retired since the last call, each with what it
    /// handed down before.
    pub(super) fn take_settled(&mut self) -> Vec<(Path, Option<Handed>)> {
        let mut settled = mem::take(&mut self.settled);
        settled.sort();
        settled.dedup();
        // One dropped again settles later.
        settled.retain(|path| !self.evicted.contains_key(path));
        let mut gone = Vec::new();
        let taken = settled
            .into_iter()
            .map(|path| {
                let mut handed = self.handed.remove(&path);
                if let Some(handed) = &mut handed {
                    self.release_stacks(mem::take(&mut handed.stacks));
                    if !self.entries.contains_key(&path) {
                        gone.push(path.clone());
                    }
                }
                (path, handed)
            })
            .collect();
        if !gone.is_empty() {
            self.deps_mut().remove_all(&gone);
        }
        taken
    }

    /// Keeps `records` with the work set, for settlement to transfer their
    /// descendants' work.
    ///
    /// A record whose root the work set holds a record for already joins it,
    /// its instances added: an instance can take a retired root back, and
    /// the prototype be retired again before settlement places the first.
    ///
    /// A record without an owner takes the current one
    /// ([`set_owner`](Self::set_owner)), and a merged record the newer.
    pub(super) fn retire_prototypes(&mut self, records: impl IntoIterator<Item = RetiredPrototype>) {
        for mut record in records {
            record.owner = record.owner.or(self.owner);
            if let Some(&at) = self.retired_at.get(&record.root) {
                let merged = &mut self.retired[at];
                let mut known: sdf::PathSet = merged.instances.iter().cloned().collect();
                merged.instances.extend(
                    record
                        .instances
                        .into_iter()
                        .filter(|instance| known.insert(instance.clone())),
                );
                // Instances no round has tried yet make the merged record
                // worth trying again.
                merged.failed_in = merged.failed_in.min(record.failed_in);
                merged.owner = merged.owner.max(record.owner);
                continue;
            }
            self.retired_at.insert(record.root.clone(), self.retired.len());
            self.retired.push(record);
        }
    }

    /// Whether the work set keeps a retired-prototype record.
    pub(super) fn has_retired(&self) -> bool {
        !self.retired.is_empty()
    }

    /// Takes the retired-prototype records out for settlement to transfer.
    pub(super) fn take_retired(&mut self) -> Vec<RetiredPrototype> {
        self.retired_at.clear();
        mem::take(&mut self.retired)
    }

    /// Moves `root`'s work subtree under each of `targets`, re-rooted, each
    /// copy owning its stacks and carrying its failure; with no target, the
    /// work leaves the work set. A copy landing on a path the work set holds
    /// already merges into that entry, which owns each stack once; one
    /// landing on a cached prim is dropped, since that prim composed already.
    /// Returns the paths the work left, under `root`; none when `targets`
    /// holds `root` itself, since each path keeps its work there.
    pub(super) fn transfer_work(&mut self, root: &Path, targets: &[Path]) -> Vec<Path> {
        let taken = self.evicted.remove_subtree(root);
        for target in targets {
            for (path, unsettled) in &taken {
                let Some(path) = path.replace_prefix(root, target) else {
                    continue;
                };
                if self.entries.contains_key(&path) {
                    continue;
                }
                let held = self.evicted.get(&path).map_or(&[][..], |held| &held.stacks[..]);
                let added: Vec<LayerStackId> = unsettled
                    .stacks
                    .iter()
                    .copied()
                    .filter(|stack| !held.contains(stack))
                    .collect();
                self.own_stacks(added.iter().copied());
                if let Some(held) = self.evicted.get_mut(&path) {
                    held.stacks = held.stacks.iter().chain(&added).copied().collect();
                    if held.failure.is_none() {
                        held.failure.clone_from(&unsettled.failure);
                    }
                    held.owner = held.owner.max(unsettled.owner);
                } else {
                    let stacks = added.into_boxed_slice();
                    let failure = unsettled.failure.clone();
                    self.evicted.insert(
                        path,
                        Unsettled {
                            stacks,
                            failure,
                            owner: unsettled.owner,
                        },
                    );
                }
            }
        }
        // Each copy counted its own stacks, so the taken entries' go.
        let mut left = Vec::with_capacity(taken.len());
        for (path, unsettled) in taken {
            self.release_stacks(unsettled.stacks.iter().copied());
            left.push(path);
        }
        // A copy placed back at `root` itself kept its path.
        if targets.contains(root) {
            left.clear();
        }
        self.settled.extend(left.iter().cloned());
        left
    }
}

/// Who settlement work is reported for, and the walk work: the ownership
/// side of the work set.
impl IndexStore {
    /// Sets the owner the work queued from here on is recorded for, `None`
    /// while no one is told of it, and returns the previous one.
    pub(super) fn set_owner(&mut self, owner: Option<Owner>) -> Option<Owner> {
        mem::replace(&mut self.owner, owner)
    }

    /// Sets whether a removal queues its paths to walk, and returns whether
    /// it did.
    pub(super) fn set_walking(&mut self, walking: bool) -> bool {
        !mem::replace(&mut self.quiet_removals, !walking)
    }

    /// The owner work is recorded for now ([`set_owner`](Self::set_owner)).
    pub(super) fn owner(&self) -> Option<Owner> {
        self.owner
    }

    /// The owner the work-set prim at `path` settles for.
    pub(super) fn owner_at(&self, path: &Path) -> Option<Owner> {
        self.evicted.get(path).and_then(|unsettled| unsettled.owner)
    }

    /// Sets whether walk work is queued, dropping what is queued when not.
    pub(super) fn set_complete(&mut self, complete: bool) {
        self.complete = complete;
        if !complete {
            self.walks.clear();
        }
    }

    /// Queues `path` to walk for the instances it registers, for `owner`:
    /// its subtree when `below`, the prim alone otherwise; `change` when an
    /// invalidation or a resync queued it. A path queued already merges
    /// each part, the prim's and its descendants', on its own
    /// ([`Walk::merge`]), and is tried again whatever round it failed in.
    /// Nothing is queued unless [`set_complete`](Self::set_complete) is on.
    pub(super) fn queue_walk(&mut self, path: Path, below: bool, change: bool, owner: Owner) {
        if !self.complete {
            return;
        }
        let walk = Walk { change, owner };
        let item = WalkItem {
            here: walk,
            below: below.then_some(walk),
            failed_in: None,
        };
        self.put_walk(path, item);
    }

    /// Queues the namespace of `root`, a prototype root just registered,
    /// for `owner`, complete or not: walked for the instances it holds
    /// while [`set_complete`](Self::set_complete) is on, and otherwise kept
    /// unwalked, as the claim that credits what settles in it to `owner`
    /// ([`claim`](Self::claim)) until the operation ends
    /// ([`end_claims`](Self::end_claims)).
    pub(super) fn queue_namespace(&mut self, root: Path, owner: Owner) {
        let walk = Walk { change: false, owner };
        let item = WalkItem {
            here: walk,
            below: Some(walk),
            failed_in: None,
        };
        self.put_walk(root, item);
    }

    /// Whether the walk work is walked ([`set_complete`](Self::set_complete)).
    pub(super) fn is_complete(&self) -> bool {
        self.complete
    }

    /// Drops the namespaces kept unwalked
    /// ([`queue_namespace`](Self::queue_namespace)): the outermost operation
    /// ended, and what settles in them later is credited as it settles.
    pub(super) fn end_claims(&mut self) {
        if !self.complete {
            self.walks.clear();
        }
    }

    /// Merges `item` into the walk work at `path`, whose round of failure
    /// becomes `item`'s.
    fn put_walk(&mut self, path: Path, item: WalkItem) {
        match self.walks.get_mut(&path) {
            Some(held) => {
                held.here = held.here.merge(item.here);
                held.below = match (held.below, item.below) {
                    (Some(held), Some(walk)) => Some(held.merge(walk)),
                    (held, walk) => held.or(walk),
                };
                held.failed_in = item.failed_in;
            }
            None => {
                self.walks.insert(path, item);
            }
        }
    }

    /// The walk work's paths, parents before children, less those whose
    /// walk failed in the current round.
    pub(super) fn walk_work(&self) -> Vec<Path> {
        self.walks
            .subtree(&Path::abs_root())
            .filter(|(_, item)| item.failed_in != Some(self.round))
            .map(|(path, _)| path.clone())
            .collect()
    }

    /// Takes the walk queued at `path` out, for settlement to take its step.
    pub(super) fn take_walk(&mut self, path: &Path) -> Option<WalkItem> {
        self.walks.remove(path)
    }

    /// Puts `item` back at `path`, a walk settlement could not finish:
    /// failed in the current round when `failed`.
    pub(super) fn return_walk(&mut self, path: Path, mut item: WalkItem, failed: bool) {
        if failed {
            item.failed_in = Some(self.round);
        }
        self.put_walk(path, item);
    }

    /// The owner of the outstanding work that covers the instance at each
    /// of `paths`, when some does, for the instance's registration to be
    /// credited to. Any other owner outranks a least one
    /// ([`Owner::least`]), then the change that touched the prim outranks a
    /// walk that only reaches it, then the deepest covering path, then the
    /// newest owner. A retired record listing the instance, a dropped prim
    /// at or above it, and a walk an invalidation queued are changes; a
    /// walk of a parent's children or of a namespace is not. A walk of a
    /// prim alone covers its own path only.
    pub(super) fn claim(&self, paths: &[&Path]) -> Option<Owner> {
        let mut best: Option<(bool, bool, usize, Owner)> = None;
        let mut offer = |change: bool, depth: usize, owner: Owner| {
            let key = (owner.ranked, change, depth, owner);
            if best.is_none_or(|held| key > held) {
                best = Some(key);
            }
        };
        for &path in paths {
            for record in &self.retired {
                if let Some(owner) = record.owner
                    && record.instances.contains(path)
                {
                    offer(true, path.prim_element_count(), owner);
                }
            }
            for (at, unsettled) in self.evicted.ancestors(path) {
                if let Some(owner) = unsettled.owner {
                    offer(true, at.prim_element_count(), owner);
                }
            }
            for (at, item) in self.walks.ancestors(path) {
                let walk = if at == path { Some(item.here) } else { item.below };
                if let Some(walk) = walk {
                    offer(walk.change, at.prim_element_count(), walk.owner);
                }
            }
        }
        best.map(|(_, _, _, owner)| owner)
    }

    /// Whether any work the work set holds settles for `owner`.
    // TODO(perf): this and `reown` scan the whole work set, once for each scope
    // that closes, every outer read's included, so N reads that each leave a
    // root's walk queued cost O(N^2) before the walks run. A count of the units
    // each owner holds would answer this at once, and an index by owner would
    // let `reown` visit only that owner's units.
    pub(super) fn has_work_of(&self, owner: Owner) -> bool {
        self.evicted.iter().any(|(_, unsettled)| unsettled.owner == Some(owner))
            || self.handed.iter().any(|(_, handed)| handed.owner == Some(owner))
            || self.retired.iter().any(|record| record.owner == Some(owner))
            || self
                .walks
                .iter()
                .any(|(_, item)| item.owners().any(|held| held == owner))
    }

    /// Hands every unit of work `from` owns to `to`: its evicted prims, the
    /// prims whose children to check, its retired prototypes and its walks.
    pub(super) fn reown(&mut self, from: Owner, to: Owner) {
        for (_, unsettled) in self.evicted.iter_mut() {
            if unsettled.owner == Some(from) {
                unsettled.owner = Some(to);
            }
        }
        for (_, handed) in self.handed.iter_mut() {
            if handed.owner == Some(from) {
                handed.owner = Some(to);
            }
        }
        for record in &mut self.retired {
            if record.owner == Some(from) {
                record.owner = Some(to);
            }
        }
        for (_, item) in self.walks.iter_mut() {
            for walk in iter::once(&mut item.here).chain(item.below.as_mut()) {
                if walk.owner == from {
                    walk.owner = to;
                }
            }
        }
    }

    /// Forgets who every unit of work settles for, and drops every walk:
    /// no one is told of what they register.
    pub(super) fn forget_owners(&mut self) {
        self.walks.clear();
        for (_, unsettled) in self.evicted.iter_mut() {
            unsettled.owner = None;
        }
        for (_, handed) in self.handed.iter_mut() {
            handed.owner = None;
        }
        for record in &mut self.retired {
            record.owner = None;
        }
    }
}

/// The distinct non-root layer stacks an index's arena references — the
/// stacks a cached entry owns. The full arena counts, inert and culled nodes
/// included, since query paths still dereference their stacks, and so do the
/// stacks a variant fallback chose from, whose variants a change compares
/// against the choice, and those of its instance sites and of the nodes erased
/// from it, which a change is matched against (C++
/// `PcpCulledDependency::layerStack` holds a reference).
fn owned_stacks(index: &PrimIndex) -> HashSet<LayerStackId> {
    index
        .arena()
        .map(|node| node.layer_stack_id())
        .chain(index.fallback_reads().iter().map(|read| read.stack))
        .chain(index.instance_stacks())
        .chain(index.culled_dependencies().iter().map(|culled| culled.layer_stack))
        .filter(|&stack| stack != LayerStackId::ROOT)
        .collect()
}

/// How far up the namespace a lookup reaches for registered sites.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Ancestry {
    /// The changed site and every ancestor of it.
    AtOrAbove,
    /// Ancestors only, leaving the site itself to `Dependencies::exact_lookup`.
    StrictlyAbove,
}

/// Deduplicates translated paths in place, keeping first-seen order.
fn dedup_owned(mut paths: Vec<Path>) -> Vec<Path> {
    let mut seen = sdf::PathSet::default();
    paths.retain(|p| seen.insert(p.clone()));
    paths
}

/// The assets of the unreadable or unresolved layers `errors` name.
pub(super) fn failed_assets(errors: &Diagnostics) -> impl Iterator<Item = &str> {
    errors.iter().filter_map(|error| match error {
        CompositionDiagnostic::MalformedLayer { asset_path, .. }
        | CompositionDiagnostic::UnresolvedLayer { asset_path, .. } => Some(asset_path.as_str()),
        _ => None,
    })
}

/// Files `batch` in `deps`, each prim with what [`complete`] adds to its
/// registration, prepared on the thread pool.
fn file_all(deps: &mut Dependencies, entries: &sdf::PathTable<PrimEntry>, mut batch: Vec<(Path, Registration)>) {
    (&mut batch)
        .maybe_into_par_iter()
        .for_each(|(path, registration)| complete(entries, path, registration));
    let filed: Vec<Path> = match deps.has_orphans() {
        true => batch.iter().map(|(path, _)| path.clone()).collect(),
        false => Vec::new(),
    };
    deps.add_all(batch);
    demote_below(deps, entries, &filed);
}

/// Takes back the ancestral registrations of the cached children of each of
/// `filed` ([`Dependencies::demote_all`]), and the instance sites they share
/// with it ([`Dependencies::demote_instances`]), which the registration just
/// filed at it reaches. A descendant below an uncached prim keeps them: that prim's
/// own arcs may be what it reads through.
fn demote_below(deps: &mut Dependencies, entries: &sdf::PathTable<PrimEntry>, filed: &[Path]) {
    if !deps.has_orphans() {
        return;
    }
    let mut children = Vec::new();
    for path in filed {
        let Some(parent) = entries.get(path) else {
            continue;
        };
        for (child, entry) in entries.children(path) {
            deps.demote_instances(child, &entry.index, &parent.index);
            children.push(child.clone());
        }
    }
    deps.demote_all(&children);
}

/// Adds to `registration` the sites the index cached at `path` reads only
/// through its namespace ancestors ([`Registration::add_ancestry`]) when its
/// parent has no cached entry: no cached ancestor's registration reaches
/// them then. A root prim reads nothing through the pseudo-root. The sites of
/// the instances the index silenced join them
/// ([`Registration::add_instances`]).
fn complete(entries: &sdf::PathTable<PrimEntry>, path: &Path, registration: &mut Registration) {
    let above = path.parent().filter(|parent| !parent.is_abs_root());
    let parent = above.as_ref().and_then(|parent| entries.get(parent));
    let orphan = above.is_some() && parent.is_none();
    if !orphan && !registration.reads_instances() {
        return;
    }
    let Some(entry) = entries.get(path) else {
        return;
    };
    if orphan {
        registration.add_ancestry(path, &entry.index);
    }
    registration.add_instances(&entry.index, parent.map(|parent| &parent.index), orphan);
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::pcp::LayerGraph;

    use crate::pcp::layer_graph::ExternalStack;
    use crate::pcp::mapping::MapFunction;
    use crate::pcp::prim_graph::{ArcType, NodeDesc, NodeFlags};
    use crate::pcp::prim_index::CompositionContext;
    use crate::pcp::prim_indexer::ExprVarDeps;

    fn p(s: &str) -> Path {
        sdf::path(s).expect("valid path")
    }

    fn graph(n: usize) -> LayerGraph {
        let layers = (0..n)
            .map(|i| sdf::Layer::new_in_memory(format!("l{i}.usda")))
            .collect();
        LayerGraph::from_layers(layers, 0, sdf::LayerRegistry::default())
    }

    /// A node whose map carries `source -> target`, so a synthetic index can
    /// name exactly what a site translates to. It is a reference authored at
    /// the prim, which makes it a direct dependency of the prim.
    fn node(g: &LayerGraph, layer: LayerId, site: &Path, map: MapFunction) -> NodeDesc {
        let stack = match g.external_stack_id(layer, LayerStackId::ROOT) {
            ExternalStack::Ready(id) => id,
            ExternalStack::Demand => panic!("no minted stack for test layer {layer:?}"),
        };
        let mut desc = NodeDesc::new(stack, layer, site.clone(), ArcType::Reference, map);
        desc.flags |= NodeFlags::TRANSITIVE_DIRECT;
        desc
    }

    /// Registers `index` at `path` so the lookups can join it back.
    fn register(store: &mut IndexStore, g: &LayerGraph, path: &Path, index: PrimIndex) {
        let registration = Registration::of(path, &index, g, ExprVarDeps::default());
        let prim = Cacheable::new(index, Diagnostics::default(), Diagnostics::default());
        store.insert(path, prim, CompositionContext::default(), registration);
    }

    /// A one-layer graph plus a store holding a single index at `/Ref`, whose
    /// nodes all sit at site `/Source` and map it to the given targets — the
    /// shape every translation case below varies.
    fn ref_reading_source(maps: impl IntoIterator<Item = MapFunction>) -> (LayerGraph, LayerId, IndexStore) {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let site = p("/Source");
        let mut index = PrimIndex::default();
        for map in maps {
            index.push_node(node(&g, l0, &site, map));
        }
        let mut store = IndexStore::default();
        register(&mut store, &g, &p("/Ref"), index);
        (g, l0, store)
    }

    /// The instanceable memo answers only at the revision it was recorded at.
    /// The recorded answer here disagrees with the index, which has no
    /// instanceable node, so the two reads tell the memo from the index: a
    /// restale stamps a new revision, and the next query reads the index.
    #[test]
    fn instanceable_follows_revision() -> Result<(), QueryError> {
        let g = graph(1);
        let prim = p("/Prim");
        let mut store = IndexStore::default();
        register(&mut store, &g, &prim, PrimIndex::default());
        store.seed_instanceable(&prim, true);
        assert!(
            store.instanceable(g.read_view().shared(), &prim)?,
            "the recorded answer is read"
        );

        store.restale(&prim, &BTreeSet::new(), false);
        assert!(
            !store.instanceable(g.read_view().shared(), &prim)?,
            "a new revision answers afresh"
        );
        Ok(())
    }

    /// The map a reference-shaped node carries: `source` composes at `target`.
    fn renaming(source: &str, target: &str) -> MapFunction {
        MapFunction::from_pair_identity(p(source), p(target))
    }

    /// The strict-ancestor lookup translates a change *below* an arc's site
    /// onto the dependent's namespace, and reports nothing for the site itself
    /// — which `exact_lookup` covers, at the dependent's own path.
    #[test]
    fn strict_ancestor_translates() {
        let (g, l0, store) = ref_reading_source([renaming("/Source", "/Ref")]);

        assert_eq!(
            store.translated_ancestor_dependents(&g, l0, &p("/Source/Child")),
            vec![p("/Ref/Child")],
            "the change below the arc composes under the dependent"
        );
        assert!(
            store.translated_ancestor_dependents(&g, l0, &p("/Source")).is_empty(),
            "the site itself is `exact_lookup`'s to report"
        );
    }

    /// The index of `/Ref/Child` below a `/Ref` referencing `/Source`. Its one
    /// node reads `/Source/Child` through the parent's reference and is not a
    /// direct dependency of the child.
    fn ancestral_child(g: &LayerGraph, layer: LayerId) -> PrimIndex {
        let mut desc = node(g, layer, &p("/Source/Child"), renaming("/Source/Child", "/Ref/Child"));
        desc.flags -= NodeFlags::TRANSITIVE_DIRECT;
        let mut index = PrimIndex::default();
        index.push_node(desc);
        index
    }

    /// A child reading a site through its parent's reference files no site of
    /// its own and is reached through the parent's, also while the parent is
    /// dropped alone and once it is cached again.
    #[test]
    fn dropped_parent_reaches_child() {
        let (g, l0, mut store) = ref_reading_source([renaming("/Source", "/Ref")]);
        let child = p("/Ref/Child");
        register(&mut store, &g, &child, ancestral_child(&g, l0));
        let site = p("/Source/Child");
        let reached = |store: &IndexStore, state: &str| {
            let child = slice::from_ref(&child);
            assert_eq!(store.graph_ancestor_lookup(&g, l0, &site), child, "{state}");
            assert_eq!(store.affected_paths(&g, l0, &site), child, "{state}");
            assert!(store.dependencies().exact_lookup(&g, l0, &site).is_empty(), "{state}");
        };
        reached(&store, "cached");

        store.remove_all([&p("/Ref")]);
        reached(&store, "dropped");

        let mut parent = PrimIndex::default();
        parent.push_node(node(&g, l0, &p("/Source"), renaming("/Source", "/Ref")));
        register(&mut store, &g, &p("/Ref"), parent);
        store.take_settled();
        reached(&store, "cached again");

        store.remove_subtrees([&p("/Ref")]);
        assert!(store.graph_ancestor_lookup(&g, l0, &site).is_empty());
        assert!(store.dependencies().reads_no_site());
    }

    /// Files the dependencies of the cached `path` again, its index unchanged.
    fn refile(store: &mut IndexStore, g: &LayerGraph, path: &Path) {
        let index = store.index_at(path).expect("a cached prim").clone();
        let registration = Registration::of(path, &index, g, ExprVarDeps::default());
        let prim = Cacheable::new(index, Diagnostics::default(), Diagnostics::default());
        store.install_refreshed(vec![(path.clone(), prim, registration)]);
    }

    /// A child files the instance sites its parent does not have. The parent
    /// stands for the others while it is cached, or dropped alone. Filed again
    /// below a parent that lost such a site, the child files it itself.
    #[test]
    fn instance_sites_filed() {
        let g = graph(1);
        let mut store = IndexStore::default();
        let silencing = |sites: &[&str]| {
            let mut index = PrimIndex::default();
            for site in sites {
                index.note_instance_site((LayerStackId::ROOT, p(site)));
            }
            index
        };
        let (parent, child) = (p("/Q"), p("/Q/C"));
        let reached = |store: &IndexStore, site: &str| {
            let mut prims: Vec<Path> = store
                .dependencies()
                .instances()
                .beneath(LayerStackId::ROOT, &p(site))
                .cloned()
                .collect();
            prims.sort();
            prims
        };
        register(&mut store, &g, &parent, silencing(&["/I"]));
        register(&mut store, &g, &child, silencing(&["/I", "/J/K"]));
        assert_eq!(
            reached(&store, "/I"),
            slice::from_ref(&parent),
            "the parent covers the child"
        );
        assert_eq!(
            reached(&store, "/J"),
            slice::from_ref(&child),
            "a site beneath the edited one"
        );
        assert!(reached(&store, "/J/K/L").is_empty(), "a site above the edited one");

        store.remove_all([&parent]);
        assert_eq!(
            reached(&store, "/I"),
            slice::from_ref(&parent),
            "the dropped parent stands for the child"
        );
        register(&mut store, &g, &parent, silencing(&["/I"]));
        store.take_settled();
        assert_eq!(reached(&store, "/I"), slice::from_ref(&parent));
        assert_eq!(reached(&store, "/J"), slice::from_ref(&child));

        store.remove_all([&parent]);
        register(&mut store, &g, &parent, PrimIndex::default());
        store.take_settled();
        refile(&mut store, &g, &child);
        assert_eq!(
            reached(&store, "/I"),
            slice::from_ref(&child),
            "the new parent has no such site"
        );
        store.remove_subtrees([&parent]);
        assert!(reached(&store, "/").is_empty() && store.dependencies().instances().is_empty());

        register(&mut store, &g, &child, silencing(&["/I"]));
        assert_eq!(reached(&store, "/I"), slice::from_ref(&child), "a child cached first");
        register(&mut store, &g, &parent, silencing(&["/I"]));
        assert_eq!(
            reached(&store, "/I"),
            slice::from_ref(&parent),
            "is covered once its parent is"
        );
        store.remove_subtrees([&parent]);

        store.defer_filing();
        register(&mut store, &g, &parent, silencing(&["/I"]));
        register(&mut store, &g, &child, silencing(&["/I"]));
        store.remove_all([&parent]);
        register(&mut store, &g, &p("/R"), silencing(&["/I"]));
        store.resume_filing();
        assert_eq!(
            reached(&store, "/I"),
            [parent, p("/R")],
            "dropped while filing is deferred"
        );
    }

    /// A child files a site whose spec can decide what an instance shares
    /// unless its parent read it in the same state, and files it apart from a
    /// node silenced at the same site.
    #[test]
    fn shared_reads_filed() {
        let g = graph(1);
        let mut store = IndexStore::default();
        let site = || (LayerStackId::ROOT, p("/A"));
        let reading = |present: bool| {
            let mut index = PrimIndex::default();
            index.note_shared_read(site(), present);
            index
        };
        let readers = |store: &IndexStore| {
            let filed = store.dependencies().instances().sharing(LayerStackId::ROOT, &p("/A"));
            let mut prims: Vec<Path> = filed.into_iter().flatten().cloned().collect();
            prims.sort();
            prims
        };
        let (parent, child) = (p("/Q"), p("/Q/C"));
        register(&mut store, &g, &parent, reading(true));
        register(&mut store, &g, &child, reading(true));
        assert_eq!(readers(&store), slice::from_ref(&parent));
        store.remove_all([&parent]);
        assert_eq!(
            readers(&store),
            slice::from_ref(&parent),
            "the dropped parent stands for it"
        );
        register(&mut store, &g, &parent, reading(false));
        store.take_settled();
        refile(&mut store, &g, &child);
        assert_eq!(readers(&store), [parent.clone(), child.clone()], "in another state");

        store.remove_all([&parent]);
        let mut silencing = PrimIndex::default();
        silencing.note_instance_site(site());
        register(&mut store, &g, &parent, silencing);
        store.take_settled();
        refile(&mut store, &g, &child);
        assert_eq!(
            readers(&store),
            slice::from_ref(&child),
            "a silenced node stands for no read"
        );
        store.remove_subtrees([&parent]);
        assert!(readers(&store).is_empty() && store.dependencies().instances().is_empty());
    }

    /// An index owns the stack of an instance site it read, of either kind,
    /// which may be no node's of its own, and is found among the stack's users.
    #[test]
    fn instance_site_owns_stack() {
        let g = graph(2);
        let ExternalStack::Ready(stack) = g.external_stack_id(g.all_ids()[1], LayerStackId::ROOT) else {
            panic!("no minted stack for the second layer");
        };
        let note: [fn(&mut PrimIndex, LayerStackId); 2] = [
            |index, stack| index.note_instance_site((stack, p("/I"))),
            |index, stack| index.note_shared_read((stack, p("/A")), true),
        ];
        for note in note {
            let mut index = PrimIndex::default();
            note(&mut index, stack);
            assert!(owned_stacks(&index).contains(&stack));
            let mut store = IndexStore::default();
            register(&mut store, &g, &p("/Q"), index);
            assert_eq!(store.dependencies().prims_for_stack(stack), [p("/Q")]);

            let mut index = PrimIndex::default();
            note(&mut index, LayerStackId::ROOT);
            register(&mut store, &g, &p("/R"), index);
            let root_layer = HashSet::from([g.all_ids()[0]]);
            assert_eq!(store.dependencies().indices_for_layers(&g, &root_layer), [p("/R")]);
        }
    }

    /// A grandchild stays reached while the parent whose reference it reads
    /// through is dropped, though the grandparent is cached again.
    #[test]
    fn dropped_parent_across_gap() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let mut store = IndexStore::default();
        register(&mut store, &g, &p("/A"), PrimIndex::default());
        let mut parent = PrimIndex::default();
        parent.push_node(node(&g, l0, &p("/Source"), renaming("/Source", "/A/B")));
        register(&mut store, &g, &p("/A/B"), parent);
        let leaf = p("/A/B/C");
        let mut desc = node(&g, l0, &p("/Source/C"), renaming("/Source/C", "/A/B/C"));
        desc.flags -= NodeFlags::TRANSITIVE_DIRECT;
        let mut index = PrimIndex::default();
        index.push_node(desc);
        register(&mut store, &g, &leaf, index);

        store.remove_all([&p("/A"), &p("/A/B")]);
        register(&mut store, &g, &p("/A"), PrimIndex::default());
        store.take_settled();
        let site = p("/Source/C");
        assert_eq!(store.graph_ancestor_lookup(&g, l0, &site), vec![leaf]);
    }

    /// A parent and child cached while filing is deferred, the parent then
    /// dropped before filing resumes: the drop files the batch with the
    /// parent still cached, whose registration goes on reaching the child.
    #[test]
    fn deferred_parent_dropped() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let mut store = IndexStore::default();
        store.defer_filing();
        let mut parent = PrimIndex::default();
        parent.push_node(node(&g, l0, &p("/Source"), renaming("/Source", "/Ref")));
        register(&mut store, &g, &p("/Ref"), parent);
        let child = p("/Ref/Child");
        register(&mut store, &g, &child, ancestral_child(&g, l0));
        store.remove_all([&p("/Ref")]);
        store.resume_filing();
        let site = p("/Source/Child");
        assert!(store.dependencies().exact_lookup(&g, l0, &site).is_empty());
        assert_eq!(store.graph_ancestor_lookup(&g, l0, &site), vec![child]);
    }

    /// A child cached below an uncached parent files the sites it reads
    /// through its ancestors itself.
    #[test]
    fn orphan_files_ancestry() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let mut store = IndexStore::default();
        let child = p("/Ref/Child");
        register(&mut store, &g, &child, ancestral_child(&g, l0));
        let site = p("/Source/Child");
        assert_eq!(store.dependencies().exact_lookup(&g, l0, &site), vec![child.clone()]);
        assert_eq!(store.graph_ancestor_lookup(&g, l0, &site), vec![child]);
    }

    /// Every matching node is translated, distinct results survive, and two
    /// nodes translating to one place collapse to a single entry.
    ///
    /// Deliberately not an ordering test: `push_node` appends each handle to
    /// both the arena and the strength order, so a synthetic index built with
    /// it alone cannot tell the two apart. See `translation_follows_strength`.
    #[test]
    fn translation_expands_dedups() {
        let (g, l0, store) = ref_reading_source(["/A", "/B", "/A"].map(|target| renaming("/Source", target)));

        assert_eq!(
            store.translated_ancestor_dependents(&g, l0, &p("/Source/Child")),
            vec![p("/A/Child"), p("/B/Child")],
            "three nodes, two distinct answers, first-seen order"
        );
    }

    /// The walk visits a site's nodes strongest-first, as C++ does through
    /// `PcpPrimIndex::GetNodeRange`. Arena order is a different permutation, so
    /// the weaker node is pushed first and must come back second.
    #[test]
    fn translation_follows_strength() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        let site = p("/Source");
        let mut index = PrimIndex::default();
        index.push_node(node(&g, l0, &site, renaming("/Source", "/Weak")));
        index.push_node_strongest(node(&g, l0, &site, renaming("/Source", "/Strong")));
        let mut store = IndexStore::default();
        register(&mut store, &g, &p("/Ref"), index);

        assert_eq!(
            store.translated_ancestor_dependents(&g, l0, &p("/Source/Child")),
            vec![p("/Strong/Child"), p("/Weak/Child")],
            "strength order, not the arena order the nodes were pushed in"
        );
    }

    /// A map whose result is shadowed by a closer inverse match is not a
    /// translation at all: `translate_to_target`'s bijection check drops it,
    /// where the bare prefix map would have kept it.
    #[test]
    fn shadowed_match_drops() {
        let g = graph(1);
        let l0 = g.all_ids()[0];
        // `{ / -> /, /_class_Model -> /Model }`: mapping `/Model` through the
        // identity is shadowed by the explicit pair's target.
        let mut index = PrimIndex::default();
        index.push_node(node(&g, l0, &p("/Model"), renaming("/_class_Model", "/Model")));
        let mut store = IndexStore::default();
        register(&mut store, &g, &p("/Ref"), index);

        assert!(
            store
                .translated_ancestor_dependents(&g, l0, &p("/Model/Child"))
                .is_empty(),
            "a non-invertible mapping has no composed image to invalidate"
        );
    }

    /// A blocked mapping — an empty target — carries nothing, so the node
    /// contributes no path rather than falling back to the dependent's root.
    #[test]
    fn unmappable_site_drops() {
        let (g, l0, store) = ref_reading_source([MapFunction::null()]);

        assert!(
            store
                .translated_ancestor_dependents(&g, l0, &p("/Source/Child"))
                .is_empty(),
            "a null map has no image for the changed path"
        );
    }

    /// `graph_ancestor_lookup` leaves the layer-agnostic self-registration out
    /// while still returning the genuine graph readers of that site.
    #[test]
    fn graph_lookup_skips_self() {
        let g = graph(2);
        let (l0, l1) = (g.all_ids()[0], g.all_ids()[1]);
        let site = p("/Source");

        // A prim cached at `/Source` that reads only its own layer.
        let mut bystander = PrimIndex::default();
        bystander.push_node(node(&g, l0, &site, MapFunction::identity()));
        let mut store = IndexStore::default();
        register(&mut store, &g, &site, bystander);

        // A prim whose graph genuinely reads `/Source` on `l1`.
        let user = p("/User");
        let mut reader = PrimIndex::default();
        reader.push_node(node(&g, l1, &site, renaming("/Source", "/User")));
        register(&mut store, &g, &user, reader);

        assert_eq!(store.graph_ancestor_lookup(&g, l1, &site), vec![user]);
    }

    /// The paths `store`'s work set holds, parents before children.
    pub(crate) fn evicted(store: &IndexStore) -> Vec<String> {
        let evicted = store.evicted.subtree(&Path::abs_root());
        evicted.map(|(path, _)| path.to_string()).collect()
    }

    /// A dropped index's stacks stay owned while it waits in the work set,
    /// so no sweep is scheduled; releasing the work set lets them go.
    #[test]
    fn evicted_holds_stacks() {
        let g = graph(2);
        let referenced = g.all_ids()[1];
        let mut index = PrimIndex::default();
        index.push_node(node(&g, referenced, &p("/Source"), MapFunction::identity()));
        let stack = index.arena().next().expect("one node").layer_stack_id();
        assert_ne!(stack, LayerStackId::ROOT, "the node is in its own stack");
        let mut store = IndexStore::default();
        register(&mut store, &g, &p("/Ref"), index);

        store.remove_all([&p("/Ref")]);
        assert_eq!(evicted(&store), ["/Ref"]);
        assert!(store.stack_owners.contains_key(&stack), "still owned");
        assert!(!store.ownership_lost());

        store.retire(&Path::abs_root());
        assert!(evicted(&store).is_empty());
        store.take_settled();
        assert!(!store.stack_owners.contains_key(&stack));
        assert!(store.ownership_lost(), "the release schedules a sweep");
    }

    /// A prim dropped again while it waits goes to the latest change's
    /// owner, unless a least owner's change reaches a ranked owner's work.
    #[test]
    fn redrop_keeps_ranked() {
        let g = graph(1);
        let mut store = IndexStore::default();
        for path in ["/A", "/B"] {
            register(&mut store, &g, &p(path), PrimIndex::default());
        }
        store.set_owner(Some(Owner::new(3)));
        store.remove_all([&p("/A")]);
        store.remove_subtrees([&p("/B")]);
        store.set_owner(Some(Owner::least(4)));
        store.remove_all([&p("/A")]);
        store.remove_subtrees([&p("/B")]);
        assert_eq!(store.owner_at(&p("/A")), Some(Owner::new(3)));
        assert_eq!(store.owner_at(&p("/B")), Some(Owner::new(3)));
        store.set_owner(Some(Owner::new(5)));
        store.remove_all([&p("/A")]);
        assert_eq!(store.owner_at(&p("/A")), Some(Owner::new(5)));
    }

    /// Transferred work owns its stacks once per copy, a copy merging into a
    /// held entry owns each stack once, and work with no target leaves.
    #[test]
    fn transfer_counts_stacks() {
        let g = graph(2);
        let referenced = g.all_ids()[1];
        let indexed = || {
            let mut index = PrimIndex::default();
            index.push_node(node(&g, referenced, &p("/Source"), MapFunction::identity()));
            index
        };
        let stack = indexed().arena().next().expect("one node").layer_stack_id();
        let mut store = IndexStore::default();
        for path in ["/__Prototype_2", "/__Prototype_2/Part", "/__Prototype_3/Part"] {
            register(&mut store, &g, &p(path), indexed());
        }
        store.remove_subtrees([&p("/__Prototype_2"), &p("/__Prototype_3")]);
        assert_eq!(store.stack_owners[&stack], 3);

        // Two groups, one of them landing on a held entry.
        store.transfer_work(&p("/__Prototype_2"), &[p("/__Prototype_3"), p("/__Prototype_4")]);
        assert_eq!(
            evicted(&store),
            [
                "/__Prototype_3",
                "/__Prototype_3/Part",
                "/__Prototype_4",
                "/__Prototype_4/Part"
            ]
        );
        assert_eq!(store.stack_owners[&stack], 4, "one owner per entry");

        store.transfer_work(&p("/__Prototype_4"), &[]);
        assert_eq!(evicted(&store), ["/__Prototype_3", "/__Prototype_3/Part"]);
        assert_eq!(store.stack_owners[&stack], 2);
        store.retire(&Path::abs_root());
        assert!(!store.stack_owners.contains_key(&stack));
    }

    /// A retired record for a root the work set holds one for joins it, so
    /// each root keeps one record.
    #[test]
    fn retired_roots_merge() {
        let record = |instances: &[&str], failed_in| RetiredPrototype {
            root: p("/__Prototype_1"),
            instances: instances.iter().map(|instance| p(instance)).collect(),
            failed_in,
            owner: None,
        };
        let mut store = IndexStore::default();
        store.retire_prototypes([record(&["/A", "/B"], None), record(&["/B", "/C"], Some(2))]);
        let records = store.take_retired();
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].instances, [p("/A"), p("/B"), p("/C")]);
        assert_eq!(records[0].failed_in, None, "the new instances are tried again");
    }

    /// A walk of a prim alone, queued where a walk of its subtree waits,
    /// takes the prim and leaves the descendants to the subtree's owner.
    #[test]
    fn prim_walk_keeps_descent() {
        let mut store = IndexStore::default();
        store.set_complete(true);
        let (subtree, prim) = (Owner::new(3), Owner::new(4));
        store.queue_walk(p("/A"), true, true, subtree);
        store.queue_walk(p("/A"), false, true, prim);
        assert_eq!(store.claim(&[&p("/A")]), Some(prim));
        assert_eq!(store.claim(&[&p("/A/B")]), Some(subtree));
        assert!(store.has_work_of(subtree) && store.has_work_of(prim));
    }

    /// The least owner's walk of a deeper path ranks below another owner's
    /// walk of an ancestor.
    #[test]
    fn least_owner_ranks_last() {
        let mut store = IndexStore::default();
        store.set_complete(true);
        store.queue_walk(p("/A"), true, true, Owner::new(3));
        store.queue_walk(p("/A/B"), true, true, Owner::LEAST);
        assert_eq!(store.claim(&[&p("/A/B/C")]), Some(Owner::new(3)));
        assert_eq!(store.claim(&[&p("/D")]), None);
        // A least owner's deeper change loses to a walk of another owner
        // that only reaches the prim, a least owner handed out later too.
        store.queue_namespace(p("/E"), Owner::new(3));
        store.queue_walk(p("/E/F"), true, true, Owner::LEAST);
        store.queue_walk(p("/E/F/G"), true, true, Owner::least(5));
        assert_eq!(store.claim(&[&p("/E/F/G/H")]), Some(Owner::new(3)));
        // Between least owners, the deeper change wins.
        store.queue_walk(p("/I"), true, true, Owner::LEAST);
        store.queue_walk(p("/I/J"), true, true, Owner::least(5));
        assert_eq!(store.claim(&[&p("/I/J/K")]), Some(Owner::least(5)));
        // Queued at one path, a least owner's change keeps no walk of another
        // owner's from the path, in either order.
        store.queue_namespace(p("/L"), Owner::new(3));
        store.queue_walk(p("/L"), true, true, Owner::least(6));
        store.queue_walk(p("/M"), true, true, Owner::least(6));
        store.queue_namespace(p("/M"), Owner::new(3));
        for path in ["/L/N", "/M/N"] {
            assert_eq!(store.claim(&[&p(path)]), Some(Owner::new(3)));
        }
    }

    /// No walk is queued unless complete notices are asked for.
    #[test]
    fn walks_need_complete() {
        let mut store = IndexStore::default();
        store.queue_walk(p("/A"), true, true, Owner::new(3));
        assert!(store.walk_work().is_empty());
    }
}
