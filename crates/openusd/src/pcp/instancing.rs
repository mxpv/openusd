//! Scene-graph instancing: shared prototypes for `instanceable` prims (spec
//! 11.3.3).
//!
//! Instances with the same [`InstanceKey`] — the arc-introduced opinions that
//! define their subtree, independent of stage path — share one composed
//! prototype. [`PrototypeRegistry`] owns that mapping (an [`IndexCache`] holds
//! one as a field); the composition-coupled glue stays on `IndexCache` because
//! it needs the composed indices. The prototype *namespace* is the single
//! composition of a set of identical instances and composes in place: the root
//! from its materialized `/__Prototype_N` index, a descendant by deepening that
//! graph. Every descendant-serving query enters through
//! [`IndexCache::effective_path`], which redirects an instance proxy `/A/tail`
//! onto `/__Prototype_N/tail` so identical instances are composed only once,
//! while an instance root composes in place (it may override property values).
//! Materializing the root independently keeps its shared content addressable
//! without the seeding instance's root-level overrides leaking in.

use std::borrow::Cow;
use std::collections::HashMap;
use std::mem;

use crate::sdf;
use crate::sdf::Path;
use crate::tf::Token;
use crate::vt::Value;

use super::dependencies::Registration;
use super::diagnostics::Diagnostics;
use super::index_cache::{IndexCache, OwnStatus};
use super::index_store::{Cacheable, Owner};
use super::layer_graph::{LayerGraph, LayerView};
use super::load_rules::LoadRules;
use super::mapping::map_expression_paths;
use super::population_mask::PopulationMask;
use super::prim_graph::{NodeId, extend_reversed};
use super::prim_index::{CompositionContext, PrimEntry, PrimIndex};
use super::prim_indexer::ExprVarDeps;
use super::{LayerStackId, QueryError};

/// The shared-prototype registry (spec 11.3.3): maps each instancing key to its
/// prototype and tracks the instances that share it. Owns no composition state
/// — the [`IndexCache`] computes an [`InstanceKey`] from a composed index and
/// hands it to [`register`](Self::register); the registry only dedups by key,
/// mints `/__Prototype_N` identities, and answers prototype/instance queries.
#[derive(Default)]
pub(super) struct PrototypeRegistry {
    /// Prototypes keyed by their `/__Prototype_N` root path. A namespace-aware
    /// table so the common query direction (path to prototype) is a single
    /// lookup, while change invalidation can fan a touched path up to an
    /// enclosing root and down to the roots below it without scanning every
    /// entry.
    by_root: sdf::PathTable<Prototype>,
    /// Reverse index from each instance's composed path to its `/__Prototype_N`
    /// root, so a changed path resolves to the prototypes whose instances it
    /// touches via bounded ancestor/subtree lookups rather than a full scan. A
    /// nested instance is keyed by its prim inside the enclosing prototype, so
    /// those lookups reach it through that prototype's namespace.
    by_instance: sdf::PathTable<Path>,
    /// Maps an instancing key to its prototype root, the lookup direction used
    /// only when registering an instance to dedup against an existing key.
    by_key: HashMap<InstanceKey, Path>,
    /// The `N` of the last `/__Prototype_N` minted, in registration order,
    /// so the first prototype is `/__Prototype_1` (C++
    /// `Usd_InstanceCache::_lastPrototypeIndex`). Never rewound —
    /// [`remove_affected`](Self::remove_affected) leaves it alone — so a
    /// `/__Prototype_N` identity is never reused for a different composition
    /// within a session.
    count: usize,
    /// Each prototype [`remove_affected`](Self::remove_affected) retired, by
    /// its key. An instance registering under a retired key during
    /// settlement takes the root back, as C++ `Usd_InstanceCache` keeps a
    /// prototype whose key still has instances and only assigns it a new
    /// source; one first registered by a later query does not (see the
    /// `TODO` in `IndexCache::settle_pass`). Once settlement has placed
    /// every retired root's work, they are forgotten
    /// ([`forget_retired`](Self::forget_retired)), as C++ drops a prototype
    /// its round left with no instance (`_RemovePrototypeIfNoInstances`).
    retired: HashMap<InstanceKey, RetiredRoot>,
}

/// A retired prototype's root, kept for an instance of its key to take back.
#[derive(Debug)]
struct RetiredRoot {
    root: Path,
    /// The prototype's registration order.
    index: usize,
}

/// What registering an instance did to its prototype
/// ([`PrototypeRegistry::register`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Registered {
    /// The instance joined a registered prototype.
    Joined,
    /// The instance minted a fresh `/__Prototype_N` identity.
    Minted,
    /// The instance took back the root a prototype of its key retired.
    TakenBack,
}

/// A prim that changed with what lies beneath it, beyond what the edits that
/// caused it reported, with the owner it is credited to: a prototype root a
/// registration materialized, freshly minted or taken back, or a prim that
/// settling its parent or itself found to compose differently.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SubtreeChange {
    pub(crate) root: Path,
    pub(crate) owner: Owner,
}

/// A shared prototype for a set of instances with the same [`InstanceKey`]
/// (spec 11.3.3). The prototype *root* is composed as an independent
/// `/__Prototype_N` index, built from the canonical instance's shared subtree —
/// the arcs introduced at the instance and everything below them — with the
/// instance-local opinions (the local root override and the ancestral arcs the
/// instance is nested under) inerted (see
/// [`PrimIndex::mark_unshared_inert`]). The index composes in the
/// canonical instance's namespace ([`PrimIndex::source_path`]), and what is
/// read from it is named in the reader's ([`InstancePathMap`]). Its descendants
/// compose in place by deepening that graph, and every sharing instance's
/// proxies redirect onto the prototype namespace through
/// [`IndexCache::redirect_anchor`], so identical instances compose once.
/// Materializing the root is what keeps a query on `/__Prototype_N` itself free
/// of the seeding instance's root-level overrides (spec 11.3.3 permits
/// overriding property values at an instance root).
pub(super) struct Prototype {
    /// The instancing key its instances share.
    key: InstanceKey,
    /// Registration order (the `N` in `/__Prototype_N`). Kept so prototypes can
    /// be returned in mint order without parsing the path.
    index: usize,
    /// Every instance sharing this prototype, by composed path — so a nested
    /// instance appears once, as its prim inside the enclosing prototype,
    /// however many proxies stand for it. The first is the canonical instance,
    /// whose composed subtree seeded the materialization.
    instances: Vec<Path>,
}

impl Prototype {
    /// The canonical instance's load rules, re-rooted onto the path it
    /// composes at (`LoadRules::make_relative_to`), so a `/__Prototype_N`
    /// descendant build resolves its own payload-inclusion decision against
    /// the instance's authored rules (see `IndexCache::scoped_load_rules`).
    /// For a nested instance that path lies inside the enclosing prototype,
    /// so the rules are already that prototype's relative table.
    pub(super) fn relative_load_rules(&self) -> &LoadRules {
        &self.key.load_rules
    }

    /// The canonical instance's population mask, re-rooted onto the path it
    /// composes at (`PopulationMask::make_relative_to`), so a query inside
    /// this prototype's namespace resolves against the mask in the instance
    /// namespace its author wrote it in (see `IndexCache::scoped_mask`).
    /// Every instance sharing this prototype has the same one, because it is
    /// part of the [`InstanceKey`].
    pub(super) fn relative_mask(&self) -> &PopulationMask {
        &self.key.mask
    }
}

/// Identity of an instance prim's shared composition (spec 11.3.3, C++
/// `Usd_InstanceKey` over `PcpInstanceKey`): the arcs whose opinions determine
/// its subtree, independent of the instance's own stage path. Instances with
/// equal keys share a prototype. See `instance_key` for which arcs count.
///
/// Each arc keeps its site path as composed, variant selections included, and
/// the resolved selection set is carried as well, as C++ keys both.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct InstanceKey {
    arcs: Vec<InstanceArc>,
    /// The resolved `(variant set, selection)` pairs, in composition order.
    selections: Vec<(String, String)>,
    /// The instance's load rules, re-rooted onto its own path
    /// (`LoadRules::make_relative_to`). Two otherwise-identical instances
    /// with different load rules mint separate prototypes (C++
    /// `Usd_InstanceKey`), since a shared prototype's descendants must
    /// resolve one consistent payload-inclusion decision.
    load_rules: LoadRules,
    /// The instance's population mask, re-rooted onto its own path
    /// (`PopulationMask::make_relative_to`). Two otherwise-identical instances
    /// the mask exposes differently mint separate prototypes (C++
    /// `Usd_InstanceKey`), since a shared prototype composes one subtree and
    /// that subtree is filtered by the mask.
    ///
    /// C++ also folds each instance's value-clip definitions into the key; this
    /// port does not, so the key is not yet fully `Usd_InstanceKey`-equivalent.
    mask: PopulationMask,
}

/// One arc contribution in an [`InstanceKey`]. Floats are stored as bit
/// patterns so the key is `Hash`/`Eq`.
#[derive(Clone, PartialEq, Eq, Hash)]
struct InstanceArc {
    arc: u8,
    layer_stack: LayerStackId,
    path: String,
    layer_offset_bits: (u64, u64),
}

/// What an [`IndexCache`] has answered about one path's place in the stage's
/// population, the per-prim record C++ `Usd_PrimData` keeps. Each answer is
/// filled on its own, by the query that asks for it, so a query reads no
/// more of the prim than its answer needs.
#[derive(Default)]
pub(super) struct PrimRecord {
    /// The nearest strict ancestor that is an instance
    /// ([`IndexCache::enclosing_instance`]).
    pub(super) enclosing: Answer<Option<Path>>,
    /// The prim whose index composes this one: itself, or the prototype prim
    /// an instance proxy reads ([`IndexCache::effective_prim`]).
    pub(super) composed: Answer<Path>,
    /// Whether the population reaches the prim and the prim exists and is
    /// active ([`IndexCache::is_populated`]).
    pub(super) populated: Answer<bool>,
    /// Whether the prim is an instance ([`IndexCache::is_instance`]).
    pub(super) instance: Answer<bool>,
    /// The prim's own status inputs short of the load rules' decision on its
    /// payload ([`OwnStatus::read`]), `None` when nothing composes there
    /// ([`IndexCache::own_status`]). An instance proxy's are recorded at its
    /// own path and at the prototype prim it reads, which every proxy
    /// standing for that prim shares.
    pub(super) own: Answer<Option<OwnStatus>>,
}

/// One answer in a [`PrimRecord`].
#[derive(Default)]
pub(super) enum Answer<T> {
    /// No query has asked yet, or every answer so far was provisional
    /// ([`IndexCache::provisional`]).
    #[default]
    Unasked,
    /// The answer, valid until the record is cleared.
    Known(T),
}

impl<T> Answer<T> {
    /// The answer, if one is known.
    pub(super) fn known(&self) -> Option<&T> {
        match self {
            Answer::Unasked => None,
            Answer::Known(answer) => Some(answer),
        }
    }
}

impl PrototypeRegistry {
    /// Registers an instance against its prototype: dedups by `key`, recording
    /// the instance the first time a key is seen and minting `/__Prototype_N`,
    /// or taking back the root a retired prototype of `key` left. Returns the
    /// prototype path and what this call did, so the caller knows to
    /// materialize the index of a root it minted or took back, seeding from
    /// the `composed` that registered it — the prototype's canonical
    /// instance. That call stores `key`, whose load rules and mask are the
    /// prototype's relative ones; a cache hit's existing entry already holds
    /// an identical key.
    ///
    /// `composed` is the path whose index composes the instance
    /// ([`IndexCache::effective_path`]), which is the instance's identity here:
    /// every proxy standing for one nested instance shares a single entry, in
    /// the enclosing prototype's namespace.
    fn register(&mut self, key: InstanceKey, composed: &Path) -> (Path, Registered) {
        if let Some(root) = self.by_key.get(&key) {
            let root = root.clone();
            // The reverse index answers "already registered here?" in one
            // lookup, and the two are written together below.
            if self.by_instance.get(composed) != Some(&root) {
                let prototype = self.by_root.get_mut(&root).expect("key index points to a prototype");
                prototype.instances.push(composed.clone());
                self.by_instance.insert(composed.clone(), root.clone());
            }
            return (root, Registered::Joined);
        }

        let (path, index, registered) = self
            .retired
            .remove(&key)
            .map(|retired| (retired.root, retired.index, Registered::TakenBack))
            .unwrap_or_else(|| {
                self.count += 1;
                let path = Path::new(&format!("/{PROTOTYPE_PREFIX}{}", self.count))
                    .expect("synthetic prototype path is valid");
                (path, self.count, Registered::Minted)
            });
        self.by_key.insert(key.clone(), path.clone());
        self.by_root.insert(
            path.clone(),
            Prototype {
                key,
                index,
                instances: vec![composed.clone()],
            },
        );
        self.by_instance.insert(composed.clone(), path.clone());
        (path, registered)
    }

    /// The prototype registered at `prototype`, holding the canonical
    /// instance's load rules and population mask re-rooted onto the path it
    /// composes at. `None` for an unknown path.
    fn get(&self, prototype: &Path) -> Option<&Prototype> {
        self.by_root.get(prototype)
    }

    /// The path the prim at the stage path `prim` composes at, through each
    /// registered instance at or above it.
    pub(super) fn composed_path(&self, prim: &Path) -> Path {
        let mut at = prim.clone();
        while let Some((instance, root)) = self.by_instance.nearest_ancestor(&at) {
            at = at.replace_prefix(instance, root).expect("the instance is an ancestor");
        }
        at
    }

    /// The root of the prototype whose instances have `key`, or, where none
    /// does, of the one the instance at the stage path `instance` shares.
    pub(super) fn root_of(&self, key: &InstanceKey, instance: &Path) -> Option<Path> {
        self.by_key.get(key).cloned().or_else(|| {
            let composed = self.composed_path(instance);
            self.by_root.contains_key(&composed).then_some(composed)
        })
    }

    /// The instances of the prototype at `prototype`, in the order they
    /// registered.
    pub(super) fn sharers(&self, prototype: &Path) -> &[Path] {
        self.by_root.get(prototype).map_or(&[], |entry| &entry.instances)
    }

    /// The canonical instance backing the prototype at `prototype` — the first
    /// registered, which seeded its materialization — or `None` for an unknown
    /// path.
    pub(super) fn canonical_of(&self, prototype: &Path) -> Option<Path> {
        self.by_root.get(prototype).and_then(|p| p.instances.first().cloned())
    }

    /// The instances sharing the prototype at `prototype` (a `/__Prototype_N`
    /// path), by composed path and sorted by namespace path, so neither the
    /// membership nor the order depends on how the instances were queried
    /// ([`register`](Self::register)). Empty for unknown paths.
    fn instances_of(&self, prototype: &Path) -> Vec<Path> {
        let mut instances = self
            .by_root
            .get(prototype)
            .map_or_else(Vec::new, |p| p.instances.clone());
        instances.sort();
        instances
    }

    /// The registered `/__Prototype_N` roots, in registration order.
    fn roots(&self) -> Vec<Path> {
        let mut roots: Vec<(&Path, &Prototype)> = self.by_root.iter().collect();
        roots.sort_by_key(|(_, prototype)| prototype.index);
        roots.into_iter().map(|(root, _)| root.clone()).collect()
    }

    /// Whether `path` is a registered `/__Prototype_N` root.
    pub(super) fn is_root(&self, path: &Path) -> bool {
        // The stage's opinion reads ask about ordinary paths on every query.
        // The syntactic test answers those without a registry lookup.
        is_prototype_namespace(path) && self.by_root.contains_key(path)
    }

    /// The root of the prototype that takes its content from the instance at
    /// `path`, its canonical one.
    pub(super) fn root_from(&self, path: &Path) -> Option<Path> {
        let root = self.by_instance.get(path)?;
        (self.canonical_of(root).as_ref() == Some(path)).then(|| root.clone())
    }

    /// Whether `path` is a registered instance, by composed path, or a
    /// `/__Prototype_N` root: the two paths whose index a prototype's key was
    /// computed from or materialized into.
    pub(super) fn is_registered(&self, path: &Path) -> bool {
        self.by_instance.contains_key(path) || self.by_root.contains_key(path)
    }

    /// Returns the registered `/__Prototype_N` root enclosing `path`, inclusive
    /// of `path` itself, or `None` when it is outside every registered
    /// prototype namespace.
    ///
    /// [`register`](Self::register) mints every root as a root prim, nested
    /// prototypes included. The only candidate is therefore `path`'s root
    /// prim. The stage asks about ordinary paths on every query, and the
    /// namespace test returns `None` for them before building that root prim.
    fn enclosing_root(&self, path: &Path) -> Option<Path> {
        if !is_prototype_namespace(path) {
            return None;
        }
        let root = path.root_prim()?;
        self.is_root(&root).then_some(root)
    }

    /// Removes every prototype the change set could have invalidated, returning
    /// the dropped `/__Prototype_N` roots so the cache can evict their indices.
    /// A prototype is affected when a changed prim path is one of its
    /// instances, its root, or an ancestor of either: the instance's
    /// `instanceable` opinion or arcs, and with them its key, may have changed.
    /// A change strictly beneath an instance or a root leaves the key alone
    /// (C++ `Usd_InstanceCache` re-keys only the instance prim indices a
    /// change names): it reaches the prototype's own namespace, whose indices
    /// it drops like any other. Unaffected prototypes keep their
    /// instance-to-prototype mapping and materialized index, so a localized
    /// edit does not recompute every key (spec 11.3.3).
    ///
    /// `count` stays monotonic (see its doc). An instance registering again
    /// under the key of a prototype retired here takes that prototype's root
    /// back ([`retired`](Self::retired)); any other mints a fresh identity.
    ///
    /// Each changed path resolves to the prototypes it could affect through
    /// bounded lookups: the [`by_root`](Self::by_root) entries at or below it
    /// and, via the [`by_instance`](Self::by_instance) reverse index, the
    /// prototypes whose instances lie at or below it. The cost scales with the
    /// change set and the touched subtrees, not the total prototype count.
    ///
    /// A nested instance is registered inside its enclosing prototype's
    /// namespace, so an affected root is itself a path to sweep: each newly
    /// affected root rejoins the worklist and a whole nesting chain drops
    /// together. A root is enqueued only on its first insertion into
    /// `affected`, which both terminates the sweep and puts its scan count at
    /// the change set plus the affected roots. The closure is computed in full
    /// before anything is removed, since the table entries are the edges to the
    /// deeper prototypes.
    fn remove_affected(&mut self, changed: &[Path]) -> Vec<RetiredPrototype> {
        let mut affected = sdf::PathSet::default();
        let mut worklist: Vec<&Path> = changed.iter().collect();
        while let Some(p) = worklist.pop() {
            let roots = self.by_root.subtree(p).map(|(root, _)| root);
            let instances = self.by_instance.subtree(p).map(|(_, root)| root);
            let touched = roots.chain(instances);
            for root in touched {
                if !affected.contains(root) {
                    affected.insert(root.clone());
                    worklist.push(root);
                }
            }
        }
        let mut retired = Vec::with_capacity(affected.len());
        for root in &affected {
            if let Some(prototype) = self.by_root.remove(root) {
                for instance in &prototype.instances {
                    self.by_instance.remove(instance);
                }
                self.by_key.remove(&prototype.key);
                self.retired.insert(
                    prototype.key,
                    RetiredRoot {
                        root: root.clone(),
                        index: prototype.index,
                    },
                );
                retired.push(RetiredPrototype {
                    root: root.clone(),
                    instances: prototype.instances,
                    failed_in: None,
                    owner: None,
                });
            }
        }
        // Sorted so a cascade returns its roots in a stable order, whatever the
        // hash set's iteration happens to be.
        retired.sort_by(|a, b| a.root.cmp(&b.root));
        retired
    }

    /// The registered instances at or above `path`, by composed path.
    fn instances_at_or_above<'a>(&'a self, path: &Path) -> impl Iterator<Item = &'a Path> + use<'a> {
        self.by_instance.ancestors(path).map(|(instance, _)| instance)
    }

    /// The nearest registered instance strictly above the prim `path` names
    /// or lies on, with its prototype root. A property of the instance itself
    /// is the instance's own, and none is returned for it (C++
    /// `UsdStage::_IsObjectDescendantOfInstance`).
    pub(super) fn instance_above(&self, path: &Path) -> Option<(&Path, &Path)> {
        if self.by_instance.is_empty() {
            return None;
        }
        let prim = path.prim_path();
        self.by_instance
            .ancestors(&prim)
            .find(|(instance, _)| **instance != prim)
    }

    /// Forgets the retired roots, so a key that comes back later mints a
    /// fresh identity.
    pub(super) fn forget_retired(&mut self) {
        self.retired.clear();
    }
}

/// A prototype an invalidation retired, kept with the work set so its
/// descendants' work can follow the instances that shared it into the groups
/// they settle into.
#[derive(Debug)]
pub(super) struct RetiredPrototype {
    /// The prototype's `/__Prototype_N` root.
    pub(super) root: Path,
    /// The instances that shared it, as the registry held them, or where
    /// settlement has moved them since: each by its composed path, a nested
    /// instance by its path inside the enclosing prototype. The first was the
    /// canonical instance.
    pub(super) instances: Vec<Path>,
    /// The settlement round deciding its instances' groups last failed in.
    pub(super) failed_in: Option<u64>,
    /// Who the transfer of its work, and what that registers, is reported for
    /// ([`IndexStore::retire_prototypes`](super::index_store::IndexStore::retire_prototypes)).
    pub(super) owner: Option<Owner>,
}

/// The reserved name every synthetic prototype root starts with. The mint
/// ([`PrototypeRegistry::register`]) writes it and
/// [`is_prototype_namespace`] recognizes it, so the spelling has one owner.
const PROTOTYPE_PREFIX: &str = "__Prototype_";

/// Whether `path` lies in the reserved prototype namespace *syntactically* — it
/// is a synthetic root or a descendant of one — whether or not any prototype is
/// registered there (C++ `Usd_InstanceCache::IsPathInPrototype`).
///
/// This is the predicate for namespace *policy*, which must not depend on how
/// much has been composed: a load rule naming `/__Prototype_9` is meaningless
/// before that root exists just as much as after. Whether a live prototype
/// stands at a path is [`IndexCache::is_prototype`]; whether a path is inside
/// one is [`IndexCache::is_in_prototype`].
pub(crate) fn is_prototype_namespace(path: &Path) -> bool {
    path.is_abs()
        && path
            .root_prim_name()
            .is_some_and(|name| name.starts_with(PROTOTYPE_PREFIX))
}

/// Whether `path` is a `/__Prototype_N` root. A property of the root is not
/// one.
pub(crate) fn is_prototype_root(path: &Path) -> bool {
    is_prototype_namespace(path) && path.is_root_prim() && path.is_prim()
}

/// The index a prototype root composes from `canonical`, the cached entry of
/// the instance that minted it, with the child context the root hands its
/// descendants. The nodes that bring the prototype nothing to share are inert
/// (C++ `Pcp_DisableNonInstanceableNodesVisitor`). A `defaultPrim`
/// placeholder among them still selects variants for the prototype's children,
/// and [`instance_key`] does not tell it apart, so every sharer reads the
/// canonical instance's selections. The index stays in the canonical
/// instance's namespace, as C++ composes a prototype through its source prim
/// index.
pub(super) fn prototype_root_index(canonical: &PrimEntry) -> (PrimIndex, CompositionContext) {
    let mut index = canonical.index.clone();
    index.mark_unshared_inert();
    // Seeded from a namespace root, so the prototype inherits nothing from
    // where its instance sits: its clip presence comes from the arcs the
    // instanceable prim brings in (spec 11.3.3). It still composes beneath the
    // canonical instance, and beneath the instances around that one.
    let above = CompositionContext {
        instances: canonical.context.instances.clone(),
        ..CompositionContext::default()
    };
    let context = index
        .context_for_children(&above)
        .beneath(index.source_path().expect("an instance composes a root"));
    (index, context)
}

/// Renames `paths`, which `index` translated into the namespace it composes in
/// ([`PrimIndex::source_path`]), into the namespace of `owner`, the prim it is
/// cached at. Only the index of a prim in a prototype composes elsewhere: under
/// the prototype's canonical instance.
pub(super) fn project_cached_paths(owner: &Path, index: &PrimIndex, paths: &mut [Path]) {
    if paths.is_empty() || !is_prototype_namespace(owner) {
        return;
    }
    let Some((source, root)) = index.source_path().zip(owner.root_prim()) else {
        return;
    };
    let below = owner.prim_element_count() - 1;
    let from = source
        .nth_parent(below)
        .expect("a prototype prim lies as deep in its source");
    debug_assert_eq!(owner.replace_prefix(&root, &from).as_ref(), Some(source));
    for path in paths {
        if let Some(renamed) = path.replace_prefix(&from, &root) {
            *path = renamed;
        }
    }
}

/// The prefixes that name a path composed for a prim in a prototype in the
/// namespace the prim is read in (C++ `_ProtoToInstancePathMap` of
/// `UsdPrim`): for each prototype the prim is read through, the prototype's
/// canonical instance and the prim standing for it where the read is made.
#[derive(Default)]
pub(super) struct InstancePathMap {
    pairs: Vec<(Path, Path)>,
}

impl InstancePathMap {
    /// `path` with the longest of the canonical instances it lies at or beneath
    /// replaced, once, or `None` beneath none.
    fn map(&self, path: &Path) -> Option<Path> {
        self.pairs
            .iter()
            .filter(|(source, _)| path.has_prefix(source))
            .max_by_key(|(source, _)| source.prim_element_count())
            .and_then(|(source, target)| path.replace_prefix(source, target))
    }

    /// Maps each of `paths`. Two that become equal both stay, as in C++.
    pub(super) fn map_paths(&self, paths: &mut [Path]) {
        for path in paths {
            if let Some(mapped) = self.map(path) {
                *path = mapped;
            }
        }
    }

    /// Maps each path `expr` names.
    fn map_expression(&self, expr: sdf::PathExpression) -> sdf::PathExpression {
        map_expression_paths(expr, |path| Some(self.map(path).unwrap_or_else(|| path.clone())))
    }
}

/// Computes the instancing key for an already-built instance index (C++
/// `PcpInstanceKey`): the arcs whose opinions define the prototype subtree,
/// independent of the instance's own stage path (spec 11.3.3).
/// `instance_depth` is the instance prim's own namespace depth, used to
/// partition shared from instance-local nodes
/// ([`PrimIndex::instance_local_nodes`]).
///
/// The nodes are walked strong to weak, skipping culled subtrees, and a node
/// joins the key when it is instanceable ([`PrimIndex::instanceable_nodes`]). A
/// node without specs adds nothing to the prototype, so two instances whose
/// implied arcs differ only in such nodes — an ancestor's class implied down to
/// each instance's own path, say — still share. Below an instanceable node the
/// walk stops, since the node's site already determines what lies under it,
/// unless the index has a payload ([`PrimIndex::has_payloads`], C++
/// `PcpPrimIndex::HasAnyPayloads`), whose inclusion can differ between
/// instances.
///
/// Each arc keeps its site path as composed, variant selections included, and
/// the resolved selection set is folded in as well (see [`InstanceKey`]).
/// `load_rules` and `mask` are the instance's load rules and population mask,
/// already re-rooted onto its own path (`LoadRules::make_relative_to`,
/// `PopulationMask::make_relative_to`), so two instances also only share a
/// prototype when their load state and their exposure agree.
fn instance_key(index: &PrimIndex, instance_depth: u16, load_rules: LoadRules, mask: PopulationMask) -> InstanceKey {
    let instanceable = index.instanceable_nodes(instance_depth);
    let has_payload = index.has_payloads();
    let mut arcs = Vec::new();
    let mut stack: Vec<NodeId> = index.root().into_iter().collect();
    while let Some(id) = stack.pop() {
        let node = index.node(id);
        if node.is_culled() {
            continue;
        }
        if instanceable[id.idx()] {
            arcs.push(InstanceArc {
                arc: node.arc() as u8,
                layer_stack: node.layer_stack_id(),
                path: node.path().to_string(),
                layer_offset_bits: node.map_to_root().time_offset().to_bits(),
            });
            if !has_payload {
                continue;
            }
        }
        // Children in reverse, so the stack pops them strongest first.
        extend_reversed(&mut stack, node.children());
    }
    InstanceKey {
        arcs,
        selections: index.variant_selections(),
        load_rules,
        mask,
    }
}

impl IndexCache {
    /// Evicts only the prototypes a prim-level change touches (spec 11.3.3):
    /// every prototype one of whose instances, or whose root, is one of the
    /// `changed` prim paths or lies beneath one is removed from the registry
    /// and has its materialized `/__Prototype_N` index dropped.
    /// Unaffected prototypes keep their mapping and index, so a localized edit
    /// does not recompute every key.
    ///
    /// Pure analysis over the change list (no composition), so it stays
    /// rayon-friendly: see [`PrototypeRegistry::remove_affected`]. A
    /// layer-stack edit instead drops the affected prototypes through
    /// [`Self::invalidate_layers`].
    ///
    /// Returns the roots it retired, sorted, then the instances that shared
    /// them. A caller reporting what an edit invalidated must name the roots
    /// in their own right: the retirement cascades through a worklist, so a
    /// nested root goes without any `changed` path covering it, and a
    /// `/__Prototype_N` root stands in its own namespace where no instance
    /// path could subsume it. An instance composes under another prototype,
    /// though its own index read nothing the change touched.
    pub(crate) fn invalidate_prototypes(&mut self, changed: &[Path]) -> Vec<Path> {
        // A prototype's whole namespace composes in place now (the root from
        // its materialized index, descendants by deepening it; see
        // [`Self::redirect_anchor`]), so each affected root's entire subtree
        // must be dropped, not just the root spec. The dropped roots owned
        // redirections and eligibility answers of their own, so those memos go
        // with them.
        self.clear_population_memos();
        let retired = self.prototypes.remove_affected(changed);
        let roots = retired.iter().map(|prototype| &prototype.root);
        let instances = retired.iter().flat_map(|prototype| &prototype.instances);
        let invalidated: Vec<Path> = roots.chain(instances).cloned().collect();
        self.drop_prototypes(retired);
        invalidated
    }

    /// The registered instances at or above each of `paths`, by composed path:
    /// the instances whose key a load rule at one of `paths` is part of
    /// ([`instance_key`]).
    pub(crate) fn instances_at_or_above(&self, paths: &[Path]) -> Vec<Path> {
        paths
            .iter()
            .flat_map(|path| self.prototypes.instances_at_or_above(path))
            .cloned()
            .collect()
    }

    /// The path a composed-change notice names for `path` (C++ `UsdStage`
    /// remapping its changes to prototypes), `None` for one no notice names.
    /// A path beneath the instance a prototype was composed from stands for
    /// that prototype's prim, so it is named in the prototype's namespace,
    /// through each nested instance in turn. A path beneath another instance
    /// of it is no prototype's, and is dropped (C++
    /// `Usd_InstanceCache::GetPrimsInPrototypesUsingPrimIndexPath`). Every
    /// other path, a property of an instance itself among them, is named as
    /// it is.
    pub(crate) fn notice_path(&self, path: &Path) -> Option<Path> {
        let mut path = path.clone();
        while let Some((instance, root)) = self.prototypes.instance_above(&path) {
            let canonical = self.prototypes.by_root.get(root).and_then(|p| p.instances.first());
            if canonical != Some(instance) {
                return None;
            }
            path = path.replace_prefix(instance, root)?;
        }
        Some(path)
    }

    /// Whether a notice leaves a change of a prototype root's info or
    /// properties to the root's instances, `path` being the root or a
    /// property of it (C++ `UsdStage::_ProcessPendingChanges`).
    ///
    /// C++ gives a prototype root an empty prim index
    /// (`Usd_PrimData::GetPrimIndex`, primData.cpp:83-87), so the root holds
    /// no property. The change reaches each instance's own index and is named
    /// at the instance, which lies beneath no instance and keeps its path
    /// (stage.cpp:2873-2885). The root is named as well when its canonical
    /// instance lies in another prototype, as C++ names each prototype an
    /// index beneath an instance serves (instanceCache.cpp:559-637).
    //
    // TODO: a root the round retired has no canonical instance left, so its
    // entries stay with it; C++ names a retired root with none of its own.
    // Telling a retired root apart from a prim spelled like one, or a root
    // retired only for a moment, needs the round's retirements carried to the
    // notice.
    pub(crate) fn names_at_instances(&self, path: &Path) -> bool {
        if !is_prototype_namespace(path) || path.prim_element_count() != 1 {
            return false;
        }
        path.root_prim()
            .and_then(|root| self.prototypes.canonical_of(&root))
            .is_some_and(|instance| !is_prototype_namespace(&instance))
    }

    /// Whether the stage's population admits `path` — the mask exposes it, it
    /// exists, and it and every ancestor are active. C++'s `_NameChildrenPred`
    /// gate, which decides both whether to descend past a prim and whether its
    /// index may register as an instance.
    ///
    /// This is eligibility for descent and instance registration, **not** prim
    /// existence: an inactive prim still exists and still composes, and C++
    /// instantiates it too — what it suppresses is that prim's descendants and
    /// its instance registration, and never the prim's own reads.
    ///
    /// The steps are ordered so nothing below an excluded or inactive ancestor
    /// is ever composed or loaded: the mask test is pure, the parent is settled
    /// before the prim itself, and only then does `path` compose.
    ///
    /// Recorded on the path's [`PrimRecord`], which makes the recursion O(1)
    /// amortized — the ancestors settle first, so each is a hit by the time a
    /// deeper query asks. As in [`Self::effective_path`], a result reached
    /// while a build demanded a not-yet-loaded layer is provisional and left
    /// unmemoized, and a path in an unregistered synthetic prototype namespace
    /// is never memoized at all, since registering that prototype changes the
    /// answer without an edit.
    ///
    /// Terminates because every step moves to a strictly shorter path: the
    /// parent recursion by construction, and the existence check only through
    /// [`Self::enclosing_instance`], which walks strict ancestors (see
    /// [`Self::is_instance`]).
    pub(crate) fn is_populated(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        if path.is_abs_root() {
            return Ok(true);
        }
        // The mask is decided first, so no record, the path's own or an
        // ancestor's, is read or built for a path it hides.
        if !self.mask_includes(path) {
            return Ok(false);
        }
        if let Some(hit) = self
            .records
            .get(path)
            .and_then(|record| record.populated.known().copied())
        {
            return Ok(hit);
        }
        let pending_before = self.pending_loads.len();
        // Short-circuiting is what orders the steps: neither the prim nor its
        // own `active` is reached until the population is known to reach it.
        // The redirect is resolved once and both reads take it, unless the
        // prim's own status already answered them.
        let populated = self.population_reaches(graph, path)?
            && if let Some(own) = self.records.get(path).and_then(|record| record.own.known().copied()) {
                own.is_some_and(|own| own.active)
            } else {
                let composed = self.effective_path(graph, path)?;
                self.has_object_at(graph, &composed)? && self.active_at(graph, &composed)?
            };
        if !self.provisional(path, pending_before) {
            self.record_mut(path).populated = Answer::Known(populated);
        }
        Ok(populated)
    }

    /// Whether the stage's population reaches `path`: the mask exposes it and
    /// its parent is populated. A prim that composes there is on the stage
    /// whatever its own `active` says, as C++ `UsdStage::_ComposeChildren`
    /// composes every child of a populated prim. Nothing at `path` itself is
    /// composed to answer.
    pub(crate) fn population_reaches(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        self.tally.population_checks += 1;
        if !self.mask_includes(path) {
            return Ok(false);
        }
        // TODO(perf): every gated stage read lands here, and building the
        // parent path allocates before the memo is probed. A borrowed parent
        // accessor on `Path`, with the memo keyed to accept it, would make a
        // memo hit allocation-free.
        match path.parent() {
            Some(parent) => self.is_populated(graph, &parent),
            // The pseudo-root, which nothing can deactivate.
            None => Ok(true),
        }
    }

    /// Whether the stage's population excludes `path`: the mask hides it, or
    /// an ancestor that composes is inactive. A path below an ancestor nothing
    /// composes — one inside a variant the stage has not selected — is not
    /// excluded, since no opinion on the stage keeps a prim from standing
    /// there.
    ///
    /// The ancestors are settled from the root down, so nothing below an
    /// inactive one is composed to answer.
    pub(crate) fn population_excludes(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        if !self.mask_includes(path) {
            return Ok(true);
        }
        let mut ancestors: Vec<Path> = path.strict_ancestors_below_root().collect();
        ancestors.reverse();
        for ancestor in &ancestors {
            if !self.is_populated(graph, ancestor)? {
                // Its own ancestors are populated, so it is either inactive,
                // which excludes everything below it, or absent.
                return self.has_object(graph, ancestor);
            }
        }
        Ok(false)
    }

    /// The names of the child prims the stage holds below `path`, in
    /// strongest-layer order: the composed names the population mask exposes,
    /// and none below a prim that is not populated (C++
    /// `UsdStage::_ComposeChildren`, which discards the descendants of an
    /// inactive prim).
    pub(crate) fn populated_children(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Token>, QueryError> {
        if !self.is_populated(graph, path)? {
            return Ok(Vec::new());
        }
        self.prim_children(graph, path)
    }

    /// Whether an answer just computed for `path` may change with no edit to
    /// notice, and so must not be memoized. Two ways it can, and every memo in
    /// this cache has to respect both:
    ///
    /// - The work demanded a layer that was not yet loaded (`pending_loads`
    ///   grew since `pending_before`), so it read the empty-on-miss index; the
    ///   stage's load loop recomputes it once the layer is in.
    /// - It names an unregistered synthetic prototype namespace, where minting
    ///   the root turns "composes nothing" into shared content
    ///   ([`Self::in_unregistered_prototype`]).
    pub(super) fn provisional(&self, path: &Path, pending_before: usize) -> bool {
        self.awaits_load(pending_before) || self.in_unregistered_prototype(path)
    }

    /// Whether `path` sits in the reserved prototype namespace with no
    /// prototype registered there — a path that composes to nothing today and
    /// to shared content once some instance mints its root.
    pub(super) fn in_unregistered_prototype(&self, path: &Path) -> bool {
        is_prototype_namespace(path) && self.prototype_root_of(path).is_none()
    }

    /// Returns `true` if `path` resolves as an instance prim (spec 11.3.3):
    /// the strongest `instanceable` opinion is `true` and the prim has at
    /// least one instanceable node ([`PrimIndex::has_instanceable_node`]), as
    /// C++ `Pcp_PrimIndexIsInstanceable` requires. An arc inherited from an
    /// ancestor does not count: its opinions are the instance's own, so a prim
    /// with no other arc keeps its local children.
    ///
    /// A `/__Prototype_N` root is never an instance, whatever its composed
    /// `instanceable` opinion says. The opinion is routinely `true` there: an
    /// asset commonly authors `instanceable = true` on the very prim its
    /// referencing layer targets, so the opinion arrives on the instanceable
    /// arc itself and is shared content the prototype must keep. It describes
    /// the instances that share this prototype, not the prototype, which stands
    /// outside the instance namespace as the single composition those instances
    /// redirect onto. Exempting the root here is also what lets
    /// [`Self::redirect_anchor`] compose plain prototype content in place: were
    /// the root an instance, its own descendants would redirect back through
    /// it. A *nested* instance inside a prototype namespace is not a prototype
    /// root, so it still resolves as an instance and mints its own prototype.
    ///
    /// Reads `instanceable` off the index that actually composes `path` — for
    /// an instance proxy that is the shared `/__Prototype_N` index, reached
    /// through [`Self::effective_path`], not a throwaway per-instance copy. So
    /// checking instance-ness while walking a deep proxy subtree composes the
    /// shared subtree once instead of a literal index per instance.
    /// `effective_path` re-enters `is_instance` on the parent to find the
    /// enclosing instance ([`Self::enclosing_instance`]), but each step moves
    /// to a shorter path and bottoms out at the root, so the recursion
    /// terminates.
    pub(crate) fn is_instance(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        if path.is_abs_root() || self.is_prototype(path) {
            return Ok(false);
        }
        if let Some(hit) = self
            .records
            .get(path)
            .and_then(|record| record.instance.known().copied())
        {
            return Ok(hit);
        }
        let pending_before = self.pending_loads.len();
        // The stage populates no prim the mask excludes or an inactive ancestor
        // buries, and C++ composes the instance flag only for the prims it
        // populated — so nothing else can register a prototype either.
        let instance = self.is_populated(graph, path)? && {
            let composed = self.effective_path(graph, path)?;
            self.ensure_index(graph, &composed)?;
            self.cached_instanceable(graph, &composed)?
        };
        if !self.provisional(path, pending_before) {
            self.record_mut(path).instance = Answer::Known(instance);
        }
        Ok(instance)
    }

    /// Composes `instance`'s shared subtree, registers it against its
    /// prototype, and materializes the prototype's index on first use,
    /// returning the prototype path. The first instance registered for a key
    /// becomes canonical and seeds the prototype; later instances with the same
    /// key reuse the already-materialized prototype, so its subtree is composed
    /// only once (spec 11.3.3). Composing the index here (and computing its
    /// [`InstanceKey`]) is the cache's job; the dedup is the
    /// [`PrototypeRegistry`]'s.
    ///
    /// The prototype is recorded under the path the instance composes at
    /// ([`IndexCache::registered`]), where every later redirect through the
    /// instance reads it.
    fn register_prototype(&mut self, graph: &LayerView<'_>, instance: &Path) -> Result<Path, QueryError> {
        let pending_before = self.pending_loads.len();
        // A nested instance can itself be an instance proxy. Its shared
        // composition lives at the corresponding prim inside the enclosing
        // prototype, so that is the index defining the nested prototype's key
        // and materialized root, and the identity it registers under.
        let composed = self.effective_path(graph, instance)?;
        if let Some(prototype) = self.registered.get(&composed).cloned() {
            self.credit(instance, &composed, &prototype, Registered::Joined);
            return Ok(prototype);
        }
        self.ensure_index(graph, &composed)?;
        let key = self.key_of(&composed, self.cached(&composed));
        let (prototype, registered) = self.prototypes.register(key, &composed);
        // Materialize the prototype's index only when this call minted it or
        // took it back: that registration made `composed` this prototype's
        // canonical instance, so its index is the one the prototype
        // materializes from.
        // The namespace it fills is empty, since an unregistered synthetic path
        // composes and memoizes nothing
        // (`IndexCache::in_unregistered_prototype`).
        if registered != Registered::Joined {
            let entry = self.store.entries().get(&composed).expect("an instance is cached");
            let (index, context) = prototype_root_index(entry);
            self.materialize_prototype(graph, &prototype, index, context);
        }
        if !self.provisional(&composed, pending_before) {
            self.registered.insert(composed.clone(), prototype.clone());
        }
        self.credit(instance, &composed, &prototype, registered);
        Ok(prototype)
    }

    /// The key of the instance that `index` composes at `composed`.
    pub(super) fn key_of(&self, composed: &Path, index: &PrimIndex) -> InstanceKey {
        // Load rules are authored against the stage namespace, so they scope at
        // the path the instance composes at; `scoped_load_rules` translates a
        // path inside a prototype onto that prototype's stored relative rules.
        let relative_load_rules = {
            let (rules, relative_instance) = self.scoped_load_rules(composed);
            rules.make_relative_to(&relative_instance)
        };
        // The mask scopes the same way and for the same reason: it names stage
        // paths, so a nested instance resolves it through the enclosing
        // prototype's stored relative mask.
        let relative_mask = {
            let (mask, relative_instance) = self.scoped_mask(composed);
            mask.make_relative_to(&relative_instance)
        };
        instance_key(
            index,
            composed.prim_element_count() as u16,
            relative_load_rules,
            relative_mask,
        )
    }

    /// Records `prototype`, which registering the instance at `instance`
    /// (composing at `composed`) did `registered` to, for the owner
    /// it is credited to, while someone is told of registrations
    /// ([`IndexStore::set_owner`](super::index_store::IndexStore::set_owner)),
    /// and queues its namespace to walk for that owner: the instances
    /// nested in it register too (C++ `_ComposeSubtreesInParallel` over each
    /// prototype `Usd_InstanceCache` adds).
    ///
    /// The owner is, in order: the owner of the outstanding work covering the
    /// instance ([`IndexStore::claim`](super::index_store::IndexStore::claim)),
    /// the owner of the unit settlement is settling, then the current owner.
    fn credit(&mut self, instance: &Path, composed: &Path, prototype: &Path, registered: Registered) {
        let Some(current) = self.store.owner() else {
            return;
        };
        // A registration that joins a root already announced reports nothing.
        if registered == Registered::Joined {
            return;
        }
        let claim = self.store.claim(&[instance, composed]);
        let owner = claim.or(self.active).unwrap_or(current);
        self.subtree_changes.push(SubtreeChange {
            root: prototype.clone(),
            owner,
        });
        self.store.queue_namespace(prototype.clone(), owner);
    }

    /// Builds and caches the composed index for a freshly minted prototype root
    /// (`/__Prototype_N`) from the canonical instance's shared subtree (spec
    /// 11.3.3). The clone of the canonical index has its instance-local nodes
    /// inerted at the instance root's own depth, so only the arcs introduced at
    /// the instance and their subtrees contribute — the local root override and
    /// the ancestral arcs the instance is nested under drop out.
    ///
    /// The prototype root's child context is seeded as a namespace root, with
    /// no instance depth — a prototype root is not an instance (see
    /// [`Self::is_instance`]) — so a descendant built by deepening this graph
    /// composes as prototype content. Every instance proxy redirects onto this
    /// namespace through [`Self::redirect_anchor`], so the prototype subtree is
    /// the one place a set of identical instances' descendants compose.
    pub(super) fn materialize_prototype(
        &mut self,
        graph: &LayerGraph,
        prototype: &Path,
        index: PrimIndex,
        context: CompositionContext,
    ) {
        let registration = Registration::of(prototype, &index, graph, ExprVarDeps::default());
        let prim = Cacheable::new(index, Diagnostics::default(), Diagnostics::default());
        self.cache_index(prototype, prim, context, registration);
    }

    /// Returns the synthetic prototype path (`/__Prototype_N`) shared by
    /// `instance`, registering it on first use. `None` when `instance` is not
    /// an instance prim (spec 11.3.3).
    pub(crate) fn prototype_of(&mut self, graph: &LayerView<'_>, instance: &Path) -> Result<Option<Path>, QueryError> {
        if !self.is_instance(graph, instance)? {
            return Ok(None);
        }
        Ok(Some(self.register_prototype(graph, instance)?))
    }

    /// The instances sharing the prototype at `prototype` (a `/__Prototype_N`
    /// path), sorted by namespace path. Each is the path whose index composes
    /// that instance, so a nested instance is reported once, as its prim inside
    /// the enclosing prototype. Empty for unknown paths.
    pub(crate) fn instances_of(&self, prototype: &Path) -> Vec<Path> {
        self.prototypes.instances_of(prototype)
    }

    /// The registered `/__Prototype_N` roots, in registration order.
    pub(crate) fn prototypes(&self) -> Vec<Path> {
        self.prototypes.roots()
    }

    /// Sets the owner the work invalidations and retirements queue from
    /// here on is recorded for, and registrations are credited to when
    /// nothing else decides ([`credit`](Self::credit)), and returns the
    /// previous one.
    pub(crate) fn set_owner(&mut self, owner: Option<Owner>) -> Option<Owner> {
        self.store.set_owner(owner)
    }

    /// Sets whether a removal queues its paths to walk for the instances
    /// they register, and returns whether it did: a change applied names
    /// paths in its layers' own namespaces, which are no stage prims.
    pub(crate) fn set_walking(&mut self, walking: bool) -> bool {
        self.store.set_walking(walking)
    }

    /// Sets whether settlement walks what a change resyncs, and the
    /// namespace of each prototype root it mints, for the instances they
    /// hold (C++ `UsdStage::_RecomposePrims`, which composes the whole
    /// resynced subtree): on while someone is told every prototype a
    /// resync covers. Off, only what an operation composes registers.
    pub(crate) fn set_complete(&mut self, complete: bool) {
        self.store.set_complete(complete);
    }

    /// Ends the claims of the prototype namespaces registered while the
    /// outermost operation ran, kept while settlement walks nothing
    /// ([`set_complete`](Self::set_complete)).
    pub(crate) fn end_claims(&mut self) {
        self.store.end_claims();
    }

    /// Stops recording who work is reported for: no one is told of
    /// registrations any more, so the walk work and the credits queued are
    /// dropped.
    pub(crate) fn forget_owners(&mut self) {
        self.store.set_owner(None);
        self.store.forget_owners();
        self.subtree_changes.clear();
        for demand in &mut self.pending_loads {
            demand.owner = None;
        }
    }

    /// Queues the prims a change resynced to walk for the instances they
    /// register, for the current owner: each of `subtrees` with everything
    /// beneath it, each of `prims` alone.
    // TODO(perf): a resynced subtree is walked whole whether or not the change
    // could have made anything in it instanceable; the change set could
    // narrow the walk to the subtrees whose instancing it touched.
    pub(crate) fn queue_resyncs(&mut self, subtrees: &[Path], prims: &[Path]) {
        let Some(owner) = self.store.owner() else {
            return;
        };
        for subtree in subtrees {
            self.store.queue_walk(subtree.clone(), true, true, owner);
        }
        for prim in prims {
            self.store.queue_walk(prim.clone(), false, true, owner);
        }
    }

    /// Takes the changes settlement found since they were last taken.
    pub(crate) fn take_subtree_changes(&mut self) -> Vec<SubtreeChange> {
        mem::take(&mut self.subtree_changes)
    }

    /// Whether any work the work set holds settles for `owner`.
    pub(crate) fn has_work_of(&self, owner: Owner) -> bool {
        self.store.has_work_of(owner) || self.pending_loads.iter().any(|demand| demand.owner == Some(owner))
    }

    /// Hands every unit of work `from` owns to `to`, the demands parked for
    /// a later load included.
    pub(crate) fn reown(&mut self, from: Owner, to: Owner) {
        self.store.reown(from, to);
        self.reown_demands(from, to);
    }

    /// Hands the demands `from` parked for a later load to `to`.
    fn reown_demands(&mut self, from: Owner, to: Owner) {
        for demand in &mut self.pending_loads {
            if demand.owner == Some(from) {
                demand.owner = Some(to);
            }
        }
    }

    /// Whether settlement walks what a change resyncs
    /// ([`set_complete`](Self::set_complete)).
    pub(crate) fn is_complete(&self) -> bool {
        self.store.is_complete()
    }

    /// Returns `true` if `path` is a `/__Prototype_N` root.
    pub(crate) fn is_prototype(&self, path: &Path) -> bool {
        self.prototypes.is_root(path)
    }

    /// Returns `true` if `path` is inside a registered prototype's namespace —
    /// the `/__Prototype_N` root itself or any descendant of it (spec 11.3.3).
    ///
    /// Inclusive of the root, as in C++, where `UsdPrim::IsPrototype()` is
    /// defined as `IsInPrototype() && GetPath().IsRootPrimPath()`. It asserts
    /// only namespace membership: a path under a registered root that composes
    /// to no prim still answers `true` here, so a caller reporting prim state
    /// (`Prim::is_in_prototype`) checks existence itself.
    pub(crate) fn is_in_prototype(&self, path: &Path) -> bool {
        self.prototype_root_of(path).is_some()
    }

    /// Returns the registered `/__Prototype_N` root enclosing `path` (inclusive
    /// of `path` when it is itself a root), or `None` when `path` is outside
    /// every registered prototype namespace (spec 11.3.3). The lookup that
    /// scopes load rules and the population mask onto a prototype's stored,
    /// instance-relative tables.
    pub(crate) fn prototype_root_of(&self, path: &Path) -> Option<Path> {
        self.prototypes.enclosing_root(path)
    }

    /// The stage-namespace policy governing `path`, and `path` translated into
    /// its coordinate space.
    ///
    /// Load rules and the population mask are both authored against stage
    /// paths, while a `/__Prototype_N` descendant is cached at a synthetic path
    /// no author could have written — so each prototype stores its canonical
    /// instance's table, and a path inside one resolves against that with the
    /// synthetic root replaced by the absolute root. Outside a prototype
    /// namespace `global` and `path` pass through untouched. Nesting needs no
    /// walk: a nested prototype's stored tables were themselves derived from
    /// its enclosing prototype's when it was minted.
    pub(super) fn scoped<'a, T>(
        &'a self,
        path: &'a Path,
        global: &'a T,
        stored: impl FnOnce(&'a Prototype) -> &'a T,
    ) -> (&'a T, Cow<'a, Path>) {
        let Some(root) = self.prototype_root_of(path) else {
            return (global, Cow::Borrowed(path));
        };
        let relative = path
            .replace_prefix(&root, &Path::abs_root())
            .unwrap_or_else(Path::abs_root);
        let prototype = self
            .prototypes
            .get(&root)
            .expect("a registered prototype root has stored tables");
        (stored(prototype), Cow::Owned(relative))
    }

    /// The population mask governing `path`, in `path`'s scope — see
    /// [`Self::scoped`].
    ///
    /// An all-inclusive stage mask is returned with `path` unscoped. Each
    /// prototype stores the stage mask made relative to its instance
    /// ([`PopulationMask::make_relative_to`]), and that keeps an
    /// all-inclusive mask all-inclusive. The stage mask is fixed at open.
    /// Every scope therefore gives the same answer.
    pub(super) fn scoped_mask<'a>(&'a self, path: &'a Path) -> (&'a PopulationMask, Cow<'a, Path>) {
        if self.population_mask.is_all() {
            return (&self.population_mask, Cow::Borrowed(path));
        }
        self.scoped(path, &self.population_mask, Prototype::relative_mask)
    }

    /// Whether the stage's population exposes `path` (the mask test C++ makes
    /// in `_ComposeChildren`). Prototype content resolves through
    /// [`Self::scoped_mask`]. A mask that excludes anything is asked in the
    /// instance namespace it names, where C++ asks it of the prototype's
    /// source prim index path, the same place.
    ///
    /// A pure registry read: it composes nothing and takes `&self`, so a caller
    /// already holding the cache can use it.
    pub(crate) fn mask_includes(&self, path: &Path) -> bool {
        let (mask, relative) = self.scoped_mask(path);
        mask.includes(&relative)
    }

    /// The stage's population mask, as opened.
    pub(crate) fn population_mask(&self) -> &PopulationMask {
        &self.population_mask
    }

    /// Filters a composed child-name list to the prims the population mask
    /// exposes (C++ `_ComposeChildren`).
    ///
    /// A `parent` whose whole subtree the mask includes admits every child
    /// without a per-name test — C++'s short-circuit, and the one an
    /// all-inclusive mask takes too, since it holds the absolute root. `parent`
    /// is scoped once, so a prototype's children are tested in the instance
    /// namespace the mask names.
    pub(crate) fn filter_child_names(&self, parent: &Path, children: Vec<Token>) -> Vec<Token> {
        let (mask, relative) = self.scoped_mask(parent);
        if mask.includes_subtree(&relative) {
            return children;
        }
        children
            .into_iter()
            .filter(|name| relative.append_child(name).is_ok_and(|child| mask.includes(&child)))
            .collect()
    }

    /// Returns `true` if `path` is an instance proxy — a strict descendant of
    /// an instance prim standing in for a prim in that instance's shared
    /// prototype (spec 11.3.3). This holds both in the ordinary instance
    /// namespace (`/A/child`) and inside a prototype namespace under a *nested*
    /// instance (`/__Prototype_N/.../NestedInstance/child`): each has an
    /// enclosing instance. Prototype content not under a nested instance has no
    /// enclosing instance (a prototype root is never one; see
    /// [`Self::is_instance`]), so it is in a prototype, not a proxy.
    ///
    /// A proxy stands in for a real prim in the shared prototype, so a path
    /// under an instance that composes to no prim (e.g. a misspelled child) is
    /// not a proxy — mirroring the existence check on [`Self::is_instance`] /
    /// `Prim::is_valid`.
    pub(crate) fn is_instance_proxy(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        if path.is_abs_root() || self.is_prototype(path) {
            return Ok(false);
        }
        if self.enclosing_instance(graph, path)?.is_none() {
            return Ok(false);
        }
        self.has_object(graph, path)
    }

    /// The path of the index the prim at `path` reads its children and
    /// payloads from (C++ `Usd_PrimData::GetSourcePrimIndex().GetPath()`):
    /// for an instance proxy, the prim at the same place beneath its
    /// prototype's canonical instance, followed out of each enclosing
    /// prototype until it names a stage prim; `path` itself otherwise, and
    /// where a prototype on the way has no canonical instance.
    pub(crate) fn source_index_path(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Path, QueryError> {
        let Some(source) = self.prim_in_prototype(graph, path)? else {
            return Ok(path.clone());
        };
        Ok(self.outside_prototypes(&source).unwrap_or_else(|| path.clone()))
    }

    /// `path` named outside prototype namespace: a path in a prototype at the
    /// same place beneath the prototype's canonical instance, followed out of
    /// each enclosing prototype until it names a stage path, as C++ names a
    /// prototype prim's source index (`Usd_PrimData::GetSourcePrimIndex`);
    /// `path` itself outside prototype namespace. `None` when a prototype on
    /// the way has no canonical instance.
    pub(super) fn outside_prototypes(&self, path: &Path) -> Option<Path> {
        let mut path = path.clone();
        // A canonical instance nested in another prototype lies in that
        // prototype's namespace, which maps out through its own canonical
        // instance. The prototypes a nesting chain registers are distinct,
        // so the chain ends.
        while is_prototype_namespace(&path) {
            let root = path.root_prim()?;
            let canonical = self.prototypes.canonical_of(&root)?;
            path = path.replace_prefix(&root, &canonical)?;
        }
        Some(path)
    }

    /// The map from the namespace the index cached at `composed` composes in to
    /// that of `requested`, the prim it serves or a property of it. Each
    /// prototype around `composed`, outermost first, maps its canonical
    /// instance to the prim that stands for it above `requested`. Empty where
    /// `composed` lies in no prototype.
    ///
    /// It follows the registrations that redirect `requested` onto `composed`,
    /// one for each instance around it, and composes nothing.
    pub(super) fn instance_path_map(&self, requested: &Path, composed: &Path) -> InstancePathMap {
        let mut map = InstancePathMap::default();
        if !is_prototype_namespace(composed) {
            return map;
        }
        let requested = requested.prim_path();
        let mut read_through = |root: &Path, prim: &Path| {
            let below = prim.prim_element_count() - 1;
            if let Some(source) = self.outside_prototypes(root)
                && let Some(target) = requested.nth_parent(below)
            {
                map.pairs.push((source, target));
            }
        };
        let mut prim = requested.clone();
        if is_prototype_namespace(&prim)
            && let Some(root) = prim.root_prim()
        {
            read_through(&root, &prim);
        }
        while let Some((instance, root)) = self.prototypes.instance_above(&prim)
            && let Some(inner) = prim.replace_prefix(instance, root)
        {
            read_through(root, &inner);
            prim = inner;
        }
        map
    }

    /// Names the path expressions `values` hold, composed by the index at
    /// `composed`, where the prim `requested` names or lies on is read
    /// ([`instance_path_map`](Self::instance_path_map)). Any other value is
    /// left alone.
    pub(super) fn name_expressions<'a>(
        &self,
        requested: &Path,
        composed: &Path,
        values: impl IntoIterator<Item = &'a mut Value>,
    ) {
        if !is_prototype_namespace(composed) {
            return;
        }
        let mut map = None;
        for value in values {
            let named = value.map_path_expressions(|expr| {
                map.get_or_insert_with(|| self.instance_path_map(requested, composed))
                    .map_expression(expr)
            });
            if let Some(named) = named {
                *value = named;
            }
        }
    }

    /// Returns the prim in the shared prototype an instance proxy stands in
    /// for: a proxy `instance/tail` maps to `/__Prototype_N/tail` (spec
    /// 11.3.3). `None` when `path` is not an instance proxy (including a path
    /// under an instance that composes to no prim).
    pub(crate) fn prim_in_prototype(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Option<Path>, QueryError> {
        if !self.is_instance_proxy(graph, path)? {
            return Ok(None);
        }
        let instance = self
            .enclosing_instance(graph, path)?
            .expect("an instance proxy has an enclosing instance");
        let prototype = self.register_prototype(graph, &instance)?;
        Ok(path.replace_prefix(&instance, &prototype))
    }

    /// Returns the nearest strict ancestor of `path` that resolves as an
    /// instance prim (spec 11.3.3), or `None` when `path` is not inside an
    /// instance.
    ///
    /// The answer is the parent when the parent is an instance, and the
    /// parent's own answer otherwise. C++ `Usd_MoveToChild` carries a prim's
    /// instance-proxy state to its child the same way. The answer is recorded
    /// on the path's [`PrimRecord`] unless it is provisional, as in
    /// [`Self::is_populated`], so a top-down traversal answers each prim in
    /// O(1).
    pub(crate) fn enclosing_instance(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<Option<Path>, QueryError> {
        let Some(parent) = path.parent().filter(|parent| !parent.is_abs_root()) else {
            return Ok(None);
        };
        if let Some(hit) = self
            .records
            .get(path)
            .and_then(|record| record.enclosing.known().cloned())
        {
            return Ok(hit);
        }
        let pending_before = self.pending_loads.len();
        let enclosing = if self.is_instance(graph, &parent)? {
            Some(parent)
        } else {
            self.enclosing_instance(graph, &parent)?
        };
        if !self.provisional(path, pending_before) {
            self.record_mut(path).enclosing = Answer::Known(enclosing.clone());
        }
        Ok(enclosing)
    }

    /// Maps a prim path to the path that actually composes it. An instance
    /// proxy — a strict descendant of an instance prim — is redirected into the
    /// shared prototype's namespace, so identical instances share one composed
    /// subtree (spec 11.3.3). Other paths — the prototype namespace itself, an
    /// instance root, and non-instanced prims — pass through unchanged.
    fn redirect_prim(&mut self, graph: &LayerView<'_>, prim: &Path) -> Result<Path, QueryError> {
        match self.redirect_anchor(graph, prim)? {
            Some((origin, target)) => Ok(prim.replace_prefix(&origin, &target).unwrap_or_else(|| prim.clone())),
            None => Ok(prim.clone()),
        }
    }

    /// Returns the `(origin, target)` prefixes that map `prim`'s queried
    /// namespace onto the shared prototype's composition, or `None` when `prim`
    /// composes in place (spec 11.3.3).
    ///
    /// `prim` redirects onto the nearest enclosing instance's prototype, so
    /// identical instances share one composed subtree. This is uniform across
    /// namespaces: an ordinary instance proxy (`/A/tail` →
    /// `/__Prototype_N/tail`, including the canonical instance's own
    /// descendants) and a nested instance proxy *inside* a prototype
    /// (`/__Prototype_1/Nested/tail`, where `Nested` is itself an instance →
    /// the nested prototype) both map onto the prototype they stand in for.
    ///
    /// A prim with no enclosing instance composes in place: an instance *root*
    /// (spec 11.3.3 lets it override property values), the prototype root and
    /// its plain content (a prototype root is never an instance, so never an
    /// enclosing one; see [`Self::is_instance`] — the shared subtree lives
    /// there, composed by deepening the materialized index), and every
    /// non-instanced prim.
    fn redirect_anchor(&mut self, graph: &LayerView<'_>, prim: &Path) -> Result<Option<(Path, Path)>, QueryError> {
        if let Some(instance) = self.enclosing_instance(graph, prim)? {
            let prototype = self.register_prototype(graph, &instance)?;
            return Ok(Some((instance, prototype)));
        }
        Ok(None)
    }

    /// Redirects `path` (prim or property) through [`Self::redirect_prim`],
    /// preserving any property suffix. Applied at every descendant-serving
    /// query entry point so an instance proxy's subtree is served from the
    /// shared prototype rather than recomposed per instance.
    ///
    /// The prim-level redirection is recorded on the prim's [`PrimRecord`]
    /// (including the identity result for a non-redirected prim, the common
    /// case), so the enclosing instance is looked up once per prim path; the
    /// record is cleared whenever the prototype registry is invalidated.
    pub(super) fn effective_path(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Path, QueryError> {
        let prim = path.prim_path();
        let redirected = self.effective_prim(graph, &prim)?;
        if redirected == prim {
            return Ok(path.clone());
        }
        // Re-anchor any property suffix onto the redirected prim; for a prim
        // path this is the redirected prim itself.
        Ok(path.replace_prefix(&prim, &redirected).unwrap_or(redirected))
    }

    /// The prim-path half of [`Self::effective_path`]: `prim` itself, or the
    /// prototype prim serving it when it is an instance proxy.
    pub(super) fn effective_prim(&mut self, graph: &LayerView<'_>, prim: &Path) -> Result<Path, QueryError> {
        if let Some(hit) = self
            .records
            .get(prim)
            .and_then(|record| record.composed.known().cloned())
        {
            return Ok(hit);
        }
        let pending_before = self.pending_loads.len();
        let redirected = self.redirect_prim(graph, prim)?;
        if !self.provisional(prim, pending_before) {
            self.record_mut(prim).composed = Answer::Known(redirected.clone());
        }
        Ok(redirected)
    }

    /// The record of `path`, created empty when the cache has answered nothing
    /// about it yet.
    pub(super) fn record_mut(&mut self, path: &Path) -> &mut PrimRecord {
        self.records.entry(path.clone()).or_default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::slice;

    fn path(s: &str) -> Path {
        Path::new(s).expect("valid test path")
    }

    /// A key whose identity is a single tagged selection, enough to drive the
    /// registry's dedup without composing a real index.
    fn key(tag: &str) -> InstanceKey {
        InstanceKey {
            arcs: Vec::new(),
            selections: vec![(tag.to_string(), tag.to_string())],
            load_rules: LoadRules::default(),
            mask: PopulationMask::all(),
        }
    }

    /// A path is named by the longest canonical instance it lies at or beneath,
    /// once, and one beneath none is left as it is.
    #[test]
    fn instance_path_map_longest() {
        let map = InstancePathMap {
            pairs: vec![
                (path("/J"), path("/I")),
                (path("/A/N"), path("/I/N")),
                (path("/I"), path("/K")),
                (path("/A"), path("/P")),
            ],
        };
        let mut paths = ["/J/C", "/A/N", "/A/N/T.x", "/A/S", "/JJ", "/I/C"].map(path);
        map.map_paths(&mut paths);
        assert_eq!(paths, ["/I/C", "/I/N", "/I/N/T.x", "/P/S", "/JJ", "/K/C"].map(path));

        let expr = map.map_expression(sdf::PathExpression::parse("/J/C// //x %/A/N:set + /A/S"));
        assert_eq!(expr.to_string(), "/I/C// //x %/I/N:set + /P/S");
    }

    /// `remove_affected` drops only the prototypes whose instances or root the
    /// change set touches, leaving the rest mapped, and none for a change
    /// beneath an instance, which leaves its key alone. Re-registering the key
    /// takes the dropped root back until the retired roots are forgotten, and
    /// mints a fresh identity after.
    #[test]
    fn remove_affected_targets_touched() {
        let mut reg = PrototypeRegistry::default();
        // /A and /B share one prototype; /C has its own.
        let (p0, minted0) = reg.register(key("p"), &path("/A"));
        assert_eq!(reg.register(key("p"), &path("/B")).1, Registered::Joined);
        let (p1, minted1) = reg.register(key("q"), &path("/C"));
        assert_eq!([minted0, minted1], [Registered::Minted; 2]);
        assert_ne!(p0, p1);

        assert!(reg.remove_affected(&[path("/C/Child")]).is_empty());
        assert!(reg.remove_affected(&[p1.append_child("Child").unwrap()]).is_empty());

        // A change at /C touches only its prototype.
        let dropped = reg.remove_affected(&[path("/C")]);
        assert_eq!(roots(&dropped), vec![p1.clone()]);
        assert_eq!(dropped[0].instances, [path("/C")]);
        assert_eq!(reg.canonical_of(&p0), Some(path("/A")));
        assert!(reg.canonical_of(&p1).is_none());

        // Re-registering /C takes its prototype back, to be materialized
        // again.
        let (p1b, taken) = reg.register(key("q"), &path("/C"));
        assert_eq!(taken, Registered::TakenBack);
        assert_eq!(p1b, p1);
        assert_eq!(reg.roots(), [p0.clone(), p1.clone()], "in registration order");

        // Once forgotten, a dropped key mints a fresh identity (count stays
        // monotonic).
        reg.remove_affected(&[path("/C")]);
        reg.forget_retired();
        let (p1c, minted) = reg.register(key("q"), &path("/C"));
        assert_eq!(minted, Registered::Minted);
        assert_ne!(p1c, p1);
    }

    /// `enclosing_root` finds a prototype's root from the root itself, its
    /// properties, its variant selections and its descendants, including a
    /// nested prototype's, and nothing for ordinary or unregistered paths.
    #[test]
    fn enclosing_root_cases() {
        let mut reg = PrototypeRegistry::default();
        let (p0, _) = reg.register(key("outer"), &path("/A"));
        let (p1, _) = reg.register(key("inner"), &path(&format!("{p0}/Inner")));
        for (query, root) in [
            (format!("{p0}"), &p0),
            (format!("{p0}.attr"), &p0),
            (format!("{p0}{{v=x}}Child.attr"), &p0),
            (format!("{p0}/Inner/Leaf"), &p0),
            (format!("{p1}/Leaf"), &p1),
        ] {
            assert_eq!(reg.enclosing_root(&path(&query)).as_ref(), Some(root), "{query}");
        }
        for query in ["/", "/A", "/A/Child", "/__Prototype_9/Child", "/__PrototypeX"] {
            assert_eq!(reg.enclosing_root(&path(query)), None, "{query}");
        }
    }

    /// A nested prototype registers inside its enclosing prototype's namespace,
    /// so a change at the outermost instance drops the whole dependent chain.
    #[test]
    fn remove_affected_cascades() {
        let mut reg = PrototypeRegistry::default();
        let (p0, _) = reg.register(key("outer"), &path("/A"));
        let (p1, _) = reg.register(key("mid"), &path(&format!("{p0}/Inner")));
        let (p2, _) = reg.register(key("inner"), &path(&format!("{p1}/Nested")));

        let dropped = roots(&reg.remove_affected(&[path("/A")]));
        for root in [&p0, &p1, &p2] {
            assert!(dropped.contains(root), "{root} must be dropped");
            assert!(reg.canonical_of(root).is_none(), "{root} must be unmapped");
        }
    }

    /// An unrelated change leaves every prototype mapping intact.
    #[test]
    fn remove_affected_keeps_unrelated() {
        let mut reg = PrototypeRegistry::default();
        let (p0, _) = reg.register(key("p"), &path("/A"));
        let (p1, _) = reg.register(key("q"), &path("/C"));

        assert!(reg.remove_affected(&[path("/Extra")]).is_empty());
        assert!(reg.canonical_of(&p0).is_some());
        assert!(reg.canonical_of(&p1).is_some());
    }

    /// A change at an instance's ancestor (or the prototype root itself) is on
    /// the chain, so it invalidates the prototype.
    #[test]
    fn remove_affected_ancestor_and_root() {
        let mut reg = PrototypeRegistry::default();
        let (p0, _) = reg.register(key("p"), &path("/Group/A"));

        // The prototype root itself is on the chain.
        assert_eq!(roots(&reg.remove_affected(slice::from_ref(&p0))), vec![p0.clone()]);

        // Re-register, then touch an ancestor of the instance.
        let (p0b, _) = reg.register(key("p"), &path("/Group/A"));
        assert_eq!(roots(&reg.remove_affected(&[path("/Group")])), vec![p0b]);
    }

    /// The roots of `retired`, in order.
    fn roots(retired: &[RetiredPrototype]) -> Vec<Path> {
        retired.iter().map(|prototype| prototype.root.clone()).collect()
    }

    /// A prototype root is the root prim alone: neither a property of it nor
    /// a prim beneath it.
    #[test]
    fn prototype_root_spellings() -> crate::Result<()> {
        assert!(is_prototype_root(&sdf::path("/__Prototype_1")?));
        for path in ["/__Prototype_1.x", "/__Prototype_1/C", "/A"] {
            assert!(!is_prototype_root(&sdf::path(path)?), "{path}");
        }
        Ok(())
    }
}
