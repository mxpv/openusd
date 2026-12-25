//! Prim status, predicates, and the traversal they filter.

use std::hash::Hash;

use bitflags::bitflags;

use crate::{Result, pcp, sdf, tf, usd};

use super::Stage;

bitflags! {
    /// Resolved stage-level status bits for a prim.
    #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
    pub struct PrimStatus: u32 {
        /// The prim and all ancestors are active.
        const ACTIVE = 1 << 0;
        /// The prim is loaded according to the stage's current load behavior.
        const LOADED = 1 << 1;
        /// The prim and all ancestors have defining specifiers.
        const DEFINED = 1 << 2;
        /// The prim or an ancestor has a `class` specifier.
        const ABSTRACT = 1 << 3;
        /// The prim is instanceable and has at least one composition arc.
        const INSTANCE = 1 << 4;
        /// The prim is part of the contiguous model hierarchy.
        const MODEL = 1 << 5;
        /// The prim lies within a prototype's namespace (`/__Prototype_N`).
        const IN_PROTOTYPE = 1 << 6;
    }
}

impl PrimStatus {
    /// The bits a prim composes from its parent's status and its own opinions
    /// (C++ `Usd_PrimData::_ComposeAndCacheFlags`), answered together: the
    /// three the default traversal requires and the one it rejects.
    const INHERITED: PrimStatus = PrimPredicate::INHERITED_REQUIRED.union(PrimPredicate::INHERITED_REJECTED);

    /// The pseudo-root's status, which every root prim composes from: active,
    /// loaded and defined, as C++ `Usd_PrimData` sets it.
    const ROOT: PrimStatus = PrimStatus::ACTIVE.union(PrimStatus::LOADED).union(PrimStatus::DEFINED);
}

/// Predicate used to filter prim traversal by resolved status bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrimPredicate {
    required: PrimStatus,
    rejected: PrimStatus,
    /// When `false` (the default), traversal does not descend into an instance
    /// prim's subtree — its contents are reached through the prototype
    /// (`Prim::prototype`). When `true`, instance subtrees are traversed
    /// directly (the "instance proxy" view, spec 11.3.3).
    traverse_instance_proxies: bool,
}

impl PrimPredicate {
    /// Status bits inherited from a prim's ancestors. Missing any of these on a
    /// parent guarantees that no descendant can have them either, enabling
    /// subtree pruning during traversal.
    const INHERITED_REQUIRED: PrimStatus = PrimStatus::ACTIVE.union(PrimStatus::LOADED).union(PrimStatus::DEFINED);

    /// Status bits that, once set on an ancestor, are inherited by every descendant.
    const INHERITED_REJECTED: PrimStatus = PrimStatus::ABSTRACT;

    /// Match every composed prim, descending into instance subtrees so the
    /// full composed namespace is visited regardless of instancing.
    pub const ALL: Self = Self {
        required: PrimStatus::empty(),
        rejected: PrimStatus::empty(),
        traverse_instance_proxies: true,
    };

    /// OpenUSD-style default traversal predicate.
    ///
    /// Matches prims that are active, loaded, defined, and not abstract.
    pub const DEFAULT: Self = Self::new(Self::INHERITED_REQUIRED, Self::INHERITED_REJECTED);

    /// The default region, but descending into instance subtrees (instance
    /// proxies). Schema and connection readers gather every prim of interest
    /// across the stage and so must reach instanced content; public traversal
    /// stops at instances and reaches their contents through the prototype, but
    /// prototypes are not yet materialized as separately traversable roots.
    pub const DEFAULT_PROXIES: Self = Self {
        required: Self::INHERITED_REQUIRED,
        rejected: Self::INHERITED_REJECTED,
        traverse_instance_proxies: true,
    };

    /// Creates a predicate with required and rejected status bits. Instance
    /// subtrees are not traversed; see [`Self::with_instance_proxies`].
    pub const fn new(required: PrimStatus, rejected: PrimStatus) -> Self {
        Self {
            required,
            rejected,
            traverse_instance_proxies: false,
        }
    }

    /// Returns a copy that descends into instance subtrees (instance proxies)
    /// when `enabled`, instead of stopping at instance prims (spec 11.3.3).
    pub fn with_instance_proxies(mut self, enabled: bool) -> Self {
        self.traverse_instance_proxies = enabled;
        self
    }

    /// Returns `true` if `status` satisfies the predicate.
    pub const fn matches(self, status: PrimStatus) -> bool {
        status.contains(self.required) && !status.intersects(self.rejected)
    }

    /// Returns the set of status bits this predicate actually consults.
    fn consulted_bits(self) -> PrimStatus {
        let mut bits = self.required.union(self.rejected);
        // Stopping at instances requires knowing which prims are instances.
        if !self.traverse_instance_proxies {
            bits = bits.union(PrimStatus::INSTANCE);
        }
        bits
    }

    /// This predicate restricted to its inherited bits. It descends and
    /// prunes exactly like the original while also visiting the prims the
    /// original declines for non-inherited bits (e.g. a `MODEL` rejection,
    /// which excludes a model prim whose non-model descendants still
    /// match), so a traversal under it visits a depth-first order with only
    /// whole subtrees skipped, over a superset of the original's prims. A
    /// projection equal to the original means the original's own traversal
    /// already has that gap-free shape.
    pub(crate) fn inherited_projection(self) -> Self {
        Self {
            required: self.required.intersection(Self::INHERITED_REQUIRED),
            rejected: self.rejected.intersection(Self::INHERITED_REJECTED),
            traverse_instance_proxies: self.traverse_instance_proxies,
        }
    }

    /// Returns `true` if no descendant can satisfy this predicate.
    fn prunes_descendants(self, status: PrimStatus) -> bool {
        !self.inherited_projection().matches(status)
    }

    /// The prims a walk under this predicate descends below, by their own
    /// status, and what it reads of each: a predicate testing an inherited
    /// bit reads the prim's own status, which those bits compose from. A
    /// prim whose parent passes the predicate's inherited bits fails them
    /// only through its own opinions, so this prunes where
    /// [`prunes_descendants`](Self::prunes_descendants) does.
    fn descent(self) -> pcp::Descent {
        pcp::Descent {
            status: self.consulted_bits().intersects(PrimStatus::INHERITED),
            loaded: self.required.contains(PrimStatus::LOADED),
            defined: self.required.contains(PrimStatus::DEFINED),
            concrete: self.rejected.contains(PrimStatus::ABSTRACT),
        }
    }
}

impl Default for PrimPredicate {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// The status a prim composed when a walk listed it, for the walk to hand back
/// when it lists the prim's own children
/// ([`Prim::filtered_children_from`](crate::usd::Prim::filtered_children_from)).
///
/// A prim's active, loaded, defined and abstract bits come from its parent's
/// and its own opinions (C++ `Usd_PrimData::_ComposeAndCacheFlags`). A walk
/// that hands each prim's status down composes each prim once, where a
/// prim asked on its own composes every prim above it.
///
/// The status is that of one prim of one stage under the stage's population
/// when it was read. It is passed over for a fresh read once the population
/// has changed, and where it is handed to another prim than the one it was
/// read for.
#[derive(Debug, Clone)]
pub struct ComposedStatus {
    /// The prim the status is of.
    prim: usd::Prim,
    /// The prim's inherited bits, and its `INSTANCE` bit where
    /// `instance_known`.
    status: PrimStatus,
    /// Whether `status` says if the prim is an instance.
    instance_known: bool,
    /// The population epoch `status` was read under.
    epoch: u64,
}

impl ComposedStatus {
    /// Whether the prim is an instance, or `None` where the listing that
    /// composed the status did not ask: one under a predicate that
    /// traverses instance proxies stops at no instance, and has no need to
    /// know.
    pub fn is_instance(&self) -> Option<bool> {
        self.instance_known.then(|| self.status.contains(PrimStatus::INSTANCE))
    }
}

impl Stage {
    /// Returns the resolved stage status bits for a prim.
    pub fn prim_status(&self, prim: impl sdf::IntoPath) -> Result<PrimStatus> {
        self.prim_status_masked(&sdf::try_into_path(prim)?.prim_path(), PrimStatus::all())
    }

    /// Computes only the status bits set in `mask`, with the inherited four
    /// ([`PrimStatus::INHERITED`]) answered together whenever any is asked,
    /// since one composition down the ancestor chain yields them all. Bits
    /// outside `mask` are otherwise left unset. Used by traversal so unused
    /// checks (e.g. INSTANCE, MODEL for default traversal) are skipped.
    pub(in crate::usd) fn prim_status_masked(&self, prim: &sdf::Path, mask: PrimStatus) -> Result<PrimStatus> {
        let status = self.masked(prim, |g, c| {
            let mut status = PrimStatus::empty();
            if mask.intersects(PrimStatus::INHERITED) {
                let chain: Vec<sdf::Path> = prim.ancestors_below_root().collect();
                status = chain.iter().rev().try_fold(PrimStatus::ROOT, |parent, ancestor| {
                    Self::status_below(c, g, parent, ancestor)
                })?;
            }
            if mask.contains(PrimStatus::INSTANCE) {
                status.set(PrimStatus::INSTANCE, c.is_instance(g, prim)?);
            }
            Ok(status)
        })?;
        self.with_own_status(prim, status, mask)
    }

    /// [`prim_status_masked`](Self::prim_status_masked) for a prim whose
    /// parent's inherited bits are `parent`: its own compose from them in one
    /// step.
    fn child_status_masked(&self, prim: &sdf::Path, parent: PrimStatus, mask: PrimStatus) -> Result<PrimStatus> {
        let status = self.masked(prim, |g, c| {
            let mut status = PrimStatus::empty();
            if mask.intersects(PrimStatus::INHERITED) {
                status = Self::status_below(c, g, parent, prim)?;
            }
            if mask.contains(PrimStatus::INSTANCE) {
                status.set(PrimStatus::INSTANCE, c.is_instance(g, prim)?);
            }
            Ok(status)
        })?;
        self.with_own_status(prim, status, mask)
    }

    /// The children of `parent` that match `predicate`, in the order
    /// [`Prim::children`](crate::usd::Prim::children) lists them, each with the
    /// status it composed (C++ `UsdPrim::GetFilteredChildren`).
    ///
    /// `composed` is the parent's own status where a walk has it from the
    /// step that listed the parent. With it, and while the population it
    /// was read under stands, each child composes its status from the
    /// parent's in one step, as C++ `Usd_PrimData` does. Without it the
    /// parent's status is composed from the pseudo-root first.
    ///
    /// An instance has no children unless `predicate` traverses instance
    /// proxies. An instance proxy lists its children under either setting,
    /// as C++ `Usd_CreatePredicateForTraversal` keeps proxy traversal on
    /// for a walk that starts at a proxy.
    pub(in crate::usd) fn filtered_children(
        &self,
        parent: &sdf::Path,
        predicate: PrimPredicate,
        composed: Option<ComposedStatus>,
    ) -> Result<Vec<(usd::Prim, ComposedStatus)>> {
        self.settle()?;
        let epoch = self.population_epoch();
        let composed = composed.filter(|composed| {
            composed.epoch == epoch && composed.prim.path() == parent && composed.prim.stage() == self
        });
        let status = match &composed {
            _ if parent.is_abs_root() => PrimStatus::ROOT,
            Some(composed) => composed.status,
            None => self.prim_status_masked(parent, PrimStatus::INHERITED)?,
        };
        if !predicate.traverse_instance_proxies {
            let instance = match composed.as_ref().and_then(ComposedStatus::is_instance) {
                Some(instance) => instance,
                None => self.masked(parent, |g, cache| cache.is_instance(g, parent))?,
            };
            if instance && !self.masked(parent, |g, cache| cache.is_instance_proxy(g, parent))? {
                return Ok(Vec::new());
            }
        }

        // A child's inherited bits are composed whatever the predicate
        // consults, so that its status can be handed to the next step.
        let needed = predicate.consulted_bits().union(PrimStatus::INHERITED);
        let instance_known = needed.contains(PrimStatus::INSTANCE);
        let names = self.masked(parent, |g, cache| cache.populated_children(g, parent))?;
        let mut children = Vec::with_capacity(names.len());
        for name in names {
            let Ok(child) = parent.append_child(name) else {
                continue;
            };
            let status = self.child_status_masked(&child, status, needed)?;
            if predicate.matches(status) {
                let child = usd::Prim::new(self, child);
                let composed = ComposedStatus {
                    prim: child.clone(),
                    status,
                    instance_known,
                    epoch,
                };
                children.push((child, composed));
            }
        }
        Ok(children)
    }

    /// The status of `prim` under `predicate`, for a walk that starts at the
    /// prim and lists it first (C++ `UsdPrimRange(start, predicate)`), or
    /// `None` where the prim does not match or nothing composes it.
    pub(in crate::usd) fn matching_status(
        &self,
        prim: &sdf::Path,
        predicate: PrimPredicate,
    ) -> Result<Option<ComposedStatus>> {
        self.settle()?;
        if !self.has_object(prim)? {
            return Ok(None);
        }
        let needed = predicate.consulted_bits().union(PrimStatus::INHERITED);
        let status = self.prim_status_masked(prim, needed)?;
        Ok(predicate.matches(status).then(|| ComposedStatus {
            prim: usd::Prim::new(self, prim.clone()),
            status,
            instance_known: needed.contains(PrimStatus::INSTANCE),
            epoch: self.population_epoch(),
        }))
    }

    /// `prim`'s inherited bits below a parent whose are `parent`, from the
    /// prim's own opinions as C++ `Usd_PrimData::_ComposeAndCacheFlags`
    /// combines them: active and defined require the parent's, abstract is
    /// the parent's or the prim's own `class`, and loaded requires an active
    /// prim below a loaded parent whose own payload, if any, the load rules
    /// include. A prim nothing composes has no status.
    fn status_below(
        cache: &mut pcp::IndexCache,
        graph: &pcp::LayerView<'_>,
        parent: PrimStatus,
        prim: &sdf::Path,
    ) -> Result<PrimStatus, pcp::QueryError> {
        let Some(own) = cache.own_status(graph, prim)? else {
            return Ok(PrimStatus::empty());
        };
        let active = parent.contains(PrimStatus::ACTIVE) && own.active;
        let mut status = PrimStatus::empty();
        status.set(PrimStatus::ACTIVE, active);
        status.set(
            PrimStatus::LOADED,
            active && parent.contains(PrimStatus::LOADED) && own.payload_included,
        );
        status.set(
            PrimStatus::DEFINED,
            parent.contains(PrimStatus::DEFINED) && own.defining,
        );
        status.set(PrimStatus::ABSTRACT, parent.contains(PrimStatus::ABSTRACT) || own.class);
        Ok(status)
    }

    /// `status` with the bits `mask` asks for that neither `prim`'s ancestors
    /// nor its own composition decide.
    fn with_own_status(&self, prim: &sdf::Path, mut status: PrimStatus, mask: PrimStatus) -> Result<PrimStatus> {
        if mask.intersects(PrimStatus::MODEL | PrimStatus::IN_PROTOTYPE) {
            let prim = usd::Prim::new(self, prim.clone());
            if mask.contains(PrimStatus::MODEL) {
                status.set(PrimStatus::MODEL, prim.is_model()?);
            }
            if mask.contains(PrimStatus::IN_PROTOTYPE) {
                status.set(PrimStatus::IN_PROTOTYPE, prim.is_in_prototype()?);
            }
        }
        Ok(status)
    }

    /// Whether the composed prim at `path` satisfies `predicate`.
    pub fn prim_matches(&self, path: &sdf::Path, predicate: PrimPredicate) -> Result<bool> {
        Ok(predicate.matches(self.prim_status_masked(path, predicate.consulted_bits())?))
    }

    /// Traverses composed prims depth-first, visiting prims that match `predicate`.
    ///
    /// Pass [`PrimPredicate::DEFAULT`] for OpenUSD's usual traversal region
    /// (active, loaded, defined, non-abstract). Descendants are pruned when
    /// inherited status bits make it impossible for them to match, such as below
    /// unloaded, undefined, or abstract prims when the predicate excludes those
    /// regions. An inactive prim has no descendants on the stage. A predicate
    /// that admits it, [`PrimPredicate::ALL`] included, visits the prim and
    /// nothing below it (C++ `UsdPrimRange` under `UsdPrimAllPrimsPredicate`).
    pub fn traverse(&self, predicate: PrimPredicate, mut visitor: impl FnMut(&sdf::Path)) -> Result<()> {
        self.traverse_from(&sdf::Path::abs_root(), predicate, |path| {
            visitor(path);
            Ok(())
        })
    }

    /// [`traverse`](Self::traverse) over `root` and the prims beneath it,
    /// visiting `root` itself where it matches (C++ `UsdPrimRange(root,
    /// predicate)`). A `root` that is no prim on the stage matches nothing.
    /// The walk stops at the first error `visitor` returns.
    pub(in crate::usd) fn traverse_from(
        &self,
        root: &sdf::Path,
        predicate: PrimPredicate,
        mut visitor: impl FnMut(&sdf::Path) -> Result<()>,
    ) -> Result<()> {
        self.settle()?;
        if !root.is_abs_root() && (!root.is_prim() || root.has_variant_selection() || !self.has_object(root)?) {
            return Ok(());
        }
        let needed = predicate.consulted_bits();
        // The prims the walk is about to read compose together, a namespace
        // at a time, on the thread pool when it has threads to share them:
        // the stage's namespace first, and, as the walk enters each instance
        // the predicate descends into, its prototype's. The pool is asked
        // last, so a walk that cannot use it never starts it.
        let descent = predicate.descent();
        let parallel = tf::par::is_parallel();
        let proxies = parallel && predicate.traverse_instance_proxies;
        if parallel {
            self.with_cache(|graph, cache| {
                cache.prefetch(graph, root, descent);
                Ok(())
            })?;
        }
        // The walk's first read of an instance's child registers the
        // instance's prototype, minting it when it is new. The prototype is
        // asked for just before that read, so prototypes number in the order
        // a serial walk mints them. When the predicate reads inherited bits,
        // that read is the child's status read, which redirects the child
        // first thing. Otherwise it is the read of the child's children,
        // after the visitor has seen the child. A read that fails here is
        // left for the walk's own read to report.
        let status_redirects = descent.status;
        let prefetch_prototype = |instance: &sdf::Path| {
            self.with_cache(|graph, cache| {
                if let Ok(Some(prototype)) = cache.prototype_of(graph, instance) {
                    cache.prefetch(graph, &prototype, descent);
                }
                Ok(())
            })
        };
        // Each prim carries its parent's status and the population epoch it
        // was read under, and the first child of an instance whose prototype
        // is asked for there carries the instance. While the population is
        // unchanged the prim composes its inherited bits from that status
        // and its own opinions, as C++ `Usd_PrimData` does; after a change it
        // walks its ancestors afresh.
        let mut stack: Vec<(sdf::Path, _, Option<sdf::Path>)> = vec![(root.clone(), None, None)];

        while let Some((path, parent, first_of)) = stack.pop() {
            let epoch = self.population_epoch();
            let (status, descends) = if path.is_abs_root() {
                (PrimStatus::ROOT, true)
            } else {
                let status = match parent {
                    Some((parent_epoch, parent)) if parent_epoch == epoch => {
                        self.child_status_masked(&path, parent, needed)?
                    }
                    _ => self.prim_status_masked(&path, needed)?,
                };
                if predicate.matches(status) {
                    visitor(&path)?;
                }
                if let Some(instance) = first_of {
                    prefetch_prototype(&instance)?;
                }
                // Stop at instance prims unless instance proxies are requested;
                // the instance's subtree is the prototype's (spec 11.3.3).
                let descends = !predicate.prunes_descendants(status)
                    && (predicate.traverse_instance_proxies || !status.contains(PrimStatus::INSTANCE));
                (status, descends)
            };
            let (children, instance) = if descends {
                self.masked(&path, |g, cache| {
                    let children = cache.populated_children(g, &path)?;
                    let instance = proxies && !children.is_empty() && cache.is_instance(g, &path).unwrap_or(false);
                    Ok((children, instance))
                })?
            } else {
                (Vec::new(), false)
            };
            if instance && status_redirects {
                prefetch_prototype(&path)?;
            }
            // Push in reverse so first child is visited first.
            let pushed = stack.len();
            for name in children.iter().rev() {
                if let Ok(child) = path.append_child(name) {
                    stack.push((child, Some((epoch, status)), None));
                }
            }
            if instance
                && !status_redirects
                && stack.len() > pushed
                && let Some((_, _, first)) = stack.last_mut()
            {
                *first = Some(path);
            }
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::fs;
    use std::path::Path as FsPath;
    use std::rc::Rc;

    use crate::tf::par::tests::on_threads;
    use crate::usd::sink::StageSink;
    use crate::usd::stage::tests::{large_layer, layer_named, traversed};
    use crate::usd::stage::{InitialLoadSet, LoadPolicy};
    use crate::vt;

    use super::*;

    /// Writes a scene a default traversal prefetches into `dir` and returns
    /// its root: siblings with nested children, two instances of one asset,
    /// a reference read on demand beside a local child, a large text layer,
    /// and an inactive prim, a class and an `over`, which the walk prunes.
    fn prefetch_scene(dir: &FsPath) -> Result<String> {
        fs::write(
            dir.join("asset.usda"),
            "#usda 1.0\ndef \"Asset\" {\n    def \"Geo\" {\n        def \"Mesh\" {}\n    }\n}\n",
        )?;
        fs::write(
            dir.join("ref.usda"),
            "#usda 1.0\ndef \"Ref\" {\n    def \"Inner\" {}\n}\n",
        )?;
        large_layer(&dir.join("big.usda"), 9, &[])?;
        fs::write(
            dir.join("root.usda"),
            "#usda 1.0\n\
             def \"A\" {\n    double x = 1\n    def \"B\" {\n        def \"C\" {}\n    }\n}\n\
             def \"I1\" (instanceable = true\n    references = @asset.usda@</Asset>) {}\n\
             def \"I2\" (instanceable = true\n    references = @asset.usda@</Asset>) {}\n\
             def \"R\" (references = @ref.usda@</Ref>) {\n    def \"Local\" {}\n}\n\
             def \"Big\" (references = @big.usda@</Big>) {}\n\
             def \"Off\" (active = false) {\n    def \"Hidden\" {}\n}\n\
             class \"Klass\" {\n    def \"K\" {}\n}\n\
             over \"Over\" {\n    def \"O\" {}\n}\n",
        )?;
        Ok(dir.join("root.usda").to_string_lossy().into_owned())
    }

    /// Each prim a traversal of the stage at `root` under `predicate` visits
    /// on a pool of `threads` ([`on_threads`]), and the composition errors
    /// after it. One thread composes without the prefetch.
    fn composed_on(
        root: &str,
        threads: usize,
        predicate: PrimPredicate,
    ) -> Result<(Vec<Visited>, Vec<pcp::CompositionDiagnostic>)> {
        on_threads(threads, || {
            let stage = Stage::open(root)?;
            Ok((composed(&stage, predicate)?, stage.composition_errors()))
        })
    }

    /// A traversal that prefetches composes and reports what one that does
    /// not does, at any thread count, under the default predicate, one that
    /// visits every prim, and one that tests `active` alone, with and
    /// without instance proxies.
    #[test]
    fn prefetch_matches_serial() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = prefetch_scene(dir.path())?;
        let (serial, _) = composed_on(&root, 1, PrimPredicate::DEFAULT)?;
        let visited: Vec<&str> = serial.iter().map(|(path, _, _)| path.as_str()).collect();
        assert_eq!(
            visited,
            [
                "/A",
                "/A/B",
                "/A/B/C",
                "/I1",
                "/I2",
                "/R",
                "/R/Inner",
                "/R/Local",
                "/Big",
                "/Big/Child"
            ]
        );
        let (every, _) = composed_on(&root, 1, PrimPredicate::ALL)?;
        assert!(every.iter().any(|(path, _, _)| path == "/Klass/K"), "{every:?}");
        let active = PrimPredicate::new(PrimStatus::ACTIVE, PrimStatus::empty());
        for predicate in [
            PrimPredicate::DEFAULT,
            PrimPredicate::ALL,
            active,
            active.with_instance_proxies(true),
        ] {
            let serial = composed_on(&root, 1, predicate)?;
            for threads in [2, 8] {
                assert_eq!(
                    composed_on(&root, threads, predicate)?,
                    serial,
                    "{threads} threads, {predicate:?}"
                );
            }
        }
        Ok(())
    }

    /// A traversal that prefetches visits the prims a relocation alone names,
    /// one beneath another included.
    #[test]
    fn prefetch_relocation_named() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            "#usda 1.0\n(\n    relocates = { </A/X>: </B/K>, </A/Y>: </B/K/L> }\n)\ndef \"A\" {}\ndef \"B\" {}\n",
        )?;
        let root = root.to_string_lossy();
        let active = PrimPredicate::new(PrimStatus::ACTIVE, PrimStatus::empty());
        for predicate in [PrimPredicate::ALL, active] {
            for threads in [1, 2, 8] {
                let (visited, _) = composed_on(&root, threads, predicate)?;
                let visited: Vec<&str> = visited.iter().map(|(path, _, _)| path.as_str()).collect();
                assert_eq!(
                    visited,
                    ["/A", "/B", "/B/K", "/B/K/L"],
                    "{threads} threads, {predicate:?}"
                );
            }
        }
        Ok(())
    }

    /// A traversal that starts at an instance, or at one of its proxies,
    /// visits what a serial one visits, and caches no index at a proxy path,
    /// at any thread count.
    #[test]
    fn instance_root_prefetch() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = prefetch_scene(dir.path())?;
        let proxies = PrimPredicate::new(PrimStatus::ACTIVE, PrimStatus::empty()).with_instance_proxies(true);
        for (start, own) in [("/I1", 1), ("/I1/Geo", 0)] {
            let start = sdf::path(start)?;
            let walk = |threads| {
                on_threads(threads, || {
                    let stage = Stage::open(&root)?;
                    let mut visited = Vec::new();
                    stage.traverse_from(&start, proxies, |path| {
                        visited.push(path.clone());
                        Ok(())
                    })?;
                    let indexed = (visited.iter()).filter(|path| stage.cache().is_indexed(path)).count();
                    Ok((visited, indexed))
                })
            };
            let serial = walk(1)?;
            assert!(serial.0.len() > 1, "{start} has proxies beneath it: {serial:?}");
            assert_eq!(serial.1, own, "only an instance has an index of its own: {serial:?}");
            for threads in [2, 8] {
                assert_eq!(walk(threads)?, serial, "{start}, {threads} threads");
            }
        }
        Ok(())
    }

    /// A proxy traversal and a prototype discovery that prefetch compose
    /// what serial ones compose, and number prototypes as they do, depth
    /// first: the instance nested in the first prototype mints before the
    /// second top-level instance's prototype. A traversal of every prim
    /// does the same.
    #[test]
    fn prefetch_proxies_serial() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("leaf.usda"),
            "#usda 1.0\ndef \"Leaf\" {\n    def \"Tip\" {}\n}\n",
        )?;
        fs::write(
            dir.path().join("asset.usda"),
            "#usda 1.0\ndef \"Asset\" {\n    def \"Geo\" {\n        def \"Mesh\" {}\n    }\n\
             def \"Nested\" (instanceable = true\n        references = @leaf.usda@</Leaf>) {}\n\
             def \"Off\" (active = false) {\n        def \"Hidden\" {}\n    }\n}\n",
        )?;
        fs::write(
            dir.path().join("other.usda"),
            "#usda 1.0\ndef \"Other\" {\n    def \"Part\" {}\n    class \"Klass\" {\n        def \"K\" {}\n    }\n}\n",
        )?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\n\
             def \"I1\" (instanceable = true\n    references = @asset.usda@</Asset>) {}\n\
             def \"I2\" (instanceable = true\n    references = @other.usda@</Other>) {}\n\
             def \"I3\" (instanceable = true\n    references = @asset.usda@</Asset>) {}\n",
        )?;
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        // The prims a proxy traversal visits, with their child and property
        // names, then the prototypes it registered, and every prototype with
        // its child names and instances.
        let walked = |threads, discover_first: bool, predicate| {
            on_threads(threads, || {
                let stage = Stage::open(&root)?;
                if discover_first {
                    stage.prototypes()?;
                }
                let composed = composed(&stage, predicate)?;
                let registered = stage.cache().prototypes();
                let mut prototypes = Vec::new();
                for prototype in stage.prototypes()? {
                    let prim = stage.prim(prototype.as_str())?;
                    let names = prim.child_names()?;
                    let names: Vec<&str> = names.iter().map(tf::Token::as_str).collect();
                    prototypes.push((prototype.to_string(), names.join(","), prim.instances()?));
                }
                Ok((composed, registered, prototypes))
            })
        };
        for predicate in [PrimPredicate::DEFAULT_PROXIES, PrimPredicate::ALL] {
            for discover_first in [false, true] {
                let serial = walked(1, discover_first, predicate)?;
                for threads in [2, 8] {
                    assert_eq!(walked(threads, discover_first, predicate)?, serial, "{threads} threads");
                }
            }
        }
        let (visited, registered, prototypes) = walked(2, false, PrimPredicate::DEFAULT_PROXIES)?;
        assert!(
            visited.iter().any(|(path, _, _)| path == "/I1/Nested/Tip"),
            "{visited:?}"
        );
        assert_eq!(registered.len(), 3);
        let names: Vec<&str> = prototypes.iter().map(|(_, names, _)| names.as_str()).collect();
        assert_eq!(names, ["Geo,Nested,Off", "Tip", "Part,Klass"]);
        Ok(())
    }

    /// A visitor that asks for a later instance's prototype at an earlier
    /// instance or its child numbers prototypes as a serial walk does, both
    /// under a walk of every prim, which redirects the child after visiting
    /// it, and under ones that read statuses, which redirect it before.
    #[test]
    fn prefetch_prototype_numbering() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("a.usda"),
            "#usda 1.0\ndef \"A\" {\n    def \"Child\" {}\n}\n",
        )?;
        fs::write(
            dir.path().join("b.usda"),
            "#usda 1.0\ndef \"B\" {\n    def \"Part\" {}\n}\n",
        )?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\n\
             def \"I1\" (instanceable = true\n    references = @a.usda@</A>) {}\n\
             def \"I2\" (instanceable = true\n    references = @b.usda@</B>) {}\n",
        )?;
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let numbered = |threads, predicate, at: &str| {
            on_threads(threads, || {
                let stage = Stage::open(&root)?;
                let mut asked = None;
                stage.traverse(predicate, |path| {
                    if path.as_str() == at {
                        asked = stage.prim("/I2").ok().and_then(|prim| prim.prototype().ok().flatten());
                    }
                })?;
                Ok((asked, stage.prim("/I1")?.prototype()?))
            })
        };
        for (predicate, at) in [
            (PrimPredicate::ALL, "/I1/Child"),
            (PrimPredicate::DEFAULT_PROXIES, "/I1"),
            (PrimPredicate::DEFAULT_PROXIES, "/I1/Child"),
            (
                PrimPredicate::new(PrimStatus::empty(), PrimStatus::MODEL).with_instance_proxies(true),
                "/I1/Child",
            ),
        ] {
            let serial = numbered(1, predicate, at)?;
            assert!(serial.0.is_some());
            for threads in [2, 8] {
                assert_eq!(numbered(threads, predicate, at)?, serial, "{threads} threads at {at}");
            }
        }
        Ok(())
    }

    /// A traversal leaves the stage listing its root layer first and the
    /// layers it reached through references after it in identifier order,
    /// at any thread count: the last prim's target, opened last, lists first.
    #[test]
    fn prefetch_layer_order() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("deep.usda"),
            "#usda 1.0\ndef \"D\" (references = @deeper.usda@</E>) {}\n",
        )?;
        fs::write(dir.path().join("deeper.usda"), "#usda 1.0\ndef \"E\" {}\n")?;
        fs::write(dir.path().join("shallow.usda"), "#usda 1.0\ndef \"S\" {}\n")?;
        fs::write(dir.path().join("a.usda"), "#usda 1.0\ndef \"S\" {}\n")?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\n\
             def \"A\" {\n    def \"X\" (references = @deep.usda@</D>) {}\n}\n\
             def \"B\" (references = @shallow.usda@</S>) {}\n\
             def \"C\" (references = @a.usda@</S>) {}\n",
        )?;
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        for threads in [1, 2, 8] {
            let names = on_threads(threads, || {
                let stage = Stage::open(&root)?;
                traversed(&stage, PrimPredicate::DEFAULT)?;
                Ok(stage.layer_identifiers())
            })?;
            let names: Vec<_> = names
                .iter()
                .map(|identifier| FsPath::new(identifier).file_name().and_then(|name| name.to_str()))
                .collect();
            assert_eq!(
                names,
                [
                    Some("root.usda"),
                    Some("a.usda"),
                    Some("deep.usda"),
                    Some("deeper.usda"),
                    Some("shallow.usda")
                ],
                "{threads} threads"
            );
        }
        Ok(())
    }

    /// The layer diagnostics of the layers a traversal opened, an invalid
    /// relocate in each of two referenced layers and a missing sublayer of
    /// each, and the missing sublayer a layer referenced under two variable
    /// contexts names in each, report in one order at any thread count,
    /// though a serial walk opens the deeper prims' targets first and a
    /// parallel one opens them last.
    #[test]
    fn prefetch_layer_diagnostic_order() -> Result<()> {
        let dir = tempfile::tempdir()?;
        for (name, prim) in [("deep", "D"), ("shallow", "S")] {
            fs::write(
                dir.path().join(format!("{name}.usda")),
                format!(
                    "#usda 1.0\n(\n    relocates = {{ </{prim}>: </{prim}2> }}\n    \
                     subLayers = [@missing_{name}.usda@]\n)\ndef \"{prim}\" {{}}\n"
                ),
            )?;
        }
        for name in ["one", "two"] {
            fs::write(
                dir.path().join(format!("{name}.usda")),
                format!(
                    "#usda 1.0\n(\n    expressionVariables = {{ string V = \"{name}\" }}\n)\n\
                     def \"W\" (references = @lib.usda@</L>) {{}}\n"
                ),
            )?;
        }
        fs::write(
            dir.path().join("lib.usda"),
            "#usda 1.0\n(\n    subLayers = [@`\"missing_${V}.usda\"`@]\n)\ndef \"L\" {}\n",
        )?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\n\
             def \"A\" {\n    def \"X\" (references = @deep.usda@</D>) {}\n    \
             def \"Y\" (references = @one.usda@</W>) {}\n}\n\
             def \"B\" (references = @shallow.usda@</S>) {}\n\
             def \"C\" (references = @two.usda@</W>) {}\n",
        )?;
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let errors = |threads| {
            on_threads(threads, || {
                let stage = Stage::open(&root)?;
                traversed(&stage, PrimPredicate::DEFAULT)?;
                Ok(stage.composition_errors())
            })
        };
        let serial = errors(1)?;
        assert_eq!(serial.len(), 6, "{serial:?}");
        for threads in [2, 8] {
            assert_eq!(errors(threads)?, serial, "{threads} threads");
        }
        Ok(())
    }

    /// A reload reloads the layers a traversal opened in one order at any
    /// thread count, though a serial walk opens the deeper prim's target
    /// first and a parallel one opens it last.
    #[test]
    fn reload_layer_order() -> Result<()> {
        /// Records the name of each reloaded layer it observes.
        struct Reloaded(&'static str, Rc<RefCell<Vec<&'static str>>>);

        impl sdf::LayerSink for Reloaded {
            fn after_commit(&self, _: &sdf::CommittedLayerChange<'_>) {
                self.1.borrow_mut().push(self.0);
            }
        }

        let dir = tempfile::tempdir()?;
        let write = |version: i32| -> Result<()> {
            for (name, prim) in [("deep", "D"), ("shallow", "S")] {
                fs::write(
                    dir.path().join(format!("{name}.usda")),
                    format!("#usda 1.0\ndef \"{prim}\" {{\n    int v = {version}\n}}\n"),
                )?;
            }
            Ok(())
        };
        write(1)?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\n\
             def \"A\" {\n    def \"X\" (references = @deep.usda@</D>) {}\n}\n\
             def \"B\" (references = @shallow.usda@</S>) {}\n",
        )?;
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let reloaded = |threads| {
            on_threads(threads, || {
                write(1)?;
                let stage = Stage::open(&root)?;
                traversed(&stage, PrimPredicate::DEFAULT)?;
                let heard = Rc::new(RefCell::new(Vec::new()));
                for name in ["deep", "shallow"] {
                    let identifier = layer_named(&stage, &format!("{name}.usda"));
                    let layer = stage.layer(&identifier)?.expect("the layer is open");
                    layer.add_sink(Reloaded(name, Rc::clone(&heard)))?;
                }
                write(2)?;
                stage.reload()?;
                Ok(heard.take())
            })
        };
        let serial = reloaded(1)?;
        assert_eq!(serial, ["deep", "shallow"]);
        for threads in [2, 8] {
            assert_eq!(reloaded(threads)?, serial, "{threads} threads");
        }
        Ok(())
    }

    /// A traversal that fails at a prim visits the prims a serial one
    /// visits and returns the same error, whatever the read-ahead composed
    /// past it. /A fails before the visitor sees it; the read-ahead can
    /// compose /B, and its property-type conflict, first.
    #[test]
    fn prefetch_error_stops() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("b.usda"), "#usda 1.0\ndef \"B\" {\n    int x\n}\n")?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\n\
             def \"A\" {}\n\
             def \"B\" (references = @b.usda@</B>) {\n    rel x\n}\n",
        )?;
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let failed = |threads| {
            on_threads(threads, || {
                let stage = Stage::open(&root)?;
                stage.root_layer().edit(|e| {
                    let active = vt::Value::String("yes".into());
                    e.data_mut().set_field(&sdf::path("/A")?, "active", active);
                    Ok(())
                })?;
                let mut visited = Vec::new();
                let error = stage
                    .traverse(PrimPredicate::DEFAULT, |path| visited.push(path.to_string()))
                    .expect_err("/A's active is a string");
                Ok((visited, error.to_string()))
            })
        };
        let serial = failed(1)?;
        assert_eq!(serial, (Vec::new(), "cannot cast String to Bool".to_string()));
        assert_eq!(failed(2)?, serial, "2 threads");
        Ok(())
    }

    /// The stage at `root`, loading no payload, with each prim of
    /// `payloads` authoring a `payload` whose asset path is the expression
    /// beside it.
    fn malformed_payloads(root: &FsPath, payloads: &[(&str, &str)]) -> Result<Stage> {
        let stage = Stage::builder()
            .load(InitialLoadSet::LoadNone)
            .open(root.to_string_lossy())?;
        stage
            .root_layer()
            .edit(|e| {
                for (path, expression) in payloads {
                    e.data_mut().set_field(
                        &sdf::Path::new(path)?,
                        sdf::FieldKey::Payload.as_str(),
                        vt::Value::AssetPath(sdf::AssetPath::new(*expression)),
                    );
                }
                Ok(())
            })
            .expect("the layer is free");
        Ok(stage)
    }

    /// A walk of every prim on a stage that loads no payload, a traversal's
    /// or the prototype discovery's, reports what a serial one does: it reads
    /// no prim's `payload`, so a malformed asset expression under it reports
    /// nothing.
    #[test]
    fn prefetch_population_diagnostics() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("root.usda");
        fs::write(&root, "#usda 1.0\ndef \"P\" {\n    def \"C\" {}\n}\n")?;
        let failures = |threads, discover: bool| {
            on_threads(threads, || {
                let stage = malformed_payloads(&root, &[("/P", "`if(`")])?;
                if discover {
                    assert!(stage.prototypes()?.is_empty());
                } else {
                    assert_eq!(traversed(&stage, PrimPredicate::ALL)?, ["/P", "/P/C"]);
                }
                Ok(stage.composition_errors())
            })
        };
        for discover in [false, true] {
            let serial = failures(1, discover)?;
            for threads in [2, 8] {
                assert_eq!(failures(threads, discover)?, serial, "{threads} threads");
            }
        }
        Ok(())
    }

    /// The failures of asset expressions under `payload` at two depths
    /// report in one order at any thread count, under the default predicate
    /// and under one that tests `active` alone, both of which read each
    /// prim's `payload`.
    #[test]
    fn prefetch_diagnostic_order() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("root.usda");
        fs::write(&root, "#usda 1.0\ndef \"A\" {\n    def \"X\" {}\n}\ndef \"B\" {}\n")?;
        let failures = |threads, predicate| {
            on_threads(threads, || {
                let stage = malformed_payloads(&root, &[("/A/X", "`if(`"), ("/B", "`if(x`")])?;
                traversed(&stage, predicate)?;
                Ok(stage.composition_errors())
            })
        };
        for predicate in [
            PrimPredicate::DEFAULT,
            PrimPredicate::new(PrimStatus::ACTIVE, PrimStatus::empty()),
        ] {
            let serial = failures(1, predicate)?;
            assert_eq!(serial.len(), 2, "{serial:?}");
            for threads in [2, 8] {
                assert_eq!(
                    failures(threads, predicate)?,
                    serial,
                    "{threads} threads, {predicate:?}"
                );
            }
        }
        Ok(())
    }

    /// The errors of many prims, each with a property both an attribute and
    /// a relationship, report in one order at any thread count.
    #[test]
    fn prefetch_error_order() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut text = String::from("#usda 1.0\nclass \"K\" {\n    rel x\n}\n");
        for i in 0..64 {
            text.push_str(&format!(
                "def \"P{i}\" (inherits = </K>) {{\n    double x = 1\n    def \"C\" (inherits = </K>) {{\n        double x = 1\n    }}\n}}\n"
            ));
        }
        fs::write(dir.path().join("root.usda"), text)?;
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let errors = |threads| {
            on_threads(threads, || {
                let stage = Stage::open(&root)?;
                traversed(&stage, PrimPredicate::DEFAULT)?;
                Ok(stage.composition_errors())
            })
        };
        let serial = errors(1)?;
        assert_eq!(serial.len(), 128);
        for threads in [2, 8] {
            assert_eq!(errors(threads)?, serial, "{threads} threads");
        }
        Ok(())
    }

    /// Settling what a mute or an edit dropped composes, values, reports and
    /// diagnoses what it does on one thread, at any thread count, with
    /// complete prototypes asked for or not. Below `/A`, whose toggle drops
    /// its subtree, a child that names a missing layer drops again for its
    /// failure, beside siblings composed ahead of it.
    #[test]
    fn settle_matches_serial() -> Result<()> {
        /// Records each commit, muting and composed-objects notice, asking
        /// for complete prototypes when it holds `true`.
        struct Notices(bool, Rc<RefCell<Vec<String>>>);

        impl StageSink for Notices {
            fn interests(&self) -> usd::Interests {
                match self.0 {
                    true => usd::Interests::all(),
                    false => usd::Interests::default(),
                }
            }

            fn after_commit(&self, _: &Stage, _: &usd::CommittedChange<'_>) {
                self.1.borrow_mut().push("commit".to_owned());
            }

            fn layer_muting_changed(&self, _: &Stage, layer: &str, muted: bool) {
                self.1.borrow_mut().push(format!("{layer} {muted}"));
            }

            fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
                // Transaction ids differ from one run to the next.
                let cause = match change.cause {
                    usd::Cause::Commit(_) => "commit".to_owned(),
                    usd::Cause::Settlement(_) => "settlement".to_owned(),
                    cause => format!("{cause:?}"),
                };
                let resynced = change.resynced;
                self.1.borrow_mut().push(format!("{cause} {resynced:?}"));
            }
        }

        let dir = tempfile::tempdir()?;
        let root = prefetch_scene(dir.path())?;
        fs::write(
            dir.path().join("session.usda"),
            "#usda 1.0\nover \"A\" {\n    def \"Missing\" (references = @missing.usda@</X>) {}\n    \
             def \"Z1\" {\n        def \"Z2\" {}\n    }\n}\n",
        )?;
        let session = dir.path().join("session.usda").to_string_lossy().into_owned();
        let settled = |threads, complete| {
            on_threads(threads, || {
                let stage = Stage::builder().session_layer(session.as_str()).open(&root)?;
                let heard = Rc::new(RefCell::new(Vec::new()));
                let _sink = stage.add_sink(Notices(complete, Rc::clone(&heard)))?;
                let state = |stage: &Stage| -> Result<String> {
                    let x = stage.attribute("/A.x")?.get_at::<f64>(usd::TimeCode::new(0.0))?;
                    Ok(format!("{:?} {x:?}", composed(stage, PrimPredicate::DEFAULT)?))
                };
                let mut seen = vec![state(&stage)?];
                for layer in ["asset.usda", "ref.usda", "big.usda"] {
                    let layer = layer_named(&stage, layer);
                    stage.mute_layer(layer.as_str());
                    seen.push(state(&stage)?);
                    stage.unmute_layer(&layer);
                    seen.push(state(&stage)?);
                }
                stage.override_prim("/A")?.set_active(false)?;
                seen.push(state(&stage)?);
                stage.override_prim("/A")?.set_active(true)?;
                seen.push(state(&stage)?);
                stage.prim("/A")?.inherits().add(sdf::path("/Klass")?)?;
                seen.push(state(&stage)?);
                seen.push(format!("{:?}", stage.composition_errors()));
                seen.extend(heard.take());
                Ok(seen)
            })
        };
        for complete in [false, true] {
            let serial = settled(1, complete)?;
            for threads in [2, 8] {
                assert_eq!(
                    settled(threads, complete)?,
                    serial,
                    "{threads} threads, complete {complete}"
                );
            }
        }
        Ok(())
    }

    /// Unmuting a sublayer whose reference on `/W` names a layer only it
    /// brings in composes `/W` once in the pass that waits on that layer,
    /// however many of the prims below it settle there, and each prim once
    /// after the load, at any thread count.
    #[test]
    fn unmute_waiting_fanout() -> Result<()> {
        const CHILDREN: usize = 16;
        let dir = tempfile::tempdir()?;
        let children: String = (0..CHILDREN)
            .map(|i| format!("    def \"C{i}\" {{\n        def \"G\" {{}}\n    }}\n"))
            .collect();
        fs::write(
            dir.path().join("base.usda"),
            format!("#usda 1.0\ndef \"W\" {{\n{children}}}\n"),
        )?;
        fs::write(
            dir.path().join("sub.usda"),
            "#usda 1.0\nover \"W\" (prepend references = @asset.usda@</A>) {}\n",
        )?;
        fs::write(
            dir.path().join("asset.usda"),
            "#usda 1.0\ndef \"A\" {\n    double x = 1\n}\n",
        )?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\n(\n    subLayers = [@sub.usda@, @base.usda@]\n)\n",
        )?;
        let root = dir.path().join("root.usda").to_string_lossy().into_owned();
        let unmuted = |threads| {
            on_threads(threads, || {
                let stage = Stage::open(&root)?;
                let before = composed(&stage, PrimPredicate::DEFAULT)?;
                let sub = layer_named(&stage, "sub.usda");
                stage.mute_layer(sub.as_str());
                let muted = stage.tally();
                stage.unmute_layer(&sub);
                assert_eq!(composed(&stage, PrimPredicate::DEFAULT)?, before);
                Ok(stage.tally().builds - muted.builds)
            })
        };
        // The pseudo-root and `/W` while the layer loads, then `/W` and the
        // prims below it.
        let prims = 1 + 2 * CHILDREN as u64;
        for threads in [1, 2, 8] {
            assert_eq!(unmuted(threads)?, 2 + prims, "{threads} threads");
        }
        Ok(())
    }

    /// A traversal after a read that composed part of the stage visits what
    /// a traversal of a fresh stage visits.
    #[test]
    fn prefetch_partially_warm() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            let root = prefetch_scene(dir.path())?;
            let cold = traversed(&Stage::open(&root)?, PrimPredicate::DEFAULT)?;
            let warm = Stage::open(&root)?;
            assert_eq!(warm.prim("/A/B")?.child_names()?, ["C"]);
            assert_eq!(traversed(&warm, PrimPredicate::DEFAULT)?, cold);
            Ok(())
        })
    }

    /// A prim whose reference names a missing layer, which its build asks the
    /// loader to look for again without waiting on it, keeps its local child.
    #[test]
    fn prefetch_recheck_parent() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            fs::write(
                dir.path().join("root.usda"),
                "#usda 1.0\ndef \"P\" (references = @missing.usda@</X>) {\n    def \"C\" {}\n}\n",
            )?;
            let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
            assert_eq!(traversed(&stage, PrimPredicate::DEFAULT)?, ["/P", "/P/C"]);
            Ok(())
        })
    }

    /// An instance the default traversal stops at still has its children for
    /// a traversal of the instance proxies.
    #[test]
    fn pruned_instance_proxies() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            let stage = Stage::open(prefetch_scene(dir.path())?)?;
            assert!(
                !traversed(&stage, PrimPredicate::DEFAULT)?
                    .iter()
                    .any(|path| path.starts_with("/I1/"))
            );
            let proxies = traversed(&stage, PrimPredicate::DEFAULT_PROXIES)?;
            assert!(proxies.iter().any(|path| path == "/I1/Geo/Mesh"), "{proxies:?}");
            Ok(())
        })
    }

    /// Writes two instances of one asset into `dir`, whose `Geo` child
    /// carries a payload holding `Mesh` beside a plain `Rig` child, and
    /// returns the root's path.
    fn proxy_scene(dir: &FsPath) -> Result<String> {
        fs::write(
            dir.join("geo.usda"),
            "#usda 1.0\ndef \"Geo\" {\n    def \"Mesh\" {}\n}\n",
        )?;
        fs::write(
            dir.join("asset.usda"),
            "#usda 1.0\ndef \"Asset\" {\n    def \"Geo\" (payload = @geo.usda@</Geo>) {}\n    def \"Rig\" {}\n}\n",
        )?;
        fs::write(
            dir.join("root.usda"),
            "#usda 1.0\n\
             def \"I1\" (instanceable = true\n    references = @asset.usda@</Asset>) {}\n\
             def \"I2\" (instanceable = true\n    references = @asset.usda@</Asset>) {}\n",
        )?;
        Ok(dir.join("root.usda").to_string_lossy().into_owned())
    }

    /// Edits to a prototype prim's `active`, children and child order after
    /// a proxy traversal are seen by the next one, through every proxy.
    #[test]
    fn proxy_edits_seen() -> Result<()> {
        for threads in [1, 2] {
            on_threads(threads, || {
                let dir = tempfile::tempdir()?;
                let stage = Stage::open(proxy_scene(dir.path())?)?;
                let walk = || traversed(&stage, PrimPredicate::DEFAULT_PROXIES);
                assert_eq!(
                    walk()?,
                    [
                        "/I1",
                        "/I1/Geo",
                        "/I1/Geo/Mesh",
                        "/I1/Rig",
                        "/I2",
                        "/I2/Geo",
                        "/I2/Geo/Mesh",
                        "/I2/Rig"
                    ]
                );
                let asset = stage.layer(&layer_named(&stage, "asset.usda"))?.expect("loaded");
                let edit = |path: &str, field: sdf::FieldKey, value: vt::Value| {
                    asset
                        .edit(|e| {
                            e.data_mut().set_field(&sdf::Path::new(path)?, field.as_str(), value);
                            Ok(())
                        })
                        .expect("the layer is free");
                };
                edit("/Asset/Geo", sdf::FieldKey::Active, vt::Value::Bool(false));
                assert_eq!(walk()?, ["/I1", "/I1/Rig", "/I2", "/I2/Rig"]);
                edit("/Asset/Geo", sdf::FieldKey::Active, vt::Value::Bool(true));
                assert_eq!(walk()?.len(), 8);
                edit(
                    "/Asset",
                    sdf::FieldKey::PrimOrder,
                    vt::Value::TokenVec(vec!["Rig".into(), "Geo".into()].into()),
                );
                assert_eq!(
                    walk()?,
                    [
                        "/I1",
                        "/I1/Rig",
                        "/I1/Geo",
                        "/I1/Geo/Mesh",
                        "/I2",
                        "/I2/Rig",
                        "/I2/Geo",
                        "/I2/Geo/Mesh"
                    ]
                );
                asset
                    .edit(|e| {
                        sdf::PrimSpec::new(e.data_mut(), "/Asset/Rig/Bone", sdf::Specifier::Def, "")?;
                        Ok(())
                    })
                    .expect("the layer is free");
                let proxies = walk()?;
                assert!(proxies.iter().any(|path| path == "/I1/Rig/Bone"), "{proxies:?}");
                assert!(proxies.iter().any(|path| path == "/I2/Rig/Bone"), "{proxies:?}");
                assert_eq!(stage.prim("/I2/Rig")?.child_names()?, ["Bone"]);
                Ok(())
            })?;
        }
        Ok(())
    }

    /// Unloading one instance after a proxy traversal unloads only its
    /// proxies, and loading it again brings them back.
    #[test]
    fn proxy_load_rules() -> Result<()> {
        for threads in [1, 2] {
            on_threads(threads, || {
                let dir = tempfile::tempdir()?;
                let stage = Stage::open(proxy_scene(dir.path())?)?;
                let walk = || traversed(&stage, PrimPredicate::DEFAULT_PROXIES);
                let loaded = [
                    "/I1",
                    "/I1/Geo",
                    "/I1/Geo/Mesh",
                    "/I1/Rig",
                    "/I2",
                    "/I2/Geo",
                    "/I2/Geo/Mesh",
                    "/I2/Rig",
                ];
                assert_eq!(walk()?, loaded);
                stage.unload("/I1")?;
                assert_eq!(walk()?, ["/I1", "/I1/Rig", "/I2", "/I2/Geo", "/I2/Geo/Mesh", "/I2/Rig"]);
                assert!(!stage.prim("/I1/Geo")?.is_loaded()?);
                assert!(stage.prim("/I2/Geo")?.is_loaded()?);
                stage.load("/I1", LoadPolicy::WithDescendants)?;
                assert_eq!(walk()?, loaded);
                Ok(())
            })?;
        }
        Ok(())
    }

    /// A `primChildren` edit after a traversal that drops a name, or lists
    /// it again, while the child's spec stays, changes the children the
    /// next traversal visits.
    #[test]
    fn prim_children_membership() -> Result<()> {
        for threads in [1, 2] {
            on_threads(threads, || {
                let dir = tempfile::tempdir()?;
                fs::write(
                    dir.path().join("root.usda"),
                    "#usda 1.0\ndef \"A\" {\n    def \"B\" {}\n    def \"C\" {}\n}\n",
                )?;
                let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
                let walk = || traversed(&stage, PrimPredicate::DEFAULT);
                assert_eq!(walk()?, ["/A", "/A/B", "/A/C"]);
                let root = stage.layer(&layer_named(&stage, "root.usda"))?.expect("loaded");
                let list = |names: &[&str]| {
                    root.edit(|e| {
                        let names = names.iter().map(|&name| name.into()).collect();
                        e.data_mut().set_field(
                            &sdf::Path::new("/A")?,
                            sdf::ChildrenKey::PrimChildren.as_str(),
                            vt::Value::TokenVec(names),
                        );
                        Ok(())
                    })
                    .expect("the layer is free");
                };
                list(&["C"]);
                assert_eq!(walk()?, ["/A", "/A/C"]);
                assert_eq!(stage.prim("/A")?.child_names()?, ["C"]);
                list(&["C", "B"]);
                assert_eq!(walk()?, ["/A", "/A/C", "/A/B"]);
                Ok(())
            })?;
        }
        Ok(())
    }

    /// An `over` added after a traversal below a prim, in the prim's own
    /// layer, in a layer it references, and in a prototype its instances
    /// share, is a child the next traversal visits.
    #[test]
    fn inert_child_seen() -> Result<()> {
        for threads in [1, 2] {
            on_threads(threads, || {
                let dir = tempfile::tempdir()?;
                let root = proxy_scene(dir.path())?;
                fs::write(
                    dir.path().join("lib.usda"),
                    "#usda 1.0\ndef \"L\" {\n    def \"K\" {}\n}\n",
                )?;
                let mut text = fs::read_to_string(&root)?;
                text.push_str("def \"R\" (references = @lib.usda@</L>) {}\n");
                fs::write(&root, text)?;
                let stage = Stage::open(&root)?;
                let walk = || traversed(&stage, PrimPredicate::ALL);
                let before = walk()?;
                assert!(before.iter().any(|path| path == "/R/K"), "{before:?}");
                let over = |layer: &str, path: &str| {
                    let layer = stage.layer(&layer_named(&stage, layer)).unwrap().expect("loaded");
                    layer
                        .edit(|e| {
                            sdf::PrimSpec::new(e.data_mut(), path, sdf::Specifier::Over, "")?;
                            Ok(())
                        })
                        .expect("the layer is free");
                };
                over("root.usda", "/R/Local");
                over("lib.usda", "/L/Lib");
                over("asset.usda", "/Asset/Rig/Shared");
                let after = walk()?;
                for path in ["/R/Local", "/R/Lib", "/I1/Rig/Shared", "/I2/Rig/Shared"] {
                    assert!(after.iter().any(|visited| visited == path), "{path}: {after:?}");
                }
                assert_eq!(stage.prim("/I2/Rig")?.child_names()?, ["Shared"]);
                Ok(())
            })?;
        }
        Ok(())
    }

    /// `instanceable` authored after a traversal on a prim with a reference
    /// and a child of its own makes it an instance: its children come from
    /// the reference alone.
    #[test]
    fn instanceable_after_warm() -> Result<()> {
        for threads in [1, 2] {
            on_threads(threads, || {
                let dir = tempfile::tempdir()?;
                fs::write(
                    dir.path().join("lib.usda"),
                    "#usda 1.0
def \"L\" {
    def \"K\" {}
}
",
                )?;
                fs::write(
                    dir.path().join("root.usda"),
                    "#usda 1.0
def \"P\" (references = @lib.usda@</L>) {
    def \"Own\" {}
}
",
                )?;
                let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
                assert_eq!(stage.prim("/P")?.child_names()?, ["K", "Own"]);
                let root = stage.layer(&layer_named(&stage, "root.usda"))?.expect("loaded");
                root.edit(|e| {
                    e.data_mut().set_field(
                        &sdf::Path::new("/P")?,
                        sdf::FieldKey::Instanceable.as_str(),
                        vt::Value::Bool(true),
                    );
                    Ok(())
                })
                .expect("the layer is free");
                assert_eq!(stage.prim("/P")?.child_names()?, ["K"]);
                Ok(())
            })?;
        }
        Ok(())
    }

    /// A `primOrder` edit after a traversal reorders the children the next
    /// traversal visits.
    #[test]
    fn prim_order_after_warm() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            fs::write(
                dir.path().join("root.usda"),
                "#usda 1.0\ndef \"Parent\" {\n    def \"X\" {}\n    def \"Y\" {}\n}\n",
            )?;
            let stage = Stage::open(dir.path().join("root.usda").to_string_lossy())?;
            assert_eq!(
                traversed(&stage, PrimPredicate::DEFAULT)?,
                ["/Parent", "/Parent/X", "/Parent/Y"]
            );
            stage
                .root_layer()
                .edit(|e| {
                    e.data_mut().set_field(
                        &sdf::Path::new("/Parent")?,
                        sdf::FieldKey::PrimOrder.as_str(),
                        vt::Value::TokenVec(vec!["Y".into(), "X".into()].into()),
                    );
                    Ok(())
                })
                .expect("the layer is free");
            assert_eq!(
                traversed(&stage, PrimPredicate::DEFAULT)?,
                ["/Parent", "/Parent/Y", "/Parent/X"]
            );
            Ok(())
        })
    }

    /// An expression in an `asset` value authored under `payload` reports its
    /// failure to evaluate at any thread count.
    #[test]
    fn asset_payload_diagnostic() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("root.usda");
        fs::write(&root, "#usda 1.0\ndef \"P\" {\n    def \"C\" {}\n}\n")?;
        let failures = |threads| {
            on_threads(threads, || {
                let stage = Stage::builder()
                    .load(InitialLoadSet::LoadNone)
                    .open(root.to_string_lossy())?;
                stage
                    .root_layer()
                    .edit(|e| {
                        e.data_mut().set_field(
                            &sdf::Path::new("/P")?,
                            sdf::FieldKey::Payload.as_str(),
                            vt::Value::AssetPath(sdf::AssetPath::new("`if(`")),
                        );
                        Ok(())
                    })
                    .expect("the layer is free");
                assert_eq!(traversed(&stage, PrimPredicate::DEFAULT)?, ["/P", "/P/C"]);
                Ok(stage
                    .composition_errors()
                    .into_iter()
                    .filter(|error| matches!(error, pcp::CompositionDiagnostic::InvalidExpression { .. }))
                    .count())
            })
        };
        let serial = failures(1)?;
        assert!(serial > 0);
        assert_eq!(failures(2)?, serial);
        Ok(())
    }

    /// One prim a traversal visited, with its child and property names.
    type Visited = (String, Vec<tf::Token>, Vec<tf::Token>);

    /// Each prim a traversal of `stage` under `predicate` visits.
    fn composed(stage: &Stage, predicate: PrimPredicate) -> Result<Vec<Visited>> {
        let mut composed = Vec::new();
        for path in traversed(stage, predicate)? {
            let prim = stage.prim(path.as_str())?;
            composed.push((path, prim.child_names()?, prim.property_names()?));
        }
        Ok(composed)
    }
}
