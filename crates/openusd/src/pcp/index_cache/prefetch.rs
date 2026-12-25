//! Prefetching: composing, on the thread pool, the prims a traversal is
//! about to visit, with what the traversal reads of them.

use std::collections::HashMap;
use std::mem;

use crate::ar;
use crate::sdf::{self, Path};
use crate::tf::Token;
use crate::tf::par::*;

use crate::pcp::QueryError;
use crate::pcp::instancing::Answer;
use crate::pcp::layer_graph::{LayerRead, LayerView};
use crate::pcp::prim_index::{CompositionContext, Demand, Seeds};

use super::IndexCache;
use super::build::{Builds, Built};
use super::prim::{OwnStatus, compose_child_names, read_active};

impl IndexCache {
    /// Composes the prims below `root` that a walk pruning by `descent`
    /// reads, a level at a time, the uncached prims of a level together:
    /// sibling prims compose independently once their parent is cached, so
    /// with the `rayon` feature a level's builds run on the thread pool. Each
    /// prim is then admitted here in the level's order, composed child order
    /// below each parent, as [`ensure_index`](Self::ensure_index) admits it.
    /// Each build runs in a resolver cache scope sharing the one open on the
    /// calling thread, or a cache of the prefetch's own when none is (C++
    /// `PcpCache::ComputePrimIndexesInParallel`).
    ///
    /// It descends below a prim that `descent` descends below
    /// ([`OwnStatus::descends`]) and that is not an instance. For a `root`
    /// that is an instance it composes nothing, and for an instance proxy the
    /// prim the proxy stands in for in its prototype. A prim
    /// whose build or status read demands a layer is left with its subtree.
    /// While nothing has changed what the stage composes, the next call for
    /// `root` and `descent` resumes from what was left, and returns at once
    /// when nothing was. A prim whose build, admission or status read fails
    /// is left, with its subtree, for the read that asks for it to report.
    pub(crate) fn prefetch(&mut self, graph: &LayerView<'_>, root: &Path, descent: Descent) {
        // An instance's children compose in its prototype's namespace, which
        // a prefetch of the prototype covers, and a proxy's are the children
        // of the prim it stands in for there.
        if !root.is_abs_root() {
            match self.prim_in_prototype(graph, root) {
                Ok(Some(in_prototype)) => return self.prefetch(graph, &in_prototype, descent),
                Ok(None) if !self.is_instance(graph, root).unwrap_or(true) => {}
                _ => return,
            }
        }
        let key = (root.clone(), descent);
        let stamp = self.prefetch_stamp();
        let mut level = match self.prefetching.at(stamp).get_mut(&key) {
            Some(left) if left.is_empty() => return,
            Some(left) => mem::take(left),
            None => self.child_paths(graph, root).unwrap_or_default(),
        };
        let cache = ar::CacheScope::current().unwrap_or_default();
        let mut waiting = Vec::new();
        while !level.is_empty() {
            let jobs: Vec<(&Path, CompositionContext, bool)> = level
                .iter()
                .filter(|path| self.unbuilt(path))
                .filter_map(|path| Some((path, self.parent_context(path)?, self.is_loaded(path))))
                .collect();
            let builds = Builds {
                layers: graph.shared(),
                fallbacks: &self.variant_fallbacks,
                scope: &cache,
            };
            let entries = self.store.entries();
            let ruled = !self.load_rules().is_empty();
            // TODO(perf): each job opens a scope on the shared cache; one per
            // worker for the whole level would do.
            let compose = |(path, context, load_payloads): &(&Path, CompositionContext, bool)| {
                let built = builds.compose(path, context, Seeds::of(entries, path), *load_payloads)?;
                let expansion = Expansion::read(&built, builds.layers, ruled, *load_payloads, descent);
                Ok((built, expansion))
            };
            let built: Vec<Result<_, QueryError>> = jobs.maybe_par_iter().map(compose).collect();
            self.tally.builds += jobs.len() as u64;
            // Admission runs here, in the level's order, on the calling
            // thread. Each build carries what it read off its prim, so
            // admitting it files its demands and caches its entry. What the
            // level caches is registered as one batch.
            self.store.reserve(jobs.len());
            self.store.defer_filing();
            // The children of each prim admitted with its expansion read.
            let mut expanded: HashMap<&Path, Vec<Token>, sdf::PathHasher> = HashMap::default();
            for ((path, context, _), built) in jobs.into_iter().zip(built) {
                let Ok((built, expansion)) = built else {
                    continue;
                };
                let pending_before = self.pending_loads.len();
                if self.admit(path, &context, pending_before, built).is_err() {
                    continue;
                }
                // Admitted and cached, the prim waits on no layer, and no
                // prefetched prim lies below an instance, where a prototype
                // would redirect it: its read is the cache's answer.
                if !self.is_indexed(path) {
                    waiting.push(path.clone());
                } else if let Some(expansion) = expansion {
                    let record = self.record_mut(path);
                    match expansion.status {
                        ExpansionStatus::Own(own) => record.own = Answer::Known(own),
                        ExpansionStatus::Populated(populated) => record.populated = Answer::Known(populated),
                    }
                    let children = match expansion.children {
                        Some(children) => {
                            self.store.set_child_names(path, children.as_slice().into());
                            children
                        }
                        None => Vec::new(),
                    };
                    expanded.insert(path, children);
                }
            }
            self.store.resume_filing();
            let mut next = Vec::new();
            for path in &level {
                if !self.is_indexed(path) {
                    continue;
                }
                // A prim built here was read where it was built; one cached
                // before, or whose read failed, is read here.
                if let Some(children) = expanded.remove(path) {
                    next.extend(child_paths_of(path, &self.filter_child_names(path, children)));
                    continue;
                }
                // A status read that demands a layer answers provisionally, so
                // the prim waits for the next pass to read it again. One that
                // reports a diagnostic is forgotten, with what it reported,
                // and its subtree left to the walk, which reports it in the
                // walk's own order.
                let pending_before = self.pending_loads.len();
                let reported = self.query_diagnostics.len();
                let children = match self.descends(graph, path, descent) {
                    Ok(true) => self.child_paths(graph, path).unwrap_or_default(),
                    _ => Vec::new(),
                };
                if self.query_diagnostics.len() > reported {
                    self.query_diagnostics.truncate(reported);
                    self.records.remove(path);
                    self.registered.remove(path);
                } else if self.awaits_load(pending_before) {
                    waiting.push(path.clone());
                } else {
                    next.extend(children);
                }
            }
            level = next;
        }
        let stamp = self.prefetch_stamp();
        self.prefetching.at(stamp).insert(key, waiting);
    }

    /// What a [`prefetch`](Self::prefetch) stops under: a change to the
    /// population or an evicted index moves it, and an edit that changes
    /// neither leaves what it composed as it was.
    fn prefetch_stamp(&self) -> (u64, u64) {
        (self.population_epoch, self.store.evictions())
    }

    /// Whether a walk pruning by `descent` reads the prims below the
    /// composed prim `path`, whose ancestors it descends below, reading as
    /// much of the prim's status as that walk does ([`Descent::status`]).
    fn descends(&mut self, graph: &LayerView<'_>, path: &Path, descent: Descent) -> Result<bool, QueryError> {
        let descends = match descent.status {
            true => self.own_status(graph, path)?.is_some_and(|own| own.descends(descent)),
            false => self.is_populated(graph, path)?,
        };
        Ok(descends && !self.is_instance(graph, path)?)
    }

    /// The paths of the child prims the stage holds below `path`.
    ///
    /// TODO(perf): a prefetch after any population change walks the stage
    /// from its root, and reads the status of every prim cached before the
    /// change again.
    fn child_paths(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<Path>, QueryError> {
        Ok(child_paths_of(path, &self.populated_children(graph, path)?))
    }
}

/// Where the [`prefetch`](IndexCache::prefetch)es since the stage last
/// changed what it composes stopped.
#[derive(Default)]
pub(super) struct Prefetching {
    /// [`IndexCache::prefetch_stamp`] when they ran: a later prefetch
    /// resumes from what one left only while it holds.
    stamp: (u64, u64),
    /// The prims each prefetch left to compose once the layers they
    /// demanded load, each with its subtree, by root and descent: none when
    /// it composed everything it reached.
    waiting: HashMap<(Path, Descent), Vec<Path>>,
}

impl Prefetching {
    /// What the prefetches under `stamp` left, emptied when it is not the
    /// stamp they ran under.
    fn at(&mut self, stamp: (u64, u64)) -> &mut HashMap<(Path, Descent), Vec<Path>> {
        if self.stamp != stamp {
            self.stamp = stamp;
            self.waiting = HashMap::new();
        }
        &mut self.waiting
    }
}

/// What a prefetch reads off a prim it built, on the worker that built it:
/// what the walk it runs ahead of reads of the prim's status, and the names
/// of the children that walk visits below it.
struct Expansion {
    /// What was read of the prim's status.
    status: ExpansionStatus,
    /// The composed child names, before the population mask filters them;
    /// `None` where the traversal does not descend.
    children: Option<Vec<Token>>,
}

/// What an [`Expansion`] read of a prim's status, for the prim's
/// [`PrimRecord`](crate::pcp::instancing::PrimRecord): as much as the walk the
/// prefetch runs ahead of reads, so the prefetch reports no failure that walk
/// would not.
enum ExpansionStatus {
    /// What the prim's opinions say of its own status ([`OwnStatus::read`]),
    /// `None` where nothing composes, for a walk that reads it
    /// ([`Descent::status`]).
    Own(Option<OwnStatus>),
    /// Whether the prim is populated ([`IndexCache::is_populated`]), for a
    /// walk that reads its existence and `active` alone.
    Populated(bool),
}

impl Expansion {
    /// Reads `built`, the populated child of a populated prim at a path no
    /// prototype redirects, through `layers`, under load rules when `ruled`
    /// that include it when `loaded`, composing its child names where a walk
    /// pruning by `descent` descends. `None` when the build waits on a
    /// layer, which leaves the prim uncached, or when a field fails to read
    /// or holds an `asset`-typed opinion, which the cache's own read reports.
    ///
    /// TODO(perf): a prim admission then leaves waiting for a layer its
    /// own build did not demand has its names composed for nothing.
    fn read(built: &Built, layers: LayerRead<'_>, ruled: bool, loaded: bool, descent: Descent) -> Option<Self> {
        if built.demands.iter().any(Demand::waits) {
            return None;
        }
        let index = built.prim.index();
        // Its parent names every prim a prefetch builds, which makes one with
        // no spec a prim where a relocation can have given the name
        // ([`IndexCache::has_object`]).
        if index.is_empty() && !layers.has_relocates() {
            return Some(Self {
                status: match descent.status {
                    true => ExpansionStatus::Own(None),
                    false => ExpansionStatus::Populated(false),
                },
                children: None,
            });
        }
        let mut plain = true;
        let mut read = |field: &str| {
            index.resolve_plain(field, layers).unwrap_or_else(|| {
                plain = false;
                Ok(None)
            })
        };
        let (status, descends) = if descent.status {
            let own = OwnStatus::read(false, ruled, &mut read).ok()?;
            (
                ExpansionStatus::Own(Some(own)),
                own.include(|| loaded).descends(descent),
            )
        } else {
            let active = read_active(false, &mut read).ok()?;
            (ExpansionStatus::Populated(active), active)
        };
        if !plain {
            return None;
        }
        // An instance stops the traversal; admission records it.
        let descends = descends && matches!(built.instanceable, Ok(false));
        Some(Self {
            status,
            children: descends.then(|| compose_child_names(index, layers, false).0),
        })
    }
}

/// The prims a walk descends below, by their own status, and what it reads
/// of each: the children predicate C++
/// `PcpCache::ComputePrimIndexesInParallel` is handed, for a
/// [`prefetch`](IndexCache::prefetch) to compose and read what the walk
/// reads. A prefetch descends below no inactive prim and no instance,
/// whatever the walk prunes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Descent {
    /// Whether the walk reads each prim's own status
    /// ([`IndexCache::own_status`]); without it, it reads only whether the
    /// prim is populated ([`IndexCache::is_populated`]).
    pub status: bool,
    /// Whether the walk prunes below a prim whose payload the load rules
    /// exclude.
    pub loaded: bool,
    /// Whether it prunes below a prim whose specifier does not define it.
    pub defined: bool,
    /// Whether it prunes below a `class` prim.
    pub concrete: bool,
}

impl Descent {
    /// A walk of every populated prim, which reads whether each is
    /// populated and descends below each active one.
    pub(crate) const POPULATED: Self = Self {
        status: false,
        loaded: false,
        defined: false,
        concrete: false,
    };
}

/// The paths of the children `names` names below `path`.
fn child_paths_of(path: &Path, names: &[Token]) -> Vec<Path> {
    names.iter().filter_map(|name| path.append_child(name).ok()).collect()
}
