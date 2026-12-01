//! Prim Cache Population (PCP) — the composition engine.
//!
//! This module implements USD's composition algorithm, which merges opinions
//! from multiple layers into a single composed scene graph. It is the Rust
//! equivalent of [Pixar's PCP
//! module](https://openusd.org/dev/api/pcp_page_front.html).
//!
//! # LIVERPS strength ordering
//!
//! USD composes opinions using seven arc types, ordered by strength
//! (mnemonic "liver-peas"):
//!
//! 1. **L**ocal — direct opinions in the root layer stack (sublayers)
//! 2. **I**nherits — opinions from class prims (`inherits = </Class>`)
//! 3. **V**ariants — opinions from the selected variant
//!    (`variants = { string v = "sel" }`)
//! 4. **R**elocates — non-destructive namespace remapping
//!    (`relocates = { </Src>: </Tgt> }`)
//! 5. **R**eferences — opinions from referenced layers
//!    (`references = @model.usd@</Prim>`)
//! 6. **P**ayloads — like references but deferred
//!    (`payload = @heavy.usd@</Prim>`)
//! 7. **S**pecializes — like inherits but weakest (`specializes = </Base>`)
//!
//! Within each arc type, opinions are ordered by layer strength (root layer
//! strongest, deepest sublayer weakest).
//!
//! # Relocates
//!
//! Relocates are non-destructive namespace remapping authored via
//! `relocates = { </Source>: </Target> }` in a layer's metadata. They
//! allow moving prims in the composed namespace without modifying the
//! underlying layers. They are split between the indexer and the cache:
//!
//! - `layerRelocates` are extracted from each layer's pseudoroot at
//!   construction and mapped into the composed namespace through each
//!   layer's namespace mapping.
//! - When composing a prim that is a relocate target, the indexer
//!   (`eval_node_relocations`) finds the pre-relocation source path, composes
//!   it as a sub-index, and grafts the result as a `Relocate` arc node. Each
//!   grafted node carries the source site's full layer stack, so a relocate
//!   source spanning several sublayers keeps every member, not just the
//!   strongest.
//! - Child names are folded per composition node: each node's layer-stack
//!   relocates (chained within the layer stack) rename, remove, or add direct
//!   children, and every relocation source becomes a prohibited name
//!   (`IndexCache::compute_prim_child_names` →
//!   `relocates::apply_child_relocates`).
//!
//! # Module structure
//!
//! | Item | C++ equivalent | Description |
//! |------|---------------|-------------|
//! | `layer_graph` | `PcpLayerStack` | The loaded layers and their sublayer DAG, keyed by the graph-minted [`LayerId`] handle (physical layer storage). Owns the composed-stack registry (`layer_stack`). Owned by [`Stage`](crate::usd::Stage), passed to each build by shared reference. Sublayer edges are always derived from `subLayers` metadata, the single source of truth. |
//! | `layer_stack` | `PcpLayerStack` identity | Composed-stack identity (`LayerStackId`) and the registry of source-keyed instances (`LayerStackRegistry`): a [`LayerId`] names a physical layer, a `LayerStackId` a composed view under an expression-variable override source (`VarsSource`, the C++ `PcpExpressionVariablesSource`), so a `${VAR}` sublayer reached from two var-authoring sources resolves independently. |
//! | `index_cache` | `PcpCache` | Lazily-built composition cache (`IndexCache`). Main interface for [`Stage`](crate::usd::Stage). Borrows the `layer_graph` per query. |
//! | `instancing` | `Pcp` instancing | Scene-graph instancing (spec 11.3.3): the `PrototypeRegistry` object (owned by `IndexCache`) plus the composition glue (`is_instance`, the `effective_path` redirection that maps an instance proxy's subtree onto the shared `/__Prototype_N` namespace) as a second `IndexCache` impl. |
//! | [`CompositionDiagnostic`] | `PcpErrorBase` | Composition errors: arc cycles, unresolved layers, missing/invalid `defaultPrim`. |
//! | `prim_index` | `PcpPrimIndex` | Per-prim composition support: the [`PrimIndex`] type with its build entry points (`build_with_cache` / `build_with_cache_in`) and the `CompositionContext` that flows parent-to-child. |
//! | `compose_site` | `PcpComposeSite` | Site field composition: the list-op primitives (`compose_references_in`, `collect_payloads_in`, `compose_arc_list_in`) the `prim_indexer` drives to read a node's arc fields across its layer stack, plus the asset-path anchoring and time-codes retiming they fold in. |
//! | `prim_indexer` | `Pcp_PrimIndexer` | Task-queue composition engine (`Indexer`): grows the graph node-by-node by draining a priority task queue. The sole composition path. |
//! | `prim_graph` | `PcpPrimIndex` / `PcpNodeRef` | Arena-backed `PrimIndexGraph` of [`Node`]s with parent/child and origin links, plus the strength-order projection. A child prim's graph shares its parent's node data. |
//! | `prim_resolve` | — | Value resolution over a composed [`PrimIndex`]: the per-field strength-ordered opinion walk (spec section 12). |
//! | `overlay` | — | Prim opinions an authoring batch has queued, composed into a prim's existence, specifier and type before they are written. |
//! | `value_resolve` | `UsdStage::_GetResolvedValueAtTimeImpl` | The shared attribute-value walk: `ResolveMode`, the `OpinionResolver` seam every value query runs through, and the `Resolution` they answer with. |
//! | `asset_resolve` | `Usd_AssetPathContext` | Value-time `asset` provenance: the `AssetSite` every value source supplies, projected onto the anchor and variable scope the `sdf` resolution tail takes. Shared by the composed-opinion path and the clip cache, whose layers no stack holds. |
//! | `clip` | `Usd_Clips` / `Usd_ClipSet` | Value clips (spec 12.3.4): the `ClipSet` metadata model with its stage-to-clip timing, and the `ClipCache` reading the clip and manifest layers the graph holds for clips alone. |
//! | `clip_manifest` | `Usd_GenerateClipManifest` | Builds the manifest layer indexing which attributes a clip set's clips carry time samples for — generated on request through [`ClipsAPI`](crate::usd::ClipsAPI), and synthesized by `ClipCache` for a set that authors none. |
//! | `mapping` | `PcpMapFunction` | Namespace mapping between composition arcs — each [`Node`] carries `map_to_parent` and `map_to_root`. |
//! | [`VariantFallbackMap`] | `PcpVariantFallbackMap` | Maps variant set names to ordered fallback selections, used when no selection is authored. |
//! | `load_rules` | `UsdStageLoadRules` | Per-path payload-inclusion policy ([`LoadRules`]/[`Rule`]): nearest-ancestor-with-lookahead rule resolution, plus the `IndexCache` glue that turns a rule change into per-build payload-expansion decisions and bounded cache invalidation. |
//! | `population_mask` | `UsdStagePopulationMask` | The prim paths a stage exposes ([`PopulationMask`]), as a sorted antichain. Sits here, like `load_rules`, because an instance-relative mask is part of a prototype's instancing key, so two instances the mask reaches differently share no prototype; `usd` re-exports it under its C++ name. |
//! | `relocates` | — | Stateless relocate free functions (effective relocates, transitive chaining, child-name folding). Layer-authored pairs and stack-effective queries are read from `LayerGraph`; all data is passed through parameters. |
//! | `dependencies` | `Pcp_Dependencies` | Reverse `(LayerId, site) → prim-index paths` map (`Dependencies`) driving surgical change fanout. |
//! | `diagnostics` | `PcpErrorVector` | The `Diagnostics` collection every recoverable [`CompositionDiagnostic`] is reported into, holding the one insertion invariant its owners share. |
//!
//! Layer loading lives in [`sdf::LayerRegistry`]; the
//! loaded layers and their sublayer DAG are held in `LayerGraph`.
//!
//! # Architecture
//!
//! Each [`PrimIndex`] is an arena-backed, single-rooted tree
//! of [`Node`]s: a synthetic, inert root owns every otherwise-parentless node,
//! so the graph is one tree rather than a forest. Nodes carry two namespace
//! mappings: `map_to_parent` (translates paths to the parent node's namespace)
//! and `map_to_root` (translates directly to the root namespace). These
//! [`MapFunction`]s are the foundation for namespace remapping across
//! composition arcs (including relocates). After construction, a separate
//! projection orders the nodes strongest-to-weakest — a pre-order DFS of
//! strength-ordered children followed by the globally-weak specializes band —
//! so value resolution is a linear scan.
//!
//! A `CompositionContext` flows from parent prims to children. It carries
//! what a prim's place in the namespace decides for it: whether an ancestor
//! authors value clips, and the depth of the instance it sits inside.
//!
//! # Variant fallbacks
//!
//! A [`VariantFallbackMap`] can be provided when opening a stage via
//! [`StageBuilder::variant_fallbacks`](crate::usd::StageBuilder::variant_fallbacks).
//! When a prim has a variant set but no authored selection, the engine tries
//! each fallback in order. The first fallback matching an existing variant in
//! the set is used; if none match, the set stays unselected. Authored
//! selections always take priority over fallbacks.
//!
//! The `IndexCache` stores both the [`PrimIndex`]
//! and the `CompositionContext` for each composed
//! prim. During depth-first traversal, parents are always composed before
//! children, so the context chain is always populated. Each per-prim build
//! takes only shared references, making it suitable for future parallel
//! execution.
//!
//! Recoverable composition errors ([`CompositionDiagnostic`]) are retained by
//! the cache and exposed through
//! [`Stage::composition_errors`](crate::usd::Stage::composition_errors).
//! Operational failures are returned to the caller.
//!
//! # Cache invalidation
//!
//! When a layer is authored, only the prim indices observably affected by
//! the write are dropped from the cache. The pipeline mirrors C++
//! `PcpChanges`:
//!
//! 1. The authoring callsite returns an [`sdf::ChangeList`]
//!    describing what it just did (the path, flag bits for spec adds/removes,
//!    field names in `info_changed`).
//! 2. `Changes::did_change` reads the change list and classifies each entry
//!    into the effects it has — a set, not a single tier, since one edit can
//!    restructure composition *and* move a schema identity:
//!    - Significant — graph topology may be wrong. Drop the index and every
//!      namespace descendant. Triggered by composition-arc fields
//!      (`references`, `payload`, `inheritPaths`, `specializes`,
//!      `variantSetNames`, `variantSelection`, `instanceable`, `specifier`,
//!      `active`) and by non-inert prim adds/removes.
//!    - Prim — local rebuild only, descendants survive. Currently collapsed
//!      into significant; the field exists for a future finer-grained split.
//!    - Spec — graph topology is fine, only a spec stack changed. An inert spec
//!      add/remove rescans `has_specs` in place over the memoized per-node spec
//!      stack and keeps the index.
//!    - Value — the graph is fine and the prim composes different values.
//!      Nothing is dropped: each affected prim is stamped with a fresh
//!      `PrimRevision`, which retires the answers cached against it (an
//!      `AttributeQuery`'s resolved source) and clears the resolved-target
//!      memos the edit restaled.
//!    - Type — a prim's schema identity moved, through `typeName`,
//!      `apiSchemas`, or the stage's `fallbackPrimTypes` (its session and root
//!      layers), whose reach no path can scope.
//!
//!    Layer-stack-tier flags (`subLayers`, sublayer offsets,
//!    `timeCodesPerSecond`, `expressionVariables`, `layerRelocates`) recompose
//!    the affected layer stacks and drop only the indices that read them
//!    (`IndexCache::invalidate_layers`), not the whole cache.
//!
//!    `defaultPrim` has a channel of its own. Only a reference or payload that
//!    named no target prim resolves through it, and each such build records the
//!    layer it consulted, so the edit evicts exactly those indices. What it
//!    *reports* is the C++ set, derived from the field's prior value — see the
//!    parity notes below.
//!
//! 3. `Changes::apply` surgically removes the affected entries from the
//!    cache into its work set, and the stage settles each, rebuilding or
//!    retiring it, before the edit returns (`IndexCache::settle_pass`). One
//!    a held store or a suspended settlement leaves settles at the next
//!    drain, and an index missing from the cache is built as it is read.
//!
//! A reverse `(LayerId, site_path) → prim_index_paths` map (the
//! `Dependencies` table internal to the cache) makes step 2 cheap: every
//! [`PrimIndex`] registers its observed sites when it
//! finishes building, and the classifier looks up dependents — including
//! ancestors of the changed site, since an arc at `/Foo` makes `/Foo/Bar`'s
//! composition transitively dependent on `/Foo`.
//!
//! Property authoring (attribute values, time samples, `targetPaths` /
//! `connectionPaths`) never invalidates the prim graph: those queries read live
//! layer data on every call. What it does invalidate is what was cached *from*
//! them — the value tier stamps the composing prims and clears the affected
//! per-property resolved-target memos, so both recompute on next read.
//!
//! Where a dependent reads the edited site through an *ancestor* arc, the
//! composed path it is affected at comes from that dependent's own composition
//! graph: the reverse index hands back the registrations a change reaches, and
//! `IndexStore` maps the changed path through the very nodes that registered
//! them (C++ `PcpCache::FindSiteDependencies`). An arc that renames what lies
//! below it — a relocate inside a referenced subtree, an implied-class graft —
//! is therefore followed rather than approximated, so a value edit restales the
//! prim that actually composes it.
//!
//! An `expressionVariables` edit invalidates on two channels, as C++ does. The
//! prims whose composition read a changed value are dropped, the ordinary
//! per-path tier. The apply phase separately collects every prim using a stack
//! whose composed variables moved (`change::asset_path_victims`), covering what
//! no dependency record could: a value-time `` `${VAR}` `` expression in an
//! `asset` value is evaluated on every read against its opinion's layer stack
//! (`asset_resolve::resolve_values`) outside any prim index build, so it
//! records no per-variable dependency a targeted invalidation could follow —
//! while the value it resolves to can well be cached, as an
//! [`AttributeQuery`](crate::usd::AttributeQuery) replaying a static value
//! source does. A clip-sourced value is covered by the same set, since the prim
//! reading it composes the node that introduced the clips. The stage reports
//! that set on its own notice channel, distinct from a resync — see
//! [`usd::ObjectsChanged::asset_paths_resynced`](crate::usd::ObjectsChanged::asset_paths_resynced).
//!
//! Layer muting ([`Stage::mute_layer`](crate::usd::Stage::mute_layer) /
//! [`unmute_layer`](crate::usd::Stage::unmute_layer)) recomposes incrementally
//! rather than clearing the cache: the toggle drops only the indices whose
//! composition reads a layer stack containing the (un)muted layer.
//! `LayerGraph::mute_fanout` derives that layer set — the toggled layer, every
//! layer whose subtree contains it, and the root layer when the stage root
//! stack is touched — and `IndexCache`'s layer-muting drop evicts the indices a
//! node (or a recorded muted reference/payload target) ties to it.
//!
//! # Relationship and connection targets
//!
//! A relationship/connection target translates through the contributing node's
//! `map_to_root` ([`MapFunction`]) — the bidirectional invertibility check
//! ([`translate_to_target`](mapping::MapFunction::translate_to_target), C++
//! `PcpMapFunction::_Map` / `PcpTranslatePathFromNodeToRoot`) and the relocates
//! folded into each arc map (C++ `_CreateMapExpressionForArc` /
//! `GetExpressionForRelocatesAtPath`), including nested relocate chains
//! (`LayerGraph::combined_relocates`) and the *block* a relocate to an
//! out-of-scope prim leaves in the composed map. There is no separate
//! relocate-chaining or escaped-source pass for resolved targets; the
//! deleted-path walk still chains through the prim's effective relocates
//! because it has no per-node origin.
//!
//! A relationship/connection authored in a class that targets a *different*
//! instance of that class is dropped with the "is authored in a class but
//! refers to an instance of that class" message (C++
//! `PcpErrorInvalidInstanceTargetPath`); the *self* instance keeps the generic
//! out-of-scope message, and a self target reachable through the class's own
//! relocates is kept at its pre-relocation path (the invertibility check yields
//! all three outcomes). The cross-prim "target inherits the class" check (C++
//! `_TargetInClassAndTargetsInstance`) is
//! `IndexCache::compute_instance_targets`; the per-node target walk in
//! `resolve_path_list_op_validated` drops each invalid contribution from its
//! own node only, so a valid stronger opinion for the same path survives.
//!
//! # Expressions in `clips` metadata
//!
//! A `` `${VAR}` `` in a clip set's `assetPaths`, `templateAssetPath` or
//! `manifestAssetPath` is evaluated before the set is parsed
//! (`PrimIndex::resolve_clip_sets`), against the variables in scope at the
//! opinion that supplied the field.
//!
//! This diverges from C++, deliberately: `clipSetDefinition.cpp` reads all
//! three raw, and `UsdStage::_MakeResolvedAssetPaths` never descends into a
//! `VtDictionary`, so an expression there is inert. The Sdf variable-expression
//! documentation promises support in asset-valued metadata, which these are,
//! and an expression in these fields resolves to nothing today — so nothing can
//! depend on the old behaviour. A parity choice, not a gap.
//!
//! Only `asset`-typed fields are covered. A `templateAssetPath` authored as a
//! `string` still reads through (`clip::asset_input`), but holds no evaluated
//! path — `asset_resolve` walks the asset-bearing `Value` variants, which a
//! string-typed field is not one of.
//!
//! # `asset` values a schema declares
//!
//! A schema fallback is authored outside every layer stack, so it never reaches
//! this module's resolution tail; the schema tier anchors its `default`
//! against wherever the schematics layer itself resolved from.
//! A schema-declared *metadatum* is anchored by neither tier, matching C++,
//! where `ConsumeUsdFallback` applies none of the layer-to-stage
//! transformation `ConsumeAuthored` applies.
//!
//! # Permissions (`permission = private`)
//!
//! `permission` is `sdf`-level metadata only ([`sdf::Permission`]); composition
//! and value resolution never read it. C++'s own arc-, prim-, and
//! target-permission enforcement (`_AddArc`'s privacy check,
//! `_EnforcePermissions`, `_TargetIsPermitted`) is compiled out for `Usd`-mode
//! `PcpCache`s — the mode `UsdStage`, and therefore this crate, always uses —
//! so a real stage never denies an arc or filters a target on `permission`.
//! This is a deliberate parity choice, not a gap: editing `permission` is an
//! ordinary metadata change with no composition effect.
//!
//! # Ordered prim children
//!
//! Child names fold weakest-to-strongest with `primOrder` reapplied per layer
//! (mirroring C++ `PcpComposeSiteChildNames`). Relocates apply per node during
//! that fold (`IndexCache::compute_prim_child_names` →
//! `relocates::apply_child_relocates`, the port of C++
//! `_ComposePrimChildNamesAtNode`): at each node its layer stack's relocates
//! rename, remove, or add direct children — a renamed child keeps the source's
//! position — and every relocation source becomes a prohibited name removed
//! from the final order.
//!
//! # Structural specializes
//!
//! Specializes global weakness (spec 10.4.1) is realized by copying specializes
//! nodes under the local root (C++ `_PropagateNodeToRoot`, the indexer's
//! `propagate_node_to_root`): specialize is the weakest arc, so
//! `finalize_strength_order`'s plain DFS already places the globally-weak band
//! last and orders it with the C++ `PcpCompareSiblingNodeStrength` comparison.
//!
//! # `defaultPrim` parity
//!
//! A reference or payload naming no target prim resolves through the target
//! layer's `defaultPrim` (`prim_indexer`'s `resolve_default_prim`, C++
//! `_GetDefaultPrimPath`). C++ tracks that dependency with a culled placeholder
//! arc grafted at the target's pseudo-root when the field names no prim, so its
//! site table can find the referrer later. This port records the consultation
//! directly on the index instead
//! (`NonSiteDeps::default_prim`) and skips the arc,
//! which keeps the composed graph free of a node that contributes nothing.
//!
//! Two consequences, both deliberate:
//!
//! - An edit evicts only the indices that recorded consulting the field. C++
//!   fans out from the prim path the field used to name — reaching prims that
//!   referenced that path explicitly and compose identically either way — and
//!   from the pseudo-root site when there was no prior value, which sweeps in
//!   every dependent of the layer. The composed results are the same; the set
//!   recomputed is smaller.
//! - The resync notice follows C++ where C++ is precise: with a prior value it
//!   is that site's fanout, over-reporting exactly as C++ does. With none it is
//!   the recorded consumers rather than every dependent of the layer, since the
//!   breadth there only compensates for the placeholder this port does not
//!   create.
//!
//! # Remaining work
//!
//! - Cross-prim parallelism: `IndexCache::prefetch` composes the prims a
//!   traversal visits, under any predicate and in a prototype's namespace
//!   too, a namespace level at a time on a thread pool under the `rayon`
//!   feature. Each worker builds the prim's cache entry, the dependencies
//!   its index registers and the status the traversal reads; the calling
//!   thread admits the level's prims in order. A prototype composes once
//!   the traversal reaches its instance. A level's
//!   dependencies are filed together: a large batch files each group of
//!   maps and each layer stack's sites on the pool, and a small one files
//!   prim by prim. Each stack's table files on one thread, and the largest
//!   bounds the pass (`TODO(rayon)`). A settlement pass composes its work
//!   set ahead of its walk (`IndexCache::speculate`), and the walk takes
//!   each build as it reaches the prim, deciding each prim in order on the
//!   calling thread. A round of its walk work reads each step's population,
//!   instancing and children on the calling thread (`IndexCache::walk_pass`,
//!   `TODO(rayon)`). The layers a pass demands are decoded
//!   together (`sdf::ReadAhead`), each opened on the calling thread.
//! - Releasing a muted layer's memory: `LayerGraph` keeps a muted layer's node
//!   interned so unmute is a rebuild; C++ drops its references. The node and
//!   its backing data are retained for the life of the graph.
//! - Muted sublayer diagnostics: the loader (`LayerRegistry::open_stack`)
//!   reports every missing/unreadable sublayer raw, unaware of muting; the
//!   stage reports only those a muted-aware check finds contributing
//!   (`LayerGraph::retain_contributing` over the effective layers, the members
//!   of every live composed stack) and applies it at report time
//!   (`Stage::composition_errors`). The effective set is a pure function of the
//!   muted set and the live composed stacks: muting a branch suppresses its
//!   diagnostics and unmuting restores them, for both the root layer stack and
//!   reference/payload target stacks. Like all lazily composed state, the
//!   reported set reflects the composition performed so far: a stack's members
//!   and diagnostics retire together when a sweep reclaims the unreferenced
//!   instance — once settlement retires or rebuilds the last prim that owned
//!   it, the sweep at the end of that edit reclaims it, so a target severed
//!   from composition (its only arc muted, unloaded, or deleted) stops
//!   reporting promptly — and recomposition re-derives them if the problem
//!   still exists.
//!
//! See <https://openusd.org/release/glossary.html#livrps-strength-ordering>

use std::collections::HashMap;
use std::convert::Infallible;
use std::mem;
use std::sync::Arc;

pub(crate) mod asset_resolve;
pub(crate) mod change;
pub(crate) mod clip;
pub(crate) mod clip_manifest;
mod compose_site;
pub(crate) mod dependencies;
pub(crate) mod diagnostics;
pub(crate) mod index_cache;
mod index_store;
pub(crate) mod instancing;
pub(crate) mod layer_graph;
pub(crate) mod layer_stack;
pub(crate) mod load_rules;
mod mapping;
pub(crate) mod overlay;
pub(crate) mod population_mask;
pub(crate) mod prim_graph;
pub(crate) mod prim_index;
pub(crate) mod prim_indexer;
pub(crate) mod prim_resolve;
mod relocates;
pub(crate) mod value_resolve;

use crate::sdf::schema::FieldKey;
use crate::sdf::{self, Path};
use crate::tf;
use crate::vt::{self, Value};

pub(crate) use asset_resolve::AssetMode;
pub(crate) use change::{ApplyOutcome, Changes, LayerChanges, Report, ReportedPaths};
pub(crate) use diagnostics::Diagnostics;
pub(crate) use index_cache::{AttributeValueSource, Gated, IndexCache, StampedValueSource, ValueRead};
pub(crate) use index_cache::{Descent, IndexedPrim, OutlinedFields, Standing};
pub use index_cache::{GraphStats, SpecSiteRecord, Tally};
pub(crate) use index_store::{Owner, PrimRevision};
pub(crate) use instancing::{Minted, is_prototype_namespace};
pub use layer_graph::StackIdentity;
pub(crate) use layer_graph::{
    GraphState, LayerGraph, LayerRead, LayerView, LoadFailure, MuteChange, Reclaim, SublayerDemand,
};
pub use layer_graph::{LayerId, LayerStackIdentifier};
pub(crate) use layer_stack::{LayerStackId, StackMarks};
pub use load_rules::{LoadRules, Rule};
pub(crate) use load_rules::{Requested, RuleVictims};
pub use mapping::MapFunction;
pub(crate) use overlay::{Overlay, Planned, PrimFields};
pub use population_mask::{PopulationMask, PopulationMaskError};
pub use prim_graph::{ArcType, Node, NodeFlags, NodeId};
pub(crate) use prim_index::Demand;
pub use prim_index::{PrimIndex, PrimIndexView};
pub(crate) use prim_resolve::Composing;
pub(crate) use relocates::{BatchRelocate, analyze_relocate_occurrences, first_unrepresentable_relocate};
pub(crate) use value_resolve::{Interp, Resolution, ResolveMode, ResolveSourceKind, TimedValue, spline_value_at};
pub use value_resolve::{ResolveNode, ResolveStackIdentity};

/// Maps variant set names to ordered lists of fallback selections.
///
/// When a prim has a variant set but no authored selection, the composition
/// engine tries each fallback in order; a set with no applicable fallback stays
/// unselected.
///
/// This is the Rust equivalent of C++ `PcpVariantFallbackMap`.
///
/// # Example
///
/// ```
/// use openusd::pcp::VariantFallbackMap;
///
/// let fallbacks = VariantFallbackMap::new()
///     .add("shadingComplexity", ["full", "simple"])
///     .add("renderQuality", ["high", "medium", "low"]);
/// ```
#[derive(Debug, Clone, Default)]
pub struct VariantFallbackMap(HashMap<String, Vec<String>>);

impl VariantFallbackMap {
    /// Creates an empty variant fallback map.
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds fallback selections for a variant set.
    ///
    /// The selections are tried in order — the first one matching an existing
    /// variant in the set is used.
    pub fn add(mut self, set_name: impl Into<String>, selections: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.0
            .insert(set_name.into(), selections.into_iter().map(Into::into).collect());
        self
    }

    /// Returns the fallback selections for a variant set.
    ///
    /// Returns an empty slice if no fallbacks are registered for the set.
    pub fn get(&self, set_name: &str) -> &[String] {
        self.0.get(set_name).map(Vec::as_slice).unwrap_or_default()
    }

    /// Returns `true` if no fallbacks have been registered.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// The effective time-codes-per-second of a layer for offset retiming (spec
/// 12.3.2): the authored `timeCodesPerSecond`, else `framesPerSecond`, else the
/// 24.0 default. When a sublayer or reference/payload target has a different
/// effective rate than the layer that introduces it, the arc retimes by
/// `introducing / target`, folded into the composed [`sdf::LayerOffset`]'s
/// scale.
pub(crate) fn effective_time_codes_per_second(data: &dyn sdf::AbstractData) -> f64 {
    // Read directly from the layer's `AbstractData`: this must work for any
    // backend (text, crate, in-memory), whereas the `PseudoRootSpec` accessors
    // require the concrete in-memory `Data` backing a `Layer` may not have.
    let root = Path::abs_root();
    let read = |key: FieldKey| -> Option<f64> {
        match data.try_field(&root, key.as_str()).ok()??.into_owned() {
            Value::Double(v) => Some(v),
            Value::Float(v) => Some(v as f64),
            _ => None,
        }
    };
    let rate = read(FieldKey::TimeCodesPerSecond)
        .or_else(|| read(FieldKey::FramesPerSecond))
        .unwrap_or(24.0);
    // A non-positive or non-finite authored rate is degenerate. Fall back to
    // the 24.0 default so the retiming ratio stays finite and positive: the
    // sublayer offset path folds this scale into the composed offset without
    // re-running `LayerOffset::sanitized` (the scale > 0 guard), so an
    // `inf`/`NaN`/negative rate here would otherwise corrupt downstream value
    // resolution.
    if rate.is_finite() && rate > 0.0 { rate } else { 24.0 }
}

/// The kind of authored field a variable expression came from, carried by
/// [`CompositionDiagnostic::InvalidExpression`] to name the failing site in
/// diagnostics.
///
/// The composition-time kinds mirror C++ `PcpErrorVariableExpressionError`'s
/// context. [`AssetValue`](Self::AssetValue) has no C++ counterpart there —
/// value-time failures are reported from the Usd tier — and rides this channel
/// because it is the crate's one diagnostic surface
/// ([`Stage::composition_errors`](crate::usd::Stage::composition_errors)).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, strum::Display)]
#[strum(serialize_all = "lowercase")]
#[non_exhaustive]
pub enum ExpressionContext {
    /// A reference's asset path.
    Reference,
    /// A payload's asset path.
    Payload,
    /// A `subLayers` entry's asset path.
    Sublayer,
    /// A variant selection.
    Variant,
    /// An `asset`-valued attribute or metadatum, evaluated at value-resolution
    /// time rather than while composing the graph.
    #[strum(serialize = "asset value")]
    AssetValue,
}

/// Operational failure answering a composed query or building a prim index.
///
/// Recoverable composition problems are [`CompositionDiagnostic`] diagnostics
/// collected on the side
/// ([`Stage::composition_errors`](crate::usd::Stage::composition_errors));
/// this type carries only operational failures, at most citing a diagnostic
/// as context ([`IncompleteClipManifest`]). A variant boxes any payload larger
/// than a word, so the error stays within two words (asserted below) on the
/// query paths that return it constantly.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum QueryError {
    /// A layer backend failed to decode an authored field value.
    #[error(transparent)]
    Data(Box<sdf::DataError>),

    /// A recombined path string failed validation.
    #[error(transparent)]
    Path(Box<sdf::PathParseError>),

    /// A composed metadata value does not hold the type the query requires.
    #[error(transparent)]
    Cast(Box<vt::CastError>),

    /// Synthesizing an in-memory layer (a generated clip manifest) failed.
    #[error(transparent)]
    Edit(Box<sdf::EditError>),

    /// A clip the schedule names could not be read, so a complete manifest
    /// cannot be generated.
    #[error(transparent)]
    IncompleteClipManifest(Box<IncompleteClipManifest>),

    /// A value-clip layer demanded during value resolution failed to load.
    #[error(transparent)]
    ClipLoad(Box<ClipLoad>),

    /// The stage's layers could not be read, or a layer could not be added to
    /// them: the layers' store refused it, most often because they were in use
    /// ([`sdf::LayerError::Busy`]).
    #[error(transparent)]
    Layer(Box<sdf::LayerError>),

    /// The stage composes nothing more: a panic left its composition
    /// half-built, which cannot be finished. Names the transaction whose
    /// change was being applied, when one was.
    #[error(
        "the stage is poisoned: a panic interrupted {}",
        .0.map_or_else(|| "composing it".to_owned(), |generation| format!("applying transaction {generation}'s change"))
    )]
    Poisoned(Option<u64>),
}

impl QueryError {
    /// Whether this is a layer store refusing access while its layers are in
    /// use ([`sdf::LayerError::Busy`]): from inside an edit of them, or from
    /// user code (a resolver, a file format) composition runs while the stage
    /// is part-composed. The query can be asked again once that edit or
    /// composition step ends.
    pub fn is_busy(&self) -> bool {
        matches!(self, Self::Layer(error) if matches!(**error, sdf::LayerError::Busy))
    }
}

/// A field that fails to decode keeps its [`Data`](QueryError::Data)
/// variant; the store's refusals are [`Layer`](QueryError::Layer).
impl From<sdf::LayerError> for QueryError {
    fn from(error: sdf::LayerError) -> Self {
        match error {
            sdf::LayerError::Data(e) => Self::from(e),
            other => Self::Layer(Box::new(other)),
        }
    }
}

const _: () = assert!(mem::size_of::<QueryError>() <= 16);

/// An infallible conversion can never produce an error; the impl exists so
/// generic `TryFrom<vt::Value>` bounds accept the reflexive conversion.
impl From<Infallible> for QueryError {
    fn from(error: Infallible) -> Self {
        match error {}
    }
}

impl From<sdf::DataError> for QueryError {
    fn from(error: sdf::DataError) -> Self {
        Self::Data(Box::new(error))
    }
}

impl From<sdf::PathParseError> for QueryError {
    fn from(error: sdf::PathParseError) -> Self {
        Self::Path(Box::new(error))
    }
}

impl From<vt::CastError> for QueryError {
    fn from(error: vt::CastError) -> Self {
        Self::Cast(Box::new(error))
    }
}

impl From<sdf::EditError> for QueryError {
    fn from(error: sdf::EditError) -> Self {
        Self::Edit(Box::new(error))
    }
}

/// A clip the schedule names could not be read, so a complete manifest cannot
/// be generated ([`QueryError::IncompleteClipManifest`]). Its own error type so
/// the variant stays transparent over the boxed payload.
#[derive(Debug, thiserror::Error)]
#[error("cannot generate a complete manifest for clip set {clip_set:?} on {prim}")]
pub struct IncompleteClipManifest {
    /// The clip set whose manifest was requested.
    clip_set: String,
    /// The prim the clip set is authored on.
    prim: Path,
    /// The diagnostic for the unreadable clip.
    #[source]
    source: CompositionDiagnostic,
}

impl IncompleteClipManifest {
    /// Wraps the unreadable-clip diagnostic with the requested set and prim.
    pub(crate) fn new(clip_set: impl Into<String>, prim: Path, source: CompositionDiagnostic) -> Self {
        Self {
            clip_set: clip_set.into(),
            prim,
            source,
        }
    }
}

impl From<IncompleteClipManifest> for QueryError {
    fn from(error: IncompleteClipManifest) -> Self {
        Self::IncompleteClipManifest(Box::new(error))
    }
}

/// A value-clip layer demanded during value resolution failed to load
/// ([`QueryError::ClipLoad`]). Its own error type so the variant stays
/// transparent over the boxed payload.
#[derive(Debug, thiserror::Error)]
#[error("failed to load clip layer {identifier:?}")]
pub struct ClipLoad {
    /// The clip layer's canonical identifier.
    identifier: String,
    /// The underlying load failure, shared with the record of it that keeps
    /// the clip from being opened again.
    #[source]
    source: Arc<sdf::layer_registry::LoadError>,
}

impl ClipLoad {
    /// Wraps a clip layer's load failure with its identifier.
    pub(crate) fn new(identifier: impl Into<String>, source: Arc<sdf::layer_registry::LoadError>) -> Self {
        Self {
            identifier: identifier.into(),
            source,
        }
    }
}

impl From<ClipLoad> for QueryError {
    fn from(error: ClipLoad) -> Self {
        Self::ClipLoad(Box::new(error))
    }
}

/// An error encountered while building a [`PrimIndex`].
///
/// These errors represent composition diagnostics. Recoverable failures skip
/// the broken opinion and are retained by [`Stage`](crate::usd::Stage).
#[derive(Debug, Clone, PartialEq, Eq, Hash, thiserror::Error)]
#[non_exhaustive]
pub enum CompositionDiagnostic {
    /// A composition arc cycle was detected (C++ `PcpErrorArcCycle`). The arc
    /// closing the cycle is dropped so the rest of the prim still composes;
    /// `.0.hops` is the chain of arcs from the composing prim to the
    /// cycle-closing (CANNOT) arc, for the diagnostic.
    #[error("composition arc cycle at {}", .0.composing)]
    ArcCycle(CycleChain),

    /// A layer referenced by a composition arc was not found among loaded
    /// layers (C++ "Could not open asset … for {arc}").
    #[error("unresolved {arc:?} layer @{asset_path}@ at {site_path}")]
    UnresolvedLayer {
        /// The asset path that could not be matched.
        asset_path: String,
        /// The composition arc type that introduced this dependency.
        arc: ArcType,
        /// Identifier of the layer that authored the arc.
        introduced_by: String,
        /// The prim path where the arc was authored.
        site_path: Path,
    },

    /// A reference/payload target resolved but its layer could not be read or
    /// parsed (C++ "could not open asset … for {arc}"). The arc is dropped
    /// while the rest of the prim still composes; `reason` carries the
    /// underlying read/parse failure, surfaced once the stage's load barrier
    /// records the target failed.
    #[error("malformed {arc:?} layer @{asset_path}@ at {site_path}: {reason}")]
    MalformedLayer {
        /// The asset path whose target layer could not be read.
        asset_path: String,
        /// The composition arc type that introduced this dependency.
        arc: ArcType,
        /// Identifier of the layer that authored the arc.
        introduced_by: String,
        /// The prim path where the arc was authored.
        site_path: Path,
        /// The underlying read or parse error.
        reason: String,
    },

    /// A value clip named by a clip set could not be read (C++ "Unable to open
    /// clip layer @%s@"). The clip contributes neither declarations to the
    /// set's manifest nor values, while the rest of the schedule still
    /// resolves.
    #[error("unreadable clip layer @{asset_path}@ for clip set {clip_set:?} at {prim_path}: {reason}")]
    UnreadableClip {
        /// The clip asset path, anchored to the layer that authored the set.
        asset_path: String,
        /// Name of the clip set that names the clip.
        clip_set: String,
        /// The prim the clip set is composed on.
        prim_path: Path,
        /// Why the clip could not be read.
        reason: String,
    },

    /// A reference or payload targets a muted layer (C++
    /// `PcpErrorMutedAssetPath`). A muted target contributes no opinions, so
    /// the arc is dropped while the rest of the prim still composes. Recorded
    /// whether or not the target was ever loaded.
    #[error("muted {arc:?} layer @{asset_path}@ at {site_path}")]
    MutedAssetPath {
        /// The asset path naming the muted target, anchored to its authoring
        /// layer.
        asset_path: String,
        /// The composition arc type that introduced this dependency.
        arc: ArcType,
        /// Identifier of the layer that authored the arc.
        introduced_by: String,
        /// The prim path where the arc was authored.
        site_path: Path,
    },

    /// A reference/payload names a prim path that is not a plain absolute prim
    /// path — e.g. one carrying a variant selection (C++
    /// `PcpErrorInvalidPrimPath`). The text parser rejects such paths at read
    /// time; binary input reaches composition unchecked, so the arc is dropped
    /// here while the rest of the prim still composes.
    #[error("invalid {arc:?} prim path <{prim_path}> at {site_path}")]
    InvalidPrimPath {
        /// The composition arc type.
        arc: ArcType,
        /// The invalid prim path as authored.
        prim_path: Path,
        /// The prim path where the arc was authored.
        site_path: Path,
    },

    /// A composed variant selection is not a valid variant name, so the
    /// variant arc cannot be addressed in layer storage. The arc is dropped
    /// while the rest of the prim still composes.
    #[error("invalid variant selection {{{set}={selection}}} at {site_path}")]
    InvalidVariantSelection {
        /// The variant set name.
        set: String,
        /// The invalid selected variant.
        selection: String,
        /// The prim path where the selection applies.
        site_path: Path,
    },

    /// A reference/payload resolved its target layer, but the named prim path
    /// authors no spec there (C++ `PcpErrorUnresolvedPrimPath`). The arc is
    /// dropped while the rest of the prim still composes.
    #[error("unresolved {arc:?} prim path @{target_layer}@<{prim_path}> at {site_path}")]
    UnresolvedPrimPath {
        /// The composition arc type.
        arc: ArcType,
        /// Identifier of the resolved target layer that lacks the prim.
        target_layer: String,
        /// The prim path that authors no spec in the target layer.
        prim_path: Path,
        /// Identifier of the layer that authored the arc.
        introduced_by: String,
        /// The prim path where the arc was authored.
        site_path: Path,
    },

    /// A reference/payload targets a layer without specifying a prim path, and
    /// the layer's `defaultPrim` names no prim — it is absent, holds a
    /// non-token value, or is not a prim path. C++ reports all three as one
    /// `PcpErrorUnresolvedPrimPath` naming `./defaultPrim`.
    ///
    /// One error rather than three because composition treats the three states
    /// identically — the arc is skipped and the prim composes without it — so a
    /// finer diagnostic would draw a distinction nothing downstream acts on.
    /// For the same reason the message does not quote the offending value.
    #[error("{arc:?} target @{layer_id}@ defaultPrim does not resolve to a prim (at {site_path})")]
    UnresolvedDefaultPrim {
        /// Identifier of the target layer.
        layer_id: String,
        /// The composition arc type.
        arc: ArcType,
        /// The prim path where the arc was authored.
        site_path: Path,
    },

    /// A composition-time variable expression failed to parse or did not
    /// evaluate to a string (C++ `PcpErrorVariableExpressionError`); the
    /// [`context`](Self::InvalidExpression::context) field names the kind of
    /// opinion that carried it. The opinion is skipped and the rest of the
    /// prim still composes, so this is recoverable.
    #[error("invalid {context} expression {expression} in {source_layer} at {site_path}: {message}")]
    InvalidExpression {
        /// The raw, unevaluated backtick expression.
        expression: String,
        /// The kind of authored field the expression came from.
        context: ExpressionContext,
        /// Identifier of the layer that authored the expression.
        source_layer: String,
        /// The prim path where the expression was authored.
        site_path: Path,
        /// The parse or evaluation failure.
        message: String,
    },

    /// A composition arc (inherit/specialize/reference/payload/relocate)
    /// targets a prim that is the source of a relocation — a prohibited child
    /// of its parent (C++ `PcpErrorArcToProhibitedChild`): allowing it would
    /// resurrect the opinions the relocation moved away. The arc is dropped.
    /// Reported while composing the prim that authored the arc (`composing`,
    /// stamped by the cache).
    #[error("{arc:?} at {site} targets prohibited relocation source {target}")]
    ProhibitedRelocationSource {
        /// The composition arc type.
        arc: ArcType,
        /// The prim that authored the arc.
        site: Path,
        /// Identifier of the layer that authored the arc.
        site_layer: String,
        /// The prohibited arc target.
        target: Path,
        /// Identifier of the layer containing the target.
        target_layer: String,
        /// The relocation source making the target prohibited.
        reloc_source: Path,
        /// Identifier of the layer authoring the relocation.
        reloc_layer: String,
        /// The prim being composed when the arc was followed.
        composing: Path,
    },

    /// A relationship target or attribute connection authored across a
    /// composition arc names a path outside that arc's namespace scope (C++
    /// `PcpErrorInvalidExternalTargetPath`). The target cannot translate
    /// through the arc, so it is dropped. Reported while composing the owning
    /// prim.
    #[error("invalid external target {target} on {property}")]
    InvalidExternalTargetPath {
        /// Whether this is an attribute connection.
        is_connection: bool,
        /// The dropped target path.
        target: Path,
        /// The owning property path.
        property: Path,
        /// Identifier of the authoring layer.
        layer: String,
        /// The composition arc crossed by the opinion.
        arc: ArcType,
        /// The arc's root in composed namespace.
        arc_root: Path,
        /// The prim being composed when the target was found.
        composing: Path,
    },

    /// A relationship target or attribute connection authored in a class (an
    /// inherit/specialize node) names an *instance* of that class rather than a
    /// path within the class (C++ `PcpErrorInvalidInstanceTargetPath`).
    /// Pointing at a specific instance breaks the invertibility of path
    /// translation, so the target is dropped. The *self* instance (the one
    /// being composed) keeps the generic
    /// [`InvalidExternalTargetPath`](Self::InvalidExternalTargetPath) "outside
    /// scope" message instead. Reported while composing the owning prim.
    #[error("class target {target} on {property} names an instance of the class")]
    InvalidInstanceTargetPath {
        /// Whether this is an attribute connection.
        is_connection: bool,
        /// The dropped target path, in the authoring node's namespace.
        target: Path,
        /// The owning property path, in the authoring node's namespace.
        property: Path,
        /// Identifier of the authoring (class) layer.
        layer: String,
        /// The prim being composed when the target was found.
        composing: Path,
    },

    /// A property composes specs of inconsistent types — an attribute spec and
    /// a relationship spec at the same path (C++
    /// `PcpErrorInconsistentPropertyType`). The strongest (defining) spec's
    /// type wins; weaker specs of the other type are ignored. Reported while
    /// composing the owning prim (`.composing`).
    #[error("inconsistent spec types for property {property}")]
    InconsistentPropertyType {
        /// The composed property path.
        property: Path,
        /// Identifier of the defining spec's layer.
        defining_layer: String,
        /// The defining spec's path.
        defining_path: Path,
        /// Whether the defining spec is an attribute.
        defining_is_attribute: bool,
        /// Identifier of the conflicting spec's layer.
        conflicting_layer: String,
        /// The conflicting spec's path.
        conflicting_path: Path,
        /// Whether the conflicting spec is an attribute.
        conflicting_is_attribute: bool,
        /// The prim being composed when the conflict was found.
        composing: Path,
    },

    /// A layer authors a direct opinion at a relocation source path, which is
    /// invalid and ignored (C++ `PcpErrorOpinionAtRelocationSource`): once a
    /// prim is relocated, its source location must be empty. Reported while
    /// composing the prim that follows the relocation (`composing`); the cache
    /// stamps that path when collecting the build's errors.
    #[error("invalid opinion at relocation source {source_path} in layer {layer}")]
    OpinionAtRelocationSource {
        /// The relocation source path carrying the invalid opinion.
        source_path: Path,
        /// Identifier of the layer authoring the invalid opinion.
        layer: String,
        /// The prim being composed when the relocation was followed.
        composing: Path,
    },

    /// A sublayer asset path could not be resolved while building a layer stack
    /// (C++ `PcpErrorInvalidSublayerPath`). The missing sublayer is skipped.
    #[error("unresolved sublayer @{asset_path}@ introduced by @{introduced_by}@")]
    UnresolvedSublayer {
        /// The unresolved authored asset path.
        asset_path: String,
        /// Identifier of the layer that authored the sublayer.
        introduced_by: String,
    },

    /// A sublayer resolved but its layer could not be read or parsed. Only the
    /// bad sublayer is dropped; the layer that declared it (and the rest of the
    /// stack) still composes, matching C++ `SdfLayer`, which opens the parent
    /// and reports the unreadable sublayer.
    #[error("malformed sublayer @{asset_path}@ introduced by @{introduced_by}@: {reason}")]
    MalformedSublayer {
        /// The authored asset path whose layer could not be read.
        asset_path: String,
        /// Identifier of the layer that authored the sublayer.
        introduced_by: String,
        /// The underlying read or parse error.
        reason: String,
    },

    /// A layer's `subLayers` form a cycle — a layer includes itself, directly
    /// or transitively (C++ `PcpErrorSublayerCycle`). Detected while building
    /// the stage root layer stack; the cyclic sublayer is skipped and the rest
    /// of the stack still composes. `root_layer` is the layer whose sublayer
    /// list re-introduces `seen_layer`.
    #[error("sublayer cycle: {root_layer} re-includes {seen_layer}")]
    SublayerCycle {
        /// Identifier of the layer whose `subLayers` closes the cycle.
        root_layer: String,
        /// Identifier of the already-seen layer the cycle re-includes.
        seen_layer: String,
    },

    /// Several relocations in a layer stack move different sources to the same
    /// target (C++ `PcpErrorInvalidSameTargetRelocations`). All of them are
    /// invalid and dropped.
    #[error("multiple relocations target {target}")]
    SameTargetRelocations {
        /// The shared target path.
        target: Path,
        /// Source paths and their authoring layer identifiers.
        sources: Vec<(Path, String)>,
    },

    /// Two relocations in a layer stack conflict — one's target is another's
    /// source, or one's source/target is a descendant of another's source (C++
    /// `PcpErrorInvalidConflictingRelocation`). The relocate is dropped;
    /// `reason` is the specific rule violated.
    #[error("conflicting relocation from {source_path} to {target_path}")]
    ConflictingRelocation {
        /// The reported relocate's source.
        source_path: Path,
        /// The reported relocate's target.
        target_path: Path,
        /// Identifier of the reported relocate's layer.
        layer: String,
        /// The conflicting relocate's source.
        other_source_path: Path,
        /// The conflicting relocate's target.
        other_target_path: Path,
        /// Identifier of the conflicting relocate's layer.
        other_layer: String,
        /// The conflict rule violated.
        reason: RelocateConflictReason,
    },

    /// An authored relocate that breaks a structural rule — source and target
    /// identical or nested, or a root-prim source — is invalid and ignored (C++
    /// `PcpErrorInvalidAuthoredRelocates`). It is dropped while the layer stack
    /// still composes. `reason` is the specific rule violated.
    #[error("invalid relocate from {source_path} to {target_path} authored in {layer}: {reason}")]
    InvalidRelocate {
        /// The relocate source path.
        source_path: Path,
        /// The relocate target path.
        target_path: Path,
        /// Identifier of the layer that authored the relocate.
        layer: String,
        /// The structural rule the relocate violates.
        reason: InvalidRelocateReason,
    },

    /// A cached prim an invalidation dropped could not be composed again, so
    /// the cache keeps the layer stacks its last composition used until it
    /// composes or is shown to be gone. Reported while the failure lasts; a
    /// later settlement round tries again.
    #[error("{path} could not be composed again: {reason}")]
    SettlementFailed {
        /// The prim's path.
        path: Path,
        /// The error composing it raised.
        reason: String,
    },
}

/// A sublayer load failure an open reported: the authored asset path, the
/// layer that authored it, and the failure.
pub(crate) type LoadFailureSeed = (String, String, LoadFailure);

/// The failure a layer-registry load error records for its sublayer, so the
/// stage reports it without opening the sublayer again, or `None` for an
/// expression that selects no layer.
pub(crate) fn load_failure_seed(error: &sdf::layer_registry::Error) -> Option<LoadFailureSeed> {
    match error {
        sdf::layer_registry::Error::UnresolvedAsset {
            asset_path,
            referencing_layer,
        } => Some((asset_path.clone(), referencing_layer.clone(), LoadFailure::Unresolved)),
        sdf::layer_registry::Error::UnreadableAsset {
            asset_path,
            referencing_layer,
            source,
        } => Some((
            asset_path.clone(),
            referencing_layer.clone(),
            LoadFailure::Unreadable(Arc::clone(source)),
        )),
        sdf::layer_registry::Error::InvalidExpression { .. } => None,
    }
}

impl From<sdf::layer_registry::Error> for CompositionDiagnostic {
    /// Lifts a layer-registry load error into a composition error: a sublayer
    /// that failed to resolve while opening a layer stack (the root stack or a
    /// reference/payload target reached on demand) is an
    /// [`UnresolvedSublayer`](CompositionDiagnostic::UnresolvedSublayer); a
    /// sublayer that resolved but could not be read is a
    /// [`MalformedSublayer`](CompositionDiagnostic::MalformedSublayer); a
    /// sublayer expression that failed to evaluate is an
    /// [`InvalidExpression`](CompositionDiagnostic::InvalidExpression) with the
    /// sublayer context — field for field the diagnostic the layer graph
    /// regenerates for the same entry, so the two copies compare equal and
    /// report once.
    fn from(error: sdf::layer_registry::Error) -> Self {
        match error {
            sdf::layer_registry::Error::UnresolvedAsset {
                asset_path,
                referencing_layer,
            } => CompositionDiagnostic::UnresolvedSublayer {
                asset_path,
                introduced_by: referencing_layer,
            },
            sdf::layer_registry::Error::UnreadableAsset {
                asset_path,
                referencing_layer,
                source,
            } => CompositionDiagnostic::MalformedSublayer {
                asset_path,
                introduced_by: referencing_layer,
                reason: tf::error_chain(&*source),
            },
            sdf::layer_registry::Error::InvalidExpression {
                expression,
                referencing_layer,
                reason,
            } => CompositionDiagnostic::InvalidExpression {
                expression,
                context: ExpressionContext::Sublayer,
                source_layer: referencing_layer,
                site_path: Path::abs_root(),
                message: reason,
            },
        }
    }
}

/// Structural rule violated by an authored relocate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, thiserror::Error)]
pub enum InvalidRelocateReason {
    /// A root prim cannot be relocated.
    #[error("Root prims cannot be the source of a relocate.")]
    RootPrimSource,
    /// A relocate cannot target its source.
    #[error("The target of a relocate cannot be the same as its source.")]
    SourceEqualsTarget,
    /// A relocate target cannot contain its source.
    #[error("The target of a relocate cannot be an ancestor of its source.")]
    TargetIsAncestor,
    /// A relocate source cannot contain its target.
    #[error("The target of a relocate cannot be a descendant of its source.")]
    TargetIsDescendant,
}

/// Pairwise rule violated by two relocates in one layer stack.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, thiserror::Error)]
pub enum RelocateConflictReason {
    /// One relocate targets another relocate's source.
    #[error("The target of a relocate cannot be the source of another relocate in the same layer stack.")]
    TargetIsSource,
    /// One relocate sources another relocate's target.
    #[error("The source of a relocate cannot be the target of another relocate in the same layer stack.")]
    SourceIsTarget,
    /// One relocate targets a descendant of another relocate's source.
    #[error("The target of a relocate cannot be a descendant of the source of another relocate.")]
    TargetDescendant,
    /// One relocate sources a descendant of another relocate's source.
    #[error("The source of a relocate cannot be a descendant of the source of another relocate.")]
    SourceDescendant,
}

/// A composition arc cycle ([`CompositionDiagnostic::ArcCycle`]). The chain
/// reads from the composing prim (`composing`, in the `root_layer`) through
/// each `hops` site; the last hop is the arc that closes the cycle and is
/// dropped.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CycleChain {
    /// The prim being composed when the cycle was detected (the chain root).
    pub composing: Path,
    /// Identifier of the layer the composing prim's root node resolves in.
    pub root_layer: String,
    /// Each arc in the cycle chain, in order; the final entry is the dropped,
    /// cycle-closing arc.
    pub hops: Vec<CycleHop>,
}

/// One arc in a composition cycle chain ([`CycleChain::hops`]): the arc type
/// and the `(layer, path)` site it reaches.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CycleHop {
    /// The arc reaching this site (selects "references" / "inherits from" / …).
    pub arc: ArcType,
    /// Identifier of the layer the site resolves in.
    pub layer: String,
    /// The site path, in that layer's namespace.
    pub path: Path,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn layer(id: &str, text: &str) -> sdf::Layer {
        sdf::Layer::new(id, Box::new(sdf::usda::parse(text).expect("parse usda")))
    }

    fn relocate_count(graph: &LayerGraph) -> usize {
        graph
            .all_ids()
            .iter()
            .filter(|&&id| !graph.get(id).unwrap().relocates.is_empty())
            .count()
    }

    /// `recompute_relocates` re-derives both the cached flag and the per-layer
    /// relocate pairs from the current layer data. A `layerRelocates` edit
    /// reaches the graph through `IndexCache::recompute_relocates`, so both
    /// must be refreshed there or the indexer keeps reading stale relocate
    /// state.
    #[test]
    fn recompute_relocate_data_syncs() {
        let plain = layer("root.usd", "#usda 1.0\ndef \"A\" {}\n");
        let mut graph = LayerGraph::from_layers(vec![plain], 0, sdf::LayerRegistry::default());
        let id = graph.root_id().expect("root layer");
        assert!(!graph.has_relocates(), "a graph with no layerRelocates starts clear");
        assert!(
            graph.get(id).unwrap().relocates.is_empty(),
            "no relocate pairs to start"
        );

        // Author layerRelocates onto the layer (as an in-place edit would) and
        // refresh the state the way `recompute_relocates` now does. The source
        // is a non-root prim — a root prim cannot be a relocate source.
        let relocates = layer("root.usd", "#usda 1.0\n(\n    relocates = { </Grp/A>: </Grp/B> }\n)\n").relocates();
        graph
            .handle(id)
            .edit(|e| {
                sdf::PrimSpec::new(e.data_mut(), "/Grp", sdf::Specifier::Def, "")?;
                sdf::PrimSpec::new(e.data_mut(), "/Grp/A", sdf::Specifier::Def, "")?;
                e.set_relocates(relocates)
            })
            .expect("the edit commits");
        graph.recompute_relocates();
        assert!(
            graph.has_relocates(),
            "recompute picks up the newly authored layerRelocates"
        );
        assert_eq!(
            graph.relocation_source(LayerStackId::ROOT, &Path::new("/Grp/B").unwrap()),
            Some(Path::new("/Grp/A").unwrap()),
            "recompute re-extracts the per-layer relocate pairs the indexer reads"
        );
    }

    #[test]
    fn sublayer_relocate_conflict() {
        let root = layer(
            "root.usda",
            r#"#usda 1.0
(
    subLayers = [@sub.usda@]
    relocates = { </World/A>: </World/C> }
)
"#,
        );
        let sub = layer(
            "sub.usda",
            r#"#usda 1.0
(
    relocates = { </World/B>: </World/C> }
)
"#,
        );
        let graph = LayerGraph::from_layers(vec![root, sub], 0, sdf::LayerRegistry::default());

        assert!(
            graph
                .errors()
                .iter()
                .any(|error| matches!(error, CompositionDiagnostic::SameTargetRelocations { .. })),
            "relocates in one sublayer stack must conflict"
        );
        assert_eq!(
            graph.relocation_source(LayerStackId::ROOT, &Path::new("/World/C").unwrap()),
            None,
            "every relocate sharing the target is dropped"
        );
    }

    #[test]
    fn duplicate_sublayer_relocate() {
        let root = layer(
            "root.usda",
            r#"#usda 1.0
(
    subLayers = [@sub.usda@, @sub.usda@]
)
"#,
        );
        let sub = layer(
            "sub.usda",
            r#"#usda 1.0
(
    relocates = { </Ref/Orig>: </Ref/Geom> }
)
"#,
        );
        let graph = LayerGraph::from_layers(vec![root, sub], 0, sdf::LayerRegistry::default());

        assert!(
            !graph
                .errors()
                .iter()
                .any(|error| matches!(error, CompositionDiagnostic::SameTargetRelocations { .. })),
            "a repeated sublayer has one authored relocate occurrence"
        );
        assert_eq!(
            graph.relocation_source(LayerStackId::ROOT, &Path::new("/Ref/Geom").unwrap()),
            Some(Path::new("/Ref/Orig").unwrap())
        );
    }

    #[test]
    fn duplicate_source_conflict() {
        let root = layer(
            "root.usda",
            r#"#usda 1.0
(
    subLayers = [@sub.usda@]
    relocates = {
        </World/A>: </World/T>,
        </World/B>: </World/T>
    }
)
"#,
        );
        let sub = layer(
            "sub.usda",
            r#"#usda 1.0
(
    relocates = { </World/A>: </World/U> }
)
"#,
        );
        let mut graph = LayerGraph::from_layers(vec![root, sub], 0, sdf::LayerRegistry::default());

        assert_eq!(
            graph.relocation_source(LayerStackId::ROOT, &Path::new("/World/U").unwrap()),
            None,
            "weaker duplicate source must stay dropped even when the stronger occurrence conflicts"
        );
        let sub = graph.id_of("sub.usda").expect("sub layer");
        // The sub-stack handle is minted on demand at the load barrier in
        // production; this direct relocate query composes nothing, so mint it
        // via `intern_external` under the root context.
        let sub_stack = graph.intern_external(sub, LayerStackId::ROOT).0;
        assert_eq!(
            graph.relocation_source(sub_stack, &Path::new("/World/U").unwrap()),
            Some(Path::new("/World/A").unwrap()),
            "duplicate-source dropping is scoped to the stack being composed"
        );
    }

    #[test]
    fn unrelated_relocates_coexist() {
        let first = layer(
            "first.usda",
            r#"#usda 1.0
(
    relocates = { </World/A>: </World/C> }
)
"#,
        );
        let second = layer(
            "second.usda",
            r#"#usda 1.0
(
    relocates = { </World/B>: </World/C> }
)
"#,
        );
        let graph = LayerGraph::from_layers(vec![first, second], 0, sdf::LayerRegistry::default());

        assert!(
            !graph
                .errors()
                .iter()
                .any(|error| matches!(error, CompositionDiagnostic::SameTargetRelocations { .. })),
            "relocates in unrelated layer stacks do not conflict"
        );
        assert_eq!(relocate_count(&graph), 2);
    }

    /// `effective_time_codes_per_second` reads the authored rate but clamps a
    /// degenerate one (zero / negative / non-finite) back to the 24.0 default,
    /// so the retiming ratio folded into sublayer offsets stays finite and
    /// positive (the fold runs without re-`sanitized`-ing the result).
    #[test]
    fn effective_tcps_clamps_degenerate() {
        let header = |meta: &str| format!("#usda 1.0\n(\n{meta}\n)\ndef \"A\" {{}}\n");
        let tcps = |meta: &str| effective_time_codes_per_second(layer("l.usd", &header(meta)).data());

        assert_eq!(tcps("    timeCodesPerSecond = 48"), 48.0, "authored rate is used");
        assert_eq!(
            tcps("    framesPerSecond = 12"),
            12.0,
            "framesPerSecond is the fallback"
        );
        assert_eq!(tcps(""), 24.0, "unset rate defaults to 24");
        assert_eq!(
            tcps("    timeCodesPerSecond = 0"),
            24.0,
            "zero rate clamps to the default"
        );
        assert_eq!(
            tcps("    timeCodesPerSecond = -24"),
            24.0,
            "negative rate clamps to the default"
        );
    }
}
