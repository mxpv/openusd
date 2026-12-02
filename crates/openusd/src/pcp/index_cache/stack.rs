//! Spec stacks: the sites contributing to a prim or property, where an
//! opinion would stand among them, and the variant selections composed
//! at a prim.

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};

use crate::sdf::{self, LayerOffset, Path, SpecType};
use crate::ts;
use crate::vt::Value;

use crate::pcp::diagnostics::Diagnostics;
use crate::pcp::index_store::PrimRevision;
use crate::pcp::layer_graph::{LayerGraph, LayerView};
use crate::pcp::layer_stack::LayerStackId;
use crate::pcp::prim_index::{CompositionContext, PrimEntry, PrimIndex, Seeds, SiteScope};
use crate::pcp::prim_resolve::{FieldFold, RequiredRule};
use crate::pcp::value_resolve::{ClipProbe, OpinionResolver, OpinionSite, ResolveMode, Step, Withheld};
use crate::pcp::{CompositionDiagnostic, LayerId, QueryError};

use super::{IndexCache, IndexedPrim};

impl IndexCache {
    /// Returns the composed [`PrimIndex`] for a prim, building it if needed
    /// (C++ `UsdPrim::GetPrimIndex` / `PcpCache::ComputePrimIndex`). The borrow
    /// is tied to the cache, so callers reach it through the borrowing
    /// [`PrimIndexRef`](crate::usd::PrimIndexRef) view.
    pub fn index(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<&PrimIndex, QueryError> {
        let prim = self.composing_prim(graph, &path.prim_path())?;
        Ok(self.cached(prim.path()))
    }

    /// Returns the prim stack: each `(layer, spec path)` site that contributes
    /// a prim spec, strongest first (C++ `UsdPrim::GetPrimStack`).
    ///
    /// Projects the live spec sites; permission-denied sites are kept — they
    /// still author a spec, so the structural introspection lists them, unlike
    /// value resolution.
    pub fn prim_stack(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<SpecSiteRecord>, QueryError> {
        let prim = self.composing_prim(graph, &path.prim_path())?;
        let index = self.cached(prim.path());
        let stack = index
            .live_spec_sites()
            .map(|(site, node)| SpecSiteRecord::in_graph(graph, site.layer, node.path().clone(), site.offset))
            .collect();
        Ok(stack)
    }

    /// Returns the property stack for a property path: each `(layer, spec
    /// path)` site that authors a property spec, strongest first. Backs
    /// C++ `UsdProperty::GetPropertyStack`. A non-property path yields an empty
    /// stack.
    ///
    /// `time` selects the walk: `None` collects the graph specs alone, while a
    /// numeric time also lists the clip layer each participating value-clip set
    /// sources the property from there, unless it is a manifest the stage
    /// synthesized.
    pub fn property_stack(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        time: Option<f64>,
    ) -> Result<Vec<SpecSiteRecord>, QueryError> {
        let path = self.effective_path(graph, path)?;
        if !path.is_property() {
            return Ok(Vec::new());
        }
        let prim_path = path.prim_path();
        let suffix = path.property_suffix().to_owned();
        self.ensure_index(graph, &prim_path)?;
        let mode = match time {
            None => ResolveMode::Default,
            Some(time) => ResolveMode::Numeric(time),
        };
        let mut resolver = StackResolver {
            graph,
            prop_path: &path,
            prim_path: &prim_path,
            time,
            sites: Vec::new(),
            conflicts: Diagnostics::default(),
            defining: DefiningKind::default(),
        };
        self.resolve_property(graph, &prim_path, &suffix, mode, &mut resolver)?;
        let StackResolver { sites, conflicts, .. } = resolver;
        // The walk re-derives these on every call, and the prim build detects
        // the same conflicts from its own pass; the channel keeps one copy of
        // each, so the diagnostic reads once however often it is found.
        self.query_diagnostics.extend(conflicts);
        Ok(sites)
    }

    /// Returns what the specs of the property `suffix` names on `prim`
    /// declare and author, decoding no value but those of its declaration:
    /// the spec type [`spec_type`](Self::spec_type) gives, the fields of each
    /// spec the default-time [`property_stack`](Self::property_stack) lists,
    /// and the composed `typeName`, `variability` and `custom`, each where
    /// `folds` names it.
    ///
    /// The walk is the property stack's, and reports the same conflicts.
    /// `variability` composes by the rule of the strongest spec's kind
    /// and `custom` as its metadata composes, the weakest spec's
    /// ([`RequiredRule::of`]).
    pub(crate) fn property_outline(
        &mut self,
        graph: &LayerView<'_>,
        prim: &IndexedPrim,
        suffix: &str,
        folds: OutlinedFields,
    ) -> Result<PropertyOutline, QueryError> {
        let mut resolver = OutlineResolver {
            graph,
            prim,
            suffix,
            spec_type: None,
            specs: Vec::new(),
            fields: BTreeSet::new(),
            authored: OutlinedFields::default(),
            type_name: OutlineFold::new(folds),
            variability: OutlineRequired::new(sdf::FieldKey::Variability, folds),
            custom: OutlineRequired::new(sdf::FieldKey::Custom, folds),
            conflicts: Diagnostics::default(),
            defining: DefiningKind::default(),
        };
        self.resolve_property(graph, prim.path(), suffix, ResolveMode::Default, &mut resolver)?;
        let OutlineResolver {
            spec_type,
            specs,
            fields,
            authored,
            type_name,
            variability,
            custom,
            conflicts,
            ..
        } = resolver;
        self.query_diagnostics.extend(conflicts);
        Ok(PropertyOutline {
            spec_type,
            specs,
            fields,
            authored,
            type_name: type_name.finish(),
            variability: variability.finish(graph),
            custom: custom.finish(graph),
        })
    }

    /// Reports where a value opinion for the property at `path` would stand
    /// to a read at `time` if `layer` authored it at `spec_path`, the layer's
    /// own spelling of the property. A `time` of `None` is the default time.
    ///
    /// At the default time a stronger site counts when it holds a `default`
    /// or a value block, which are all such a read looks at. At a numeric
    /// time it also counts when it holds time samples or a block of them, or
    /// introduces a value-clip set that sources the property. A spec that
    /// only declares the property holds no value opinion and is passed over.
    pub fn opinion_standing(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        layer: LayerId,
        spec_path: &Path,
        time: Option<f64>,
    ) -> Result<Option<Standing>, QueryError> {
        let path = self.effective_path(graph, path)?;
        if !path.is_property() {
            return Ok(Some(Standing::Absent));
        }
        let prim_path = path.prim_path();
        let suffix = path.property_suffix().to_owned();
        self.ensure_index(graph, &prim_path)?;
        // A site with no spec for the prim may have been culled and erased; the
        // walk then stops where the strongest such node sat.
        let index = self.cached(&prim_path);
        let site = spec_path.prim_path();
        let culled = index
            .culled_dependencies()
            .iter()
            .filter(|culled| culled.site == site && graph.stack_contains(culled.layer_stack, layer))
            .map(|culled| culled.rank)
            .min()
            .map(|rank| (rank, index.strength_ranks()));
        // A site no node of this index sits at may have been erased from an
        // ancestor's, which this index then seeded without.
        let held = culled.is_some()
            || index
                .graph()
                .nodes()
                .any(|node| node.path() == &site && graph.stack_contains(node.layer_stack_id(), layer));
        let stronger_sites = match held {
            true => None,
            false => self.sites_above_erased(graph, &prim_path, layer, spec_path, &suffix)?,
        };
        let mut resolver = StandingResolver {
            graph,
            layer,
            spec_path,
            stronger: None,
            reached: false,
            culled,
            stronger_sites,
        };
        self.resolve_property(graph, &prim_path, &suffix, ResolveMode::at(time), &mut resolver)?;
        // The walk visits only live nodes: a culled site weaker than all of
        // them is reached where the walk ends.
        if resolver.culled.is_some() || resolver.stronger_sites.is_some() {
            resolver.reached = true;
        }
        Ok(Some(match resolver {
            StandingResolver { reached: false, .. } => Standing::Absent,
            StandingResolver { stronger: None, .. } => Standing::Strongest,
            StandingResolver {
                stronger: Some(site), ..
            } => Standing::Shadowed(site),
        }))
    }

    /// The `(layer, path)` sites stronger than `spec_path` in `layer` among
    /// `prim`'s opinions, read from `prim`'s index composed with every node
    /// its namespace ancestors' indices culled ([`Self::compose_unculled`]).
    /// `None` when that index holds no live node at the site either, or
    /// composing it needs a layer that is not loaded.
    ///
    /// Culling drops only nodes that author no spec and keeps the strength
    /// order of the rest, so a site of the cached index is stronger than the
    /// one asked about exactly when the set holds it.
    fn sites_above_erased(
        &self,
        graph: &LayerView<'_>,
        prim: &Path,
        layer: LayerId,
        spec_path: &Path,
        suffix: &str,
    ) -> Result<Option<HashSet<(LayerId, Path)>>, QueryError> {
        let mut built = sdf::PathTable::<PrimEntry>::new();
        if !self.compose_unculled(graph, prim, &mut built)? {
            return Ok(None);
        }
        let Some(entry) = built.get(prim) else {
            return Ok(None);
        };
        let mut stronger = HashSet::new();
        for (node, site_layer, _) in entry.index.live_sites(graph, SiteScope::EveryLayer) {
            let query_path = PrimIndex::query_path(node, Some(suffix)).into_owned();
            if site_layer == layer && query_path == *spec_path {
                return Ok(Some(stronger));
            }
            stronger.insert((site_layer, query_path));
        }
        Ok(None)
    }

    /// Composes `prim` and its namespace ancestors into `built` without
    /// culling, each from its parent's entry there, as the cache composed
    /// them. A prim in a prototype namespace composes below the prototype
    /// root, which is derived from its canonical instance's chain as when the
    /// prototype was materialized. Returns `false` when composing needs a
    /// layer that is not loaded, or `prim` names an unregistered prototype.
    fn compose_unculled(
        &self,
        graph: &LayerView<'_>,
        prim: &Path,
        built: &mut sdf::PathTable<PrimEntry>,
    ) -> Result<bool, QueryError> {
        let mut chain: Vec<Path> = prim.ancestors_below_root().collect();
        chain.reverse();
        if crate::pcp::instancing::is_prototype_namespace(prim) {
            let Some(root) = self.prototype_root_of(prim) else {
                return Ok(false);
            };
            let Some(canonical) = self.prototypes.canonical_of(&root) else {
                return Ok(false);
            };
            if !self.compose_unculled(graph, &canonical, built)? {
                return Ok(false);
            }
            let canonical_index = &built
                .get(&canonical)
                .expect("the canonical instance was just composed")
                .index;
            let (index, context, _) = crate::pcp::instancing::prototype_root_index(canonical_index, &canonical, &root);
            built.insert(root.clone(), unculled_entry(index, context));
            chain.retain(|path| path.has_prefix(&root) && *path != root);
        }
        for path in chain {
            let parent_ctx = path
                .parent()
                .and_then(|parent| self.store.context_at(&parent))
                .copied()
                .unwrap_or_default();
            let (mut index, _errors, demands, _deps, _copied) = PrimIndex::build_with_cache_in(
                &path,
                graph.shared(),
                &parent_ctx,
                &self.variant_fallbacks,
                Seeds::of(built, &path),
                LayerStackId::ROOT,
                self.is_loaded(&path),
                false,
            )?;
            if !demands.is_empty() {
                return Ok(false);
            }
            if let Some(depth) = parent_ctx.instance_depth {
                index.mark_instance_local_inert(path.prim_element_count() as u16, depth);
            }
            let context = self.store.context_at(&path).copied().unwrap_or_default();
            built.insert(path, unculled_entry(index, context));
        }
        Ok(true)
    }

    /// Returns the variant selections composed onto a prim, as `(set,
    /// selection)` pairs sorted by set name. Backs C++
    /// `UsdVariantSets::GetAllVariantSelections`. These are the effective
    /// selections — authored, fallback, or default — read from the variant
    /// selection sites composed into the index, so they match the variant
    /// branches that actually contribute opinions.
    pub fn variant_selections(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
    ) -> Result<Vec<(String, String)>, QueryError> {
        let prim = self.composing_prim(graph, &path.prim_path())?;
        Ok(self.cached(prim.path()).variant_selections())
    }

    /// The variant sets the prim at `path` declares, in composed order (C++
    /// `UsdVariantSets::GetNames`).
    pub fn variant_set_names(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<Vec<String>, QueryError> {
        let prim = self.composing_prim(graph, &path.prim_path())?;
        self.cached(prim.path()).variant_set_names(graph.shared())
    }

    /// The variants variant set `set` of the prim at `path` holds, sorted
    /// (C++ `UsdVariantSet::GetVariantNames`).
    pub fn variant_names(&mut self, graph: &LayerView<'_>, path: &Path, set: &str) -> Result<Vec<String>, QueryError> {
        let prim = self.composing_prim(graph, &path.prim_path())?;
        self.cached(prim.path()).variant_names(graph.shared(), set)
    }

    /// The variant of `set` composition selects for the prim at `path` (C++
    /// `UsdVariantSet::GetVariantSelection`).
    pub fn variant_selection(
        &mut self,
        graph: &LayerView<'_>,
        path: &Path,
        set: &str,
    ) -> Result<Option<String>, QueryError> {
        let prim = self.composing_prim(graph, &path.prim_path())?;
        Ok(self.cached(prim.path()).variant_selection(set))
    }
}

/// The property-kind rule a spec stack applies: the strongest spec's kind
/// (attribute vs relationship) defines the property, and a weaker spec of the
/// other kind is inconsistent (C++ `PcpErrorInconsistentPropertyType`) — it is
/// dropped from the stack and reported.
///
/// Driven by both walks that build a property stack, so the rule is stated
/// once.
#[derive(Default)]
pub(super) struct DefiningKind {
    defining: Option<(SpecType, String, Path)>,
}

impl DefiningKind {
    /// Offers one spec to the rule. `None` admits it to the stack; `Some`
    /// rejects it and carries the conflict to report. `prop_path` is called
    /// only to build that conflict.
    pub(super) fn admit(
        &mut self,
        spec_type: SpecType,
        layer: &str,
        path: &Path,
        prop_path: impl FnOnce() -> Path,
        prim_path: &Path,
    ) -> Option<CompositionDiagnostic> {
        match &self.defining {
            None => {
                self.defining = Some((spec_type, layer.to_string(), path.clone()));
                None
            }
            Some((def_type, def_layer, def_path)) if *def_type != spec_type => {
                Some(CompositionDiagnostic::InconsistentPropertyType {
                    property: prop_path(),
                    defining_layer: def_layer.clone(),
                    defining_path: def_path.clone(),
                    defining_is_attribute: *def_type == SpecType::Attribute,
                    conflicting_layer: layer.to_string(),
                    conflicting_path: path.clone(),
                    conflicting_is_attribute: spec_type == SpecType::Attribute,
                    composing: prim_path.clone(),
                })
            }
            Some(_) => None,
        }
    }
}

/// Collects the spec sites contributing to a property, strongest first (the
/// resolver behind [`IndexCache::property_stack`]).
///
/// Unlike the value resolvers this never stops the walk and never claims a
/// site: every contributing spec is wanted, which is also why a site that
/// authors a value does not suppress a clip at the same anchor.
struct StackResolver<'a> {
    graph: &'a LayerView<'a>,
    prop_path: &'a Path,
    prim_path: &'a Path,
    /// The stage time the stack was asked for, when it named one. Value clips
    /// contribute nothing at the default time, so only a numeric query lists
    /// them.
    time: Option<f64>,
    sites: Vec<SpecSiteRecord>,
    conflicts: Diagnostics,
    defining: DefiningKind,
}

/// What the specs of one property declare and author
/// ([`IndexCache::property_outline`]).
#[derive(Debug)]
pub(crate) struct PropertyOutline {
    /// The type of the strongest spec, whatever kind the weaker ones are.
    pub(crate) spec_type: Option<SpecType>,
    /// The specs the property stack lists at the default time, strongest
    /// first: the strongest spec's kind, and none of the other. Each is the
    /// [`OutlinedFields`] that spec authors.
    pub(crate) specs: Vec<OutlinedFields>,
    /// Every field those specs author.
    pub(crate) fields: BTreeSet<String>,
    /// Which [`OutlinedFields`] any spec of the property authors, the specs
    /// the stack leaves out included.
    pub(crate) authored: OutlinedFields,
    /// The strongest `typeName` opinion, as its layer holds it, or the
    /// failure to read one. `None` where the outline was not asked to fold
    /// it.
    pub(crate) type_name: Result<Option<Value>, QueryError>,
    /// The composed `variability` ([`RequiredRule::of`]), or the failure to
    /// read the spec that answers it. `None` where the outline was not asked
    /// to fold it, or no spec of the property exists.
    pub(crate) variability: Result<Option<Value>, QueryError>,
    /// The composed `custom` metadata, the weakest spec's
    /// ([`RequiredRule::Weakest`]), or the failure to read the spec that
    /// answers it. `None` where the outline was not asked to fold it, or no
    /// spec of the property exists.
    pub(crate) custom: Result<Option<Value>, QueryError>,
}

/// Which of the fields [`OutlinedFields::KEYS`] names a spec authors, the
/// value and declaration fields a reader of an outline asks about.
#[derive(Debug, Default, Clone, Copy)]
pub(crate) struct OutlinedFields(u32);

impl OutlinedFields {
    /// The fields an outline records, one bit each.
    const KEYS: [sdf::FieldKey; 8] = [
        sdf::FieldKey::Default,
        sdf::FieldKey::TimeSamples,
        sdf::FieldKey::Spline,
        sdf::FieldKey::TypeName,
        sdf::FieldKey::Variability,
        sdf::FieldKey::Custom,
        sdf::FieldKey::ConnectionPaths,
        sdf::FieldKey::TargetPaths,
    ];

    /// The outlined fields the spec at `path` authors in `data`.
    fn of(data: &dyn sdf::AbstractData, path: &Path) -> Self {
        Self(data.field_mask(path, &Self::KEYS.map(|key| key.as_str())))
    }

    /// The outlined fields among `fields`, a spec's field names.
    fn among(fields: &[String]) -> Self {
        let mut bits = 0;
        for (bit, key) in Self::KEYS.iter().enumerate() {
            if fields.iter().any(|field| field == key.as_str()) {
                bits |= 1 << bit;
            }
        }
        Self(bits)
    }

    /// Whether `key`, one of [`KEYS`](Self::KEYS), is authored.
    pub(crate) fn has(self, key: sdf::FieldKey) -> bool {
        Self::bit(key).is_some_and(|bit| self.0 & (1 << bit) != 0)
    }

    /// These fields, with `key`, one of [`KEYS`](Self::KEYS), where `with`
    /// says so.
    pub(crate) fn with(self, key: sdf::FieldKey, with: bool) -> Self {
        match (with, Self::bit(key)) {
            (true, Some(bit)) => Self(self.0 | (1 << bit)),
            _ => self,
        }
    }

    /// The bit `key`, one of [`KEYS`](Self::KEYS), takes.
    fn bit(key: sdf::FieldKey) -> Option<usize> {
        let bit = Self::KEYS.iter().position(|outlined| outlined.as_str() == key.as_str());
        debug_assert!(bit.is_some(), "{key:?} is not outlined");
        bit
    }
}

/// Outlines the specs of a property (the resolver behind
/// [`IndexCache::property_outline`]), visiting the sites
/// [`StackResolver`] visits at the default time and admitting the same.
///
/// The declaration fields fold at every spec, the ones the stack leaves out
/// included, as a field read reads every site that authors a spec.
struct OutlineResolver<'a> {
    graph: &'a LayerView<'a>,
    prim: &'a IndexedPrim,
    suffix: &'a str,
    spec_type: Option<SpecType>,
    specs: Vec<OutlinedFields>,
    fields: BTreeSet<String>,
    authored: OutlinedFields,
    type_name: OutlineFold<StrongestTypeName>,
    variability: OutlineRequired,
    custom: OutlineRequired,
    conflicts: Diagnostics,
    defining: DefiningKind,
}

impl OpinionResolver for OutlineResolver<'_> {
    fn on_site(&mut self, site: &OpinionSite<'_>) -> Step {
        let data = self.graph.layer(site.layer).data();
        let Some(spec_type) = data.spec_type(&site.query_path) else {
            return Step::Continue;
        };
        self.spec_type.get_or_insert(spec_type);
        let layer = self.graph.identifier(site.layer);
        let outlined = match self.defining.admit(
            spec_type,
            layer,
            &site.query_path,
            || self.prim.property(self.suffix),
            self.prim.path(),
        ) {
            None => {
                let fields = data.list_fields(&site.query_path).unwrap_or_default();
                let outlined = OutlinedFields::among(&fields);
                self.specs.push(outlined);
                self.fields.extend(fields);
                outlined
            }
            Some(conflict) => {
                self.conflicts.report(conflict);
                OutlinedFields::of(data, &site.query_path)
            }
        };
        self.authored.0 |= outlined.0;
        self.type_name.offer(data, &site.query_path, outlined);
        self.variability
            .offer(site.layer, &site.query_path, spec_type, outlined);
        self.custom.offer(site.layer, &site.query_path, spec_type, outlined);
        Step::Continue
    }

    /// Every spec is outlined, so a withheld value neither answers nor ends
    /// the walk.
    fn on_withheld(&mut self, _kind: Withheld, _site: &OpinionSite<'_>) -> Step {
        Step::Continue
    }

    fn claims_sites(&self) -> bool {
        false
    }

    fn reads_defaults(&self) -> bool {
        false
    }
}

/// A [`FieldFold`] an outline runs over the specs it walks, strongest
/// first, until the fold closes or a read of the field fails.
struct OutlineFold<F> {
    /// The opinions folded so far.
    fold: F,
    /// Whether the fold takes no more opinions: it was not asked for, no
    /// weaker opinion can change it, or a read failed.
    closed: bool,
    /// The failed read that closed the fold.
    error: Option<QueryError>,
}

impl<F: FieldFold> OutlineFold<F> {
    /// A fold of the field, which stays closed unless `folds` names it.
    fn new(folds: OutlinedFields) -> Self {
        Self {
            fold: F::default(),
            closed: !folds.has(F::KEY),
            error: None,
        }
    }

    /// Folds in the opinion the spec at `path` in `data` holds, where
    /// `outlined` says it authors the field.
    fn offer(&mut self, data: &dyn sdf::AbstractData, path: &Path, outlined: OutlinedFields) {
        if self.closed || !outlined.has(F::KEY) {
            return;
        }
        match data.try_field(path, F::KEY.as_str()) {
            Ok(Some(value)) => self.closed = !self.fold.fold(value),
            Ok(None) => {}
            Err(error) => {
                self.error = Some(error.into());
                self.closed = true;
            }
        }
    }

    /// The composed value, or the failure that ended the fold.
    fn finish(self) -> Result<Option<Value>, QueryError> {
        match self.error {
            Some(error) => Err(error),
            None => Ok(self.fold.finish()),
        }
    }
}

/// A field every property spec requires ([`RequiredRule`]), composed by an
/// outline over the specs it walks, strongest first. The walk only finds the
/// spec that answers, and [`finish`](Self::finish) reads the field there.
struct OutlineRequired {
    /// The field.
    key: sdf::FieldKey,
    /// The rule, once the strongest spec is met.
    rule: Option<RequiredRule>,
    /// Whether the fold takes no more specs: it was not asked for, or the
    /// strongest spec answered.
    closed: bool,
    /// The spec that answers so far, with whether it stores the field.
    /// Under [`RequiredRule::Weakest`] each weaker spec replaces it.
    answering: Option<(LayerId, Path, bool)>,
}

impl OutlineRequired {
    /// A fold of `key` by the rule of the strongest spec's kind, which stays
    /// closed unless `folds` names the field.
    fn new(key: sdf::FieldKey, folds: OutlinedFields) -> Self {
        Self {
            key,
            rule: None,
            closed: !folds.has(key),
            answering: None,
        }
    }

    /// Takes the spec of `spec_type` at `path` in `layer`, where `outlined`
    /// says which fields it stores.
    fn offer(&mut self, layer: LayerId, path: &Path, spec_type: SpecType, outlined: OutlinedFields) {
        if self.closed {
            return;
        }
        let rule = *self.rule.get_or_insert_with(|| RequiredRule::of(self.key, spec_type));
        self.answering = Some((layer, path.clone(), outlined.has(self.key)));
        self.closed = rule == RequiredRule::Strongest;
    }

    /// The composed value, read from the spec that answers in `graph`, or
    /// the failure to read it.
    fn finish(self, graph: &LayerView<'_>) -> Result<Option<Value>, QueryError> {
        let (Some(rule), Some((layer, path, stores))) = (self.rule, self.answering) else {
            return Ok(None);
        };
        let field = self.key.as_str();
        let stored = match stores {
            true => graph.layer(layer).data().try_field(&path, field)?,
            false => None,
        };
        Ok(rule.answer(field, stored))
    }
}

/// The strongest `typeName` opinion, as its layer holds it.
#[derive(Default)]
struct StrongestTypeName(Option<Value>);

impl FieldFold for StrongestTypeName {
    const KEY: sdf::FieldKey = sdf::FieldKey::TypeName;

    fn fold(&mut self, value: Cow<'_, Value>) -> bool {
        self.0 = Some(value.into_owned());
        false
    }

    fn finish(self) -> Option<Value> {
        self.0
    }
}

/// One spec contributing to a composed property or prim, resolved out of the
/// graph's arena handles (C++ `SdfPropertySpecHandle` / `SdfPrimSpecHandle`
/// paired with its cumulative layer offset).
///
/// The resolved counterpart of the internal `SpecSite`, which holds handles
/// only meaningful inside the owning graph. C++ splits the offset-bearing stack
/// queries from the plain ones for compatibility; a site here always carries
/// its offset, so there is one spelling to keep in step.
///
/// A site holds its layer's handle, which keeps the layer, and the registry's
/// store, alive for as long as the site is kept, and is neither `Send` nor
/// `Sync`. C++ spec handles hold their layer weakly. A query builds its
/// records and hands them out: no cache keeps one, as it would keep its layer
/// from being reclaimed. A layer a kept site holds stays open in its
/// registry: a stage that lets the layer go and later reads it again finds it
/// as the site holds it, with no fresh read of its file. A layer sink that
/// keeps a site holds the store in a cycle, as one that keeps a
/// [`LayerHandle`](sdf::LayerHandle) does. Two sites are equal when they name
/// the same layer of one registry, at the same path and offset: the same file
/// opened by two registries is two layers. The layer's identifier, for a
/// diagnostic, is [`layer.identifier()`](sdf::LayerHandle::identifier).
#[derive(Debug, Clone, PartialEq)]
pub struct SpecSiteRecord {
    /// The layer holding the spec, read through live queries or a borrow.
    pub layer: sdf::LayerHandle,
    /// The spec's path within that layer, which under a reference or variant
    /// differs from the composed stage path.
    pub path: Path,
    /// The cumulative offset from the stage's root layer to this one, composing
    /// the arc's offset with the layer's own sublayer offset.
    pub offset: LayerOffset,
}

impl SpecSiteRecord {
    /// The record for the spec at `path` in the layer `layer` names, with the
    /// handle `graph` holds for it.
    pub(crate) fn in_graph(graph: &LayerGraph, layer: LayerId, path: Path, offset: LayerOffset) -> Self {
        Self {
            layer: graph.handle(layer).clone(),
            path,
            offset,
        }
    }
}

/// Where a value opinion authored at one site of a property would stand among
/// the sites that compose it.
#[derive(Debug, Clone, PartialEq)]
pub enum Standing {
    /// No stronger site holds a value opinion, so one authored at the site
    /// would answer a read.
    Strongest,
    /// A stronger site holds a value opinion: this is the strongest of them.
    Shadowed(SpecSiteRecord),
    /// The site is not one the property composes from, so nothing authored
    /// there would be read.
    Absent,
}

/// Finds the strongest value opinion above one site of a property (the
/// resolver behind [`IndexCache::opinion_standing`]).
///
/// The site asked about may hold no spec yet, so the walk visits every
/// layer, and it stops there: what is weaker cannot shadow it.
struct StandingResolver<'a> {
    graph: &'a LayerGraph,
    /// The layer of the site asked about.
    layer: LayerId,
    /// The property's path in that layer.
    spec_path: &'a Path,
    /// The strongest value opinion met so far.
    stronger: Option<SpecSiteRecord>,
    /// Whether the walk came to the site asked about.
    reached: bool,
    /// Where the site asked about sat when the index erased a culled node at
    /// it: the strongest such node's rank, and the rank of each live node by
    /// [`NodeId`](crate::pcp::NodeId). The walk reaches it at the first node no
    /// stronger than it, unless a live node at the site comes first.
    culled: Option<(usize, Vec<usize>)>,
    /// The `(layer, path)` sites stronger than the site asked about when an
    /// ancestor's index erased the node it sat at, so this index never held
    /// one: the walk reaches it at the first site outside the set.
    stronger_sites: Option<HashSet<(LayerId, Path)>>,
}

impl StandingResolver<'_> {
    /// Records `site` as holding a value opinion, where it is the first to.
    fn found(&mut self, site: &OpinionSite<'_>) {
        if self.stronger.is_none() {
            self.stronger = Some(site.spec_record(self.graph));
        }
    }
}

impl OpinionResolver for StandingResolver<'_> {
    fn on_site(&mut self, site: &OpinionSite<'_>) -> Step {
        self.reached = (site.layer == self.layer && site.query_path == *self.spec_path)
            || self
                .culled
                .as_ref()
                .is_some_and(|(rank, ranks)| ranks[site.node.id().idx()] >= *rank)
            || self
                .stronger_sites
                .as_ref()
                .is_some_and(|sites| !sites.contains(&(site.layer, site.query_path.clone())));
        match self.reached {
            true => Step::Stop,
            false => Step::Continue,
        }
    }

    fn on_default(&mut self, _value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Step {
        self.found(site);
        Step::NextSite
    }

    fn on_time_samples(&mut self, _samples: &sdf::TimeSampleMap, site: &OpinionSite<'_>) -> Step {
        self.found(site);
        Step::Continue
    }

    fn on_spline(&mut self, _spline: &ts::Spline, site: &OpinionSite<'_>) -> Step {
        self.found(site);
        Step::Continue
    }

    /// A block is a value opinion like any other. A blocked `timeSamples`
    /// field is met only by a walk at a numeric time, where the value asked
    /// about is a sample and the block withholds it. The walk goes on to
    /// find the site asked about.
    fn on_withheld(&mut self, _kind: Withheld, site: &OpinionSite<'_>) -> Step {
        self.found(site);
        Step::Continue
    }

    /// A clip set that sources the property is recorded at the site that
    /// introduced it. The walk consults clips at a numeric time alone, where
    /// such a set answers with a value or a block.
    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        if self.stronger.is_none() && probe.sources()? {
            self.found(site);
        }
        Ok(Step::Continue)
    }

    fn visits_every_layer(&self) -> bool {
        true
    }
}

impl OpinionResolver for StackResolver<'_> {
    fn on_site(&mut self, site: &OpinionSite<'_>) -> Step {
        let Some(spec_type) = self.graph.layer(site.layer).data().spec_type(&site.query_path) else {
            return Step::Continue;
        };
        let layer = self.graph.identifier(site.layer);
        match self.defining.admit(
            spec_type,
            layer,
            &site.query_path,
            || self.prop_path.clone(),
            self.prim_path,
        ) {
            None => self.sites.push(site.spec_record(self.graph)),
            Some(conflict) => self.conflicts.report(conflict),
        }
        Step::Continue
    }

    /// Every contributing spec is wanted, so a withheld value neither answers
    /// nor truncates the stack.
    fn on_withheld(&mut self, _kind: Withheld, _site: &OpinionSite<'_>) -> Step {
        Step::Continue
    }

    /// A site that authors a spec may also introduce a clip set, and the stack
    /// wants both.
    fn claims_sites(&self) -> bool {
        false
    }

    /// A site is listed for its spec, whatever value it holds.
    fn reads_defaults(&self) -> bool {
        false
    }

    /// A clip set that sources the property at the queried time contributes the
    /// clip layer it sources it from, on top of whatever spec this site
    /// authors, unless that layer is a manifest the stage synthesized. The
    /// offset is the site's own, since a set is only reached at the layer that
    /// introduced it (C++ reports `sourceLayer`'s offset for the same reason).
    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        let Some(time) = self.time else {
            return Ok(Step::Continue);
        };
        if let Some(record) = probe.spec_record_at(time, site.offset)? {
            self.sites.push(record);
        }
        Ok(Step::Continue)
    }
}

/// An entry for [`IndexCache::compose_unculled`]'s private table: `index`
/// with `context`, and none of the state a cached entry accumulates.
fn unculled_entry(index: PrimIndex, context: CompositionContext) -> PrimEntry {
    PrimEntry {
        index,
        context,
        errors: Diagnostics::default(),
        property_errors: Diagnostics::default(),
        resolved_targets: HashMap::new(),
        children: None,
        instanceable: None,
        revision: PrimRevision::placeholder(),
        built: PrimRevision::placeholder(),
    }
}

#[cfg(test)]
mod tests {
    use crate::Result;

    use super::*;
    use crate::pcp::index_cache::tests::{CONFLICT_ROOT, conflict_count, two_layer_stack};

    /// An outline composes the declaration fields over every spec, the one
    /// whose kind conflicts with the strongest included: `typeName` and
    /// `variability` as a field read composes them, and `custom` from the
    /// weakest spec, the relationship that stores `true`.
    #[test]
    fn outline_declaration_composed() -> Result<()> {
        let (graph, mut cache) = two_layer_stack(CONFLICT_ROOT, "#usda 1.0\ndef \"R\" {\n    custom rel x\n}\n");
        let view = graph.read_view();
        let prim = cache.composing_prim(&view, &sdf::path("/P")?)?;
        let folds = [
            sdf::FieldKey::TypeName,
            sdf::FieldKey::Variability,
            sdf::FieldKey::Custom,
        ]
        .into_iter()
        .fold(OutlinedFields::default(), |folds, key| folds.with(key, true));
        let outline = cache.property_outline(&view, &prim, ".x", folds)?;
        assert_eq!(conflict_count(&cache), 1);

        let path = sdf::path("/P.x")?;
        let field = |cache: &mut IndexCache, key: sdf::FieldKey| cache.resolve_field(&view, &path, key.as_str());
        assert_eq!(outline.type_name?, field(&mut cache, sdf::FieldKey::TypeName)?);
        let variability = outline.variability?;
        assert_eq!(variability, Some(Value::Variability(sdf::Variability::Uniform)));
        assert_eq!(variability, field(&mut cache, sdf::FieldKey::Variability)?);
        assert_eq!(outline.custom?, Some(Value::Bool(true)));
        Ok(())
    }
}
