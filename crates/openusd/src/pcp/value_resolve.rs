//! The shared value-resolution walk: one strength-ordered traversal of a
//! prim's contributing sites, and the vocabulary its consumers speak.
//!
//! Value resolution, property-stack collection and resolve-info collection are
//! three questions about the same walk. C++ models them as *resolvers* over one
//! driver (`ProcessLayerAtDefault` / `ProcessLayerAtTime` / `ProcessClips`,
//! driven by `UsdStage::_GetResolvedValueAtTimeImpl`); this module is the Rust
//! form of that, with
//! [`IndexCache::resolve_property`](super::IndexCache::resolve_property) as the
//! driver and [`OpinionResolver`] as the resolver seam.
//!
//! One walk is what keeps the per-time read, the cached source, the sample
//! times and the property stack answering from the same strength order.

use std::borrow::Cow;

use strum::EnumTryAs;

use crate::{sdf, ts, vt};

use super::QueryError;
use super::asset_resolve::{AssetMode, AssetSite};
use super::clip::{ClipCache, ClipQuery, ResolvedClipSet};
use super::diagnostics::Diagnostics;
use super::index_cache::SpecSiteRecord;
use super::layer_graph::StackIdentity;
use super::prim_graph::{ArcType, Node};
use super::prim_resolve::Supplied;
use super::{LayerGraph, LayerId, LayerStackId, LayerStackIdentifier, LayerView, MapFunction};

/// Which value-resolution walk to run — the Rust form of C++
/// `UsdStage::_GetResolveInfoImpl`'s three-way dispatch on
/// `const UsdTimeCode *time`.
///
/// The mode selects the walk, not a winning tier: it decides which sites are
/// visited, whether value clips are consulted, and at what time a sample map or
/// clip schedule is probed. What counts as an answer at a visited site is the
/// resolver's decision.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum ResolveMode {
    /// No specific time (C++ `time == nullptr`). Every tier participates, but a
    /// `timeSamples` opinion counts as present merely by holding a sample and a
    /// clip set by participating — nothing is interpolated and no clip is
    /// selected. Distinct from [`Default`](Self::Default), which skips the
    /// time-varying tiers outright.
    Proximal,
    /// Strictly the default time (C++ `time->IsDefault()`). `timeSamples` and
    /// value clips are skipped: neither contributes a default.
    Default,
    /// A numeric stage time (C++ `time->IsNumeric()`). Sample maps are
    /// bracketed at this time and the clip set active at it is selected.
    Numeric(f64),
}

impl ResolveMode {
    /// The mode a value read at `time` runs under: a numeric stage time, or the
    /// default time when there is none.
    pub(crate) fn at(time: Option<f64>) -> Self {
        match time {
            Some(time) => Self::Numeric(time),
            None => Self::Default,
        }
    }

    /// Whether the walk probes `timeSamples` at each site.
    pub(crate) fn visits_time_samples(self) -> bool {
        !matches!(self, Self::Default)
    }

    /// Whether the walk consults value clips at all.
    pub(crate) fn consults_clips(self) -> bool {
        !matches!(self, Self::Default)
    }
}

/// Evaluates an ordered sample map at stage time under its layer-to-stage
/// offset. The policy returns `None` for a blocked sample. It can take
/// ownership of a value when the read supplies an owned map.
pub(crate) trait Interp {
    fn evaluate(&self, samples: Cow<'_, [(f64, vt::Value)]>, time: f64, offset: sdf::LayerOffset) -> Option<vt::Value>;
}

/// Whether the walk continues to the next-weaker opinion — C++'s `bool` return
/// from `ProcessLayerAtTime` / `ProcessLayerAtDefault` / `ProcessClips`, named.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use]
pub(crate) enum Step {
    /// Keep looking, at this site's remaining tiers and then at weaker sites.
    Continue,
    /// This site has answered, but the answer can still take a weaker source:
    /// the walk resumes at the next site, since a site supplies one value (C++
    /// moves to the next layer once a tier there has answered).
    NextSite,
    Stop,
}

impl Step {
    pub(crate) fn stop(self) -> bool {
        matches!(self, Self::Stop)
    }

    /// Whether the rest of this site's tiers are skipped.
    pub(crate) fn leaves_site(self) -> bool {
        matches!(self, Self::Stop | Self::NextSite)
    }
}

/// A field authored at a site that withholds a value from every weaker opinion
/// — the two shapes the walk can find, told apart because they withhold
/// different things.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Withheld {
    /// A `default` opinion authored `ValueBlock`. Withholds the value itself,
    /// so resolution reverts to whatever comes after the authored tiers.
    DefaultBlock,
    /// The whole `timeSamples` field is blocked. Withholds this site's
    /// animation and every weaker site's, samples and splines both: this
    /// site's `default`, and every weaker one, can still answer.
    TimeSamplesFieldBlock,
}

/// What a `timeSamples` field holds, as value resolution reads it.
///
/// Classified before the query mode decides what to do with it, so every mode
/// agrees about whether there is an opinion here at all.
pub(crate) enum SampleField<'a> {
    /// A map holding at least one sample. An empty one is no more a source than
    /// an absent field: C++ requires a layer to hold at least one sample before
    /// it counts as a `timeSamples` source.
    Map(&'a sdf::TimeSampleMap),
    /// The field is blocked, withholding samples from every weaker site.
    Blocked,
    /// Anything else — not a sample opinion, so nothing to resolve from or to
    /// report as authored.
    Unusable,
}

impl<'a> SampleField<'a> {
    /// Reads a `timeSamples` field's authored value.
    pub(crate) fn classify(value: &'a vt::Value) -> Self {
        match value {
            vt::Value::TimeSamples(samples) if !samples.is_empty() => Self::Map(samples),
            vt::Value::ValueBlock | vt::Value::None => Self::Blocked,
            _ => Self::Unusable,
        }
    }
}

/// What an attribute's authored opinions resolve to at one time, the answer
/// of [`IndexCache::value_at`](super::IndexCache::value_at), named for what
/// `usd` does with it: the schema fallback is the tier it adds under these,
/// and it answers only [`TimedValue::Fallback`].
#[derive(Debug, Default, Clone, PartialEq, EnumTryAs)]
pub(crate) enum TimedValue {
    /// The value the authored sources composed, which may still be open to a
    /// weaker one.
    Value(vt::Value),
    /// A time-varying source answers at this time without supplying a value:
    /// a blocked sample, or a clip set that owns the property. C++
    /// `UsdAttribute::Get` fails there, and the fallback does not answer.
    NoValue,
    /// No authored source supplies a value, because the attribute is
    /// unauthored or masked out, or its `default` is blocked, so the schema
    /// fallback answers.
    #[default]
    Fallback,
}

/// What a value clip set answers for a property: a value, a block, or
/// nothing, where the set does not source the property.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ValueState {
    /// The set supplied a value.
    Present,
    /// The set sources the property and supplies no value for it.
    Blocked,
    /// The set does not source the property, so weaker opinions answer.
    Absent,
}

/// What one run of the shared walk learned about a property.
///
/// The facts are recorded independently because they are independent: an
/// authored opinion need not supply a value, a source can be selected and then
/// withhold one, and an opinion the walk did not resolve from is authored all
/// the same. Deriving any of them from another is what made
/// [`ResolveInfo`](crate::usd::ResolveInfo)'s predicates disagree with the
/// value read.
#[derive(Debug, Default)]
pub(crate) struct Resolution {
    /// Which kind of source answered, in `pcp` terms; `usd` maps it onto its
    /// public [`ResolveInfoSource`](crate::usd::ResolveInfoSource), adding the
    /// schema tier it owns.
    pub(crate) source: ResolveSourceKind,
    /// The site the answering source was found at, when a composition node
    /// supplied it.
    pub(crate) node: Option<ResolveNode>,
    /// The spec a property stack lists for the answering source: the layer the
    /// opinion was authored in, or — for a value clip — the layer that stack
    /// names at the queried time. `None` where no source answered, for a clip
    /// reached without a time, which selects none, and for a manifest the stage
    /// synthesized.
    pub(crate) spec: Option<SpecSiteRecord>,
    /// The kind of opinion that answered by blocking the value, where one
    /// did. A blocking opinion is not the reported [`source`](Self::source);
    /// C++ `GetResolveInfo` names a blocking `timeSamples` map or clip set as
    /// the source all the same.
    pub(crate) blocked_by: Option<ResolveSourceKind>,
    /// Whether the block withholds every weaker answer, the schema fallback
    /// included, as it does from the value read: a sample or clip block at a
    /// numeric time does, a blocked `default` does not.
    pub(crate) withheld: bool,
    /// Whether any layer authored an opinion at all, whatever became of it.
    /// Accumulated as the walk goes, so an opinion it declined to resolve from
    /// still counts.
    pub(crate) authored: bool,
    /// The weaker sites that composed into the answering source's value,
    /// strongest first. Empty unless the value composes across opinions.
    pub(crate) weaker: Vec<ResolvedSite>,
    /// Whether the composed value is still open — a `%_` the layer stack ran
    /// out of opinions for, a dictionary a weaker one would still merge into.
    /// The tier below the stack decides what that draws on, so `usd` reads this
    /// to know whether the schema fallback answered as well.
    pub(crate) open: bool,
    /// Whether the value composes over a source that varies with time.
    ///
    /// What [`weaker`](Self::weaker) says of a query that named a time, for one
    /// that did not: the walk still reads past a composing `default` to find
    /// out, because the answer is what tells a reader the value is not
    /// constant (C++ `_defaultCanComposeOverWeakerTimeVaryingSources`).
    pub(crate) varies: bool,
}

/// A site a composed value drew an opinion from, captured by value the way
/// [`ResolveNode`] is: the node a contributing `default` came from, and the
/// spec it was authored in.
///
/// `usd` gives each one the public shape C++ gives a link — a whole resolve
/// info — which this carries the two facts of that `pcp` can name.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct ResolvedSite {
    /// The tier it answered from, which a link reports as its own source.
    pub(crate) kind: ResolveSourceKind,
    pub(crate) node: ResolveNode,
    /// The spec a property stack lists for it, or `None` where the source
    /// names none — a value clip reached without a time selects no layer, and a
    /// manifest the stage synthesized names none.
    pub(crate) spec: Option<SpecSiteRecord>,
}

/// Which kind of source answered the walk — the authored tiers only. The schema
/// fallback tier is `usd`'s to add.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum ResolveSourceKind {
    #[default]
    None,
    Default,
    TimeSamples,
    Spline,
    ValueClips,
}

impl ResolveSourceKind {
    /// Whether a source of this kind answers over time: a sample map, a
    /// spline or a clip set.
    pub(crate) fn varies(self) -> bool {
        matches!(self, Self::TimeSamples | Self::Spline | Self::ValueClips)
    }
}

/// The value a spline authored at a site reached through `offset` has at
/// stage `time`, or `None` where it has none there: it holds no knots, or the
/// time falls in a value block (C++
/// `UsdStage_ResolveInfoAccess::_GetSplineValue`).
///
/// The spline is evaluated at the time mapped into its layer's, and answers
/// at its own precision. A time-valued one answers a time code, mapped back
/// out to the stage's time.
pub(crate) fn spline_value_at(spline: &ts::Spline, offset: sdf::LayerOffset, time: f64) -> Option<vt::Value> {
    let value = spline.eval(offset.inverse().apply(time))?;
    Some(match spline.is_time_valued() {
        true => vt::Value::TimeCode(sdf::TimeCode(offset.apply(value))),
        false => spline.value_type().value(value),
    })
}

/// Whether a `timeSamples` opinion supplies a value at any time at all.
///
/// False only for a map every one of whose samples is blocked — the shape
/// [`Attribute::block`](crate::usd::Attribute::block) leaves behind, since it
/// blocks each authored sample in place where C++ clears the samples outright.
/// Such a map answers the walk, stopping weaker sources, but is no more a value
/// source than an absent field, so it contributes no sample times either.
pub(crate) fn samples_supply_any_value(samples: &sdf::TimeSampleMap) -> bool {
    samples.iter().any(|(_, value)| !is_block(value))
}

/// Whether a value is one of the two spec sentinels for "no value".
pub(crate) fn is_block(value: &vt::Value) -> bool {
    matches!(value, vt::Value::ValueBlock | vt::Value::None)
}

/// [`is_block`] of any value of `kind`.
pub(crate) fn is_block_kind(kind: vt::ValueKind) -> bool {
    matches!(kind, vt::ValueKind::ValueBlock | vt::ValueKind::None)
}

/// An owned, alias-free record of the composition node an opinion came from
/// (C++ `PcpNodeRef`'s identifying facts).
///
/// [`NodeId`](super::NodeId) is a bare arena index with no generation counter:
/// after an invalidation and recompose the same index silently names a
/// different node. A [`ResolveInfo`](crate::usd::ResolveInfo) outlives the
/// index it was resolved from — that is the point of caching one — so it
/// carries the node's identifying facts by value rather than a handle that
/// could alias.
#[derive(Debug, Clone, PartialEq)]
pub struct ResolveNode {
    arc: ArcType,
    path: sdf::Path,
    map_to_root: MapFunction,
    layer_stack: ResolveStackIdentity,
}

impl ResolveNode {
    /// Captures `node`'s identity, resolving its stack against `graph`.
    ///
    /// `stage` is the composition input the walk is running under; the graph
    /// does not hold it, since a `LayerGraph` is only ever built for one.
    pub(crate) fn capture(graph: &LayerGraph, node: Node<'_>, stage: &LayerStackIdentifier) -> Self {
        Self {
            arc: node.arc(),
            path: node.path().clone(),
            map_to_root: node.map_to_root().clone(),
            layer_stack: ResolveStackIdentity {
                stage: stage.clone(),
                stack: Box::new(graph.stack_identity(node.layer_stack_id())),
            },
        }
    }

    /// The composition arc that introduced the node (C++
    /// `PcpNodeRef::GetArcType`).
    pub fn arc(&self) -> ArcType {
        self.arc
    }

    /// The prim path in the node's own namespace, which under a reference,
    /// variant or instancing redirect differs from the composed stage path.
    pub fn path(&self) -> &sdf::Path {
        &self.path
    }

    /// The node's namespace mapping into the root namespace (C++
    /// `PcpNodeRef::GetMapToRoot`), which for a prim in a prototype is that of
    /// the instance the prototype composes as.
    pub fn map_to_root(&self) -> &MapFunction {
        &self.map_to_root
    }

    /// Identity of the layer stack the node composes in.
    pub fn layer_stack(&self) -> &ResolveStackIdentity {
        &self.layer_stack
    }
}

/// Identity of the layer stack a [`ResolveNode`] composes in.
///
/// Composite because neither half suffices alone:
/// [`LayerStackIdentifier`] names a *stage's root* layer stack and cannot
/// describe a reference or payload target, while the per-stack identity is
/// meaningful only relative to a composition input — its root form carries no
/// data, so nodes from unrelated stages would compare equal. The same pairing
/// [`EditTarget`](crate::usd::EditTarget) uses.
#[derive(Debug, Clone, PartialEq)]
pub struct ResolveStackIdentity {
    stage: LayerStackIdentifier,
    /// Boxed to keep [`ResolveNode`] small, as `EditTarget` does: this is
    /// cloned per resolve-info query.
    stack: Box<StackIdentity>,
}

impl ResolveStackIdentity {
    /// The stage composition input the stack belongs to.
    pub fn stage(&self) -> &LayerStackIdentifier {
        &self.stage
    }

    /// Which stack within that composition — the root, or a reference/payload
    /// target with the variable-source chain that distinguishes two targets of
    /// the same asset.
    pub fn stack(&self) -> &StackIdentity {
        &self.stack
    }
}

/// One `(node, layer)` site the walk reached, with everything a resolver needs
/// to describe it without re-deriving the arc mapping.
pub(crate) struct OpinionSite<'a> {
    /// The contributing node.
    pub(crate) node: Node<'a>,
    /// The layer that authored at this site.
    pub(crate) layer: LayerId,
    /// That layer's time offset folded to the root namespace — C++
    /// `_GetLayerToStageOffset(node, layer)`, precomputed on the spec stack.
    pub(crate) offset: sdf::LayerOffset,
    /// The property path queried in `layer`.
    pub(crate) query_path: sdf::Path,
}

/// A site the walk selected, kept by value so a consumer can act on it once the
/// walk has released the index — the same three facts a C++ resolver stashes on
/// its resolve info (`_layer`, `_layerStack`, `_primPathInLayerStack`).
///
/// Cheap to build: no string is copied, unlike the [`AssetSite`] a consumer
/// derives from it only for a value that turns out to hold asset paths.
#[derive(Debug, Clone)]
pub(crate) struct SelectedSite {
    pub(crate) layer: LayerId,
    pub(crate) layer_stack: LayerStackId,
    pub(crate) query_path: sdf::Path,
}

impl OpinionSite<'_> {
    /// This site as a [`SelectedSite`], for a resolver whose answer is finished
    /// after the walk.
    pub(crate) fn select(&self) -> SelectedSite {
        SelectedSite {
            layer: self.layer,
            layer_stack: self.node.layer_stack_id(),
            query_path: self.query_path.clone(),
        }
    }

    /// This site as a property stack lists it: the layer, the path inside it,
    /// and the offset that reaches it.
    pub(crate) fn spec_record(&self, graph: &LayerGraph) -> SpecSiteRecord {
        SpecSiteRecord::in_graph(graph, self.layer, self.query_path.clone(), self.offset)
    }

    /// Provenance for an `asset` value authored here. Copies two strings, so
    /// build it only for a value that actually holds asset paths.
    pub(crate) fn asset_site(&self, graph: &LayerGraph) -> AssetSite {
        AssetSite::in_graph(graph, self.node.layer_stack_id(), self.layer, &self.query_path)
    }
}

/// The value-clip work a resolver can ask of one clip set reached at a site,
/// holding the mutable half of clip resolution so the walk's own state stays
/// borrow-free.
///
/// Only the resolver that needs the expensive answer pays for it: a per-time
/// read opens the active clip, while the sample-times tier materializes every
/// clip's times.
pub(crate) struct ClipProbe<'a> {
    pub(crate) cache: &'a mut ClipCache,
    pub(crate) graph: &'a LayerView<'a>,
    /// The channel a clip query's diagnostics report into, lent by the caller
    /// for the length of the probe — a clip answers through a value, so its
    /// diagnostics travel beside the walk rather than in its result.
    pub(crate) diagnostics: &'a mut Diagnostics,
    pub(crate) set: &'a ResolvedClipSet,
    pub(crate) query: ClipQuery<'a>,
}

/// What one clip set contributes to a query at a stage time.
///
/// The single reading of what a clip answered with, so a value read and an
/// introspection query cannot disagree about it.
pub(crate) enum ClipAnswer {
    /// The set does not source the property, so weaker sources still may.
    Absent,
    /// The set owns the property but supplies no value at this time: it is
    /// inactive there, or the clip authored a block (spec 12.3.4.6). It answers
    /// all the same, so nothing weaker contributes.
    Blocked,
    /// The set supplied a value.
    Value(vt::Value),
}

impl ClipAnswer {
    /// What the set contributed, in the walk's shared vocabulary — the one
    /// place a clip answer is given its meaning, so a consumer decides only
    /// what to keep, never what "blocked" is.
    ///
    /// [`ValueState::Absent`] is the only state that leaves a weaker source a
    /// chance; the other two answer.
    pub(crate) fn value_state(&self) -> ValueState {
        match self {
            Self::Absent => ValueState::Absent,
            Self::Blocked => ValueState::Blocked,
            Self::Value(_) => ValueState::Present,
        }
    }

    /// The value the set supplied, if any.
    pub(crate) fn into_value(self) -> Option<vt::Value> {
        match self {
            Self::Value(value) => Some(value),
            Self::Absent | Self::Blocked => None,
        }
    }
}

impl ClipProbe<'_> {
    /// What the set contributes at `time`, resolved exactly as the value read
    /// resolves it.
    pub(crate) fn answer_at(&mut self, time: f64, interp: &dyn Interp) -> Result<ClipAnswer, QueryError> {
        match self
            .cache
            .value_in_set(self.graph, self.diagnostics, self.set, &self.query, time, interp)?
        {
            None => Ok(ClipAnswer::Absent),
            Some(value) if is_block(&value) => Ok(ClipAnswer::Blocked),
            Some(value) => Ok(ClipAnswer::Value(value)),
        }
    }

    /// Whether the set sources the property, and so answers a read of it at
    /// any numeric time with a value or a block.
    pub(crate) fn sources(&mut self) -> Result<bool, QueryError> {
        self.cache
            .sources_in_set(self.graph, self.diagnostics, self.set, &self.query)
    }

    /// What the set contributes to a query that names no time.
    pub(crate) fn answer_untimed(&mut self) -> Result<ValueState, QueryError> {
        self.cache
            .untimed_answer_in_set(self.graph, self.diagnostics, self.set, &self.query)
    }

    /// The stage sample times the set contributes, each with what the set
    /// supplies there. `None` when the set does not participate.
    pub(crate) fn stage_samples(&mut self) -> Result<Option<Vec<(f64, Supplied)>>, QueryError> {
        self.cache
            .stage_samples_in_set(self.graph, self.diagnostics, self.set, &self.query)
    }

    /// The site a property stack lists for the set at `time`, carrying the
    /// reaching site's own offset — a set is only reached at the layer that
    /// introduced it. `None` when the set does not source the property, and
    /// when the site is a manifest the stage synthesized.
    pub(crate) fn spec_record_at(
        &mut self,
        time: f64,
        offset: sdf::LayerOffset,
    ) -> Result<Option<SpecSiteRecord>, QueryError> {
        let site = self
            .cache
            .clip_spec_site_in_set(self.graph, self.diagnostics, self.set, &self.query, time)?;
        Ok(site.map(|(layer, path)| SpecSiteRecord::in_graph(self.graph, layer, path, offset)))
    }
}

/// Consumes the opinions the shared walk reaches, in strength order — the Rust
/// form of C++'s resolver concept.
///
/// Every hook borrows what it is handed and returns a [`Step`]; nothing is
/// cloned on the resolver's behalf, so a resolver that needs an owned copy
/// clones it itself. That is what lets a per-time read borrow a sample map
/// its layer lends.
pub(crate) trait OpinionResolver {
    /// Fires for every visited site before any field is probed, whether or not
    /// the site authors a value. The property stack answers here; the value
    /// resolvers leave it at the default.
    fn on_site(&mut self, _site: &OpinionSite<'_>) -> Step {
        Step::Continue
    }

    /// The strongest `timeSamples` map at this site, borrowed in the
    /// contributing layer's own time frame. Never called in
    /// [`ResolveMode::Default`].
    fn on_time_samples(&mut self, _samples: &sdf::TimeSampleMap, _site: &OpinionSite<'_>) -> Step {
        Step::Continue
    }

    /// The spline at this site, in the contributing layer's own time frame.
    /// A site that holds a sample map answers from that, and its spline is
    /// not offered. Never called in [`ResolveMode::Default`].
    fn on_spline(&mut self, _spline: &ts::Spline, _site: &OpinionSite<'_>) -> Step {
        Step::Continue
    }

    /// A `default` opinion at this site, in the layer's own time frame. Owned
    /// where the backend decoded it for this read, so a resolver that keeps
    /// the value takes it rather than copying it.
    fn on_default(&mut self, _value: Cow<'_, vt::Value>, _site: &OpinionSite<'_>) -> Step {
        Step::Continue
    }

    /// A `timeSamples` or `spline` opinion the walk will not resolve from,
    /// because [`ResolveMode::Default`] answers from `default` alone. It is
    /// still an authored opinion, which is all a resolver can learn about it
    /// here.
    ///
    /// Only a resolver that says so through
    /// [`wants_unresolved_samples`](Self::wants_unresolved_samples) is told.
    fn on_unresolved_samples(&mut self, _site: &OpinionSite<'_>) {}

    /// Whether a default-time walk still reads the `timeSamples` and the
    /// `spline` it will not resolve from, to report them through
    /// [`on_unresolved_samples`](Self::on_unresolved_samples).
    ///
    /// Reading a field costs what the backend charges to decode it — a whole
    /// sample map, for a format that stores one compressed — so a value read
    /// pays nothing for the opinions it is going to walk past. An
    /// introspection query that counts them opts in.
    fn wants_unresolved_samples(&self) -> bool {
        false
    }

    /// Whether the walk reads a site's `default` to offer it to
    /// [`on_default`](Self::on_default), or a block of it to
    /// [`on_withheld`](Self::on_withheld).
    ///
    /// A resolver that only records the sites it walks has no use for the
    /// value, which a crate decodes whole, and opts out. The walk then neither
    /// reads the field nor checks that it is there. It does not decode a
    /// malformed `default`, so does not report one, and a `default` does not
    /// count as the site's value opinion. Only a resolver whose
    /// [`claims_sites`](Self::claims_sites) is `false` opts out.
    fn reads_defaults(&self) -> bool {
        true
    }

    /// Returns the stage time this resolver interpolates `timeSamples` at.
    ///
    /// With a time, the map the walk hands
    /// [`on_time_samples`](Self::on_time_samples) holds the samples that
    /// bracket it and may hold no others
    /// ([`sdf::AbstractData::bracketing_samples`]), so such a resolver judges
    /// the map only by interpolating it at that time. The default is `None`,
    /// for a resolver that lists or keeps every sample; the walk then reads
    /// the whole map.
    fn sample_time(&self) -> Option<f64> {
        None
    }

    /// Returns whether the kinds of a `timeSamples` map's samples may answer
    /// this resolver at the next site, without the samples' values.
    ///
    /// The walk then reads the kinds of a map that holds samples and offers
    /// them to [`on_sample_kinds`](Self::on_sample_kinds); any other field it
    /// reads whole.
    fn reads_sample_kinds(&self) -> bool {
        false
    }

    /// Receives the kind of each sample of the `timeSamples` map at `site`,
    /// in time order, and answers from them, or returns `None` to be handed
    /// the map itself through [`on_time_samples`](Self::on_time_samples).
    /// Called only while [`reads_sample_kinds`](Self::reads_sample_kinds) is
    /// `true`, and never with no kinds.
    fn on_sample_kinds(&mut self, _kinds: &[vt::ValueKind], _site: &OpinionSite<'_>) -> Option<Step> {
        None
    }

    /// Whether the walk visits the layers that author no spec for the prim
    /// as well, each through [`on_site`](Self::on_site).
    ///
    /// A value read has nothing to find at one. A query about a site that
    /// may hold no spec yet needs the walk to come to it.
    fn visits_every_layer(&self) -> bool {
        false
    }

    /// An opinion that exists and withholds a value.
    ///
    /// The default is what withholding means to a value query: a blocked
    /// `default` answers, so resolution reverts to whatever follows the
    /// authored tiers, while a blocked `timeSamples` field withholds samples
    /// alone and the walk goes on. A resolver collecting every contributor
    /// overrides it.
    fn on_withheld(&mut self, kind: Withheld, _site: &OpinionSite<'_>) -> Step {
        match kind {
            Withheld::DefaultBlock => Step::Stop,
            Withheld::TimeSamplesFieldBlock => Step::Continue,
        }
    }

    /// Whether an authored opinion at a site is that site's one answer, so a
    /// clip set introduced there is not consulted as well — C++'s
    /// `bool *foundOpinion`, which every value resolver sets and
    /// `_PropertyStackResolver` deliberately never does, since it wants both
    /// the graph spec and the clip spec at a site that has both.
    fn claims_sites(&self) -> bool {
        true
    }

    /// What the resolver makes of an `asset` path in a value a clip set
    /// returns. Only a flattening read anchors rather than resolves.
    fn asset_mode(&self) -> AssetMode {
        AssetMode::Resolve
    }

    /// A value-clip set introduced at the site the walk has reached. The
    /// resolver asks `probe` for whatever it needs; returning
    /// [`Step::Continue`] walks on to the next set.
    fn on_clips(&mut self, _probe: &mut ClipProbe<'_>, _site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        Ok(Step::Continue)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    impl<F> Interp for F
    where
        F: Fn(Cow<'_, [(f64, vt::Value)]>, f64, sdf::LayerOffset) -> Option<vt::Value>,
    {
        fn evaluate(
            &self,
            samples: Cow<'_, [(f64, vt::Value)]>,
            time: f64,
            offset: sdf::LayerOffset,
        ) -> Option<vt::Value> {
            self(samples, time, offset)
        }
    }
}
