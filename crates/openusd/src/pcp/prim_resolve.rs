//! Value resolution over a composed [`PrimIndex`].
//!
//! These methods walk the prim's composition graph in strength order and apply
//! the per-field resolution rules (spec section 12). See the
//! [module-level docs](super) for the composition overview and
//! [`prim_graph`](super::prim_graph) for the underlying node arena.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::mem;

use rustc_hash::FxHashSet;

use crate::gf;
use crate::sdf::schema::FieldKey;
use crate::sdf::{self, LayerOffset, Path, Specifier};
use crate::vt::{self, Value};

use super::asset_resolve::{self, AssetMode, AssetSite};
use super::clip;
use super::diagnostics::Diagnostics;
use super::mapping::MapFunction;
use super::prim_graph::{ArcType, Node, SpecSite};
use super::prim_index::PrimIndex;
use super::value_resolve::{self, OpinionSite, Step};
use super::{LayerGraph, LayerId, LayerRead, LayerView, QueryError};

/// A single authored opinion surfaced by [`PrimIndex::opinions`].
///
/// One opinion is yielded per contributing layer of a node's layer stack, so a
/// per-site node fans out into one opinion per sublayer that authored the
/// field.
struct Opinion<'a> {
    /// The contributing node, strongest-to-weakest in the walk.
    node: Node<'a>,
    /// Id of the contributing layer, as yielded by
    /// [`SpecSite::layer`](super::prim_graph::SpecSite::layer) and used with
    /// [`LayerRead::layer`](super::LayerRead::layer) — not a position within
    /// the node's layer stack.
    layer: LayerId,
    /// The path queried in the contributing layer (the node path with the
    /// property suffix applied).
    query_path: Cow<'a, Path>,
    /// The authored value at `query_path`.
    value: Cow<'a, Value>,
    /// Effective time offset of the contributing layer to the root namespace
    /// (the node's arc offset with the layer's sublayer offset composed on
    /// top). Used to retime time samples and clip schedules.
    offset: LayerOffset,
}

impl Opinion<'_> {
    /// Maps this opinion's value into the stage's time frame through the
    /// contributing layer's offset
    /// ([`LayerOffset::apply_to_value`](sdf::LayerOffset::apply_to_value)). The
    /// value stays borrowed unless the offset actually retimes something in it.
    fn retimed(mut self) -> Self {
        if let Some(retimed) = self.offset.apply_to_value(&self.value) {
            self.value = Cow::Owned(retimed);
        }
        self
    }
}

/// The class targets that are instance targets, as the `(target, property)`
/// node-namespace pairs the target walk matches on.
pub(crate) type InstanceTargets = FxHashSet<(Path, Path)>;

/// A value being composed from sources in strength order.
///
/// Two value kinds read past the opinion that holds them: a dictionary merges
/// weaker dictionaries into itself (spec 12.2.5), and a path expression
/// substitutes each `%_` with what a weaker opinion holds (C++ registers
/// `SdfPathExpression`'s compose-over with generic value resolution). Every
/// other kind is whatever the strongest opinion says.
///
/// Sources fold in as a walk reaches them, strongest first, and the fold says
/// when the value can take nothing more — which is where the walk stops. The
/// walk decides what a source *is*: a field read composes one field across the
/// prim's nodes ([`PrimIndex::resolve_strongest`]), while an attribute's value
/// composes across the `timeSamples`, clip and `default` tiers of every site
/// ([`IndexCache::value_at`](super::IndexCache::value_at)) and `usd` closes
/// the result over the schema fallback.
pub(crate) struct Composing {
    value: Option<Value>,
}

/// What one source did to a [`Composing`] value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Folded {
    /// It composed in, and a weaker source could still change the result.
    Composed,
    /// It composed in and closed the value: nothing weaker can change it.
    Closed,
    /// Its kind does not compose with what is already there, so it changed
    /// nothing. A walk carries on to the next source it can reach.
    Skipped,
    /// It withholds the value from everything weaker (a `ValueBlock`), so
    /// there is nothing further to fold.
    Blocked,
}

impl Folded {
    /// How far the walk that folded this source goes on.
    ///
    /// A source that composed nothing has answered all the same, so the walk
    /// resumes at the next site rather than reading another tier of the one
    /// that just answered.
    pub(crate) fn step(self) -> Step {
        match self {
            Self::Composed | Self::Skipped => Step::NextSite,
            Self::Closed | Self::Blocked => Step::Stop,
        }
    }

    /// Whether the source became part of the value.
    pub(crate) fn composed(self) -> bool {
        matches!(self, Self::Composed | Self::Closed)
    }
}

impl Composing {
    /// Nothing composed yet.
    pub(crate) fn new() -> Self {
        Self { value: None }
    }

    /// A composition another walk left open, for the tier below it to finish.
    pub(crate) fn resumed(value: Value) -> Self {
        Self { value: Some(value) }
    }

    /// Whether any source has answered yet.
    pub(crate) fn is_empty(&self) -> bool {
        self.value.is_none()
    }

    /// Folds in one source's `value`, weaker than everything folded so far.
    ///
    /// `query_path` and `map_to_root` are what place a path expression in the
    /// root namespace: the node's own namespace is not the one the result is
    /// read in, and two nodes' expressions cannot compose until both are
    /// rooted.
    pub(crate) fn fold(&mut self, value: Value, query_path: &Path, map_to_root: &MapFunction) -> Folded {
        // The anchor is built inside the rooting, so only a source that turns
        // out to hold an expression pays for it. It is the query's prim with
        // its variant selections stripped: a variant selection is no pattern
        // prefix.
        self.compose(value, &|expr| {
            map_to_root.expression_to_target(expr.make_absolute(&query_path.prim_path().strip_variant_selections()))
        })
    }

    /// [`fold`](Self::fold) for a value already in the root namespace, which a
    /// schema fallback is: no node introduced it, so nothing translates it.
    pub(crate) fn fold_rooted(&mut self, value: Value) -> Folded {
        self.compose(value, &|expr| expr)
    }

    /// The shared fold: `root` places an expression in the root namespace,
    /// and every expression that enters the value goes through it — including
    /// one a `string` or `token` opinion spells, which is an expression like
    /// any other once it is read as one.
    fn compose(&mut self, value: Value, root: &dyn Fn(sdf::PathExpression) -> sdf::PathExpression) -> Folded {
        if value_resolve::is_block(&value) {
            return Folded::Blocked;
        }
        let Some(composed) = self.value.take() else {
            // The strongest source stands on its own; what it holds decides
            // whether anything weaker is read at all.
            let value = match value {
                Value::PathExpression(expr) => Value::PathExpression(root(expr)),
                // Array elements translate across arcs like the scalar form,
                // with no per-element weaker stack for a reference to draw on,
                // so only the strongest source's array is ever read.
                Value::PathExpressionVec(exprs) => Value::PathExpressionVec(exprs.into_iter().map(root).collect()),
                other => other,
            };
            let folded = match composes_over_weaker(&value) {
                true => Folded::Composed,
                false => Folded::Closed,
            };
            self.value = Some(value);
            return folded;
        };
        match (composed, value) {
            (Value::Dictionary(mut merged), Value::Dictionary(weaker)) => {
                merged.over(weaker);
                self.value = Some(Value::Dictionary(merged));
                Folded::Composed
            }
            // A string or token opinion reads as the expression it spells,
            // matching the schema-less reads collection queries accept.
            (Value::PathExpression(expr), weaker) => {
                let Some(weaker) = weaker.into_path_expression() else {
                    self.value = Some(Value::PathExpression(expr));
                    return Folded::Skipped;
                };
                let expr = expr.compose_over(&root(weaker));
                let folded = match expr.has_weaker_reference() {
                    true => Folded::Composed,
                    false => Folded::Closed,
                };
                self.value = Some(Value::PathExpression(expr));
                folded
            }
            (composed, _) => {
                self.value = Some(composed);
                Folded::Skipped
            }
        }
    }

    /// Whether a weaker source could still change the value.
    pub(crate) fn is_open(&self) -> bool {
        self.value.as_ref().is_some_and(composes_over_weaker)
    }

    /// The value as it stands, with its composition still open, for a caller
    /// whose own tier has a weaker opinion left to offer.
    pub(crate) fn into_open(self) -> Option<Value> {
        self.value
    }

    /// The finished value: a `%_` no source answered resolves to the empty
    /// expression, which is what keeps a composition token out of a resolved
    /// value (C++ composes the finished value over `VtBackground`).
    pub(crate) fn close(self) -> Option<Value> {
        self.value.map(close_value)
    }
}

/// A field composed by folding in its opinions one at a time, strongest
/// first, by a rule of its own.
pub(crate) trait FieldFold: Default {
    /// The field the fold composes.
    const KEY: FieldKey;

    /// Folds in the next weaker opinion. Returns whether a weaker one can
    /// still change the value.
    fn fold(&mut self, value: Cow<'_, Value>) -> bool;

    /// The composed value, `None` where no opinion answered.
    fn finish(self) -> Option<Value>;
}

/// Which of a property's specs answers a field every property spec
/// requires, `variability` or `custom` ([`sdf::property_fallback`]), and how
/// a spec's value is read.
///
/// Every property spec states such a field: the value it stores, or the
/// fallback where it stores none (`SdfLayer::HasField`). A spec of either
/// kind at the property's path answers, as C++ walks every spec there.
/// An attribute's `variability` is the weakest spec's (spec 12.2.3, C++
/// `_GetAttrVariabilityImpl`) and a relationship's the strongest spec's, as
/// for any other metadata field (C++ `_GetGeneralMetadataImpl`)
/// ([`of`](Self::of)). A property's `custom` metadata is the weakest spec's
/// (C++ `_GetPropCustomImpl`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RequiredRule {
    /// The strongest spec's value, as stored: generic metadata composition,
    /// and so a relationship's `variability`.
    Strongest,
    /// The weakest spec's value, as stored, a [`Value::ValueBlock`]
    /// included: C++ `GetMetadata` of an attribute's `variability` and of a
    /// property's `custom`.
    Weakest,
    /// The weakest spec's value read as the field's type (C++
    /// `UsdAttribute::GetVariability`, which reads through
    /// `HasField<SdfVariability>`): a spec that stores a block does not
    /// answer, one that stores another type answers the fallback, and a
    /// property whose every spec stores a block answers the fallback. The
    /// other rules answer any stored value as stored.
    WeakestTyped,
}

impl RequiredRule {
    /// The rule a property of kind `spec_type` composes its `field`
    /// metadata by: the strongest spec's for a relationship's `variability`,
    /// and the weakest spec's otherwise.
    pub(crate) fn of(field: FieldKey, spec_type: sdf::SpecType) -> Self {
        match (field, spec_type) {
            (FieldKey::Variability, sdf::SpecType::Relationship) => Self::Strongest,
            _ => Self::Weakest,
        }
    }

    /// The answer to `field` a spec that stores `stored` gives, or `None`
    /// where it does not answer.
    pub(crate) fn answer(self, field: &str, stored: Option<Cow<'_, Value>>) -> Option<Value> {
        let Some(stored) = stored else {
            return sdf::property_fallback(field);
        };
        match (self, stored.as_ref()) {
            (Self::WeakestTyped, Value::ValueBlock) => None,
            (Self::WeakestTyped, value) => {
                let fallback = sdf::property_fallback(field);
                match fallback
                    .as_ref()
                    .is_some_and(|f| mem::discriminant(f) == mem::discriminant(value))
                {
                    true => Some(stored.into_owned()),
                    false => fallback,
                }
            }
            _ => Some(stored.into_owned()),
        }
    }
}

/// `custom` composed per spec 12.2.4: `true` where any opinion is true, and
/// `false` where opinions are authored but none is (C++
/// `UsdStage::_IsCustom`). The fold reads past an opinion that holds no
/// bool, a [`Value::ValueBlock`] included.
#[derive(Debug, Default)]
pub(crate) struct AnyCustom {
    /// Whether a bool opinion was read.
    authored: bool,
    /// Whether a bool opinion was true.
    custom: bool,
}

impl FieldFold for AnyCustom {
    const KEY: FieldKey = FieldKey::Custom;

    fn fold(&mut self, value: Cow<'_, Value>) -> bool {
        if let Value::Bool(custom) = *value {
            self.authored = true;
            self.custom = custom;
        }
        !self.custom
    }

    fn finish(self) -> Option<Value> {
        self.authored.then_some(Value::Bool(self.custom))
    }
}

/// What a source supplies at one time, as far as composing it with a weaker
/// source goes.
///
/// A source is classified once, where it is read: what a composition does with
/// it then follows from the classification alone, so no later step re-derives
/// it from the value.
#[derive(Debug, Clone)]
pub(crate) enum Supplied {
    /// A value a composition reads: an expression, the text that spells one,
    /// or a dictionary. Carried in the root namespace, since what it holds
    /// decides both whether it contributes and whether anything weaker does.
    Composable(Value),
    /// A value no composition reads. Only its presence matters, so it is never
    /// copied — which is what keeps a query about times off the values of
    /// animated geometry.
    Opaque,
    /// The value is withheld from here down.
    Blocked,
}

impl Supplied {
    /// What `value`, authored at a site `root` places in the root namespace,
    /// supplies.
    pub(crate) fn classify(value: &Value, root: &dyn Fn(Value) -> Value) -> Self {
        if value_resolve::is_block(value) {
            return Self::Blocked;
        }
        match reads_into_composition(value) {
            true => Self::Composable(root(value.clone())),
            false => Self::Opaque,
        }
    }

    /// What a value of `kind` supplies, where the kind alone says so. `None`
    /// for a kind composition reads, which [`classify`](Self::classify) judges
    /// from the value.
    pub(crate) fn of_kind(kind: vt::ValueKind) -> Option<Self> {
        match kind {
            kind if value_resolve::is_block_kind(kind) => Some(Self::Blocked),
            // A string or a token may spell an expression.
            kind if kind_rewrites(kind) || matches!(kind, vt::ValueKind::String | vt::ValueKind::Token) => None,
            _ => Some(Self::Opaque),
        }
    }
}

/// A composition as it stands at one time.
#[derive(Debug, Clone)]
pub(crate) enum Composed {
    /// The value here, which a weaker source can still change.
    Open(Value),
    /// Nothing weaker can change the value here — because the composition
    /// finished, because a source withheld it, or because there was never a
    /// composition to begin with.
    Closed,
}

impl Composed {
    /// What one source alone composes to.
    pub(crate) fn source(supplied: &Supplied) -> Self {
        let Supplied::Composable(value) = supplied else {
            return Self::Closed;
        };
        match composes_over_weaker(value) {
            true => Self::Open(value.clone()),
            false => Self::Closed,
        }
    }

    /// Whether a weaker source can still change the value here.
    pub(crate) fn is_open(&self) -> bool {
        matches!(self, Self::Open(_))
    }

    /// This composition with what a weaker source supplies folded in.
    ///
    /// The three answers the fold gives are the three a weaker source can have
    /// here: it contributes — closing the composition or leaving it open —
    /// it is passed over, or it withholds the value from everything weaker.
    fn over(self, weaker: &Supplied) -> Self {
        let Self::Open(value) = self else {
            return Self::Closed;
        };
        let weaker = match weaker {
            // Nothing contributes past a withheld value.
            Supplied::Blocked => return Self::Closed,
            // A value no composition reads changes nothing and ends nothing.
            Supplied::Opaque => return Self::Open(value),
            Supplied::Composable(weaker) => weaker,
        };
        let mut composing = Composing::resumed(value);
        let folded = composing.fold_rooted(weaker.clone());
        match (folded, composing.into_open()) {
            // A source the composition passed over changed nothing, so what
            // was open before it still is.
            (Folded::Composed | Folded::Skipped, Some(value)) => Self::Open(value),
            _ => Self::Closed,
        }
    }
}

/// A value as a function of stage time: what it is at each time it can change
/// at, and what it is at every other time.
///
/// Sources and compositions are both read this way, so one composition rule
/// answers for both. C++ composes the same series pairwise, through
/// `SdfComposeTimeSampleSeries`.
#[derive(Debug, Clone)]
pub(crate) struct Series<T> {
    /// What a source naming no time of its own supplies — a `default`, the
    /// schema fallback — which is the value at every time no entry speaks for.
    held: Option<T>,
    /// Ascending in stage time, one entry per time a source authored a value
    /// at. A time is an authored one whatever its value: an infinite key is a
    /// sample like any other, and is reported as one.
    entries: Vec<(f64, T)>,
}

impl<T> Default for Series<T> {
    fn default() -> Self {
        Self {
            held: None,
            entries: Vec::new(),
        }
    }
}

impl<T> Series<T> {
    /// The series a source holding one value at every time contributes, which
    /// is what a `default` is.
    pub(crate) fn held(value: T) -> Self {
        Self {
            held: Some(value),
            entries: Vec::new(),
        }
    }

    /// The series a source authoring a value per time contributes. Times are
    /// in stage time; any order is accepted.
    pub(crate) fn sampled(entries: impl IntoIterator<Item = (f64, T)>) -> Self {
        let mut entries: Vec<_> = entries.into_iter().collect();
        entries.sort_by(|(a, _), (b, _)| a.total_cmp(b));
        Self { held: None, entries }
    }

    /// Whether any source has contributed yet.
    pub(crate) fn is_empty(&self) -> bool {
        self.held.is_none() && self.entries.is_empty()
    }

    /// The times the value can change at, ascending. A source that holds at
    /// every time names none of its own.
    pub(crate) fn times(&self) -> impl Iterator<Item = f64> + '_ {
        self.entries.iter().map(|(time, _)| *time)
    }

    /// Everything the series holds, entries and the held value alike.
    fn values(&self) -> impl Iterator<Item = &T> {
        self.held.iter().chain(self.entries.iter().map(|(_, value)| value))
    }

    /// This series read through `f`.
    fn map<U>(&self, f: impl Fn(&T) -> U) -> Series<U> {
        Series {
            held: self.held.as_ref().map(&f),
            entries: self.entries.iter().map(|(time, value)| (*time, f(value))).collect(),
        }
    }

    /// What this series holds at `time`: the last entry authored at or before
    /// it, or the first, since a sample holds backwards from where it begins.
    /// A source that names no time holds its one value everywhere.
    fn at(&self, time: f64) -> Option<&T> {
        if self.entries.is_empty() {
            return self.held.as_ref();
        }
        let index = self.entries.partition_point(|(at, _)| *at <= time);
        Some(&self.entries[index.saturating_sub(1)].1)
    }
}

impl Series<Composed> {
    /// Whether a weaker source could still change the value at some time.
    pub(crate) fn is_open(&self) -> bool {
        self.values().any(Composed::is_open)
    }

    /// Composes what a weaker source supplies into this one, which every time
    /// in either now answers from.
    pub(crate) fn fold(&mut self, weaker: &Series<Supplied>) {
        if weaker.is_empty() {
            return;
        }
        if self.is_empty() {
            *self = weaker.map(Composed::source);
            return;
        }
        // Neither names a time, so one value answers at every one.
        if self.entries.is_empty() && weaker.entries.is_empty() {
            self.held = self
                .held
                .take()
                .zip(weaker.held.as_ref())
                .map(|(composed, weaker)| composed.over(weaker));
            return;
        }
        let mut times: Vec<_> = self.times().chain(weaker.times()).collect();
        times.sort_by(f64::total_cmp);
        times.dedup();
        self.entries = times
            .into_iter()
            .map(|time| {
                let composed = match (self.at(time), weaker.at(time)) {
                    (Some(composed), Some(weaker)) => composed.clone().over(weaker),
                    (Some(composed), None) => composed.clone(),
                    (None, Some(weaker)) => Composed::source(weaker),
                    (None, None) => Composed::Closed,
                };
                (time, composed)
            })
            .collect();
        // Every time either side names is an entry now, and a value holds
        // outside its own times, so nothing is left for a held value to say.
        self.held = None;
    }
}

/// `value` placed in the root namespace as the site that authored it puts it
/// there — what [`Composing::fold`] does before composing one, exposed for a
/// caller that builds a [`Composed`] of its own.
pub(crate) fn rooted_at(value: Value, site: &OpinionSite<'_>) -> Value {
    let mut composing = Composing::new();
    composing.fold(value, &site.query_path, site.node.map_to_root());
    composing.into_open().unwrap_or(Value::ValueBlock)
}

/// Whether a composition would read a value of this kind at all — as one that
/// composes, or as one a composing value draws on. A kind it would pass over
/// is never carried past the source that authored it.
pub(crate) fn reads_into_composition(value: &Value) -> bool {
    kind_rewrites(vt::ValueKind::from(value)) || value.as_path_expression().is_some()
}

/// Whether composition reports a value of `kind` as something other than
/// what the site authored: it merges weaker opinions into it, or places its
/// paths in the root namespace.
///
/// A kind composition leaves alone is exactly what the site that authored it
/// holds, so a reader that has that is holding the composed value already —
/// which is what lets one be replayed from its layer. Every kind
/// [`composes_over_weaker`] accepts is one of these.
pub(crate) fn kind_rewrites(kind: vt::ValueKind) -> bool {
    matches!(
        kind,
        vt::ValueKind::Dictionary | vt::ValueKind::PathExpression | vt::ValueKind::PathExpressionVec
    )
}

/// Whether a value keeps reading past the opinion that holds it, composing
/// weaker opinions in — the kinds a weaker source can still change.
pub(crate) fn composes_over_weaker(value: &Value) -> bool {
    match value {
        Value::Dictionary(_) => true,
        Value::PathExpression(expr) => expr.has_weaker_reference(),
        _ => false,
    }
}

/// `value` with every weaker reference it still holds resolved to the empty
/// expression.
fn close_value(value: Value) -> Value {
    let close = |expr: sdf::PathExpression| expr.compose_over(&sdf::PathExpression::nothing());
    match value {
        Value::PathExpression(expr) => Value::PathExpression(close(expr)),
        Value::PathExpressionVec(exprs) => Value::PathExpressionVec(exprs.into_iter().map(close).collect()),
        other => other,
    }
}

/// A live contributing spec site: a [`SpecSite`]
/// whose node still contributes opinions (inert and culled nodes filtered out),
/// paired with the path to query in the contributing layer. The shared output
/// of [`PrimIndex::contributing_sites`], so [`opinions`](PrimIndex::opinions)
/// and [`opinions_in_layer_time`](PrimIndex::opinions_in_layer_time) apply the
/// same node filter and query-path resolution and cannot drift.
struct ContributingSite<'a> {
    /// The contributing node, strongest-to-weakest in the walk.
    node: Node<'a>,
    /// Id of the contributing layer (see [`Opinion::layer`]).
    layer: LayerId,
    /// Effective time offset of the contributing layer to the root namespace,
    /// taken precomputed from the spec stack (see [`Opinion::offset`]).
    offset: LayerOffset,
    /// The path queried in the contributing layer (the node path with the
    /// property suffix applied).
    query_path: Cow<'a, Path>,
}

/// Why a relationship/connection target was dropped during target composition.
pub(crate) enum InvalidTargetKind {
    /// The target does not translate through its arc's domain (C++
    /// `PcpErrorInvalidExternalTargetPath`): a path outside the arc, or a class
    /// node's own instance image.
    External,
    /// The target translates but, authored in a class, names a *different*
    /// instance of that class (C++ `PcpErrorInvalidInstanceTargetPath`).
    Instance,
}

/// A relationship/connection target dropped during target composition (C++
/// `PcpBuildFilteredTargetIndex`'s invalid-target reporting). Carries the
/// node-namespace paths and arc context the diagnostic names. One node's
/// invalid contribution does not affect another's: the path is dropped from the
/// contributing node's list-op only, so a valid stronger opinion for the same
/// path survives.
pub(crate) struct InvalidTarget {
    /// Whether the drop is an out-of-scope or an instance-target error.
    pub kind: InvalidTargetKind,
    /// The dropped target/connection path, in the contributing node's
    /// namespace.
    pub target: Path,
    /// The owning property path, in the contributing node's namespace.
    pub property: Path,
    /// Global index of the layer that authored the target.
    pub layer: LayerId,
    /// The arc the target was authored across (selects the "reference" /
    /// "inherit" / … phrasing in the external message).
    pub arc: ArcType,
    /// The prim, in root namespace, where that arc is introduced (external
    /// message's arc root).
    pub arc_root: Path,
    /// The composed (root-namespace) target, for an `Instance` drop. A `delete`
    /// of this composed path retracts the error (C++
    /// `_RemoveTargetPathErrorsForPath`); `None` for an `External` drop, which
    /// a delete never matches.
    pub composed: Option<Path>,
}

impl PrimIndex {
    /// Resolves a field across the composition graph.
    ///
    /// Most fields use strongest-opinion-wins (spec 12.2). Five field classes
    /// have special rules:
    ///
    /// - `specifier`: precedence by `def`/`class`/`over` with direct-inherit
    ///   handling
    /// - `variability`: by the rule of the strongest spec's kind, the weakest
    ///   spec's for an attribute and the strongest spec's for a relationship
    ///   ([`RequiredRule::of`])
    /// - `custom`: any-true (logical OR across all authored opinions,
    ///   [`AnyCustom`])
    /// - dictionaries: recursive merge of stronger and weaker dictionary
    ///   opinions
    /// - list ops: list edits folded across all contributing opinions (12.2.6),
    ///   for the fields [`sdf::folds_list_ops`] accepts — a field composed by
    ///   dedicated machinery (arcs, targets, clips, values) keeps its raw
    ///   strongest opinion here
    /// - path expressions: `%_` weaker references composed across opinions,
    ///   each mapped into the root namespace through its node
    ///
    /// When `prop_suffix` is `None`, queries use the node's path directly
    /// (zero-copy). When `Some`, appends the suffix to form a property path for
    /// each node. A [`Value::ValueBlock`] blocks opinions from weaker layers,
    /// except in `custom`, where it is no opinion, and in `variability`,
    /// where it is the value when the spec that answers stores it.
    ///
    /// A composition the layer stack could not finish comes back open, for
    /// [`Composing::close`] to settle against whatever the tier below offers.
    ///
    /// `assets` and `errors` are as [`Self::resolve_strongest`] takes them.
    pub(crate) fn resolve_field(
        &self,
        field: &str,
        stack: &LayerView<'_>,
        prop_suffix: Option<&str>,
        assets: AssetMode,
        errors: &mut Diagnostics,
    ) -> Result<Option<Value>, QueryError> {
        self.compose_field(field, stack.shared(), prop_suffix, asset_step(stack, assets, errors))
    }

    /// [`resolve_field`](Self::resolve_field) of a prim's own `field` under
    /// [`AssetMode::Resolve`], for a field whose opinions hold no
    /// `asset`-typed value, such as `active`, `specifier`, `payload` or
    /// `instanceable`: it reads only the layers' content, so it runs on any
    /// thread. `None` when an opinion the read reaches holds an `asset`-typed
    /// value anyway, which only `resolve_field` evaluates and reports on.
    pub(crate) fn resolve_plain(
        &self,
        field: &str,
        layers: LayerRead<'_>,
    ) -> Option<Result<Option<Value>, QueryError>> {
        let mut plain = true;
        let composed = self.compose_field(field, layers, None, |value, _, _, _| {
            plain &= !AssetMode::Resolve.reaches(&value);
            value
        });
        plain.then_some(composed)
    }

    /// The field resolution [`resolve_field`](Self::resolve_field) and
    /// [`resolve_plain`](Self::resolve_plain) share, each opinion's value
    /// passed through `assets` before it composes.
    fn compose_field(
        &self,
        field: &str,
        layers: LayerRead<'_>,
        prop_suffix: Option<&str>,
        mut assets: impl FnMut(Value, &Node<'_>, LayerId, &Path) -> Value,
    ) -> Result<Option<Value>, QueryError> {
        if field == FieldKey::Specifier.as_str() {
            return self.resolve_specifier(layers, prop_suffix);
        }
        if field == FieldKey::Variability.as_str() {
            // A field read names no handle, so the strongest spec's kind
            // chooses the rule; a relationship's strongest spec is its answer.
            let strongest = self.live_spec_sites().find_map(|(site, node)| {
                let path = Self::query_path(node, prop_suffix);
                let data = layers.layer(site.layer).data();
                property_kind(data, &path).map(|kind| (kind, data, path))
            });
            return match strongest {
                None => Ok(None),
                Some((kind, data, path)) => match RequiredRule::of(FieldKey::Variability, kind) {
                    RequiredRule::Strongest => Ok(RequiredRule::Strongest.answer(field, data.try_field(&path, field)?)),
                    rule => self.required_field(layers, prop_suffix, field, rule),
                },
            };
        }
        if field == FieldKey::Custom.as_str() {
            return self.fold_field::<AnyCustom>(layers, prop_suffix);
        }
        if field == FieldKey::TimeSamples.as_str() {
            return Ok(self.resolve_time_samples(layers, prop_suffix)?.map(Value::TimeSamples));
        }
        let composed = match self.compose_strongest(field, layers, prop_suffix, &mut assets)? {
            Some(strongest) if sdf::folds_list_ops(field) => {
                Some(self.resolve_list_op(field, layers, prop_suffix, strongest)?)
            }
            other => other,
        };
        // A field read has no tier under the nodes to offer a weakest opinion,
        // so a composition they left open closes here.
        Ok(composed.map(close_value))
    }

    /// Folds a list-op-valued field across every contributing opinion into a
    /// baked explicit list op, so any field authored as a list op composes by
    /// list-edit folding (spec 12.2.6) — the dispatch C++
    /// `UsdStage::_GetGeneralMetadataImpl` performs through `_IsListOpValue`
    /// before `_GetListOpMetadataImpl` bakes the result.
    ///
    /// `strongest` is the field's already-resolved strongest opinion: its
    /// variant decides the element type, and a non-list-op value passes
    /// through unchanged. A value block stops weaker opinions while preserving
    /// the stronger composed edits.
    // TODO: a non-conformant backend may store a list-op field as a plain vec
    // (`apiSchemas` as `Value::TokenVec`). Opinions whose variant differs from
    // the strongest opinion's are skipped here; coercing them instead needs a
    // schema-aware decode step in the USDC reader (and any other backend) so a
    // list-op field is always produced as a list-op value.
    //
    // TODO(perf): the strongest opinion is materialized only for its variant
    // here, and the fold walk re-reads the sites the strongest pass already
    // visited. Peeking the borrowed discriminant before owning would resolve
    // a list-op field in one walk.
    fn resolve_list_op(
        &self,
        field: &str,
        layers: LayerRead<'_>,
        prop_suffix: Option<&str>,
        strongest: Value,
    ) -> Result<Value, QueryError> {
        macro_rules! fold {
            ($variant:ident) => {{
                let mut ops = Vec::new();
                for opinion in self.opinions(field, layers, prop_suffix) {
                    match opinion?.value.into_owned() {
                        Value::ValueBlock => break,
                        Value::$variant(op) => {
                            // An explicit opinion replaces everything weaker,
                            // so the walk stops with it.
                            let explicit = op.is_explicit();
                            ops.push(op);
                            if explicit {
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                Value::$variant(sdf::ListOp::explicit(sdf::ListOp::compose_all(&ops)))
            }};
        }

        Ok(match strongest {
            Value::TokenListOp(_) => fold!(TokenListOp),
            Value::StringListOp(_) => fold!(StringListOp),
            Value::PathListOp(_) => fold!(PathListOp),
            Value::ReferenceListOp(_) => fold!(ReferenceListOp),
            Value::PayloadListOp(_) => fold!(PayloadListOp),
            Value::IntListOp(_) => fold!(IntListOp),
            Value::Int64ListOp(_) => fold!(Int64ListOp),
            Value::UIntListOp(_) => fold!(UIntListOp),
            Value::UInt64ListOp(_) => fold!(UInt64ListOp),
            Value::UnregisteredValueListOp(_) => fold!(UnregisteredValueListOp),
            // `apiSchemas` is declared token-list-op by the core schema, so it
            // folds even when a non-conformant backend stored the strongest
            // opinion as a plain vec: the ill-typed opinion is skipped and the
            // conformant edits still compose (see the TODO above).
            _ if field == FieldKey::ApiSchemas.as_str() => fold!(TokenListOp),
            other => other,
        })
    }

    /// Resolves a path-list-op field (relationship targets / attribute
    /// connections), also returning the targets dropped during composition (C++
    /// `PcpBuildFilteredTargetIndex` / `_PathTranslateCallback`).
    ///
    /// Each authored target is translated to the root namespace through its
    /// contributing node's map (C++ `PcpTranslatePathFromNodeToRoot`). A target
    /// that does not translate is dropped as
    /// [`External`](InvalidTargetKind::External); a target whose
    /// `(target, property)` is in `instance_targets` (a class target naming a
    /// different instance of that class, precomputed cross-prim by the cache)
    /// is dropped as [`Instance`](InvalidTargetKind::Instance). Both drops
    /// apply to the contributing node's list-op only, so a valid stronger
    /// opinion for the same path survives the merge. A `delete` of a composed
    /// path retracts a matching `Instance` error (C++
    /// `_RemoveTargetPathErrorsForPath`).
    pub(crate) fn resolve_path_list_op_validated(
        &self,
        field: FieldKey,
        stack: &LayerView<'_>,
        prop_suffix: Option<&str>,
        instance_targets: &InstanceTargets,
    ) -> Result<(Vec<Path>, Vec<InvalidTarget>), QueryError> {
        let mut ops = Vec::new();
        let mut invalid = Vec::new();
        let mut deleted_composed = sdf::PathSet::default();
        // An explicit opinion replaces everything weaker, so weaker opinions
        // never contribute and are not validated — only their stronger
        // survivors are.
        let mut seen_explicit = false;
        for opinion in self.opinions(field.as_str(), stack.shared(), prop_suffix) {
            let Opinion {
                node,
                layer,
                query_path,
                value,
                ..
            } = opinion?;
            let list_op = match value.into_owned() {
                Value::ValueBlock => break,
                Value::PathListOp(op) => op,
                Value::PathVec(paths) => sdf::PathListOp::explicit(paths),
                _ => continue,
            };
            let is_explicit = list_op.is_explicit();
            // The node's map to the root namespace (C++
            // `PcpNodeRef::GetMapToRoot`).
            let map = node.map_to_root();
            let arc = node.arc();
            let arc_root = node
                .parent()
                .map_or_else(Path::abs_root, |p| self.node(p).path().clone());
            let report = !seen_explicit;
            // Translate one authored target, dropping (and recording, when not
            // shadowed) an out-of-scope or instance target.
            let mut authored = |path: Path| {
                let absolute = absolute_target(&query_path, &path);
                let mapped = map.translate_to_target(&absolute);
                let (kind, composed) = match &mapped {
                    Some(t) if instance_targets.contains(&(absolute.clone(), query_path.as_ref().clone())) => {
                        (InvalidTargetKind::Instance, Some(t.clone()))
                    }
                    Some(_) => return mapped,
                    None => (InvalidTargetKind::External, None),
                };
                if report {
                    invalid.push(InvalidTarget {
                        kind,
                        target: absolute,
                        property: query_path.as_ref().clone(),
                        layer,
                        arc,
                        arc_root: arc_root.clone(),
                        composed,
                    });
                }
                None
            };
            let op = list_op.convert(|ty, path| {
                if ty.contributes() {
                    return authored(path);
                }
                // Deletes and reorders translate silently; a deleted composed
                // path also retracts a matching instance error below.
                let mapped = map.translate_to_target(&absolute_target(&query_path, &path));
                if ty == sdf::ListOpType::Deleted
                    && let Some(deleted) = &mapped
                {
                    deleted_composed.insert(deleted.clone());
                }
                mapped
            });
            seen_explicit |= is_explicit;
            ops.push(op);
        }
        // A delete of a composed target retracts the instance error for it (C++
        // `_RemoveTargetPathErrorsForPath`); an external drop has no composed
        // path and is never matched.
        invalid.retain(|inv| inv.composed.as_ref().is_none_or(|c| !deleted_composed.contains(c)));
        Ok((sdf::ListOp::compose_all(&ops), invalid))
    }

    /// Collects the field's path-list-op opinions across the composition graph,
    /// strongest first, each translated into the stage root namespace. A bare
    /// `PathVec` (no list-op envelope) is treated as an explicit replacement of
    /// weaker opinions; a `ValueBlock` stops the walk. Shared by
    /// [`resolve_path_list_op_validated`](Self::resolve_path_list_op_validated)
    /// and
    /// [`resolve_path_list_op_deleted`](Self::resolve_path_list_op_deleted).
    fn collect_path_list_ops(
        &self,
        field: FieldKey,
        stack: &LayerView<'_>,
        prop_suffix: Option<&str>,
    ) -> Result<Vec<sdf::PathListOp>, QueryError> {
        let field = field.as_str();
        let mut ops = Vec::new();
        for opinion in self.opinions(field, stack.shared(), prop_suffix) {
            let Opinion {
                node,
                query_path,
                value,
                ..
            } = opinion?;
            let list_op = match value.into_owned() {
                Value::ValueBlock => break,
                Value::PathListOp(op) => op,
                Value::PathVec(paths) => sdf::PathListOp::explicit(paths),
                _ => continue,
            };
            ops.push(Self::map_path_list_op_to_root(list_op, &query_path, node.map_to_root()));
        }
        Ok(ops)
    }

    /// Resolves the deleted target/connection paths of a path-list-op field:
    /// every mappable, non-empty path named in a `delete` operation across the
    /// property stack, in weak-to-strong application order (C++
    /// `PcpBuildFilteredTargetIndex`'s `deletedPaths` out-param). An explicit
    /// opinion overwrites the composed result, so it clears the accumulated
    /// deletions, matching the C++ `IsExplicit()` clear.
    pub(crate) fn resolve_path_list_op_deleted(
        &self,
        field: FieldKey,
        stack: &LayerView<'_>,
        prop_suffix: Option<&str>,
    ) -> Result<Vec<Path>, QueryError> {
        // `collect_path_list_ops` yields strongest first; deletions accumulate
        // as the C++ applies them, weakest to strongest, and an explicit
        // opinion clears the accumulated deletions.
        let ops = self.collect_path_list_ops(field, stack, prop_suffix)?;
        let mut deleted = Vec::new();
        for op in ops.iter().rev() {
            // An explicit opinion fully replaces the composed result and
            // carries no residual deletions (C++ `IsExplicit()`; see
            // `ListOp::combined_with`), so it discards weaker deletions and
            // contributes none of its own.
            if op.is_explicit() {
                deleted.clear();
                continue;
            }
            deleted.extend(op.deleted_items().iter().cloned());
        }
        Ok(deleted)
    }

    /// Translate a path-list-op opinion from one contributing node into the
    /// composed stage namespace before list-op composition.
    ///
    /// Every bucket must be translated, not just contributed values: delete
    /// and reorder opinions only work when they compare against weaker items
    /// in the same namespace. Unmappable paths are dropped, matching a
    /// namespace map whose source domain does not include the authored target.
    fn map_path_list_op_to_root(op: sdf::PathListOp, anchor: &Path, map: &MapFunction) -> sdf::PathListOp {
        op.convert(|_, path| {
            // List-op targets are authored in the contributing node's
            // namespace; compose them only after translating to the stage
            // root namespace so deletes and reorders compare like-for-like
            // across layers and arcs. A variant-qualified anchor makes the
            // absolute form carry a selection, which map functions never do,
            // so it is stripped before mapping (as `translate_to_target` does
            // internally).
            let mut absolute = absolute_target(anchor, &path);
            if absolute.has_variant_selection() {
                absolute = absolute.strip_variant_selections();
            }
            map.map_source_to_target(&absolute)
        })
    }

    /// Builds the query path for a node, applying `prop_suffix` if given.
    /// Borrows the node's path when no suffix is needed (zero-copy).
    ///
    /// The suffix comes from an already-validated property path and the node
    /// path from the composed graph, so appending one to the other needs no
    /// re-validation.
    pub(super) fn query_path<'a>(node: Node<'a>, prop_suffix: Option<&str>) -> Cow<'a, Path> {
        match prop_suffix {
            Some(suffix) => Cow::Owned(Path::from_string_unchecked([node.path().as_str(), suffix].concat())),
            None => Cow::Borrowed(node.path()),
        }
    }

    /// Iterates the live contributing spec sites in strength order, strongest
    /// first — each [`live_spec_sites`](Self::live_spec_sites) entry paired
    /// with its query path. The shared query-path resolution behind both
    /// [`opinions`](Self::opinions) and
    /// [`opinions_in_layer_time`](Self::opinions_in_layer_time), so the two
    /// cannot drift.
    fn contributing_sites<'a>(
        &'a self,
        prop_suffix: Option<&'a str>,
    ) -> impl Iterator<Item = Result<ContributingSite<'a>, QueryError>> + 'a {
        self.live_spec_sites().map(move |(site, node)| {
            Ok(ContributingSite {
                node,
                layer: site.layer,
                offset: site.offset,
                query_path: Self::query_path(node, prop_suffix),
            })
        })
    }

    /// Iterates the opinions for `field` across the composition graph,
    /// strongest to weakest, each value mapped into the stage's time frame by
    /// the contributing layer's offset — C++ transforms a field value the
    /// moment it is read from its layer, before composing it
    /// (`_FieldValueToStageXf` in `ConsumeAuthored`), so a `timecode` merges
    /// and compares against weaker opinions in the one frame every consumer
    /// resolves in.
    ///
    /// A consumer that does its own retiming from
    /// [`Opinion::offset`](Opinion::offset) reads
    /// [`opinions_in_layer_time`](Self::opinions_in_layer_time) instead.
    fn opinions<'a>(
        &'a self,
        field: &'a str,
        layers: LayerRead<'a>,
        prop_suffix: Option<&'a str>,
    ) -> impl Iterator<Item = Result<Opinion<'a>, QueryError>> + 'a {
        self.opinions_in_layer_time(field, layers, prop_suffix)
            .map(|opinion| opinion.map(Opinion::retimed))
    }

    /// Iterates the authored opinions for `field` across the composition graph,
    /// strongest to weakest, each value exactly as its layer holds it — in that
    /// layer's own time frame — and skipping sites with no opinion for `field`.
    /// Reads the memoized spec stack through
    /// [`contributing_sites`](Self::contributing_sites), so each site's
    /// contributing layer and root-namespace offset are already resolved; only
    /// the `try_field` for this `field` happens per query.
    fn opinions_in_layer_time<'a>(
        &'a self,
        field: &'a str,
        layers: LayerRead<'a>,
        prop_suffix: Option<&'a str>,
    ) -> impl Iterator<Item = Result<Opinion<'a>, QueryError>> + 'a {
        self.contributing_sites(prop_suffix).filter_map(move |site| {
            let site = match site {
                Ok(site) => site,
                Err(err) => return Some(Err(err)),
            };
            match layers.layer(site.layer).data().try_field(&site.query_path, field) {
                Ok(Some(value)) => Some(Ok(Opinion {
                    node: site.node,
                    layer: site.layer,
                    query_path: site.query_path,
                    value,
                    offset: site.offset,
                })),
                Ok(None) => None,
                Err(err) => Some(Err(err.into())),
            }
        })
    }

    /// Composes a field across the prim's nodes, strongest to weakest.
    ///
    /// Each node's opinion folds into a [`Composing`] value, so a dictionary
    /// merges weaker dictionaries and a path expression substitutes its `%_`
    /// with what weaker opinions hold; every other kind is the strongest
    /// opinion alone. A [`Value::ValueBlock`] withholds the value from
    /// everything weaker, which for the strongest opinion means no value at
    /// all.
    ///
    /// A `%_` that outlives the nodes is left in the value for the caller's
    /// own weakest tier to answer: [`PrimIndex::resolve_field`] has none and
    /// closes it, while `usd` first offers the schema fallback.
    ///
    /// Each opinion's `asset` paths are taken as `assets` says, against the
    /// layer that authored it, before the opinion folds in, so an entry a
    /// weaker dictionary contributes keeps its own anchor (C++
    /// `MetadataValueComposer::ConsumeAuthored`). An expression that fails to
    /// evaluate is recorded in `errors`.
    pub(crate) fn resolve_strongest(
        &self,
        field: &str,
        stack: &LayerView<'_>,
        prop_suffix: Option<&str>,
        assets: AssetMode,
        errors: &mut Diagnostics,
    ) -> Result<Option<Value>, QueryError> {
        self.compose_strongest(
            field,
            stack.shared(),
            prop_suffix,
            &mut asset_step(stack, assets, errors),
        )
    }

    /// [`resolve_strongest`](Self::resolve_strongest) over `layers`, each
    /// opinion's value passed through `assets`, with the node, layer and
    /// path that authored it, before it folds in.
    fn compose_strongest(
        &self,
        field: &str,
        layers: LayerRead<'_>,
        prop_suffix: Option<&str>,
        assets: &mut impl FnMut(Value, &Node<'_>, LayerId, &Path) -> Value,
    ) -> Result<Option<Value>, QueryError> {
        let mut composing = Composing::new();
        for opinion in self.opinions(field, layers, prop_suffix) {
            let opinion = opinion?;
            let anchor = opinion.query_path.prim_path();
            let value = assets(
                opinion.value.into_owned(),
                &opinion.node,
                opinion.layer,
                &opinion.query_path,
            );
            let folded = composing.fold(value, &anchor, opinion.node.map_to_root());
            if folded.step().stop() {
                break;
            }
        }
        Ok(composing.into_open())
    }

    /// Resolves `timeSamples` across the composition graph, applying each
    /// node's effective layer offset (spec 12.3.2.1) so authored layer time is
    /// mapped to stage time.
    ///
    /// Walks nodes strongest-to-weakest and returns the first node that authors
    /// time samples, retimed by that node's `map_to_root` offset. A
    /// [`Value::ValueBlock`] blocks weaker layers, matching
    /// [`Self::resolve_strongest`].
    ///
    /// Unlike generic fields, time samples never merge across nodes: the
    /// strongest authored opinion wins as a whole.
    pub(crate) fn resolve_time_samples(
        &self,
        layers: LayerRead<'_>,
        prop_suffix: Option<&str>,
    ) -> Result<Option<sdf::TimeSampleMap>, QueryError> {
        self.first_time_samples(layers, prop_suffix, |map, opinion| {
            let mut samples = map.clone();
            opinion.offset.apply_to_samples(&mut samples);
            samples
        })
    }

    /// Walks `timeSamples` opinions strongest-to-weakest and applies `extract`
    /// to the first authored map, borrowed rather than cloned, paired with its
    /// layer `offset` and the [`AssetSite`] it came from. A `ValueBlock` blocks
    /// weaker layers and yields `Ok(None)`, as does the absence of any opinion.
    /// The winning opinion is handed to `extract` whole so it can describe its
    /// own [`AssetSite`] — which is what lets a sampled `asset` value be
    /// anchored and evaluated like a default-sourced one. Building that site
    /// copies two strings, so an extract that resolves no asset simply never
    /// asks for it.
    ///
    /// The map reaches `extract` in the contributing layer's own time frame, so
    /// an extract that reads a time — the map's keys or a `timecode` sample —
    /// retimes it by `Opinion::offset` itself.
    fn first_time_samples<R>(
        &self,
        layers: LayerRead<'_>,
        prop_suffix: Option<&str>,
        extract: impl FnOnce(&sdf::TimeSampleMap, &Opinion<'_>) -> R,
    ) -> Result<Option<R>, QueryError> {
        let field = FieldKey::TimeSamples.as_str();
        for opinion in self.opinions_in_layer_time(field, layers, prop_suffix) {
            let opinion = opinion?;
            match &*opinion.value {
                Value::ValueBlock => return Ok(None),
                Value::TimeSamples(map) => return Ok(Some(extract(map, &opinion))),
                _ => {}
            }
        }
        Ok(None)
    }

    /// Resolves the `clipSets` strength order, if authored. Returns the ordered
    /// clip set names (strongest first), folding the list-op edits across every
    /// contributing layer per generic list-op resolution (spec 12.2.6).
    ///
    /// The list op is composed over an empty base, matching C++
    /// `Usd_ClipSetDefinition`: an authored `clipSets` is the authoritative
    /// ordered list, so a set absent from it is excluded. This makes the
    /// return value three-way:
    ///
    /// - `None` — no opinion authored anywhere; clip sets fall back to name
    ///   order (spec 12.3.4.1).
    /// - `Some([])` — authored but composing to empty (explicit `[]` or a
    ///   delete that cancels every name); no clip sets are active.
    /// - `Some(names)` — the composed strength order.
    ///
    /// `clipSets` is a string list op (C++ `SdfStringListOp`). The `String` and
    /// `Token` list-op encodings, and bare vecs (treated as explicit), are all
    /// accepted, since USDC backends may decode the field either way. A
    /// `ValueBlock` with no stronger opinion leaves the field unauthored
    /// (`None`), falling back to name order.
    pub(crate) fn clip_sets_order(&self, stack: &LayerView<'_>) -> Result<Option<Vec<String>>, QueryError> {
        // Fold directly into the applied order. This shares the opinion-gather
        // (`clip_sets_ops`) with `clip_sets_list_op` but composes into a `Vec`
        // in one pass, rather than building an intermediate list-op — value
        // resolution reaches this per clipped-attribute read.
        let ops = self.clip_sets_ops(stack)?;
        if ops.is_empty() {
            return Ok(None);
        }
        Ok(Some(sdf::ListOp::compose_all(&ops)))
    }

    /// Resolves the `clipSets` list op composed across the stack, keeping its
    /// prepend/append/delete structure where one op states the fold and
    /// giving the composed list as an explicit op otherwise (C++
    /// `SdfListOp::ApplyOperations` over the inner op);
    /// [`clip_sets_order`](Self::clip_sets_order) is the applied order.
    /// `None` when unauthored.
    pub(crate) fn clip_sets_list_op(&self, stack: &LayerView<'_>) -> Result<Option<sdf::StringListOp>, QueryError> {
        // `clip_sets_ops` yields strongest first; fold each weaker op under the
        // accumulated stronger one.
        let ops = self.clip_sets_ops(stack)?;
        let Some((strongest, weaker)) = ops.split_first() else {
            return Ok(None);
        };
        let mut folded = strongest.clone();
        for op in weaker {
            let Some(next) = folded.combined_with(op) else {
                return Ok(Some(sdf::ListOp::explicit(sdf::ListOp::compose_all(&ops))));
            };
            folded = next;
        }
        Ok(Some(folded))
    }

    /// Gathers the contributing `clipSets` list-op opinions, strongest first,
    /// stopping at a `ValueBlock`. The `String`/`Token` list-op encodings and
    /// bare vecs (treated as explicit) are all accepted, since USDC backends
    /// may decode the field either way (spec 12.2.6).
    fn clip_sets_ops(&self, stack: &LayerView<'_>) -> Result<Vec<sdf::StringListOp>, QueryError> {
        let mut ops = Vec::new();
        for opinion in self.opinions_in_layer_time(FieldKey::ClipSets.as_str(), stack.shared(), None) {
            match opinion?.value.into_owned() {
                // Stop weaker opinions while keeping any stronger composed
                // edits.
                Value::ValueBlock => break,
                Value::StringListOp(op) => ops.push(op),
                Value::TokenListOp(op) => ops.push(op.convert(|_, token| Some(String::from(token)))),
                Value::StringVec(names) => ops.push(sdf::StringListOp::explicit(names)),
                Value::TokenVec(names) => ops.push(sdf::StringListOp::explicit(
                    names.into_iter().map(String::from).collect::<Vec<_>>(),
                )),
                _ => {}
            }
        }
        Ok(ops)
    }

    /// Resolves explicit value clip sets while preserving the layer that
    /// authored path-bearing fields. The top-level `clips` dictionary composes
    /// recursively, but relative clip assets must still be anchored to the
    /// layer that supplied `assetPaths`/`manifestAssetPath`.
    ///
    /// The three asset-valued fields have any `` `${VAR}` `` evaluated against
    /// the variables in scope at the opinion that supplied them, and a set
    /// whose expression fails is dropped with
    /// [`CompositionDiagnostic::InvalidExpression`](crate::pcp::CompositionDiagnostic::InvalidExpression)
    /// in `errors`. C++ diverges here: `clipSetDefinition.cpp` reads all three
    /// through plain dictionary lookups, and
    /// `UsdStage::_MakeResolvedAssetPaths` never descends into a
    /// `VtDictionary`, so an expression is inert there. The Sdf
    /// variable-expression documentation promises support in "asset-valued
    /// attributes and metadata", which these are, so the promise is kept here.
    pub(crate) fn resolve_clip_sets(
        &self,
        stack: &LayerView<'_>,
        errors: &mut Diagnostics,
    ) -> Result<Vec<clip::ResolvedClipSet>, QueryError> {
        let mut sets: HashMap<String, HashMap<String, Value>> = HashMap::new();
        let mut blocked_sets: HashSet<String> = HashSet::new();
        // The site that authored a set's clip asset paths: the layer, the stack
        // of the node it came from, and that node's own prim path. The stack
        // supplies the variables a clip-sourced `asset` expression evaluates
        // against, the clip layer itself belonging to no stack, and the three
        // together are the position value resolution consults the set at (C++
        // `Usd_ClipSetDefinition`'s anchor).
        let mut asset_sources: HashMap<String, clip::ClipAnchor> = HashMap::new();
        let mut manifest_layers: HashMap<String, LayerId> = HashMap::new();
        // Sets with explicit `assetPaths` (whose `active`/`times` are retimed
        // as they compose) versus the offset of a template set's authoring
        // node (whose schedule is derived later and retimed afterwards).
        let mut explicit_sets: HashSet<String> = HashSet::new();
        // Where each set's expression-valued asset fields were authored, for
        // the evaluation pass below. Recorded per field: the three can come
        // from different opinions, each with its own variables in scope and its
        // own site to name in a diagnostic. Empty unless a `${VAR}` is
        // authored.
        let mut asset_sites: HashMap<String, ClipAssetSites> = HashMap::new();
        let mut template_offsets: HashMap<String, LayerOffset> = HashMap::new();
        // Offset of the node that supplied `active`, kept so a manifest's own
        // authored times can be mapped into the retimed schedule's frame.
        let mut active_offsets: HashMap<String, LayerOffset> = HashMap::new();

        // Opinions fan out per contributing sublayer, strongest first; a value
        // block on any layer stops every weaker opinion (spec 12.3.4).
        for opinion in self.opinions_in_layer_time(FieldKey::Clips.as_str(), stack.shared(), None) {
            let Opinion {
                node,
                layer,
                query_path,
                value,
                offset,
            } = opinion?;
            let node_stack = node.layer_stack_id();
            match value.into_owned() {
                Value::ValueBlock => break,
                Value::Dictionary(dict) => {
                    for (set_name, set_value) in dict {
                        if blocked_sets.contains(&set_name) {
                            continue;
                        }
                        let Value::Dictionary(fields) = set_value else {
                            if !sets.contains_key(&set_name) {
                                blocked_sets.insert(set_name);
                            }
                            continue;
                        };
                        let composed = sets.entry(set_name.clone()).or_default();
                        for (field, value) in fields {
                            if composed.contains_key(&field) {
                                continue;
                            }
                            let value = if field == clip::keys::ACTIVE || field == clip::keys::TIMES {
                                retime_clip_stage_times(value, offset)
                            } else if field == clip::keys::TEMPLATE_ASSET_PATH
                                || field == clip::keys::MANIFEST_ASSET_PATH
                            {
                                clip::as_asset_field(value)
                            } else {
                                value
                            };
                            // The site an expression in this field evaluates
                            // against, kept for the pass that runs once the set
                            // is whole. Built here because only the opinion
                            // walk knows which layer won the field.
                            let site = || {
                                sdf::holds_asset_expression(&value)
                                    .then(|| AssetSite::in_graph(stack, node_stack, layer, &query_path))
                            };
                            // Relative clip asset paths anchor on the layer
                            // that authored them. Explicit `assetPaths` win
                            // over a template in parse_set, so they always set
                            // the anchor, while `templateAssetPath` only sets
                            // it when no explicit `assetPaths` has been
                            // composed — else a weaker template layer would
                            // mis-anchor the explicit paths the stronger layer
                            // authored.
                            if field == clip::keys::ACTIVE {
                                active_offsets.insert(set_name.clone(), offset);
                            }
                            if field == clip::keys::ASSET_PATHS {
                                asset_sources.insert(
                                    set_name.clone(),
                                    clip::ClipAnchor {
                                        layer,
                                        prim_path: query_path.clone().into_owned(),
                                        stack: node_stack,
                                    },
                                );
                                explicit_sets.insert(set_name.clone());
                                if let Some(site) = site() {
                                    asset_sites.entry(set_name.clone()).or_default().asset_paths = Some(site);
                                }
                            } else if field == clip::keys::TEMPLATE_ASSET_PATH {
                                if !explicit_sets.contains(&set_name) {
                                    asset_sources.insert(
                                        set_name.clone(),
                                        clip::ClipAnchor {
                                            layer,
                                            prim_path: query_path.clone().into_owned(),
                                            stack: node_stack,
                                        },
                                    );
                                }
                                template_offsets.insert(set_name.clone(), offset);
                                if let Some(site) = site() {
                                    asset_sites.entry(set_name.clone()).or_default().template = Some(site);
                                }
                            } else if field == clip::keys::MANIFEST_ASSET_PATH {
                                manifest_layers.insert(set_name.clone(), layer);
                                if let Some(site) = site() {
                                    asset_sites.entry(set_name.clone()).or_default().manifest = Some(site);
                                }
                            }
                            composed.insert(field, value);
                        }
                    }
                }
                _ => {}
            }
        }

        let order = self.clip_sets_order(stack)?;
        evaluate_clip_assets(stack, &mut sets, order.as_deref(), &asset_sites, errors);

        let clips = Value::Dictionary(
            sets.into_iter()
                .map(|(name, fields)| (name, Value::Dictionary(fields.into())))
                .collect(),
        );

        Ok(clip::ClipSet::parse(&clips, order.as_deref())
            .into_iter()
            .filter_map(|mut set| {
                let anchor = asset_sources.get(&set.name)?;
                let manifest_layer = manifest_layers.get(&set.name).copied();
                // Explicit `active`/`times` were retimed as they composed. A
                // template schedule is derived in clip time, so retime its
                // stage times here by the authoring node's offset.
                let template_offset = template_offsets.get(&set.name).copied();
                if !explicit_sets.contains(&set.name)
                    && let Some(offset) = template_offset
                {
                    set.retime_stage_times(offset);
                }
                // The offset the schedule now carries, so a manifest read off
                // its own layer can be compared against it in stage time.
                let active_offset = if explicit_sets.contains(&set.name) {
                    active_offsets.get(&set.name).copied().unwrap_or(LayerOffset::IDENTITY)
                } else {
                    template_offset.unwrap_or(LayerOffset::IDENTITY)
                };
                Some(clip::ResolvedClipSet {
                    set,
                    source: anchor.clone(),
                    manifest_layer,
                    active_offset,
                })
            })
            .collect())
    }

    /// Composes the field `F` folds, over its opinions in strength order.
    fn fold_field<F: FieldFold>(
        &self,
        layers: LayerRead<'_>,
        prop_suffix: Option<&str>,
    ) -> Result<Option<Value>, QueryError> {
        let mut fold = F::default();
        for opinion in self.opinions(F::KEY.as_str(), layers, prop_suffix) {
            if !fold.fold(opinion?.value) {
                break;
            }
        }
        Ok(fold.finish())
    }

    /// The `field` of the property at `prop_suffix` that `rule` reads, a
    /// field every property spec requires ([`RequiredRule`]), or `None`
    /// where no spec of the property exists.
    ///
    /// The walk runs in the rule's order and ends at the spec that answers,
    /// so a field no answering spec stores is never read.
    pub(crate) fn required_field(
        &self,
        layers: LayerRead<'_>,
        prop_suffix: Option<&str>,
        field: &str,
        rule: RequiredRule,
    ) -> Result<Option<Value>, QueryError> {
        let walk = |sites: &mut dyn Iterator<Item = (&SpecSite, Node<'_>)>| {
            let mut found = false;
            for (site, node) in sites {
                let path = Self::query_path(node, prop_suffix);
                let data = layers.layer(site.layer).data();
                // A stored value shows a spec is there; only an empty site
                // needs asking.
                let stored = data.try_field(&path, field)?;
                if stored.is_none() && property_kind(data, &path).is_none() {
                    continue;
                }
                found = true;
                if let Some(answer) = rule.answer(field, stored) {
                    return Ok(Some(answer));
                }
            }
            // Only a typed read passes over a spec, so a property it found
            // answered nothing for has every spec blocked.
            Ok(found.then(|| sdf::property_fallback(field)).flatten())
        };
        match rule {
            RequiredRule::Strongest => walk(&mut self.live_spec_sites()),
            RequiredRule::Weakest | RequiredRule::WeakestTyped => walk(&mut self.live_spec_sites().rev()),
        }
    }

    /// Specifier resolution per spec 12.2.1, over the opinions in strength
    /// order up to the first block ([`compose_specifier`]).
    fn resolve_specifier(&self, layers: LayerRead<'_>, prop_suffix: Option<&str>) -> Result<Option<Value>, QueryError> {
        let field = FieldKey::Specifier.as_str();
        let mut specs: Vec<(Specifier, ArcType)> = Vec::new();
        for site in self.contributing_sites(prop_suffix) {
            let site = site?;
            let data = layers.layer(site.layer).data();
            match data.try_field(&site.query_path, field)?.as_deref() {
                Some(Value::ValueBlock) => break,
                Some(Value::Specifier(specifier)) => specs.push((*specifier, site.node.arc())),
                // A prim or variant spec that stores none reads as the
                // fallback, as C++ `SdfLayer::HasField` answers a required
                // field. One such `over` is enough: it decides the composed
                // specifier only where no other opinion stands.
                None if specs.is_empty() => {
                    if let Some(Value::Specifier(fallback)) =
                        sdf::required_fallback(field, || data.spec_type(&site.query_path))
                    {
                        specs.push((fallback, site.node.arc()));
                    }
                }
                Some(_) | None => {}
            }
        }
        Ok(compose_specifier(&specs).map(Value::Specifier))
    }
}

/// The kind of the property spec at `path` in `data`, or `None` where `data`
/// has no property spec there.
fn property_kind(data: &dyn sdf::AbstractData, path: &Path) -> Option<sdf::SpecType> {
    data.spec_type(path)
        .filter(|kind| matches!(kind, sdf::SpecType::Attribute | sdf::SpecType::Relationship))
}

/// The asset step of a field read through `stack`: each opinion's `asset`
/// paths taken as `assets` says, against the layer that authored it, with an
/// expression that fails to evaluate recorded in `errors`.
fn asset_step<'s>(
    stack: &'s LayerView<'_>,
    assets: AssetMode,
    errors: &'s mut Diagnostics,
) -> impl FnMut(Value, &Node<'_>, LayerId, &Path) -> Value + 's {
    move |value, node, layer, query_path| {
        if !assets.reaches(&value) {
            return value;
        }
        let site = AssetSite::in_graph(stack, node.layer_stack_id(), layer, query_path);
        asset_resolve::resolve_values(stack, value, Some(&site), assets, errors)
    }
}

/// The composed specifier of `specs`, opinions in strength order with the arc
/// each came through, per spec 12.2.1; `None` for no opinion.
///
/// `over` is undefining; `def` and `class` are defining. The composed
/// specifier is `def` if the strongest defining opinion is `def`, or if the
/// strongest defining opinion not from a direct inherit is `def`. It is
/// `class` if the strongest defining opinion not from a direct inherit is
/// `class`, or if every defining opinion is `class`. It is `over` only when
/// every authored opinion is `over`.
pub(crate) fn compose_specifier(specs: &[(Specifier, ArcType)]) -> Option<Specifier> {
    if specs.is_empty() {
        return None;
    }
    let strongest_defining = specs.iter().find(|(s, _)| *s != Specifier::Over).map(|(s, _)| *s);
    let Some(strongest) = strongest_defining else {
        // All authored opinions are `over`.
        return Some(Specifier::Over);
    };

    let strongest_non_inherit_defining = specs
        .iter()
        .find(|(s, arc)| *s != Specifier::Over && *arc != ArcType::Inherit)
        .map(|(s, _)| *s);

    if strongest == Specifier::Def || strongest_non_inherit_defining == Some(Specifier::Def) {
        return Some(Specifier::Def);
    }

    let all_defining_class = specs
        .iter()
        .filter(|(s, _)| *s != Specifier::Over)
        .all(|(s, _)| *s == Specifier::Class);
    if strongest_non_inherit_defining == Some(Specifier::Class) || all_defining_class {
        return Some(Specifier::Class);
    }

    Some(strongest)
}

/// Where a clip set's expression-valued asset fields were authored, one site
/// per field: the three compose independently and can come from different
/// opinions. `None` where the field is absent or holds no expression.
#[derive(Default)]
struct ClipAssetSites {
    asset_paths: Option<AssetSite>,
    template: Option<AssetSite>,
    manifest: Option<AssetSite>,
}

/// Evaluates the variable expressions in the asset-valued fields of every clip
/// set that participates, in place, dropping a set whose paths do not come out.
///
/// Only the fields a set actually reads are evaluated: a set the composed
/// `clipSets` ordering excludes contributes nothing, and a `templateAssetPath`
/// goes unread when [`clip::has_explicit_assets`] answers. Reporting either
/// would blame an author for a field the set ignores. Precedence is only
/// settled once the set is whole, which is why this runs as its own pass.
///
/// A set is dropped when an asset path it reads fails to evaluate, as a
/// reference arc with a bad asset path is dropped rather than attempted, and
/// when one evaluates away to the expression-language `None`, which names no
/// clip. A manifest that evaluates to `None` is merely unauthored, so its field
/// is removed and the set falls back to a synthesized manifest.
fn evaluate_clip_assets(
    graph: &LayerGraph,
    sets: &mut HashMap<String, HashMap<String, Value>>,
    order: Option<&[String]>,
    asset_sites: &HashMap<String, ClipAssetSites>,
    errors: &mut Diagnostics,
) {
    if asset_sites.is_empty() {
        return;
    }
    let effective: Vec<String> = clip::effective_set_names(sets, order).into_iter().cloned().collect();
    for name in effective {
        let Some(sites) = asset_sites.get(&name) else { continue };
        let Some(fields) = sets.get_mut(&name) else { continue };
        // Whichever of the two asset-path forms the set does not read goes
        // unevaluated: a wrongly-typed `assetPaths` is as unread as a template
        // an explicit set overrides. Which fields this set reads, asked of the
        // readers themselves: the two asset-path forms are alternatives, and
        // each scalar one must be a shape `clip::asset_input` can consume — an
        // array there is ignored, the way a wrongly-typed `assetPaths` is.
        let explicit = clip::has_explicit_assets(fields);
        let reads_template = !explicit && clip::asset_input(fields, clip::keys::TEMPLATE_ASSET_PATH).is_some();
        let reads_manifest = clip::asset_input(fields, clip::keys::MANIFEST_ASSET_PATH).is_some();
        let fields_and_sites = [
            (clip::keys::ASSET_PATHS, explicit, sites.asset_paths.as_ref()),
            (clip::keys::TEMPLATE_ASSET_PATH, reads_template, sites.template.as_ref()),
            (clip::keys::MANIFEST_ASSET_PATH, reads_manifest, sites.manifest.as_ref()),
        ];
        let mut keep = true;
        for (key, read, site) in fields_and_sites {
            let (true, Some(site)) = (read, site) else { continue };
            let Some((key, value)) = fields.remove_entry(key) else {
                continue;
            };
            let (value, outcome) = asset_resolve::evaluate_values(graph, value, Some(site), errors);
            match outcome {
                sdf::AssetOutcome::Evaluated => {
                    fields.insert(key, value);
                }
                // An unauthored manifest is synthesized from the clips instead.
                sdf::AssetOutcome::None if key == clip::keys::MANIFEST_ASSET_PATH => {}
                // The set is going; evaluating its remaining fields would only
                // report a second cause for one failure.
                _ => {
                    keep = false;
                    break;
                }
            }
        }
        if !keep {
            sets.remove(&name);
        }
    }
}

/// Maps the stage-time component of clip `active`/`times` pairs through the
/// layer offset of the node that authored the field.
fn retime_clip_stage_times(value: Value, offset: LayerOffset) -> Value {
    if offset.is_identity() {
        return value;
    }
    match value {
        Value::Vec2dVec(pairs) => {
            Value::Vec2dVec(pairs.into_iter().map(|p| gf::vec2d(offset.apply(p.x), p.y)).collect())
        }
        other => other,
    }
}

/// A target, connection or class path authored on the spec at `anchor`, made
/// absolute at the nearest prim, as the text reader makes it. An absolute path
/// stays as authored, brackets included.
pub(crate) fn absolute_target(anchor: &Path, path: &Path) -> Path {
    match path.is_abs() {
        true => path.clone(),
        false => anchor.nearest_prim_path().make_absolute(path),
    }
}

#[cfg(test)]
mod tests {
    use std::mem;

    use super::*;
    use crate::tf;
    use crate::vt;

    fn dict(key: &str) -> Value {
        let mut d = vt::Dictionary::new();
        d.insert(key.to_string(), Value::Int(1));
        Value::Dictionary(d)
    }

    fn expr(text: &str) -> Value {
        Value::PathExpression(sdf::PathExpression::parse(text))
    }

    /// A kind says what a sample supplies exactly where the value would say
    /// the same, and defers to the value for every kind composition reads.
    #[test]
    fn supplied_of_kind() {
        let values = [
            Value::Double(1.0),
            Value::FloatVec(vec![1.0].into()),
            Value::ValueBlock,
            Value::None,
            Value::String("/a".into()),
            Value::Token("/a".into()),
            Value::Dictionary(vt::Dictionary::default()),
            Value::PathExpression(sdf::PathExpression::parse("/a")),
            Value::PathExpressionVec(Vec::new().into()),
        ];
        for value in values {
            let whole = Supplied::classify(&value, &|value| value);
            match Supplied::of_kind(vt::ValueKind::from(&value)) {
                Some(by_kind) => assert_eq!(mem::discriminant(&by_kind), mem::discriminant(&whole), "{value:?}"),
                None => assert!(matches!(whole, Supplied::Composable(_)), "{value:?}"),
            }
        }
    }

    /// A dictionary merges every weaker dictionary, ignores a source of another
    /// kind without ending the merge, and stops at a block.
    #[test]
    fn dictionary_merges_weaker() {
        let mut composing = Composing::new();
        assert_eq!(composing.fold_rooted(dict("a")), Folded::Composed);
        assert_eq!(composing.fold_rooted(Value::Int(7)), Folded::Skipped);
        assert_eq!(composing.fold_rooted(dict("b")), Folded::Composed);
        assert_eq!(composing.fold_rooted(Value::ValueBlock), Folded::Blocked);

        let merged = composing
            .close()
            .expect("a value")
            .try_as_dictionary()
            .expect("a dictionary");
        assert_eq!(merged.len(), 2, "{merged:?}");
    }

    /// A path expression substitutes each `%_` with the next source, including
    /// one authored as text, and is finished once none is left.
    #[test]
    fn expression_composes_weaker() {
        let mut composing = Composing::new();
        assert_eq!(composing.fold_rooted(expr("/a// %_")), Folded::Composed);
        assert_eq!(composing.fold_rooted(Value::Int(7)), Folded::Skipped);
        assert_eq!(
            composing.fold_rooted(Value::String("/b// %_".to_string())),
            Folded::Composed
        );
        assert_eq!(composing.fold_rooted(expr("/c//")), Folded::Closed);

        // Each substitution nests where the `%_` stood, which is not how the
        // same union parses.
        assert_eq!(composing.close(), Some(expr("/a// (/b// /c//)")));
    }

    /// An expression anchored inside a variant reaches the root without the
    /// variant's selection.
    #[test]
    fn expression_drops_selection() {
        let mut composing = Composing::new();
        let query = sdf::path("/A{v=s}B").unwrap();
        let value = Value::PathExpression(sdf::PathExpression::parse(".// + C"));
        let anchored = value.map_path_expressions(|e| e.make_absolute(&query)).unwrap();
        composing.fold(anchored, &query, &MapFunction::identity());
        assert_eq!(composing.close(), Some(expr("/A/B// + /A/B/C")));
        // A relative expression on a variant's own attribute anchors at the
        // prim the variant sits on.
        let mut composing = Composing::new();
        composing.fold(
            expr(".//"),
            &sdf::path("/A{v=s}.attr").unwrap(),
            &MapFunction::identity(),
        );
        assert_eq!(composing.close(), Some(expr("/A//")));
    }

    /// A relative path on a variant or its property is anchored at the prim the
    /// variant belongs to, and one on a prim in a variant climbs through the
    /// selection.
    #[test]
    fn variant_target_anchor() {
        for (anchor, path, expected) in [
            ("/A{v=s}.r", "../B", "/B"),
            ("/A{v=s}.r", "../../B", ""),
            ("/A{v=s}", "../B", "/B"),
            ("/A{v=s}B.r", "../../../C", "/C"),
            ("/A.r", "/A.r[../../B].w", "/A.r[../../B].w"),
        ] {
            let absolute = absolute_target(&sdf::path(anchor).unwrap(), &sdf::path(path).unwrap());
            assert_eq!(absolute.as_str(), expected, "{path} at {anchor}");
        }
    }

    /// A weaker reference nothing answered resolves to the empty expression, so
    /// no composition token reaches a reader.
    #[test]
    fn open_expression_closes() {
        let mut composing = Composing::new();
        composing.fold_rooted(expr("/a// %_"));
        assert!(composing.is_open());
        assert_eq!(composing.close(), Some(expr("/a//")));
    }

    /// The strongest source alone answers for a kind that composes with
    /// nothing, and the walk that folded it is told to stop.
    #[test]
    fn dense_value_wins_outright() {
        let mut composing = Composing::new();
        assert_eq!(composing.fold_rooted(Value::Int(7)), Folded::Closed);
        assert!(!composing.is_open());
        assert_eq!(composing.close(), Some(Value::Int(7)));
    }

    /// What a source supplies at one time, needing no translation.
    fn supplies(value: Value) -> Supplied {
        Supplied::classify(&value, &|value| value)
    }

    /// A source holding one value at every time.
    fn held_source(value: Value) -> Series<Supplied> {
        Series::held(supplies(value))
    }

    /// A source authoring a value per time.
    fn sampled_source(entries: impl IntoIterator<Item = (f64, Value)>) -> Series<Supplied> {
        Series::sampled(entries.into_iter().map(|(time, value)| (time, supplies(value))))
    }

    /// What the composition holds at `time`, as text.
    fn reads(series: &Series<Composed>, time: f64) -> String {
        match series.at(time) {
            Some(Composed::Open(value)) => format!("{value:?}"),
            Some(Composed::Closed) => "closed".to_string(),
            None => "nothing".to_string(),
        }
    }

    /// The composition of `sources`, strongest first.
    fn compose_sources(sources: impl IntoIterator<Item = Series<Supplied>>) -> Series<Composed> {
        let mut composed = Series::<Composed>::default();
        for source in sources {
            composed.fold(&source);
        }
        composed
    }

    /// Every kind of weaker source a composition can meet, and what each does
    /// to it. These are the four outcomes the fold has to tell apart: a source
    /// that contributes and closes, one that contributes and leaves it open,
    /// one the composition passes over, and one that withholds the value.
    #[test]
    fn weaker_source_outcomes() {
        let open = || held_source(expr("/s// %_"));
        // A composition answers about *when* a value changes, so what it holds
        // once closed no longer matters: a source that contributed closes it,
        // and one it passed over leaves the value it had standing.
        let unchanged = format!("{:?}", expr("/s// %_"));
        let cases = [
            // (weaker value, still open, what the composition reads)
            (expr("/w//"), false, "closed"),
            (expr("/w// %_"), true, "/s// (/w// %_)"),
            (Value::String("/w//".to_string()), false, "closed"),
            (Value::Int(7), true, unchanged.as_str()),
            (Value::ValueBlock, false, "closed"),
        ];
        for (weaker, stays_open, effect) in cases {
            let composed = compose_sources([open(), held_source(weaker.clone())]);
            assert_eq!(composed.is_open(), stays_open, "{weaker:?}");
            let read = reads(&composed, 0.0);
            let effect = match effect.starts_with('/') {
                true => format!("{:?}", expr(effect)),
                false => effect.to_string(),
            };
            assert_eq!(read, effect, "{weaker:?}");
        }
    }

    /// The same outcomes hold whichever tier the weaker source is: a `default`
    /// holding at every time, and a map authoring one at a time, answer alike.
    #[test]
    fn source_tiers_compose_alike() {
        for weaker in [expr("/w//"), Value::Int(7), Value::ValueBlock] {
            let held = compose_sources([held_source(expr("/s// %_")), held_source(weaker.clone())]);
            let sampled = compose_sources([held_source(expr("/s// %_")), sampled_source([(0.0, weaker.clone())])]);
            assert_eq!(
                held.is_open(),
                sampled.is_open(),
                "{weaker:?} answered differently as a sample than as a default"
            );
            assert_eq!(reads(&held, 0.0), reads(&sampled, 0.0), "{weaker:?}");
        }
    }

    /// A source is not one thing over all time: the same map can withhold a
    /// value at one time, be passed over at another, and contribute at a third.
    #[test]
    fn outcomes_vary_over_time() {
        let mixed = || sampled_source([(0.0, Value::ValueBlock), (1.0, Value::Int(7)), (2.0, expr("/w//"))]);
        let composed = compose_sources([held_source(expr("/s// %_")), mixed()]);

        assert_eq!(reads(&composed, 0.0), "closed", "the block withheld the value");
        assert_eq!(
            reads(&composed, 1.0),
            format!("{:?}", expr("/s// %_")),
            "the int was passed over"
        );
        assert_eq!(reads(&composed, 2.0), "closed", "the expression contributed");
        assert!(composed.is_open(), "the time the int was passed over is still open");

        // A weaker source is reached only where the composition stayed open —
        // at 1, where the int changed nothing — and the time it authors is one
        // the composed value can change at.
        let deeper = compose_sources([
            held_source(expr("/s// %_")),
            mixed(),
            sampled_source([(3.0, expr("/z//"))]),
        ]);
        assert_eq!(deeper.times().collect::<Vec<_>>(), vec![0.0, 1.0, 2.0, 3.0]);
        assert_eq!(reads(&deeper, 1.0), "closed", "the weakest source composed in there");
        assert!(!deeper.is_open());
    }

    /// A value no composition reads is never copied, which is what keeps a
    /// query about *when* a value changes off the values of animated geometry.
    #[test]
    fn dense_sample_is_not_carried() {
        assert!(matches!(
            supplies(Value::DoubleVec(vec![1.0; 128].into())),
            Supplied::Opaque
        ));
    }

    /// A sample holds backwards from where it begins, so a weaker source names
    /// times before the stronger one's first sample and still composes there.
    #[test]
    fn series_holds_first_sample_backwards() {
        let composed = compose_sources([
            sampled_source([(5.0, expr("/a// %_"))]),
            sampled_source([(1.0, expr("/w//"))]),
        ]);

        assert_eq!(composed.times().collect::<Vec<_>>(), vec![1.0, 5.0]);
        assert!(!composed.is_open(), "the weaker expression composed in at both times");
    }

    /// A source that holds at every time names none of its own, and composes
    /// with a weaker one at every time that one names.
    #[test]
    fn held_source_names_no_time() {
        let held = compose_sources([held_source(expr("/a// %_"))]);
        assert!(held.times().next().is_none());

        let composed = compose_sources([held_source(expr("/a// %_")), sampled_source([(2.0, expr("/w//"))])]);
        assert_eq!(composed.times().collect::<Vec<_>>(), vec![2.0]);
        assert!(!composed.is_open(), "the sampled expression composed in");
    }

    /// The questions a walk asks about a value nest, from the narrowest — does
    /// it compose here — out to the widest — would a composition read it at
    /// all. A kind that answered a narrow one and not a wider one would let a
    /// walk mask a source that contributes.
    #[test]
    fn composition_questions_nest() {
        let cases = [
            dict("a"),
            expr("/a// %_"),
            expr("/a//"),
            Value::PathExpressionVec(vec![sdf::PathExpression::parse("/a//")].into()),
            Value::Int(7),
            Value::String("/a//".to_string()),
            Value::String("/a// %_".to_string()),
            Value::Token(tf::Token::new("fixed")),
        ];
        for value in cases {
            assert!(
                !composes_over_weaker(&value) || reads_into_composition(&value),
                "{value:?} composes but is not read into a composition"
            );
            assert!(
                !composes_over_weaker(&value) || kind_rewrites(vt::ValueKind::from(&value)),
                "{value:?} composes but is reported as authored"
            );
            // A value a composition reads is carried by the classification;
            // one it does not read is the only kind that may be dropped.
            assert_eq!(
                reads_into_composition(&value),
                matches!(supplies(value.clone()), Supplied::Composable(_)),
                "{value:?}"
            );
        }
    }

    /// The predicate that decides whether a walk reads on and the fold that
    /// reads are two statements of one rule, so a kind added to either alone
    /// shows up here rather than as a chain that is quietly empty.
    #[test]
    fn composing_kinds_agree() {
        let cases = [
            dict("a"),
            expr("/a// %_"),
            expr("/a//"),
            Value::PathExpressionVec(vec![sdf::PathExpression::parse("/a// %_")].into()),
            Value::Int(7),
            Value::String("/a//".to_string()),
        ];
        for value in cases {
            let mut composing = Composing::new();
            let folded = composing.fold_rooted(value.clone());
            assert_eq!(
                composes_over_weaker(&value),
                folded == Folded::Composed,
                "{value:?} composes but the fold does not read on, or the other way round"
            );
            assert_eq!(composes_over_weaker(&value), composing.is_open(), "{value:?}");
        }
    }

    /// The tier below the walk gets the last word on a composition it resumes:
    /// its opinion folds in before the value closes, and a value that took
    /// nothing from it closes just the same.
    #[test]
    fn weakest_closes_composition() {
        let mut composing = Composing::resumed(expr("/a// %_"));
        assert!(composing.is_open());
        composing.fold_rooted(expr("/fallback//"));
        assert_eq!(composing.close(), Some(expr("/a// /fallback//")));

        let dense = Composing::resumed(Value::Int(7));
        assert!(!dense.is_open());
        assert_eq!(dense.close(), Some(Value::Int(7)));
    }
}
