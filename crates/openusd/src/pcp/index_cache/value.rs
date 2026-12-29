//! Attribute value resolution: the per-time value, its cacheable source,
//! the composed sample times, the value clips they consult, and the resolve
//! info of a read.

use std::borrow::Cow;
use std::collections::HashSet;

use crate::sdf::schema::FieldKey;
use crate::sdf::{self, LayerOffset, Path};
use crate::ts;
use crate::vt::{self, Value};

use crate::pcp::asset_resolve::{self, AssetMode, AssetSite};
use crate::pcp::clip::{ClipCache, ClipQuery, ResolvedClipSet};
use crate::pcp::diagnostics::Diagnostics;
use crate::pcp::index_store::PrimRevision;
use crate::pcp::layer_graph::{LayerGraph, LayerStackIdentifier, LayerView};
use crate::pcp::prim_graph::NodeId;
use crate::pcp::prim_index::{PrimEntry, PrimIndex, SiteScope};
use crate::pcp::prim_resolve::{
    self, Composed, Composing, Folded, Series, Supplied, composes_over_weaker, kind_rewrites,
};
use crate::pcp::value_resolve::{
    self, ClipProbe, Interp, OpinionResolver, OpinionSite, Resolution, ResolveMode, ResolveNode, ResolveSourceKind,
    ResolvedSite, SampleField, SelectedSite, Step, TimedValue, ValueState, Withheld,
};
use crate::pcp::{IncompleteClipManifest, LayerId, QueryError, clip_manifest};

use super::stack::SpecSiteRecord;
use super::{IndexCache, IndexedPrim};

impl IndexCache {
    /// Runs the shared value-resolution walk for the property at `prim +
    /// suffix` under `mode`, handing `resolver` every opinion it reaches in
    /// strength order until the resolver stops.
    ///
    /// The single transcription of value-resolution strength order: the
    /// per-time read, the cached source, the sample times, the sample summary
    /// and the property stack are all resolvers over this one walk, so they
    /// cannot disagree about which source answers.
    pub(super) fn resolve_property<R: OpinionResolver>(
        &mut self,
        graph: &LayerView<'_>,
        prim: &Path,
        suffix: &str,
        mode: ResolveMode,
        resolver: &mut R,
    ) -> Result<(), QueryError> {
        // Clips are consulted only where they can exist: without the presence
        // flag the walk visits the spec stack alone, and never composes an
        // ancestor's `clips` metadata.
        let consults_clips = self.consults_clips(mode, prim);
        if consults_clips {
            // The clip tier composes each anchor prim's clip sets out of that
            // prim's index while the site walk holds the store, so the indices
            // are made ready first. Composing the sets stays inside the walk,
            // which also decides how far up the chain it needs to look.
            for anchor in prim.ancestors_below_root() {
                self.ensure_index(graph, &anchor)?;
                if !self.may_have_clips(&anchor) {
                    break;
                }
            }
        }
        let Self {
            store,
            clip_cache,
            query_diagnostics,
            ..
        } = self;
        let clips = ClipTier::new(store.entries(), clip_cache, query_diagnostics);
        Self::resolve_property_in(graph, clips, prim, suffix, mode, resolver)
    }

    /// [`resolve_property`](Self::resolve_property) over the prims `clips`
    /// reads, which hold `prim` and, where value clips are in reach of it,
    /// its namespace ancestors.
    pub(super) fn resolve_property_in<R: OpinionResolver>(
        graph: &LayerView<'_>,
        mut clips: ClipTier<'_>,
        prim: &Path,
        suffix: &str,
        mode: ResolveMode,
        resolver: &mut R,
    ) -> Result<(), QueryError> {
        let Some(PrimEntry { index, context, .. }) = clips.entries.get(prim) else {
            return Ok(());
        };
        let consults_clips = mode.consults_clips() && context.may_have_clips;
        let scope = match consults_clips {
            true => SiteScope::EveryLayer,
            false => SiteScope::SpecStack,
        };
        // Whether a `timeSamples` field block has withheld samples from every
        // weaker site (a `ValueBlock` blocks weaker opinions for any field).
        let mut animation_blocked = false;

        // The query path depends only on the node, and `live_sites` yields a
        // node's layers together, so each node's is built once.
        let mut node_query: Option<(NodeId, Path)> = None;
        for (node, layer, offset) in index.live_sites(graph, scope) {
            let query_path = match &node_query {
                Some((id, path)) if *id == node.id() => path.clone(),
                _ => {
                    let path = PrimIndex::query_path(node, Some(suffix)).into_owned();
                    node_query = Some((node.id(), path.clone()));
                    path
                }
            };
            let site = OpinionSite {
                node,
                layer,
                offset,
                query_path,
            };

            if resolver.on_site(&site).stop() {
                return Ok(());
            }
            // Whether this site authored a value opinion. A site supplies one
            // value, so a resolver that claims what it finds does not also read
            // a clip set introduced here (C++'s `foundOpinion`).
            let mut found_opinion = false;
            let data = graph.layer(layer).data();
            // The wider walk reaches layers that author no spec for this prim,
            // so that a clip introduced there is still consulted; one lookup
            // rules the field probes out at those.
            if node.has_specs() && data.has_spec(node.path()) {
                // At the default time the field is read only for a resolver
                // that reports what it walked past; the value read skips it.
                let probes_samples = mode.visits_time_samples() || resolver.wants_unresolved_samples();
                // A resolver the samples' kinds may answer is offered those
                // first, and reads no value where they do.
                let mut answered = false;
                if !animation_blocked && probes_samples && mode.visits_time_samples() && resolver.reads_sample_kinds() {
                    let kinds = data.sample_kinds(&site.query_path)?;
                    if !kinds.is_empty()
                        && let Some(step) = resolver.on_sample_kinds(&kinds, &site)
                    {
                        answered = true;
                        found_opinion = true;
                        match step {
                            Step::Stop => return Ok(()),
                            Step::NextSite => continue,
                            Step::Continue => {}
                        }
                    }
                }
                // A read at one time asks the layer for the samples it
                // interpolates from, at the time mapped into the layer's (C++
                // `UsdStage_ResolveInfoAccess::_GetInterpolatingTimeSamples`).
                // Any other read takes the whole map.
                // TODO(perf): that includes a resolver that only records the
                // site (the property stack, the standing opinion), for which a
                // crate decodes every sample. The samples' kinds would tell
                // such a resolver a map is there.
                let samples = match resolver.sample_time() {
                    _ if answered => None,
                    Some(time) if !animation_blocked && probes_samples => {
                        data.bracketing_samples(&site.query_path, site.offset.inverse().apply(time))?
                    }
                    _ if !animation_blocked && probes_samples => {
                        data.try_field(&site.query_path, FieldKey::TimeSamples.as_str())?
                    }
                    _ => None,
                };
                if let Some(value) = samples {
                    // What the field holds decides whether there is an opinion
                    // here at all; the mode then decides what to do with it.
                    let field = SampleField::classify(&value);
                    found_opinion = matches!(field, SampleField::Map(_));
                    // A block withholds samples from every weaker site whatever
                    // the query asked for, so the flag only ever latches on.
                    animation_blocked |= matches!(field, SampleField::Blocked);
                    let step = match (field, mode.visits_time_samples()) {
                        (SampleField::Unusable, _) => Step::Continue,
                        // A default-time walk resolves from `default` alone, so
                        // the opinion is only reported as the authored one it
                        // is; this site's `default` is still probed below.
                        (_, false) => {
                            resolver.on_unresolved_samples(&site);
                            Step::Continue
                        }
                        (SampleField::Map(samples), true) => resolver.on_time_samples(samples, &site),
                        (SampleField::Blocked, true) => resolver.on_withheld(Withheld::TimeSamplesFieldBlock, &site),
                    };
                    match step {
                        Step::Stop => return Ok(()),
                        // This site has answered; a weaker source, if the
                        // answer still takes one, comes from the next site.
                        Step::NextSite => continue,
                        Step::Continue => {}
                    }
                }
                // A site answers over time from its samples or else from its
                // spline, so the spline is read only where no sample map was
                // found (C++ `_ResolveInfoResolver::ProcessLayerAtTime`).
                // TODO(perf): a timed read of an attribute with no samples
                // pays this lookup at every site. One probe of the spec's
                // field names would answer for the samples, the spline and
                // the default together.
                // TODO(perf): a crate layer decodes the spline on each read
                // of it. A cached query holds the spline it resolved, and a
                // direct read could hold one decoded on the crate data.
                // A blocked `timeSamples` field withholds a spline as it
                // withholds samples: both are the attribute's animation.
                let probes_spline = probes_samples && !found_opinion && !animation_blocked;
                let field = FieldKey::Spline.as_str();
                if probes_spline && !mode.visits_time_samples() {
                    // A default-time walk resolves from `default` alone, so a
                    // spline is only reported as the authored opinion it is.
                    if data.has_field(&site.query_path, field) {
                        resolver.on_unresolved_samples(&site);
                    }
                } else if probes_spline
                    && let Some(value) = data.try_field(&site.query_path, field)?
                    && let Value::Spline(spline) = &*value
                {
                    found_opinion = true;
                    match resolver.on_spline(spline, &site) {
                        Step::Stop => return Ok(()),
                        Step::NextSite => continue,
                        Step::Continue => {}
                    }
                }
                if resolver.reads_defaults()
                    && let Some(value) = data.try_field(&site.query_path, FieldKey::Default.as_str())?
                {
                    found_opinion = true;
                    let step = match value_resolve::is_block(&value) {
                        true => resolver.on_withheld(Withheld::DefaultBlock, &site),
                        false => resolver.on_default(value, &site),
                    };
                    match step {
                        Step::Stop => return Ok(()),
                        Step::NextSite => continue,
                        Step::Continue => {}
                    }
                }
            }
            if consults_clips
                && !(found_opinion && resolver.claims_sites())
                && clips.visit(graph, prim, suffix, &site, resolver)?.stop()
            {
                return Ok(());
            }
        }
        Ok(())
    }

    /// Resolves where an attribute's value comes from, without producing the
    /// value (C++ `UsdStage::_GetResolveInfo`). `mode` selects the walk:
    /// [`Proximal`](ResolveMode::Proximal) reports the source that would answer
    /// without naming a time, while a timed mode reports the one that answers
    /// there. `declared` is whether a schema declares the attribute
    /// ([`Self::ensure_attr_index`]).
    pub(crate) fn resolve_info(
        &mut self,
        graph: &LayerView<'_>,
        stage: &LayerStackIdentifier,
        attr_path: &Path,
        mode: ResolveMode,
        interp: &dyn Interp,
        declared: bool,
    ) -> Result<Gated<Resolution>, QueryError> {
        // Nothing authored, nothing blocked: what a prim the stage does not
        // hold resolves to, so the gated path needs no special case.
        let (prim, suffix) = match self
            .ensure_attr_index(graph, attr_path, mode, declared)?
            .read(Resolution::default)
        {
            Ok(found) => found,
            Err(answer) => return Ok(answer),
        };
        let mut resolver = InfoResolver {
            graph,
            stage,
            time: match mode {
                ResolveMode::Numeric(time) => Some(time),
                ResolveMode::Proximal | ResolveMode::Default => None,
            },
            interp,
            resolution: Resolution::default(),
            chains: !matches!(mode, ResolveMode::Proximal),
            composing: Composing::new(),
        };
        // TODO(perf): a value read and a resolve info over one attribute run
        // the walk twice and compose the same value twice. A composed-value-
        // with-provenance cache would fold the two.
        self.resolve_property(graph, &prim, &suffix, mode, &mut resolver)?;
        let InfoResolver {
            mut resolution,
            composing,
            chains: resolver_chains,
            ..
        } = resolver;
        // What the layer opinions could not finish is the schema tier's to
        // answer, and `usd` reports that tier as the chain's last link — which
        // a query that asks for no chain does not want either.
        resolution.open = resolver_chains && composing.is_open();
        Ok(Gated::Answer(resolution))
    }

    /// Resolves an attribute's value at `time`, honoring value clips
    /// (spec 12.3.4), or at the default time when `time` is `None` — which
    /// answers from `default` opinions alone, since neither samples nor clips
    /// supply one. Runs [`Self::resolve_property`], so the source it answers
    /// from is the one every other value query reports.
    ///
    /// `interp` applies the stage's interpolation policy to a sample map at a
    /// given time; it is supplied by the caller so this layer stays free of any
    /// interpolation policy.
    ///
    /// A value that composes comes back with its composition still open: the
    /// layer stack is the weakest tier `pcp` has, and `usd` closes what it
    /// composed over the schema fallback
    /// ([`Composing::close`]). A time-varying source that
    /// answers without a value is [`TimedValue::NoValue`], which the fallback
    /// does not answer.
    ///
    /// `read` says which kinds a typed read accepts and what it makes of an
    /// `asset` path in the value ([`ValueRead`]). The chosen value is
    /// finalized at its own site, and whether the type accepts its kind is the
    /// decoder's to check.
    ///
    /// `declared` is whether a schema declares the attribute. A walk that
    /// consults value clips for an attribute no layer authors answers
    /// [`Gated::NeedsDeclaration`] where it is unset
    /// ([`Self::ensure_attr_index`]).
    pub(crate) fn value_at(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        time: Option<f64>,
        interp: &dyn Interp,
        read: ValueRead,
        declared: bool,
    ) -> Result<Gated<TimedValue>, QueryError> {
        let (owner, suffix) = attr_path.split_prim();
        let prim = self.composing_prim(graph, &owner)?;
        // The spec-stack walk finds no opinion for an attribute no layer
        // authors, which resolves to the fallback. A value clip answers at
        // sites beyond the spec stack, and only for an attribute the stage
        // holds ([`Self::ensure_attr_index`]).
        if self.consults_clips(ResolveMode::at(time), prim.path()) && !declared {
            let redirected = match *prim.path() == owner {
                true => Cow::Borrowed(attr_path),
                false => Cow::Owned(prim.property(suffix)),
            };
            if !self.has_spec_at(graph, &redirected)? {
                return Ok(Gated::NeedsDeclaration {
                    undeclared: TimedValue::Fallback,
                });
            }
        }
        Ok(Gated::Answer(self.value_in(graph, &prim, suffix, time, interp, read)?))
    }

    /// [`value_at`](Self::value_at) of the attribute `suffix` names on
    /// `prim`, for an attribute a layer authors or a schema declares, which
    /// the read answers without a declaration.
    pub(crate) fn value_in(
        &mut self,
        graph: &LayerView<'_>,
        prim: &IndexedPrim<'_>,
        suffix: &str,
        time: Option<f64>,
        interp: &dyn Interp,
        read: ValueRead,
    ) -> Result<TimedValue, QueryError> {
        let mode = ResolveMode::at(time);
        let mut resolver = ValueAtResolver {
            graph,
            time,
            interp,
            composing: Composing::new(),
            errors: Diagnostics::default(),
            withheld: false,
            read,
        };
        self.resolve_property(graph, prim.path(), suffix, mode, &mut resolver)?;
        let ValueAtResolver {
            composing,
            errors,
            withheld,
            ..
        } = resolver;
        self.query_diagnostics.extend(errors);
        let mut value = composing.into_open();
        self.name_expressions(prim.requested, prim.path(), &mut value);
        Ok(match value {
            Some(value) => TimedValue::Value(value),
            None if withheld => TimedValue::NoValue,
            None => TimedValue::Fallback,
        })
    }

    /// Resolves the cacheable value source for an attribute (the source half of
    /// [`Self::value_at`]), so a [`Stage::attribute_query`] can replay it
    /// across time codes. A source no one layer's samples or spline stand in
    /// for — value clips, those that failed to load included, or a value that
    /// composes — resolves as [`AttributeValueSource::PerTime`], and the query
    /// falls back to `value_at` per call. `declared` is whether a schema
    /// declares the attribute ([`Self::ensure_attr_index`]).
    ///
    /// [`Stage::attribute_query`]: crate::usd::Stage::attribute_query
    pub(crate) fn resolve_value_source(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        declared: bool,
    ) -> Result<Gated<StampedValueSource>, QueryError> {
        let index = self.ensure_attr_index(graph, attr_path, ResolveMode::Proximal, declared)?;
        let (prim, suffix) = match index.read(|| self.stamp_source(AttributeValueSource::Static(None), attr_path, None))
        {
            Ok(found) => found,
            Err(answer) => return Ok(answer),
        };
        let mut resolver = SourceResolver {
            graph,
            source: None,
            defaulted: false,
            composing: Composing::new(),
        };
        self.resolve_property(graph, &prim, &suffix, ResolveMode::Proximal, &mut resolver)?;
        let mut source = match resolver.source {
            Some(source) => source,
            // A winning `default` composes across the nodes; with none nothing
            // was authored, which is the same static `None`.
            None => match resolver.defaulted {
                true => AttributeValueSource::Static(self.default_at(graph, &prim, &suffix)?),
                false => AttributeValueSource::Static(None),
            },
        };
        if let AttributeValueSource::Static(value) = &mut source {
            self.name_expressions(attr_path, &prim, value);
        }
        Ok(Gated::Answer(self.stamp_source(source, attr_path, Some(prim))))
    }

    /// Pairs a freshly resolved `source` with the stamp a cached view replays
    /// it under, read in the same borrow that produced it so no edit can slip
    /// between the answer and its validity token.
    ///
    /// `prim` is the composed prim the walk resolved from, or `None` when it
    /// never reached one (the attribute has no spec anywhere) — that answer
    /// still depends on the queried prim's composition, so it is stamped
    /// against the queried path's own entry, and stays unmemoizable while none
    /// is cached.
    fn stamp_source(&self, source: AttributeValueSource, attr_path: &Path, prim: Option<Path>) -> StampedValueSource {
        let queried = attr_path.prim_path();
        let prim = prim.unwrap_or_else(|| queried.clone());
        // The redirect that took an instance proxy to its prototype is memoized
        // per population epoch (`records`), so a stamp anchored at a
        // path the query did not name must re-check that epoch too.
        let redirect_epoch = (prim != queried).then(|| self.population_epoch());
        StampedValueSource {
            revision: self.prim_revision(&prim),
            prim,
            redirect_epoch,
            source,
        }
    }

    /// The `default` a walk answered with, read back for a caller that
    /// recorded that it answered rather than the value.
    ///
    /// Composed across the nodes from the strongest opinion, each resolving
    /// its own `asset` paths.
    fn default_at(&mut self, graph: &LayerView<'_>, prim: &Path, suffix: &str) -> Result<Option<Value>, QueryError> {
        let mut errors = Diagnostics::default();
        let value = self.cached(prim).resolve_strongest(
            FieldKey::Default.as_str(),
            graph,
            Some(suffix),
            AssetMode::Resolve,
            &mut errors,
        )?;
        self.query_diagnostics.extend(errors);
        Ok(value.and_then(block_to_none))
    }

    /// Resolves an attribute's composed sample times, retimed to stage time and
    /// including value-clip contributions (spec 12.3.4). `None` when no source
    /// has samples or the prim is masked out.
    ///
    /// Reports the times of whichever source [`Self::value_at`] resolves the
    /// value from, because both run [`Self::resolve_property`]. A winning
    /// `default` is a constant, so it contributes none — unless it composes,
    /// where the times are those of the source it draws on, which is where the
    /// composed value changes.
    pub(crate) fn time_sample_times(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        declared: bool,
    ) -> Result<Gated<Option<Vec<f64>>>, QueryError> {
        let resolved = self.sample_times(graph, attr_path, Want::Times, declared)?;
        Ok(resolved.map(|resolved| resolved.answered.then(|| resolved.times())))
    }

    /// Resolves an attribute's composed `timeSamples` map, retimed to stage
    /// time. `None` when the source that answers is not a `timeSamples`
    /// opinion.
    ///
    /// Reports the map of whichever source [`Self::value_at`] resolves the
    /// value from, because both run [`Self::resolve_property`]: a stronger
    /// `default` hides a weaker layer's samples here exactly as it does in the
    /// read.
    ///
    /// Two source shapes own no map and report `None`: a value-clip set, which
    /// answers with a schedule, and a composing `default`, whose value is
    /// assembled from sources rather than held anywhere. Both reach
    /// [`Self::time_sample_times`] for their times and
    /// [`Self::value_at`] for a value per time code.
    ///
    /// `assets` says what becomes of an `asset` path in a sample: left as the
    /// map holds it for [`AssetMode::Resolve`], or anchored, or evaluated,
    /// against the site whose map won (C++ `_GetTimeSampleMap` for
    /// flattening). With `flatten`, a winning map that supplies no value or
    /// that composes answers too, as its layer holds it: a flattened layer
    /// carries the blocks a read found there (C++ `forFlattening`).
    pub(crate) fn time_samples(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        assets: AssetMode,
        flatten: bool,
    ) -> Result<Option<sdf::TimeSampleMap>, QueryError> {
        let want = if flatten { Want::Flatten } else { Want::Map };
        // A clip answers with no map, so a declared attribute only a clip
        // answers for has none either.
        let Gated::Answer(SampleTimesResolver { map, map_site, .. }) =
            self.sample_times(graph, attr_path, want, false)?
        else {
            return Ok(None);
        };
        Ok(match (map, map_site) {
            (Some(map), Some(site)) if assets != AssetMode::Resolve => self
                .resolve_asset_at(graph, Some(Value::TimeSamples(map)), &site, assets)
                .and_then(Value::try_as_time_samples),
            (map, _) => map,
        })
    }

    /// Resolves the number of composed sample times for an attribute, including
    /// value-clip contributions, without retiming the times themselves. Zero
    /// when no source has samples or the prim is masked out.
    pub(crate) fn num_time_samples(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        declared: bool,
    ) -> Result<Gated<usize>, QueryError> {
        Ok(self
            .sample_times(graph, attr_path, Want::Count, declared)?
            .map(|resolved| resolved.count()))
    }

    /// Whether an attribute's value may vary over time, the introspection
    /// behind [`Attribute::might_be_time_varying`]. True when the winning value
    /// source has more than one composed sample, when it is a single
    /// `timeSamples` sample of a type that composes over weaker values, or when
    /// it is a value-clip set whose schedule alone can vary the value
    /// ([`ClipSet::may_be_time_varying`](crate::pcp::clip::ClipSet::may_be_time_varying)).
    /// Such a set answers from its schedule and manifest, and opens its clips
    /// only to generate a manifest it does not author.
    ///
    /// [`Attribute::might_be_time_varying`]: crate::usd::Attribute::might_be_time_varying
    pub(crate) fn value_might_be_time_varying(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        declared: bool,
    ) -> Result<Gated<bool>, QueryError> {
        let resolved = self.sample_times(graph, attr_path, Want::Vary, declared)?;
        Ok(resolved.map(|resolved| resolved.may_vary || resolved.count() > 1))
    }

    /// The composed sample times of whichever source [`Self::value_at`] would
    /// resolve from, plus whether that source is a clip set whose schedule
    /// alone can vary the value. `declared` is whether a schema declares the
    /// attribute ([`Self::ensure_attr_index`]).
    fn sample_times(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        want: Want,
        declared: bool,
    ) -> Result<Gated<SampleTimesResolver>, QueryError> {
        let resolver = || SampleTimesResolver {
            series: Series::default(),
            answered: false,
            map: None,
            map_site: None,
            may_vary: false,
            count: None,
            want,
            chains: !matches!(want, Want::Map | Want::Flatten),
        };
        let index = self.ensure_attr_index(graph, attr_path, ResolveMode::Proximal, declared)?;
        let (prim, suffix) = match index.read(resolver) {
            Ok(found) => found,
            Err(answer) => return Ok(answer),
        };
        let mut resolver = resolver();
        self.resolve_property(graph, &prim, &suffix, ResolveMode::Proximal, &mut resolver)?;
        let samples = resolver.map.iter_mut().flatten().map(|(_, sample)| sample);
        self.name_expressions(attr_path, &prim, samples);
        Ok(Gated::Answer(resolver))
    }

    /// Ensures `anchor`'s index is composed and resolves its value-clip sets —
    /// the shared preamble for the clip orchestration walks. Returns an owned
    /// list so the cached-index borrow is released before the per-anchor
    /// [`ClipCache`] query takes `&mut self.clip_cache`.
    ///
    /// TODO(perf): the sets are recomposed per query rather than memoized, so a
    /// `${VAR}` in a set's asset paths is re-parsed and re-evaluated on every
    /// clip read. A per-(prim, revision) cache of the returned `Vec` at this
    /// seam would bound both.
    fn clip_sets_for(&mut self, graph: &LayerView<'_>, anchor: &Path) -> Result<Vec<ResolvedClipSet>, QueryError> {
        self.ensure_index(graph, anchor)?;
        let mut errors = Diagnostics::default();
        let sets = self.cached(anchor).resolve_clip_sets(graph, &mut errors)?;
        self.query_diagnostics.extend(errors);
        Ok(sets)
    }

    /// Generates a manifest layer for the clip set named `clip_set` composed on
    /// `prim` (C++ `UsdClipsAPI::GenerateClipManifest`), declaring every
    /// attribute the set's clips carry time samples for. `write_blocks` authors
    /// a value block at each clip's activation time for the attributes that
    /// clip has no samples for.
    ///
    /// `None` for the pseudo-root, when no set of that name resolves on
    /// `prim`, and while a clip it names is still to open, which the stage's
    /// query loop opens before asking again. The manifest is a fresh
    /// anonymous layer: it is not installed on the set, so authoring
    /// `manifestAssetPath` after exporting it is the caller's to do.
    ///
    /// Errors when a clip the schedule names cannot be read. An authored
    /// manifest that silently omits a clip's attributes would stop value
    /// resolution sourcing them at all, so the incomplete result is refused
    /// rather than returned — unlike synthesis during value resolution, which
    /// degrades to the clips it can read.
    pub(crate) fn generate_clip_manifest(
        &mut self,
        graph: &LayerView<'_>,
        prim: &Path,
        clip_set: &str,
        write_blocks: bool,
    ) -> Result<Option<sdf::Layer>, QueryError> {
        if prim.is_abs_root() {
            return Ok(None);
        }
        // An instance proxy's clips are composed on the shared prototype, so
        // read them from there — the same redirect every other query entry
        // point applies.
        let prim = &self.effective_path(graph, prim)?;
        let sets = self.clip_sets_for(graph, prim)?;
        let Some(resolved) = sets.into_iter().find(|resolved| resolved.set.name == clip_set) else {
            return Ok(None);
        };
        // With a clip still to open there is no manifest yet: the stage's
        // query loop opens it and asks again.
        let Some((manifest, unread)) = self.clip_cache.generate_manifest(
            graph,
            &resolved,
            prim,
            clip_manifest::CLIP_MANIFEST_TAG,
            write_blocks,
        )?
        else {
            return Ok(None);
        };
        if let Some(error) = unread.iter().next() {
            return Err(IncompleteClipManifest::new(clip_set, prim.clone(), error.clone()).into());
        }
        Ok(Some(manifest))
    }

    /// Redirects `attr_path` through [`Self::effective_path`] and ensures the
    /// owning prim's index is composed, returning the owned prim path and
    /// property suffix for a subsequent [`Self::cached`] lookup.
    /// [`AttrIndex::Absent`] when value resolution has nothing to answer
    /// for: no spec exists at the path (absent or masked out) and a walk in
    /// `mode` consults no value clip there.
    ///
    /// A value clip answers for an attribute a schema declares and no layer
    /// authors, as the C++ resolver consults the clip sets of each node of
    /// the prim's index. A clip cannot add an attribute the stage does not
    /// otherwise hold (C++ `UsdPrim::GetAttribute` finds none to read). Only
    /// `usd` knows the declarations: `declared` says whether a schema
    /// declares this attribute, and where it is unset for a spec-less
    /// attribute a clip reaches, the answer is [`AttrIndex::NeedsDeclaration`].
    fn ensure_attr_index(
        &mut self,
        graph: &LayerView<'_>,
        attr_path: &Path,
        mode: ResolveMode,
        declared: bool,
    ) -> Result<AttrIndex, QueryError> {
        let attr_path = &self.effective_path(graph, attr_path)?;
        let has_spec = self.has_spec_at(graph, attr_path)?;
        let (prim, suffix) = attr_path.split_prim();
        self.ensure_index(graph, &prim)?;
        if !has_spec {
            if !self.consults_clips(mode, &prim) {
                return Ok(AttrIndex::Absent);
            }
            if !declared {
                return Ok(AttrIndex::NeedsDeclaration);
            }
        }
        Ok(AttrIndex::Indexed(prim, suffix.to_owned()))
    }

    /// Whether value clips may answer for the attributes of the prim at
    /// `path`: clip metadata is authored there or on an ancestor (C++
    /// `Usd_PrimData::MayHaveOpinionsInClips`).
    pub(crate) fn prim_may_have_clips(&mut self, graph: &LayerView<'_>, path: &Path) -> Result<bool, QueryError> {
        let path = self.effective_path(graph, path)?;
        self.ensure_index(graph, &path)?;
        Ok(self.may_have_clips(&path))
    }

    /// Whether value resolution has to consult value clips for `path`: clip
    /// metadata is authored there or on an ancestor.
    ///
    /// Read off the composed context, which accumulates the answer down the
    /// namespace, so this asks one prim rather than walking the chain.
    fn may_have_clips(&self, path: &Path) -> bool {
        self.store.context_at(path).is_some_and(|ctx| ctx.may_have_clips)
    }

    /// Whether a walk in `mode` over `prim`'s sites consults value clips: the
    /// mode reads them and clip metadata is in reach of the prim.
    fn consults_clips(&self, mode: ResolveMode, prim: &Path) -> bool {
        mode.consults_clips() && self.may_have_clips(prim)
    }
}

/// The resolved source of an attribute's value at a time code, the cacheable
/// half of [`IndexCache::value_at`]. A cached view
/// ([`Stage::attribute_query`](crate::usd::Stage::attribute_query)) resolves
/// this once, paying the opinion walk, then replays it across many time
/// codes.
pub(crate) enum AttributeValueSource {
    /// A time-independent value: a `default` opinion (local or fallback), or
    /// `None` when the attribute is unauthored, masked out, or blocked. The
    /// same value resolves at every time code.
    ///
    /// `Static(None)` is the default source — "this attribute resolves to
    /// nothing" — which is what a query on a prim the stage does not hold
    /// returns.
    Static(Option<Value>),
    /// A time-sampled source: the layer and spec path of the matched map, its
    /// node's layer offset, and where it was authored. The map stays in its
    /// layer, in the node's layer time frame, and each query reads from it
    /// the samples it interpolates from ([`Self::sample_at`]), as C++
    /// `UsdAttributeQuery` reads through the layer its resolve info names.
    ///
    /// The site travels with the source so a replayed read resolves an `asset`
    /// value exactly as a direct one does. Only the interpolated value is
    /// resolved, never the whole map: an expression authored at one time must
    /// not be reported by a read that selected another
    /// ([`IndexCache::resolve_asset_values`]).
    ///
    /// The site's graph handles stay valid for as long as this source does. A
    /// stale handle would panic rather than mislead, but stack reclamation
    /// retires only a stack no cached entry owns, and a live entry owns every
    /// stack in its arena — so the handles are valid exactly while the prim's
    /// [`PrimRevision`] stamp still validates, which is what gates the replay.
    TimeSamples {
        layer: LayerId,
        path: Path,
        offset: LayerOffset,
        site: AssetSite,
    },
    /// A spline source: the spline, which shares its data with the layer's,
    /// and its node's layer offset (C++ `UsdResolveInfo::_spline`). Each
    /// query evaluates it at the time mapped into its layer's.
    Spline { spline: ts::Spline, offset: LayerOffset },
    /// The value is resolved per time code through [`IndexCache::value_at`]
    /// rather than snapshotted: value clips select a different clip layer per
    /// time (spec 12.3.4), and a composing value can draw on a source that
    /// does, so neither can be replayed from one answer.
    PerTime,
}

impl Default for AttributeValueSource {
    fn default() -> Self {
        Self::Static(None)
    }
}

impl AttributeValueSource {
    /// Reads the sample map at `path` in `layer` at stage `time`: the value
    /// `interp` makes of the samples bracketing it, in stage time, or `None`
    /// where the sample that answers is a block. The read of a
    /// [`TimeSamples`](Self::TimeSamples) source.
    pub(crate) fn sample_at(
        graph: &LayerView<'_>,
        layer: LayerId,
        path: &Path,
        offset: LayerOffset,
        time: f64,
        interp: &dyn Interp,
    ) -> Result<Option<Value>, QueryError> {
        // A source is replayed under the stamp that vouches for its layer; one
        // the stage could not stamp may outlive it, and then reads no value.
        let Some(layer) = graph.try_layer(layer) else {
            return Ok(None);
        };
        let field = layer.data().bracketing_samples(path, offset.inverse().apply(time))?;
        Ok(match field.as_deref() {
            Some(Value::TimeSamples(samples)) => interp.evaluate(samples.into(), time, offset),
            _ => None,
        })
    }
}

/// An [`AttributeValueSource`] with the stamp that says how long replaying it
/// stays correct — what [`IndexCache::resolve_value_source`] hands back.
///
/// A cached view (`usd::AttributeQuery`) keeps all four together and replays
/// the source only while the stamp still validates; resolving and stamping
/// happen in one borrow, so no edit can land between the answer and the token
/// that guards it.
///
/// The default — no value, no revision — is what a query on a prim the stage
/// does not hold resolves to (`Stage::masked`): such a prim composes no index,
/// so there is nothing to validate against and nothing to memoize.
#[derive(Default)]
pub(crate) struct StampedValueSource {
    /// The composed prim the source resolved from. For an instance proxy this
    /// is the prototype prim that answered, not the queried path.
    pub prim: Path,
    /// [`prim`](Self::prim)'s revision, or `None` when no index is cached
    /// there. A `None` stamp can never validate, so its source must not be
    /// memoized.
    pub revision: Option<PrimRevision>,
    /// The population epoch to re-check, set only when the answer came from a
    /// prim other than the queried one — the redirection that reached it is
    /// itself memoized per epoch.
    pub redirect_epoch: Option<u64>,
    /// The resolved source.
    pub source: AttributeValueSource,
}

/// Collapses the spec sentinels for "no value" ([`Value::ValueBlock`] and
/// [`Value::None`]) to `None`, passing any real value through as `Some`. An
/// authored block stops fall-through to weaker sources yet presents as absent.
pub(super) fn block_to_none(value: Value) -> Option<Value> {
    match value {
        Value::ValueBlock | Value::None => None,
        other => Some(other),
    }
}

/// The clip tier of one value-resolution walk: the sets that can source the
/// property, and the cache fields consulting them needs while the site walk
/// holds the store.
pub(super) struct ClipTier<'a> {
    /// The anchor prims carrying clip sets — the property's own prim and each
    /// ancestor, nearest first, so a nearer set overrides one on an ancestor
    /// (spec 12.3.4.5).
    ///
    /// Composed on the first site that consults clips rather than ahead of the
    /// walk, so a read a stronger opinion answers raises none of the
    /// diagnostics composing them would. Once that site is reached every
    /// clip-bearing ancestor composes, since a nearer set overriding a further
    /// one is decided per property rather than per anchor.
    anchors: Option<Vec<(Path, Vec<ResolvedClipSet>)>>,
    /// The `(anchor, set)` positions already offered to the resolver.
    ///
    /// One layer stack can reach the walk through several nodes — a variant
    /// branch beside its own root, an arc grafted twice — and a set introduced
    /// in that stack applies at each of them. A set is one source and answers
    /// the same wherever it is reached, so it is consulted at the strongest
    /// site it matches and not again.
    offered: HashSet<(usize, usize)>,
    /// The composed prims the walk reads.
    entries: &'a sdf::PathTable<PrimEntry>,
    cache: &'a mut ClipCache,
    query_diagnostics: &'a mut Diagnostics,
}

impl<'a> ClipTier<'a> {
    pub(super) fn new(
        entries: &'a sdf::PathTable<PrimEntry>,
        cache: &'a mut ClipCache,
        query_diagnostics: &'a mut Diagnostics,
    ) -> Self {
        Self {
            anchors: None,
            offered: HashSet::new(),
            entries,
            cache,
            query_diagnostics,
        }
    }

    /// Offers every clip set introduced at `site` to `resolver`, nearest anchor
    /// first, until one answers.
    fn visit<R: OpinionResolver>(
        &mut self,
        graph: &LayerView<'_>,
        prim: &Path,
        suffix: &str,
        site: &OpinionSite<'_>,
        resolver: &mut R,
    ) -> Result<Step, QueryError> {
        self.compose_anchors(graph, prim)?;
        let Self {
            anchors,
            offered,
            cache,
            query_diagnostics,
            ..
        } = self;
        for (anchor_index, (anchor, sets)) in anchors.as_deref().unwrap_or_default().iter().enumerate() {
            for (set_index, set) in sets.iter().enumerate() {
                if !set.source.applies_at(site.node, site.layer) || !offered.insert((anchor_index, set_index)) {
                    continue;
                }
                // Record what the set reads before it is consulted, so a clip
                // that fails to open — or names no layer yet — is still a
                // dependency the cache can be invalidated through.
                cache.register_set_sources(graph, anchor, set);
                let step = {
                    let mut probe = ClipProbe {
                        cache,
                        graph,
                        diagnostics: query_diagnostics,
                        set,
                        query: ClipQuery {
                            anchor,
                            attr_prim: prim,
                            suffix,
                            assets: resolver.asset_mode(),
                        },
                    };
                    resolver.on_clips(&mut probe, site)
                };
                // A set that answered has spoken for this site, so no other
                // set introduced here is consulted for the same value.
                let step = step?;
                if step.leaves_site() {
                    return Ok(step);
                }
            }
        }
        Ok(Step::Continue)
    }

    /// Composes the anchors on the first call, leaving them in place after.
    ///
    /// Only a prim that authors clip metadata can carry a set, and the presence
    /// flag is monotone down the namespace, so an ancestor that reports none
    /// ends the walk: nothing above it can carry one either.
    fn compose_anchors(&mut self, graph: &LayerView<'_>, prim: &Path) -> Result<(), QueryError> {
        if self.anchors.is_some() {
            return Ok(());
        }
        let mut anchors = Vec::new();
        for anchor in prim.ancestors_below_root() {
            let Some(PrimEntry { index, .. }) = self.entries.get(&anchor).filter(|entry| entry.context.may_have_clips)
            else {
                break;
            };
            if !index.authors_clips() {
                continue;
            }
            let mut errors = Diagnostics::default();
            let sets = index.resolve_clip_sets(graph, &mut errors)?;
            self.query_diagnostics.extend(errors);
            if !sets.is_empty() {
                anchors.push((anchor, sets));
            }
        }
        self.anchors = Some(anchors);
        Ok(())
    }
}

/// Folds a source's value into a composition a walk is reading the *shape* of,
/// and reports what it did to it.
///
/// The value is owned only where the answer depends on keeping it: a value
/// nothing weaker can change closes the composition, and a walk that asks only
/// how far to read never copies one — which is every source of an ordinary
/// dense value. A walk that wants the composed value itself folds it in
/// through [`Composing::fold`] instead.
fn probe_source(composing: &mut Composing, value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Folded {
    if composing.is_empty() && !composes_over_weaker(&value) {
        return Folded::Closed;
    }
    composing.fold(value.into_owned(), &site.query_path, site.node.map_to_root())
}

/// How an attribute value read reads (the options of
/// [`IndexCache::value_at`]).
#[derive(Debug, Clone, Copy)]
pub(crate) struct ValueRead {
    /// The kinds a typed read accepts (C++ `UsdAttribute::Get<T>`): at the
    /// default time an initial `default` of any other kind is passed over for
    /// a weaker one. `None` for an untyped read.
    pub(crate) accepts: Option<fn(vt::ValueKind) -> bool>,
    /// What the read makes of an `asset` path in the value.
    pub(crate) assets: AssetMode,
}

impl Default for ValueRead {
    /// An untyped read that resolves its asset paths.
    fn default() -> Self {
        Self {
            accepts: None,
            assets: AssetMode::Resolve,
        }
    }
}

/// An attribute query's answer, or the report that the answer turns on
/// whether a schema declares the attribute, which only `usd` knows (see
/// [`IndexCache::ensure_attr_index`]).
#[derive(Debug)]
pub(crate) enum Gated<T> {
    /// What the query resolved.
    Answer(T),
    /// No layer authors the attribute and a value clip reaches its prim: a
    /// clip answers for the attribute if a schema declares it, and the query
    /// asked as though none does. `undeclared` is the answer where none does.
    NeedsDeclaration { undeclared: T },
}

impl<T> Gated<T> {
    /// Either answer passed through `f`.
    pub(crate) fn map<U>(self, f: impl FnOnce(T) -> U) -> Gated<U> {
        match self {
            Self::Answer(answer) => Gated::Answer(f(answer)),
            Self::NeedsDeclaration { undeclared } => Gated::NeedsDeclaration {
                undeclared: f(undeclared),
            },
        }
    }
}

impl<T: Default> Default for Gated<T> {
    /// The answer for a prim the stage does not hold.
    fn default() -> Self {
        Self::Answer(T::default())
    }
}

/// Where an attribute query reads, as [`IndexCache::ensure_attr_index`]
/// finds it.
enum AttrIndex {
    /// The owning prim, composed, and the property suffix.
    Indexed(Path, String),
    /// Value resolution has nothing to answer for.
    Absent,
    /// A value clip answers if a schema declares the attribute
    /// ([`Gated::NeedsDeclaration`]).
    NeedsDeclaration,
}

impl AttrIndex {
    /// The owning prim and property suffix to read, or the answer a query
    /// gives without reading: `absent` where nothing answers, and where a
    /// declaration decides, gated on it.
    fn read<T>(self, absent: impl FnOnce() -> T) -> Result<(Path, String), Gated<T>> {
        match self {
            Self::Indexed(prim, suffix) => Ok((prim, suffix)),
            Self::Absent => Err(Gated::Answer(absent())),
            Self::NeedsDeclaration => Err(Gated::NeedsDeclaration { undeclared: absent() }),
        }
    }
}

/// Resolves an attribute's value (the resolver behind
/// [`IndexCache::value_at`]).
///
/// Each tier it reaches folds into one [`Composing`] value, so a source whose
/// value can still take a weaker opinion does not end the walk: a path
/// expression's `%_` draws on whatever answers next, be that a weaker layer's
/// `default`, its samples, or a value clip. C++ composes the same way, walking
/// the chain of resolve infos it built in one pass.
struct ValueAtResolver<'a> {
    graph: &'a LayerGraph,
    /// The stage time to resolve at, or `None` for the default time — which
    /// reaches neither of the time-varying tiers, since the walk skips them.
    time: Option<f64>,
    interp: &'a dyn Interp,
    composing: Composing,
    /// The expression failures met resolving an `asset` path in a source.
    errors: Diagnostics,
    /// Whether a time-varying source answered without a value. It decides
    /// the answer only where nothing stronger composed one.
    withheld: bool,
    /// The kinds the read accepts and what it makes of an `asset` path.
    read: ValueRead,
}

impl ValueAtResolver<'_> {
    /// Folds a source's value in and reports how far the walk goes on.
    ///
    /// `anchors` says whether an `asset` in the value is resolved against
    /// `site`, before it folds in, so an entry a weaker dictionary contributes
    /// keeps its own anchor. A value clip's tier resolves its values itself.
    fn fold(&mut self, value: Value, site: &OpinionSite<'_>, anchors: bool) -> Step {
        let assets = self.read.assets;
        let value = match anchors && assets.reaches(&value) {
            true => {
                let asset_site = site.asset_site(self.graph);
                asset_resolve::resolve_values(self.graph, value, Some(&asset_site), assets, &mut self.errors)
            }
            false => value,
        };
        self.composing
            .fold(value, &site.query_path, site.node.map_to_root())
            .step()
    }
}

impl OpinionResolver for ValueAtResolver<'_> {
    fn sample_time(&self) -> Option<f64> {
        self.time
    }

    fn asset_mode(&self) -> AssetMode {
        self.read.assets
    }

    fn on_time_samples(&mut self, samples: &sdf::TimeSampleMap, site: &OpinionSite<'_>) -> Step {
        let Some(time) = self.time else {
            return Step::Continue;
        };
        let Some(value) = self
            .interp
            .evaluate(samples.into(), time, site.offset)
            .and_then(block_to_none)
        else {
            // The map answers the walk by being here, but supplies no value at
            // this time, so nothing weaker is read either.
            self.withheld = true;
            return Step::Stop;
        };
        self.fold(value, site, true)
    }

    fn on_spline(&mut self, spline: &ts::Spline, site: &OpinionSite<'_>) -> Step {
        let Some(time) = self.time else {
            return Step::Continue;
        };
        let Some(value) = value_resolve::spline_value_at(spline, site.offset, time) else {
            // The spline answers the walk by being here, but has no value at
            // this time, so nothing weaker is read either.
            self.withheld = true;
            return Step::Stop;
        };
        self.fold(value, site, false)
    }

    fn on_default(&mut self, value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Step {
        // At the default time a typed read passes over an opinion of a kind it
        // does not accept and reads on, as C++ `UsdAttribute::Get<T>` does.
        // Only the initial value is chosen this way. A value that composes is
        // kept whatever its kind, and once composition has started every weaker
        // input goes to the composer, which may turn it into the composed kind.
        if self.time.is_none()
            && self.composing.is_empty()
            && let Some(accepts) = self.read.accepts
            && !accepts(vt::ValueKind::from(value.as_ref()))
            && !composes_over_weaker(&value)
        {
            return Step::Continue;
        }
        // The opinion is authored in the layer's own time frame, so a time code
        // in it reaches the stage through that layer's offset (spec 12.3.2.1).
        let value = site.offset.apply_to_value(&value).unwrap_or_else(|| value.into_owned());
        self.fold(value, site, true)
    }

    fn on_withheld(&mut self, kind: Withheld, _site: &OpinionSite<'_>) -> Step {
        match kind {
            // Only samples were withheld: resolution carries on to this site's
            // own `default` and then to weaker sources.
            Withheld::TimeSamplesFieldBlock => Step::Continue,
            // A blocked `default` withholds the value from everything weaker,
            // leaving whatever stronger sources composed so far.
            Withheld::DefaultBlock => Step::Stop,
        }
    }

    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        let Some(time) = self.time else {
            return Ok(Step::Continue);
        };
        let answer = probe.answer_at(time, self.interp)?;
        if matches!(answer.value_state(), ValueState::Absent) {
            return Ok(Step::Continue);
        }
        // A set that owns the property answers even where it supplies no value,
        // so nothing weaker contributes.
        let Some(value) = answer.into_value().and_then(block_to_none) else {
            self.withheld = true;
            return Ok(Step::Stop);
        };
        // The clip tier resolves the assets in what it hands back, so the
        // composed value needs no anchor of its own from here.
        Ok(self.fold(value, site, false))
    }
}

/// Resolves the cacheable value source for an attribute (the resolver behind
/// [`IndexCache::resolve_value_source`]).
struct SourceResolver<'a> {
    graph: &'a LayerGraph,
    source: Option<AttributeValueSource>,
    /// Whether a `default` won, whose composed value the cached source holds.
    /// `false` when samples or clips won, or when nothing was authored.
    defaulted: bool,
    /// What the `default` opinions found so far compose to, which decides
    /// whether the walk reads on — an opinion the composition ignores does not
    /// end it, and the sources it goes on to draw on decide the answer.
    composing: Composing,
}

impl SourceResolver<'_> {
    /// Records that a `default` answered: a weaker source is reached only
    /// because that value composes, and the composition is read from where it
    /// began.
    fn select(&mut self) {
        self.defaulted = true;
    }
}

impl OpinionResolver for SourceResolver<'_> {
    fn reads_sample_kinds(&self) -> bool {
        true
    }

    /// The samples' kinds decide the source, so the map stays unread in its
    /// layer.
    ///
    /// TODO(perf): the asset site copies two strings for every sampled
    /// attribute, where the per-time read builds one only for a value that
    /// turns out to hold asset paths. The samples are not yet interpolated
    /// here, so the same guard does not apply; carrying the site's `layer` and
    /// stack id instead and resolving them when a replayed value first needs
    /// them would pay the copies only where they are read.
    fn on_sample_kinds(&mut self, kinds: &[vt::ValueKind], site: &OpinionSite<'_>) -> Option<Step> {
        // A map is replayed from its layer only where the samples are what
        // resolution reports: a value composition rewrites — one that draws on
        // weaker sources, or whose paths reach the stage through this node — is
        // resolved per time instead, as is anything a stronger composing value
        // draws on.
        if !self.composing.is_empty() || kinds.iter().any(|kind| kind_rewrites(*kind)) {
            self.source = Some(AttributeValueSource::PerTime);
            return Some(Step::Stop);
        }
        self.source = Some(AttributeValueSource::TimeSamples {
            layer: site.layer,
            path: site.query_path.clone(),
            offset: site.offset,
            site: site.asset_site(self.graph),
        });
        Some(Step::Stop)
    }

    /// A spline is replayed from the source itself. One a stronger composing
    /// value draws on is resolved per time instead, as samples are.
    fn on_spline(&mut self, spline: &ts::Spline, site: &OpinionSite<'_>) -> Step {
        self.source = Some(match self.composing.is_empty() {
            true => AttributeValueSource::Spline {
                spline: spline.clone(),
                offset: site.offset,
            },
            false => AttributeValueSource::PerTime,
        });
        Step::Stop
    }

    /// A `default` answers with the value composed from the site it won at, so
    /// only that site is recorded and the value is read from it below.
    ///
    /// A composing one reads on: what it draws on decides whether the composed
    /// value can be snapshotted at all, and only a weaker source that varies
    /// with time rules that out.
    fn on_default(&mut self, value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Step {
        self.select();
        probe_source(&mut self.composing, value, site).step()
    }

    fn on_withheld(&mut self, kind: Withheld, _site: &OpinionSite<'_>) -> Step {
        match matches!(kind, Withheld::DefaultBlock) {
            true => {
                self.select();
                Step::Stop
            }
            false => Step::Continue,
        }
    }

    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, _site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        // Participation alone decides: clip values are time-dependent, so the
        // query replays them through `value_at` per time code — whether the set
        // answers or a stronger composing `default` draws on it. Participation
        // reads the set's manifest, which a set authoring none generates from
        // its clips, opening them; with an authored one, a clip opens when a
        // time it is active at is read. A set that failed to load a file can
        // take part at a later read, which no stamp of the prim tells.
        if !probe.sources()? && !probe.lacks_manifest()? {
            return Ok(Step::Continue);
        }
        self.source = Some(AttributeValueSource::PerTime);
        Ok(Step::Stop)
    }
}

/// Resolves an attribute's composed sample times and whether its winning source
/// can vary over time (the resolver behind [`IndexCache::time_sample_times`],
/// [`IndexCache::num_time_samples`] and
/// [`IndexCache::value_might_be_time_varying`]).
///
/// A composed value is a function of time, so this asks its question of one: a
/// source can block at one time, compose at another and be passed over at a
/// third, and only a per-time series says which. Every source folds into
/// [`Series`], and the times it answers with are that series'.
struct SampleTimesResolver {
    /// What the sources so far compose to over time. Its finite times are the
    /// answer, and whether any of them is still open decides how far the walk
    /// reads.
    series: Series<Composed>,
    /// Whether a source has answered, which the empty series cannot say: a
    /// participating clip set with no discrete times contributes no entry.
    answered: bool,
    /// The winning source's sample map, retimed into stage time. Filled only
    /// for [`Want::Map`] and [`Want::Flatten`], and only when a `timeSamples`
    /// opinion won: a clip set answers with a schedule rather than a map. For
    /// [`Want::Map`] the map must also win on its own, since a composed value
    /// is held by no authored map at all (see [`IndexCache::time_samples`]).
    map: Option<sdf::TimeSampleMap>,
    /// The site whose map [`map`](Self::map) is, which anchors an `asset` in
    /// it.
    map_site: Option<SelectedSite>,
    /// Whether the winning source may vary whatever its sample count: a clip
    /// set whose schedule alone can vary the value, or a single sample that
    /// composes. Only read for [`Want::Vary`].
    may_vary: bool,
    /// The sample count, where it is read without the times themselves.
    count: Option<usize>,
    /// How much of the winning source the caller reads.
    want: Want,
    /// Whether the walk follows a composing value to the sources it draws on.
    /// A map query does not: those samples belong to no one authored map.
    chains: bool,
}

/// How much of the winning `timeSamples` source a sample query needs, so the
/// walk retimes and clones only what is asked for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Want {
    /// The sample count alone. An offset maps times one-for-one, so nothing has
    /// to be retimed to answer it.
    Count,
    /// Whether the value can vary, answered with the sample count. A clip set
    /// that sources the attribute and whose schedule alone can vary the value
    /// answers from its manifest and schedule (C++
    /// `_ValueFromClipsMightBeTimeVarying`, which counts a clip's samples only
    /// for a set with a single clip).
    Vary,
    /// The retimed sample times.
    Times,
    /// The retimed sample map, values included.
    Map,
    /// The retimed sample map as its layer holds it, blocks included: what a
    /// flattened layer writes (C++ `_GetTimeSampleMap` with `forFlattening`
    /// keeps the blocks too).
    // TODO: C++ composes a sample that composes over weaker sources into the
    // map it flattens; this keeps the sample as its layer holds it.
    Flatten,
}

impl SampleTimesResolver {
    /// The times the composed value can change at, ascending.
    fn times(&self) -> Vec<f64> {
        self.series.times().collect()
    }

    /// How many times it can change at.
    fn count(&self) -> usize {
        self.count.unwrap_or_else(|| self.series.times().count())
    }

    /// Folds a source's series in and reports how far the walk reads on.
    fn fold(&mut self, source: Series<Supplied>) -> Step {
        self.series.fold(&source);
        match self.chains && self.series.is_open() {
            true => Step::NextSite,
            false => Step::Stop,
        }
    }

    /// Answers with the map `samples` authored at `site`, placed in the stage.
    fn take_map(&mut self, samples: &sdf::TimeSampleMap, site: &OpinionSite<'_>) -> Step {
        let map = site.node.map_to_root();
        self.map = Some(prim_resolve::samples_in_stage(samples, site.offset, map));
        self.map_site = Some(site.select());
        self.answered = true;
        Step::Stop
    }
}

impl OpinionResolver for SampleTimesResolver {
    // TODO(perf): a count or a list of times reads the whole map, which a
    // crate decodes to hand over. The kinds say whether any sample composes
    // (a dictionary or a path expression may), and where none does the
    // count is theirs and the times are `sdf::AbstractData::sample_times`.
    fn reads_sample_kinds(&self) -> bool {
        self.want == Want::Vary && self.series.is_empty()
    }

    /// A winning map of several samples, at least one of them a value, may
    /// vary whatever they compose with, so their count answers
    /// [`Want::Vary`] while nothing stronger has composed (C++
    /// `UsdStage::_ValueMightBeTimeVaryingFromResolveInfo` counts them with
    /// `SdfLayer::GetNumTimeSamplesForPath`). A single sample, or a map of
    /// blocks, is judged from the map.
    fn on_sample_kinds(&mut self, kinds: &[vt::ValueKind], _site: &OpinionSite<'_>) -> Option<Step> {
        if kinds.len() < 2 || kinds.iter().all(|kind| value_resolve::is_block_kind(*kind)) {
            return None;
        }
        self.answered = true;
        self.count = Some(kinds.len());
        Some(Step::Stop)
    }

    fn on_time_samples(&mut self, samples: &sdf::TimeSampleMap, site: &OpinionSite<'_>) -> Step {
        // A flattened layer keeps whatever map won, blocks included.
        if self.want == Want::Flatten {
            return self.take_map(samples, site);
        }
        // A map supplying no value is not a value source, so it contributes no
        // times — the same judgement the value read and the resolve info make
        // of it. It still answers, blocking weaker sources.
        // TODO: C++ names such a map the source and lists its times, as this
        // walk lists the times of a clip set that blocks the value. A layer
        // flattened from such a set writes its blocks as samples, and reopened
        // lists none. Reporting a blocking sample map or clip set as the
        // source, with the block recorded beside it, is the C++ model; the
        // conformance matrix in `tests/stage.rs` pins the present one.
        if !value_resolve::samples_supply_any_value(samples) {
            self.answered = true;
            return Step::Stop;
        }
        // A map that composes nothing draws on nothing weaker, so with nothing
        // composed before it its samples are the whole answer: counting them
        // needs no series, and the map is one an authored spec holds. Whether a
        // *stronger* composition would read these values is a different
        // question, and not this one.
        // A winning map holding one sample of a type that composes may vary
        // with what it composes over (C++ `_ValueMightBeTimeVarying`, which
        // asks `VtValueTypeCanComposeOver` of the sample's type).
        if self.want == Want::Vary
            && self.series.is_empty()
            && samples.len() == 1
            && samples.iter().all(|(_, value)| value.can_compose_over())
        {
            self.answered = true;
            self.may_vary = true;
            return Step::Stop;
        }
        let composes = samples.iter().any(|(_, value)| composes_over_weaker(value));
        if !composes && self.series.is_empty() {
            if matches!(self.want, Want::Count | Want::Vary) {
                self.answered = true;
                self.count = Some(samples.len());
                return Step::Stop;
            }
            if self.want == Want::Map {
                return self.take_map(samples, site);
            }
        }
        self.answered = true;
        let root = |value| prim_resolve::rooted_at(value, site);
        let source = Series::sampled(
            samples
                .iter()
                .map(|(time, value)| (site.offset.apply(*time), Supplied::classify(value, &root))),
        );
        self.fold(source)
    }

    /// A spline answers at every time and holds no samples, so it ends the
    /// walk with no times of its own (C++ `_GetTimeSamplesInInterval` stops
    /// at one). Whether it is constant would take analyzing it, so it counts
    /// as varying.
    fn on_spline(&mut self, _spline: &ts::Spline, _site: &OpinionSite<'_>) -> Step {
        self.answered = true;
        self.may_vary = true;
        Step::Stop
    }

    /// A `default` holds at every time, so it contributes no sample times of
    /// its own — but a composing one draws on sources that do.
    fn on_default(&mut self, value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Step {
        let root = |value| prim_resolve::rooted_at(value, site);
        self.fold(Series::held(Supplied::classify(&value, &root)))
    }

    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, _site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        // A set that sources the attribute and switches clips may vary whatever
        // its clips hold. Its schedule and manifest answer, and a clip opens
        // only to generate a manifest the set does not author.
        if self.want == Want::Vary && probe.set.set.may_be_time_varying() {
            if !probe.sources()? {
                return Ok(Step::Continue);
            }
            self.answered = true;
            self.may_vary = true;
            return Ok(Step::Stop);
        }
        // TODO(perf): the count-only consumer materializes every clip's stage
        // times to read the length. `ClipSet::stage_sample_times` builds the
        // vector; a count-only form over the same per-clip times would answer
        // `num_time_samples` without it.
        let Some(supplied) = probe.stage_samples()? else {
            return Ok(Step::Continue);
        };
        self.answered = true;
        // A clip set supplies a value per stage time like any other source,
        // read from the samples its times were read from.
        Ok(self.fold(Series::sampled(supplied)))
    }
}

/// Collects where value resolution found its answer (the resolver behind
/// [`IndexCache::resolve_info`]).
struct InfoResolver<'a> {
    graph: &'a LayerGraph,
    stage: &'a LayerStackIdentifier,
    /// The stage time the query names, if any. A numeric query evaluates the
    /// samples that answer *there*; without one the map is judged as a whole.
    time: Option<f64>,
    /// The stage's interpolation policy, so a numeric query decides which
    /// samples answer exactly as the value read does.
    interp: &'a dyn Interp,
    resolution: Resolution,
    /// Whether the query asks what composed into the value. A proximal one does
    /// not — it answers which source would answer — so it records no link, as
    /// C++'s nullary `GetResolveInfo` builds no chain. It still reads past a
    /// composing source, to learn whether one it draws on varies with time.
    chains: bool,
    /// What the sources found so far compose to, which decides whether the walk
    /// reads on: only a value a weaker source could still change has a chain.
    composing: Composing,
}

impl InfoResolver<'_> {
    /// Records a source that answered and reports how far the walk goes on.
    ///
    /// The strongest source is the one reported. A weaker one is reached only
    /// because the value composes, so it becomes a link — where it composed in
    /// rather than merely answered — and, if it varies with time, says that the
    /// composed value varies with it.
    ///
    /// The spec is the caller's, since a value clip answers from a layer the
    /// site it was reached at does not name.
    // TODO(perf): each caller builds the spec record before this decides
    // whether to keep it, and a weaker source that does not compose, or any
    // weaker one under a proximal query, drops it; a value clip's record
    // re-derives the active clip. Passing a builder would spare that work.
    fn answer(
        &mut self,
        kind: ResolveSourceKind,
        site: &OpinionSite<'_>,
        spec: Option<SpecSiteRecord>,
        value: Option<Cow<'_, Value>>,
    ) -> Step {
        if matches!(self.resolution.source, ResolveSourceKind::None) {
            self.resolution.source = kind;
            self.resolution.node = Some(ResolveNode::capture(self.graph, site.node, self.stage));
            self.resolution.spec = spec;
            return self.compose(value, site).step();
        }
        // Only a composing value reads this far, so a source that varies with
        // time varies the composed value with it (C++ records the same of a
        // query that names no time, as
        // `_defaultCanComposeOverWeakerTimeVaryingSources`).
        self.resolution.varies |= kind.varies();
        let folded = self.compose(value, site);
        if folded.composed() && self.chains {
            let node = ResolveNode::capture(self.graph, site.node, self.stage);
            self.resolution.weaker.push(ResolvedSite { kind, node, spec });
        }
        folded.step()
    }

    /// Records that an opinion of `kind` answered by blocking the value.
    ///
    /// Only the source that answers is blocked; a stronger one this would
    /// have composed into keeps the value it has.
    fn block(&mut self, kind: ResolveSourceKind) {
        if matches!(self.resolution.source, ResolveSourceKind::None) {
            self.resolution.blocked_by = Some(kind);
            self.resolution.withheld = self.time.is_some() && !matches!(kind, ResolveSourceKind::Default);
        }
    }

    /// Folds a source's value in, so the walk knows whether anything weaker
    /// still composes into it.
    ///
    /// The value is owned only where it is kept: a source that closes the
    /// composition — which is every source of an ordinary dense value — ends
    /// the walk without being copied.
    fn compose(&mut self, value: Option<Cow<'_, Value>>, site: &OpinionSite<'_>) -> Folded {
        match value {
            Some(value) => probe_source(&mut self.composing, value, site),
            None => Folded::Blocked,
        }
    }
}

impl OpinionResolver for InfoResolver<'_> {
    fn sample_time(&self) -> Option<f64> {
        self.time
    }

    fn on_time_samples(&mut self, samples: &sdf::TimeSampleMap, site: &OpinionSite<'_>) -> Step {
        self.resolution.authored = true;
        // The sample that answers is read once, and interpolated exactly as the
        // value read interpolates it, so an introspection query and the read
        // cannot disagree about whether the map answered. A proximal query
        // names no time to read a sample at, and judges the map as a whole.
        let value = self
            .time
            .map(|time| self.interp.evaluate(samples.into(), time, site.offset));
        let supplies = match &value {
            Some(value) => value.is_some(),
            None => value_resolve::samples_supply_any_value(samples),
        };
        // A map that supplies no value here is not a value source: the read
        // falls through to the schema tier, and reporting `TimeSamples` would
        // disagree with it. It still answers the walk, blocking weaker sources.
        if !supplies {
            self.block(ResolveSourceKind::TimeSamples);
            return Step::Stop;
        }
        let spec = Some(site.spec_record(self.graph));
        self.answer(
            ResolveSourceKind::TimeSamples,
            site,
            spec,
            value.flatten().map(Cow::Owned),
        )
    }

    /// A query that names no time judges a map by whether any sample is not
    /// a block, which the samples' kinds tell without the samples. Where the
    /// format answers the kinds without decoding a value, it does not report
    /// a malformed sample; a read at a time decodes, and reports, the samples
    /// it interpolates.
    fn reads_sample_kinds(&self) -> bool {
        self.time.is_none()
    }

    /// Answers as [`on_time_samples`](Self::on_time_samples) answers a map
    /// at no time: a map of blocks blocks the value, and any other is the
    /// source.
    fn on_sample_kinds(&mut self, kinds: &[vt::ValueKind], site: &OpinionSite<'_>) -> Option<Step> {
        self.resolution.authored = true;
        if kinds.iter().all(|kind| value_resolve::is_block_kind(*kind)) {
            self.block(ResolveSourceKind::TimeSamples);
            return Some(Step::Stop);
        }
        let spec = Some(site.spec_record(self.graph));
        Some(self.answer(ResolveSourceKind::TimeSamples, site, spec, None))
    }

    fn on_spline(&mut self, spline: &ts::Spline, site: &OpinionSite<'_>) -> Step {
        self.resolution.authored = true;
        // Evaluated as the value read evaluates it, so the two agree about
        // whether the spline has a value at the time asked about. A proximal
        // query names no time, and the spline answers by being there.
        let value = match self.time {
            Some(time) => {
                let Some(value) = value_resolve::spline_value_at(spline, site.offset, time) else {
                    self.block(ResolveSourceKind::Spline);
                    return Step::Stop;
                };
                Some(Cow::Owned(value))
            }
            None => None,
        };
        let spec = Some(site.spec_record(self.graph));
        self.answer(ResolveSourceKind::Spline, site, spec, value)
    }

    fn on_default(&mut self, value: Cow<'_, Value>, site: &OpinionSite<'_>) -> Step {
        self.resolution.authored = true;
        let spec = Some(site.spec_record(self.graph));
        self.answer(ResolveSourceKind::Default, site, spec, Some(value))
    }

    fn on_withheld(&mut self, kind: Withheld, _site: &OpinionSite<'_>) -> Step {
        // A blocked `default` answers, withholding the value: resolution
        // reverts to whatever follows the authored tiers. A blocked
        // `timeSamples` field withholds samples alone, so the walk carries on
        // and this site's own `default`, or a weaker opinion, may still answer.
        // Either way the opinion is on record.
        self.resolution.authored = true;
        match kind {
            Withheld::DefaultBlock => {
                self.block(ResolveSourceKind::Default);
                Step::Stop
            }
            Withheld::TimeSamplesFieldBlock => Step::Continue,
        }
    }

    /// The samples or the spline are authored even though a default-time walk
    /// resolves from `default` alone, so the opinion is recorded without
    /// becoming the source.
    fn on_unresolved_samples(&mut self, _site: &OpinionSite<'_>) {
        self.resolution.authored = true;
    }

    /// Whether any layer authored an opinion is part of what a resolve info
    /// answers, so this walk reads the samples it resolves past.
    fn wants_unresolved_samples(&self) -> bool {
        true
    }

    fn on_clips(&mut self, probe: &mut ClipProbe<'_>, site: &OpinionSite<'_>) -> Result<Step, QueryError> {
        // A set that sources the property does not necessarily supply a value:
        // at a numeric time it may be inactive or blocked, and without one it
        // may carry nothing for the property anywhere. Both forms decide that
        // the way the value read does.
        let answer = match self.time {
            Some(time) => Some(probe.answer_at(time, self.interp)?),
            None => None,
        };
        let state = match &answer {
            Some(answer) => answer.value_state(),
            None => probe.answer_untimed()?,
        };
        if matches!(state, ValueState::Absent) {
            return Ok(Step::Continue);
        }
        // The set answers here. It becomes the reported source only where it
        // supplied a value: a clip that owns the property but blocks it there
        // sends the read to the schema tier, and naming the clip would disagree
        // with that — C++ reports the clip either way.
        self.resolution.authored = true;
        if matches!(state, ValueState::Blocked) {
            self.block(ResolveSourceKind::ValueClips);
            return Ok(Step::Stop);
        }
        // The site the set was reached at authors the `clips` metadata, not
        // the value: the spec to report is the one a property stack lists,
        // which is the clip layer itself. An untimed query selects no clip,
        // so it names none.
        // TODO(perf): this re-derives what the answer already knew — the
        // active entry, the clip path and the manifest — and for a
        // synthesized manifest that is not yet complete it regenerates one,
        // reopening every clip asset. A probe form returning the answer and
        // its site together would fold both passes.
        let spec = match self.time {
            Some(time) => probe.spec_record_at(time, site.offset)?,
            None => None,
        };
        let value = answer.and_then(|answer| answer.into_value()).map(Cow::Owned);
        Ok(self.answer(ResolveSourceKind::ValueClips, site, spec, value))
    }
}

#[cfg(test)]
mod tests {
    use std::fs;

    use crate::Result;

    use super::*;
    use crate::pcp::index_cache::tests::{
        collected_stack, fresh_cache, manifest_dir, parse_named_layer, settled_value_at, single_layer_stack,
    };

    /// An asset attribute's `${VAR}` inside a referenced target resolves
    /// against the variable authored on the referencing root. The target has no
    /// expression sublayers, so only the contextual instance the arc minted
    /// carries the variable to value-resolution time.
    #[test]
    fn expr_asset_inherited_context() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\n(\n    expressionVariables = {\n        string A = \"tex.png\"\n    }\n)\ndef \"M\" (\n    references = @base.usda@</B>\n) {}\n",
        );
        let base = parse_named_layer(
            "base.usda",
            "#usda 1.0\ndef \"B\" {\n    custom asset tex = @`${A}`@\n}\n",
        );
        let mut graph = LayerGraph::from_layers(vec![root, base], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        let value = settled_value_at(&mut graph, &mut cache, &sdf::path("/M.tex")?, 0.0)?
            .try_as_value()
            .expect("tex resolves");
        let asset = value.try_as_asset_path().expect("attribute is asset-typed");
        assert_eq!(
            asset.evaluated_path(),
            Some("tex.png"),
            "the referencing root's A evaluates the target's asset expression"
        );
        Ok(())
    }

    /// Opens into `graph` the clip and manifest layers the clip sets sourcing
    /// `attr` read, as the stage's query loop does between passes.
    fn open_clips(graph: &mut LayerGraph, cache: &mut IndexCache, attr: &str) -> Result<()> {
        let attr = sdf::path(attr)?;
        loop {
            let reported = cache.query_diagnostic_count();
            cache.time_sample_times(&graph.read_view(), &attr, false)?.answer();
            let mut clips = Vec::new();
            cache.swap_clip_loads(&mut clips, reported);
            if clips.is_empty() {
                return Ok(());
            }
            crate::pcp::clip::tests::intern_clips(graph, clips)?;
        }
    }

    /// A template clip set (`templateAssetPath` + start/end/stride) is
    /// expanded to explicit clips and resolves end to end through
    /// `value_at` (spec 12.3.4.1.3): `clip.1.usda` drives t=1, `clip.2.usda`
    /// drives t=2.
    #[test]
    fn resolves_template_clip_values() -> Result<()> {
        let root = format!("{}/fixtures/clip_template/root.usda", manifest_dir());
        let (mut graph, mut cache) = single_layer_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        // Exact-match sampler: each clip authors a single sample at its frame.
        let interp = |samples: Cow<'_, [(f64, Value)]>, t: f64, _: LayerOffset| {
            samples.iter().find(|(time, _)| *time == t).map(|(_, v)| v.clone())
        };

        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &interp,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 1.0)?, TimedValue::Value(vt::Value::Float(10.0)));
        assert_eq!(size(&mut cache, 2.0)?, TimedValue::Value(vt::Value::Float(20.0)));
        Ok(())
    }

    /// A template clip set authored in a sublayer with a layer offset has its
    /// derived schedule retimed into stage time (spec 12.3.4): the offset of 10
    /// shifts `clip.1`'s frame to stage t=11 and `clip.2`'s to t=12.
    #[test]
    fn template_clip_schedule_retimed_by_offset() -> Result<()> {
        let root = format!("{}/fixtures/clip_template_offset/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &exact,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 11.0)?, TimedValue::Value(Value::Float(10.0)));
        assert_eq!(size(&mut cache, 12.0)?, TimedValue::Value(Value::Float(20.0)));
        Ok(())
    }

    /// When a stronger layer authors explicit `assetPaths` and a weaker
    /// sublayer authors `templateAssetPath` for the same set, the explicit
    /// paths win (spec 12.3.4.1.3) and must anchor on the layer that authored
    /// them: `@./clip.usda@` resolves next to the root, not the sublayer.
    #[test]
    fn explicit_asset_paths_anchor_over_template() -> Result<()> {
        let root = format!("{}/fixtures/clip_asset_anchor/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &exact,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 0.0)?, TimedValue::Value(Value::Float(42.0)));
        Ok(())
    }

    /// Exact-match sampler: a clip resolves only at a frame it authors.
    fn exact(samples: Cow<'_, [(f64, Value)]>, t: f64, offset: LayerOffset) -> Option<Value> {
        let t = offset.inverse().apply(t);
        samples.iter().find(|(time, _)| *time == t).map(|(_, v)| v.clone())
    }

    /// Linear sampler over `float` samples, held outside the sample range.
    fn lerp(samples: Cow<'_, [(f64, Value)]>, t: f64, offset: LayerOffset) -> Option<Value> {
        let t = offset.inverse().apply(t);
        let as_f = |v: &Value| match v {
            Value::Float(f) => *f as f64,
            Value::Double(d) => *d,
            _ => 0.0,
        };
        let first = samples.first()?;
        if t <= first.0 {
            return Some(first.1.clone());
        }
        let last = samples.last()?;
        if t >= last.0 {
            return Some(last.1.clone());
        }
        let w = samples.windows(2).find(|w| t >= w[0].0 && t <= w[1].0)?;
        let f = (t - w[0].0) / (w[1].0 - w[0].0);
        Some(Value::Float(
            (as_f(&w[0].1) + (as_f(&w[1].1) - as_f(&w[0].1)) * f) as f32,
        ))
    }

    /// A gap in the active clip falls to the manifest's authored default
    /// (spec 12.3.4.6): `t=0` is sampled from the clip, `t=10` (no sample)
    /// resolves to the manifest default `99.0`.
    #[test]
    fn missing_clip_value_uses_manifest_default() -> Result<()> {
        let root = format!("{}/fixtures/clip_missing_default/root.usda", manifest_dir());
        let (mut graph, mut cache) = single_layer_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &exact,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 0.0)?, TimedValue::Value(Value::Float(5.0)));
        assert_eq!(size(&mut cache, 10.0)?, TimedValue::Value(Value::Float(99.0)));
        Ok(())
    }

    /// A manifest-declared attribute with no default and a gap is
    /// authoritatively absent (spec 12.3.4.6): the clip owns the attribute, so
    /// the gap blocks fall-through to the referenced time samples (`777.0`) and
    /// resolves to `None` rather than the weaker value.
    #[test]
    fn missing_clip_value_without_default_blocks() -> Result<()> {
        let root = format!("{}/fixtures/clip_missing_block/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &exact,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 0.0)?, TimedValue::Value(Value::Float(5.0)));
        assert_eq!(size(&mut cache, 10.0)?, TimedValue::NoValue);
        Ok(())
    }

    /// `resolve_value_source` gates clips precisely: on a clip-bearing prim, an
    /// attribute the manifest declares (`size`) resolves as
    /// [`AttributeValueSource::PerTime`], while a sibling the manifest does not
    /// declare (`extra`) falls through to its referenced `timeSamples` rather
    /// than being routed conservatively through the per-call clip path.
    #[test]
    fn value_source_skips_undeclared_clip_attr() -> Result<()> {
        let root = format!("{}/fixtures/clip_undeclared_arc/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;

        assert!(matches!(
            cache
                .resolve_value_source(&graph.read_view(), &sdf::path("/Model.size")?, false)?
                .answer()
                .source,
            AttributeValueSource::PerTime
        ));
        // `extra` is not in the manifest, so the clip set does not own it; the
        // source is the reference's time samples, queryable on the fast path.
        let AttributeValueSource::TimeSamples {
            layer, path, offset, ..
        } = cache
            .resolve_value_source(&graph.read_view(), &sdf::path("/Model.extra")?, false)?
            .answer()
            .source
        else {
            panic!("undeclared clip attribute must resolve as arc time samples");
        };
        assert_eq!(
            AttributeValueSource::sample_at(&graph.read_view(), layer, &path, offset, 3.0, &exact)?,
            Some(Value::Float(42.0))
        );
        Ok(())
    }

    /// A clip holds its value across its active interval, so it owns the
    /// attribute even at times where it authors no sample inside that interval.
    /// `resolve_value_source` must agree with `value_at` here: clip0 (active
    /// over stage `[0, 10)`) authors only at clip-time 50, yet holds `50.0` at
    /// stage 5, so the source is `Clips` (deferring to `value_at`) and must not
    /// collapse to the reference's weaker `999.0` time sample — the divergence
    /// a discrete sample-time gate would cache.
    #[test]
    fn value_source_clips_held_manifestless() -> Result<()> {
        let root = format!("{}/fixtures/clip_manifestless_held/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;

        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size")?,
                    Some(5.0),
                    &lerp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::Float(50.0))
        );
        assert!(matches!(
            cache
                .resolve_value_source(&graph.read_view(), &sdf::path("/Model.size")?, false)?
                .answer()
                .source,
            AttributeValueSource::PerTime
        ));
        Ok(())
    }

    /// Between two active clips a value interpolates across the activation, as
    /// C++ does: samples 0:1/20:3 and 0:5/20:7 switching at 10 give 3.5 at 5.
    #[test]
    fn clip_switch_interpolates() -> Result<()> {
        let directory = tempfile::tempdir()?;
        fs::write(
            directory.path().join("root.usda"),
            r#"#usda 1.0
    def "Model" (
    clips = {
        dictionary default = {
            asset[] assetPaths = [@a.usda@, @b.usda@]
            double2[] active = [(0, 0), (10, 1)]
            string primPath = "/Model"
        }
    }
    ) {
    float size
    }
    "#,
        )?;
        for (name, first, last) in [("a", 1, 3), ("b", 5, 7)] {
            fs::write(
                directory.path().join(format!("{name}.usda")),
                format!("#usda 1.0\ndef \"Model\" {{\n    float size.timeSamples = {{0: {first}, 20: {last}}}\n}}\n"),
            )?;
        }
        let (mut graph, mut cache) = collected_stack(directory.path().join("root.usda").to_str().unwrap());
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        for (time, expected) in [
            (0.0, 1.0),
            (5.0, 3.5),
            (9.0, 5.5),
            (10.0, 6.0),
            (15.0, 6.5),
            (20.0, 7.0),
        ] {
            assert_eq!(
                cache
                    .value_at(
                        &graph.read_view(),
                        &sdf::path("/Model.size")?,
                        Some(time),
                        &lerp,
                        ValueRead::default(),
                        false
                    )
                    .map(Gated::answer)?,
                TimedValue::Value(Value::Float(expected))
            );
        }
        Ok(())
    }

    /// A participating clip set reports each clip's activation time. The held
    /// set contributes both activations and neither clip's samples — clip0's
    /// sole sample maps to stage 50, outside its `[0, 10)` window, and clip1
    /// authors none. A manifest that omits an attribute does not source it, so
    /// `extra` falls through to the arc's own samples.
    #[test]
    fn clip_sample_times_boundaries() -> Result<()> {
        let held = format!("{}/fixtures/clip_manifestless_held/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&held);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        assert_eq!(
            cache
                .time_sample_times(&graph.read_view(), &sdf::path("/Model.size")?, false)?
                .answer(),
            Some(vec![0.0, 10.0])
        );

        let arc = format!("{}/fixtures/clip_undeclared_arc/root.usda", manifest_dir());
        let (mut graph, mut cache) = collected_stack(&arc);
        open_clips(&mut graph, &mut cache, "/Model.extra")?;
        let extra = cache
            .time_sample_times(&graph.read_view(), &sdf::path("/Model.extra")?, false)?
            .answer();
        assert_eq!(extra, Some(vec![3.0]));
        Ok(())
    }

    /// With `interpolateMissingClipValues`, a gap is filled by interpolating
    /// across the surrounding contributing clips (spec 12.3.4.7): the empty
    /// middle clip at `t=15` interpolates `0.0` (t=0 clip) and `100.0`
    /// (t=20 clip) to `75.0`.
    #[test]
    fn interpolate_missing_clip_values_across_clips() -> Result<()> {
        let root = format!("{}/fixtures/clip_missing_interp/root.usda", manifest_dir());
        let (mut graph, mut cache) = single_layer_stack(&root);
        open_clips(&mut graph, &mut cache, "/Model.size")?;
        let size = |cache: &mut IndexCache, t: f64| {
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Model.size").unwrap(),
                    Some(t),
                    &lerp,
                    ValueRead::default(),
                    false,
                )
                .map(Gated::answer)
        };
        assert_eq!(size(&mut cache, 0.0)?, TimedValue::Value(Value::Float(0.0)));
        assert_eq!(size(&mut cache, 15.0)?, TimedValue::Value(Value::Float(75.0)));
        assert_eq!(size(&mut cache, 20.0)?, TimedValue::Value(Value::Float(100.0)));
        Ok(())
    }

    /// A local default of a composing kind (here a path expression carrying
    /// `%_`) resolves through full composition instead of winning raw, so
    /// opinions across the reference arc still contribute.
    #[test]
    fn local_default_composes() -> Result<()> {
        let root = parse_named_layer(
            "root.usda",
            "#usda 1.0\ndef \"Inst\" ( references = @ref.usda@</Class> )\n{\n    custom pathExpression e = \"/local// %_\"\n}\n",
        );
        let reference = parse_named_layer(
            "ref.usda",
            "#usda 1.0\ndef \"Class\"\n{\n    custom pathExpression e = \"/Class/child//\"\n}\n",
        );
        let graph = LayerGraph::from_layers(vec![root, reference], 0, sdf::LayerRegistry::default());
        let mut cache = fresh_cache();
        let interp = |_: Cow<'_, [(f64, vt::Value)]>, _: f64, _: sdf::LayerOffset| None;
        assert_eq!(
            cache
                .value_at(
                    &graph.read_view(),
                    &sdf::path("/Inst.e")?,
                    Some(0.0),
                    &interp,
                    ValueRead::default(),
                    false
                )
                .map(Gated::answer)?,
            TimedValue::Value(Value::PathExpression(sdf::PathExpression::parse(
                "/local// /Inst/child//"
            )))
        );
        Ok(())
    }
}
