//! Composed queries: values and time samples, fields and spec stacks,
//! prim types, prototypes, and the handles over a path.

use std::sync::Arc;

use crate::usd::authoring::PlanStamp;
use crate::usd::{PrimTypeId, PrimTypeInfo, SchemaRegistry, Schematics};
use crate::{Result, pcp, sdf, tf, usd, vt};

use super::{Stage, StageAuthoringError};

impl Stage {
    /// Returns the `timeSamples` map value resolution answers from, retimed to
    /// stage time, or `None` when the source that answers is not a `timeSamples`
    /// opinion.
    ///
    /// These are the samples the source
    /// [`Attribute::get_at`](crate::usd::Attribute::get_at) reads from, so a
    /// stronger `default` hiding a weaker layer's samples yields `None` here
    /// too. A winning value-clip set answers with a schedule rather than a map
    /// and likewise yields `None`; its times reach [`Self::time_sample_times`].
    ///
    /// This returns the samples uninterpolated. Read through
    /// [`Attribute::get`](crate::usd::Attribute::get) with a time code when you
    /// need the stage's
    /// [`InterpolationType`](crate::usd::interp::InterpolationType) applied to
    /// a specific time.
    pub fn time_samples(&self, attr_path: impl sdf::IntoPath) -> Result<Option<sdf::TimeSampleMap>> {
        self.time_samples_with(&sdf::try_into_path(attr_path)?, pcp::AssetMode::Resolve, false)
    }

    /// [`time_samples`](Self::time_samples) with its `asset` paths as `assets`
    /// says. With `flatten`, what a flattened layer keeps: a winning map of
    /// blocks, or one that composes, answers too, as its layer holds it (C++
    /// `_GetTimeSampleMap` with `forFlattening`, which keeps the blocks).
    pub(crate) fn time_samples_with(
        &self,
        attr_path: &sdf::Path,
        assets: pcp::AssetMode,
        flatten: bool,
    ) -> Result<Option<sdf::TimeSampleMap>> {
        Ok(self.masked_opinions(attr_path, |g, c| c.time_samples(g, attr_path, assets, flatten))?)
    }

    /// Returns the sample times of whichever source value resolution answers
    /// from, or `None` when none has samples. Resolves the times without cloning
    /// the sample values.
    ///
    /// Wider than [`Self::time_samples`], which reports only a `timeSamples`
    /// source's map: a winning value-clip set contributes its times here.
    pub fn time_sample_times(&self, attr_path: impl sdf::IntoPath) -> Result<Option<Vec<f64>>> {
        let attr_path = sdf::try_into_path(attr_path)?;
        self.attribute_opinions(&attr_path, |g, c, declared| {
            c.time_sample_times(g, &attr_path, declared)
        })
    }

    /// Returns the number of composed `timeSamples` for an attribute, zero when
    /// none are authored. Resolves the count without cloning the sample values.
    pub fn num_time_samples(&self, attr_path: impl sdf::IntoPath) -> Result<usize> {
        let attr_path = sdf::try_into_path(attr_path)?;
        self.attribute_opinions(&attr_path, |g, c, declared| c.num_time_samples(g, &attr_path, declared))
    }

    /// Whether an attribute's value may vary over time, the introspection
    /// behind
    /// [`Attribute::might_be_time_varying`](crate::usd::Attribute::might_be_time_varying).
    /// Reports `true` when the winning value source has more than one composed
    /// sample, and conservatively when that source is a value-clip set with
    /// more than one active clip — those clips can each contribute a different
    /// value even where the discrete sample count collapses to one (spec
    /// 12.3.4).
    pub fn value_might_be_time_varying(&self, attr_path: impl sdf::IntoPath) -> Result<bool> {
        let attr_path = sdf::try_into_path(attr_path)?;
        self.attribute_opinions(&attr_path, |g, c, declared| {
            c.value_might_be_time_varying(g, &attr_path, declared)
        })
    }

    /// Evaluate an attribute's value at `time`, or at the default time when it
    /// is `None`, under the stage's current
    /// [`InterpolationType`](crate::usd::interp::InterpolationType). The
    /// crate-internal resolution engine behind
    /// [`Attribute::get`](crate::usd::Attribute::get).
    ///
    /// Resolution visits the prim's contributing sites strongest-first,
    /// probing `timeSamples` (interpolated per §12.5) then `default` at each,
    /// so a stronger layer's `default` hides a weaker layer's samples. Value
    /// clips (§12.3.4) sit between the root layer stack's own opinions and
    /// anything reached across an arc.
    ///
    /// Answers [`pcp::TimedValue::Fallback`] when the attribute is
    /// unauthored, its `default` is blocked, or the stage does not hold the
    /// queried prim, and [`pcp::TimedValue::NoValue`] when
    /// a blocked sample or a clip answers at `time` without a value.
    ///
    /// `read` says which kinds a typed read accepts and what it makes of an
    /// `asset` path ([`pcp::IndexCache::value_at`]).
    pub(crate) fn resolve_at(
        &self,
        attr_path: impl sdf::IntoPath,
        time: Option<f64>,
        read: pcp::ValueRead,
    ) -> Result<pcp::TimedValue> {
        let attr_path = sdf::try_into_path(attr_path)?;
        let interp = self.interpolation.get();
        self.attribute_opinions(&attr_path, |g, c, declared| {
            c.value_at(g, &attr_path, time, &interp, read, declared)
        })
    }

    /// Resolves the cacheable value source for an attribute, the source half of
    /// [`Self::resolve_at`], paired with the stamp it stays replayable under.
    /// Backs [`AttributeQuery`](crate::usd::AttributeQuery), which keeps both
    /// and replays the source across time codes. Resolves to
    /// [`AttributeValueSource::Static`](pcp::AttributeValueSource::Static)
    /// `None` with no stamp when the attribute's prim is outside the population
    /// mask.
    pub(crate) fn resolve_value_source(&self, attr_path: &sdf::Path) -> Result<pcp::StampedValueSource> {
        self.attribute_opinions(attr_path, |g, c, declared| {
            c.resolve_value_source(g, attr_path, declared)
        })
    }

    /// Every spec contributing to the property at `path`, strongest first, with
    /// the clip layers participating at `time` when one is named. Backs
    /// [`Attribute::property_stack`](crate::usd::Attribute::property_stack) and
    /// [`property_stack_at`](crate::usd::Attribute::property_stack_at).
    pub(crate) fn property_stack(&self, path: &sdf::Path, time: Option<f64>) -> Result<Vec<usd::SpecSite>> {
        Ok(self.masked_opinions(path, |g, c| c.property_stack(g, path, time))?)
    }

    /// The strongest site whose value opinion would shadow one authored for the
    /// attribute at the current edit target, to a read at `time`. Backs
    /// [`Attribute::shadowing_opinion_at`](crate::usd::Attribute::shadowing_opinion_at).
    pub(crate) fn shadowing_opinion(&self, attr_path: &sdf::Path, time: Option<f64>) -> Result<Option<usd::SpecSite>> {
        self.settle()?;
        let (layer, spec_path) = self.target_spec_path(attr_path)?;
        let outside = || StageAuthoringError::OutsideEditTarget {
            path: attr_path.clone(),
        };
        let layer = layer.id_in(&self.layers()).ok_or_else(outside)?;
        let standing = self.masked_opinions(attr_path, |g, c| {
            c.opinion_standing(g, attr_path, layer, &spec_path, time)
        })?;
        match standing {
            // A prim the stage does not hold has no opinions to be shadowed
            // by, and authoring on it reports that itself.
            None | Some(pcp::Standing::Strongest) => Ok(None),
            Some(pcp::Standing::Shadowed(site)) => Ok(Some(site)),
            Some(pcp::Standing::Absent) => Err(outside().into()),
        }
    }

    /// Resolves where an attribute's value comes from, without producing the
    /// value. Backs
    /// [`Attribute::resolve_info`](crate::usd::Attribute::resolve_info).
    pub(crate) fn resolve_info(&self, attr_path: &sdf::Path, mode: pcp::ResolveMode) -> Result<pcp::Resolution> {
        let stage_id = self.layer_stack_id().clone();
        // The same policy [`Self::resolve_at`] reads through, so a timed query
        // decides which samples answer exactly as the value read does.
        let interp = self.interpolation.get();
        self.attribute_opinions(attr_path, |g, c, declared| {
            c.resolve_info(g, &stage_id, attr_path, mode, &interp, declared)
        })
    }

    /// Runs an attribute query, and runs it again as a declared attribute
    /// where composition reports that the answer turns on a declaration
    /// ([`pcp::Gated::NeedsDeclaration`]).
    ///
    /// A value clip answers for an attribute a schema declares and no layer
    /// authors, and only the schema registry knows which attributes those
    /// are. The declaration is looked up only for such an attribute; where
    /// none declares it, the query's own answer for that case stands.
    // TODO(perf): a declared attribute composes twice, once to learn that its
    // declaration decides and once to answer. The declaration, memoized per
    // prim type beside the type info, would let the first pass carry it.
    fn attribute_opinions<T: Default>(
        &self,
        attr_path: &sdf::Path,
        mut query: impl FnMut(&pcp::LayerView<'_>, &mut pcp::IndexCache, bool) -> Result<pcp::Gated<T>, pcp::QueryError>,
    ) -> Result<T> {
        let undeclared = match self.masked_opinions(attr_path, |g, c| query(g, c, false))? {
            pcp::Gated::Answer(answer) => return Ok(answer),
            pcp::Gated::NeedsDeclaration { undeclared } => undeclared,
        };
        let attribute = usd::Attribute::new(self, attr_path.clone());
        if attribute.declared_spec_type()? != Some(sdf::SpecType::Attribute) {
            return Ok(undeclared);
        }
        match self.masked_opinions(attr_path, |g, c| query(g, c, true))? {
            pcp::Gated::Answer(answer) => Ok(answer),
            pcp::Gated::NeedsDeclaration { .. } => unreachable!("a declared attribute needs no declaration"),
        }
    }

    /// The epochs a memoized prim type stays valid under, read together from
    /// one settled cache borrow.
    fn type_epochs(&self) -> TypeEpochs {
        let cache = self.cache();
        TypeEpochs {
            opinions: cache.type_opinion_epoch(),
            population: cache.population_epoch(),
        }
    }

    /// The current population epoch, which advances whenever the composed
    /// population may differ.
    pub(crate) fn population_epoch(&self) -> u64 {
        self.cache().population_epoch()
    }

    /// The stamp a cached answer about `path` is rechecked against: the prim's
    /// revision (`None` when no index is cached there) and the population epoch
    /// a redirection to it was memoized under.
    ///
    /// Read from one settled cache borrow, which the caller settles for
    /// ([`process_pending`](Self::process_pending)) rather than draining here: a
    /// caller checking this against a memo it has borrowed must not have a sink
    /// fire underneath that borrow.
    pub(crate) fn value_stamp(&self, path: &sdf::Path) -> (Option<pcp::PrimRevision>, u64) {
        let cache = self.composition.settled_cache();
        (cache.prim_revision(path), cache.population_epoch())
    }

    /// The stamp an authoring plan rechecks a prim it read against: the
    /// prim's revision (`None` when no index is cached there) and the
    /// population and type-opinion epochs, the three a prim's composed fields
    /// and schema can move with. Read from one settled cache borrow, as
    /// [`value_stamp`](Self::value_stamp) is.
    pub(in crate::usd) fn plan_stamp(&self, path: &sdf::Path) -> PlanStamp {
        let cache = self.composition.settled_cache();
        PlanStamp {
            revision: cache.prim_revision(path),
            population: cache.population_epoch(),
            type_opinions: cache.type_opinion_epoch(),
        }
    }

    /// The composition's edit epoch ([`pcp::IndexCache::edit_epoch`]): an
    /// authoring plan tells from it whether anything changed what the stage
    /// composes while it was open. Drains first, so a queued direct edit
    /// counts.
    pub(in crate::usd) fn edit_epoch(&self) -> u64 {
        self.process_pending();
        self.composition.settled_cache().edit_epoch()
    }

    /// The schemas this stage resolves against (C++
    /// `UsdStage::GetSchemaRegistry` is a global; here it is per stage).
    pub fn schema_registry(&self) -> &Arc<SchemaRegistry> {
        &self.schema_registry
    }

    /// The schema type of the prim at `path` (C++ `UsdPrim::GetPrimTypeInfo`).
    ///
    /// Derived from the prim's composed `typeName` and `apiSchemas`, and shared
    /// with every other prim resolving to the same pair. A prim with neither —
    /// including one the stage does not hold — gets the registry's empty type.
    pub fn prim_type_info(&self, path: impl sdf::IntoPath) -> Result<Arc<PrimTypeInfo>> {
        Ok(self.prim_type_info_composed(path)?)
    }

    /// [`prim_type_info`](Self::prim_type_info) at the composition tier, for
    /// the internal readers and authoring routers that fold the failure into
    /// their own error.
    pub(crate) fn prim_type_info_composed(
        &self,
        path: impl sdf::IntoPath,
    ) -> Result<Arc<PrimTypeInfo>, pcp::QueryError> {
        self.settle()?;
        let path = sdf::try_into_path(path)?;
        let epochs = self.type_epochs();
        if let Some(info) = self.prim_types.borrow().lookup(epochs, &path) {
            return Ok(info);
        }

        // Keyed on the authored list, not the composed one: the composed list
        // is what the definition this identity selects reports back
        // (C++ `_ComposeAuthoredAppliedSchemas`).
        let prim = usd::Prim::new(self, path.prim_path());
        let info = self.prim_type_info_for(prim.type_name_composed()?, prim.authored_api_schemas_composed()?)?;
        self.prim_types.borrow_mut().remember(epochs, path, info.clone());
        Ok(info)
    }

    /// The schema type of a prim typed `type_name` with the authored applied
    /// schemas `applied`, the stage's `fallbackPrimTypes` standing in for
    /// a type the registry does not know: the identity
    /// [`prim_type_info_composed`](Self::prim_type_info_composed) resolves a
    /// composed prim to, for a type and list given rather than composed.
    pub(in crate::usd) fn prim_type_info_for(
        &self,
        type_name: Option<tf::Token>,
        applied: Vec<tf::Token>,
    ) -> Result<Arc<PrimTypeInfo>, pcp::QueryError> {
        let mut id = PrimTypeId::new(type_name, applied);
        if let Some(mapped) = self.fallback_prim_type(id.type_name())? {
            id = id.with_mapped_type_name(mapped);
        }
        Ok(self.schema_registry.prim_type_info(id))
    }

    /// The registered type to use in place of `type_name`, when the stage's
    /// session or root layer names one and the registry does not know the
    /// authored type (C++
    /// `Usd_PrimTypeInfoCache::ComputeInvalidPrimTypeToFallbackMap` over
    /// `UsdStage::GetMetadata`).
    ///
    /// `fallbackPrimTypes` maps each such type to an ordered list of
    /// substitutes; the first the registry knows wins, so an asset written
    /// against a newer schema still resolves against what this build has.
    fn fallback_prim_type(&self, type_name: &tf::Token) -> Result<Option<tf::Token>, pcp::QueryError> {
        const FALLBACK_PRIM_TYPES: &str = "fallbackPrimTypes";

        if type_name.as_str().is_empty() || self.schema_registry.is_concrete_type(type_name) {
            return Ok(None);
        }
        let Some(vt::Value::Dictionary(fallbacks)) =
            self.with_cache(|g, c| c.stage_metadata(g, FALLBACK_PRIM_TYPES, pcp::AssetMode::Resolve))?
        else {
            return Ok(None);
        };
        let Some(candidates) = fallbacks
            .get(type_name.as_str())
            .cloned()
            .and_then(vt::Value::try_as_token_vec)
        else {
            return Ok(None);
        };
        Ok(candidates
            .into_iter()
            .find(|candidate| self.schema_registry.is_concrete_type(candidate)))
    }

    /// Returns a [`Prim`](crate::usd::Prim) handle anchored to `path`. Mirrors
    /// C++ `UsdStage::GetPrimAtPath`. The handle is a value-type `(stage,
    /// path)` wrapper; `Ok` does not assert that a prim is composed at the path
    /// (query the handle to find out) — `Err` means `path` failed to parse.
    ///
    /// A path that cannot name a prim on the stage gives the invalid prim,
    /// whose path is empty, as in C++. That is a property or a relationship
    /// target, a path with a variant selection in it, and a relative path.
    pub fn prim(&self, path: impl sdf::IntoPath) -> Result<usd::Prim, sdf::PathParseError> {
        let path = sdf::try_into_path(path)?;
        let names_prim = path.is_abs() && (path.is_abs_root() || (path.is_prim() && !path.has_variant_selection()));
        let path = match names_prim {
            true => path,
            false => sdf::Path::default(),
        };
        Ok(usd::Prim::new(self, path))
    }

    /// Returns an [`Attribute`](crate::usd::Attribute) handle anchored to
    /// `path`. Mirrors C++ `UsdStage::GetAttributeAtPath`. Like [`Self::prim`],
    /// the `Ok` handle asserts nothing about composed scene content; query it
    /// to resolve a value.
    pub fn attribute(&self, path: impl sdf::IntoPath) -> Result<usd::Attribute, sdf::PathParseError> {
        Ok(usd::Attribute::new(self, sdf::try_into_path(path)?))
    }

    /// Returns a [`Relationship`](crate::usd::Relationship) handle anchored to
    /// `path`. Mirrors C++ `UsdStage::GetRelationshipAtPath`.
    pub fn relationship(&self, path: impl sdf::IntoPath) -> Result<usd::Relationship, sdf::PathParseError> {
        Ok(usd::Relationship::new(self, sdf::try_into_path(path)?))
    }

    /// Returns an [`AttributeQuery`](crate::usd::AttributeQuery) for the
    /// attribute at `path` — a cached value source for repeated time-code
    /// reads. The `Stage`-anchored spelling of
    /// [`Attribute::query`](crate::usd::Attribute::query).
    pub fn attribute_query(&self, path: impl sdf::IntoPath) -> Result<usd::AttributeQuery, sdf::PathParseError> {
        Ok(usd::AttributeQuery::new(&self.attribute(path)?))
    }

    /// Returns the composed list of root prim names (children of the pseudo-root).
    pub fn root_prims(&self) -> Result<Vec<tf::Token>> {
        let root = sdf::Path::abs_root();
        Ok(self.with_cache(|g, c| c.populated_children(g, &root))?)
    }

    // `has_spec` / `spec_type` below are low-level composed-spec infrastructure
    // (the post-composition analog of `SdfAbstractData::HasSpec` /
    // `GetSpecType`), shared by the composed handles. Whether the stage holds a
    // prim is `has_object`'s answer. The public, C++-shaped scene queries live
    // on the handles:
    // children / property names on `Prim` (`GetChildren` / `GetPropertyNames`),
    // targets / connections on `Relationship` / `Attribute` (`GetTargets` /
    // `GetConnections`). The handles reach the cache through [`Self::cache`]
    // and [`Self::masked`], which applies the stage's population; child lists
    // come from [`pcp::IndexCache::populated_children`].

    /// Returns `true` if any layer has a spec at the given composed path.
    ///
    /// For property paths (e.g. `/Prim.attr`), checks whether the property
    /// exists in any layer contributing to the owning prim's composition index.
    /// A property is one of the prim's opinions, so a prototype root has none.
    pub(crate) fn has_spec(&self, path: &sdf::Path) -> Result<bool, pcp::QueryError> {
        self.query_at(path, true, Reads::spec_of(path), |g, c| c.has_spec(g, path))
    }

    /// Whether the stage holds an object at `path` (C++
    /// `UsdStage::GetObjectAtPath`): a property some layer has a spec for, or
    /// a prim, which its parent's composed children can name with no spec
    /// ([`pcp::IndexCache::has_object`]).
    pub(crate) fn has_object(&self, path: &sdf::Path) -> Result<bool, pcp::QueryError> {
        self.query_at(path, true, Reads::spec_of(path), |g, c| c.has_object(g, path))
    }

    /// The composed properties on the stage beside the one at each `path` of
    /// `sites` that a rename of the property spec at its `site` in `layers`
    /// renames, at the prims `keep` keeps
    /// ([`pcp::IndexCache::property_dependents`]), each with the index in
    /// `sites` of the site it reads. A property is on the stage when the
    /// stage's population reaches its prim, as C++
    /// `UsdStage::GetPropertyAtPath` finds it. Composes no prim it names.
    pub(crate) fn property_dependents(
        &self,
        layers: &[pcp::LayerId],
        sites: &[(sdf::Path, sdf::Path)],
        keep: impl Fn(&sdf::Path) -> bool,
    ) -> Result<Vec<(usize, sdf::Path)>, pcp::QueryError> {
        self.composition.query(
            |view, cache| {
                let mut found = Vec::new();
                let mut paths = Vec::new();
                for (i, (path, site)) in sites.iter().enumerate() {
                    cache.property_dependents(view, layers, (site, path), &mut paths);
                    for dependent in paths.drain(..) {
                        let prim = dependent.prim_path();
                        if keep(&prim) && cache.population_reaches(view, &prim)? {
                            found.push((i, dependent));
                        }
                    }
                }
                Ok(found)
            },
            self,
        )
    }
    /// Returns the spec type at a composed path from the strongest contributing layer.
    pub(crate) fn spec_type(&self, path: impl sdf::IntoPath) -> Result<Option<sdf::SpecType>, pcp::QueryError> {
        let path = sdf::try_into_path(path)?;
        self.query_at(&path, true, Reads::spec_of(&path), |g, c| c.spec_type(g, &path))
    }

    /// The composed `field` at `path`, undecoded, with its `asset` paths as
    /// `assets` says: what a flattened layer keeps (C++
    /// `Usd_FlattenAccess::GetAllMetadataForFlatten`).
    pub(crate) fn field_with(
        &self,
        path: &sdf::Path,
        field: &str,
        assets: pcp::AssetMode,
    ) -> Result<Option<vt::Value>, pcp::QueryError> {
        self.masked_opinions(path, |g, c| c.resolve_field_with(g, path, field, assets))
    }

    /// Resolves a composed field value by walking the prim index from strongest
    /// to weakest. The post-composition analog of `SdfLayer::GetField` /
    /// `SdfAbstractData::Get`, for fields the typed accessors do not expose;
    /// C++ has no `UsdStage::GetField`. Prefer the typed handles
    /// ([`Attribute::get`], the `Prim::*` accessors, and the `Stage::*`
    /// accessors) where one covers the field — they delegate here.
    ///
    /// For prim paths, walks the prim index nodes. For property paths (containing
    /// a `.`), uses the owning prim's index to determine layer order, then queries
    /// the property spec directly in each layer.
    ///
    /// Returns the composed value: strongest-opinion-wins for plain fields,
    /// with spec 12.2's field-class rules — list-op folding, dictionary
    /// merging, path-expression `%_` composition,
    /// `specifier`/`variability`/`custom` — applied where they hold.
    /// A prototype root reads no field but `specifier`, which is `def` (C++
    /// reads the root through an empty prim index, and `_GetPrimSpecifierImpl`
    /// answers `def` for it).
    ///
    /// `None` if no layer provides a value. A [`vt::Value::ValueBlock`]
    /// blocks the opinions weaker than it: the composed result is whatever
    /// the stronger opinions alone produce, or `None` when the block is the
    /// strongest opinion.
    ///
    /// The return type is generic: use `vt::Value` to get the raw enum, or a
    /// concrete type (e.g. `bool`, `f64`, `String`) to convert automatically
    /// via [`TryFrom<vt::Value>`].
    ///
    /// Accepts both [`sdf::FieldKey`] and `&str` as the field name.
    ///
    /// [`Attribute::get`]: crate::usd::Attribute::get
    pub fn field<T>(&self, path: impl sdf::IntoPath, field: impl AsRef<str>) -> Result<Option<T>, pcp::QueryError>
    where
        T: TryFrom<vt::Value>,
        T::Error: Into<pcp::QueryError>,
    {
        self.settle()?;
        let path = sdf::try_into_path(path)?;
        let field = field.as_ref();
        let mut raw = self.field_with(&path, field, pcp::AssetMode::Resolve)?;
        // A prototype root reads no opinions, but is always defined (C++
        // `_GetPrimSpecifierImpl`).
        if raw.is_none() && field == sdf::FieldKey::Specifier.as_str() && self.cache().is_prototype(&path) {
            raw = Some(vt::Value::Specifier(sdf::Specifier::Def));
        }
        // A block the answering opinion holds, which only `variability`
        // composes to, is no value to a typed read.
        if matches!(raw, Some(vt::Value::ValueBlock)) {
            return Ok(T::try_from(vt::Value::ValueBlock).ok());
        }
        usd::decode_value(raw)
    }

    /// The `field` of the property at `path` that `rule` reads, a field
    /// every property spec requires ([`pcp::RequiredRule`]), or `None` where
    /// no spec of the property exists. The property's own accessors choose
    /// the rule.
    pub(crate) fn required_field(
        &self,
        path: &sdf::Path,
        field: sdf::FieldKey,
        rule: pcp::RequiredRule,
    ) -> Result<Option<vt::Value>, pcp::QueryError> {
        self.settle()?;
        let prim = path.prim_path();
        let suffix = path.property_suffix();
        self.masked_opinions(path, |g, c| {
            let indexed = c.composing_prim(g, &prim)?;
            c.required_in(g, &indexed, suffix, field.as_str(), rule)
        })
    }

    /// Runs a composed query at `path` under the stage's population: when the
    /// population does not reach the path's owning prim — the mask excludes it,
    /// or an ancestor is inactive (C++ populates neither) — resolves to
    /// `T::default()` without composing that prim; otherwise runs `query` with
    /// a short mutable cache borrow. This is the query runner the composed
    /// handles ([`Prim`](crate::usd::Prim) /
    /// [`Attribute`](crate::usd::Attribute) /
    /// [`Relationship`](crate::usd::Relationship)) build their scene queries
    /// on.
    pub(crate) fn masked<T: Default>(
        &self,
        path: &sdf::Path,
        query: impl FnMut(&pcp::LayerView<'_>, &mut pcp::IndexCache) -> Result<T, pcp::QueryError>,
    ) -> Result<T, pcp::QueryError> {
        self.query_at(path, true, Reads::Source, query)
    }

    /// Runs a query that reads a prim's opinions, under the stage's population
    /// like [`Self::masked`]. A prototype root answers `T::default()`. C++
    /// reads its opinions through an empty prim index
    /// (`Usd_PrimData::GetPrimIndex`), while its children, validity and flags
    /// come from the index the cache composed for it.
    pub(crate) fn masked_opinions<T: Default>(
        &self,
        path: &sdf::Path,
        query: impl FnMut(&pcp::LayerView<'_>, &mut pcp::IndexCache) -> Result<T, pcp::QueryError>,
    ) -> Result<T, pcp::QueryError> {
        self.query_at(path, true, Reads::Opinions, query)
    }

    /// [`Self::masked_opinions`] outside the stage's population, for the
    /// composition-tier reads that answer for a prim the stage does not hold.
    pub(crate) fn opinions<T: Default>(
        &self,
        path: &sdf::Path,
        query: impl FnMut(&pcp::LayerView<'_>, &mut pcp::IndexCache) -> Result<T, pcp::QueryError>,
    ) -> Result<T, pcp::QueryError> {
        self.query_at(path, false, Reads::Opinions, query)
    }

    /// The runner behind [`Self::masked`], [`Self::masked_opinions`] and
    /// [`Self::opinions`]: answers `T::default()` without running `query`
    /// when `gated` is set and the population does not reach the path's prim
    /// (see [`pcp::IndexCache::population_reaches`]), or when `reads` is
    /// [`Reads::Opinions`] and that prim is a prototype root.
    fn query_at<T: Default>(
        &self,
        path: &sdf::Path,
        gated: bool,
        reads: Reads,
        mut query: impl FnMut(&pcp::LayerView<'_>, &mut pcp::IndexCache) -> Result<T, pcp::QueryError>,
    ) -> Result<T, pcp::QueryError> {
        let prim = path.prim_path();
        // Before the borrow, not inside it: a prototype path is unanswerable
        // until stage population has registered its root, and completing that
        // is itself a composed walk.
        self.resolve_prototype_path(&prim)?;
        self.with_cache(move |g, c| {
            let hidden =
                (gated && !c.population_reaches(g, &prim)?) || (reads == Reads::Opinions && c.is_prototype(&prim));
            if hidden { Ok(T::default()) } else { query(g, c) }
        })
    }

    /// Completes stage population before a query on `prim` is answered, when
    /// `prim` addresses the reserved `/__Prototype_N` namespace.
    ///
    /// The registry that namespace belongs to is filled by composing
    /// instances, so a prototype path is unanswerable until the prims that
    /// share it have been populated — C++ has already done that by the time
    /// `Open` returns, while composition here is demand-driven. Whether the
    /// queried root happens to be registered decides the *result*, never
    /// whether discovery runs: an edit that adds an instance to a prototype
    /// that already exists advances the epoch while leaving the root looking
    /// known.
    ///
    /// Nothing happens for an ordinary stage path, which is every path on a
    /// stage that never asks about a prototype.
    pub(in crate::usd) fn resolve_prototype_path(&self, prim: &sdf::Path) -> Result<(), pcp::QueryError> {
        if !pcp::is_prototype_namespace(prim) {
            return Ok(());
        }
        self.ensure_prototypes_discovered()
    }

    /// Completes stage population unless it is already current for the live
    /// population epoch.
    fn ensure_prototypes_discovered(&self) -> Result<(), pcp::QueryError> {
        self.settle()?;
        if self.prototypes_discovered.get() == Some(self.population_epoch()) {
            return Ok(());
        }
        self.discover_prototypes()
    }

    /// Registers every prototype the stage's population contains (C++'s
    /// open-time `_ComposePrimIndexesInParallel` plus `Usd_InstanceChanges`,
    /// paid on demand instead).
    ///
    /// The walk is the composition's
    /// ([`discover_prototypes`](crate::usd::composition::StageComposition::discover_prototypes))
    /// from the pseudo-root, into every prototype namespace it reaches. It
    /// answers for one coherent population, whose epoch is stamped.
    //
    // TODO(perf): the walk composes — and, under `InitialLoadSet::LoadAll`,
    // loads — the whole populated namespace, so one cheap read of a
    // `/__Prototype_N` path pays for the entire stage; any structural edit
    // advances the epoch and re-arms it. C++ pays the same cost, but eagerly
    // and once per recompose; the generalization here is an incremental pass
    // keyed on the change set, registering only the subtrees an edit could have
    // made instanceable.
    fn discover_prototypes(&self) -> Result<(), pcp::QueryError> {
        let epoch = self.composition.discover_prototypes(self)?;
        self.prototypes_discovered.set(Some(epoch));
        Ok(())
    }

    /// Returns a handle to a prim's composition index (C++
    /// `UsdPrim::GetPrimIndex`). The handle is a cheap `(stage, path)` value;
    /// each of its queries borrows the cache briefly, so it can be held and
    /// reused freely.
    pub fn prim_index(&self, prim: impl sdf::IntoPath) -> Result<usd::PrimIndexRef, sdf::PathParseError> {
        Ok(usd::PrimIndexRef::new(self, sdf::try_into_path(prim)?))
    }

    /// Returns every prototype root (`/__Prototype_N`) this stage's population
    /// contains, sorted by path (C++ `UsdStage::GetPrototypes`), so
    /// `/__Prototype_10` comes before `/__Prototype_2`.
    ///
    /// Completing the population is what makes the answer whole: the registry
    /// fills as instances compose, so a stage that has composed nothing knows
    /// no prototypes until this call has walked it. Only a prim the mask
    /// exposes can register, so no filtering is applied here.
    pub fn prototypes(&self) -> Result<Vec<sdf::Path>> {
        self.settle()?;
        self.ensure_prototypes_discovered()?;
        let mut prototypes = self.cache().prototypes();
        prototypes.sort_unstable();
        Ok(prototypes)
    }

    /// Anchors an `asset` an attribute's schema fallback supplied, against the
    /// location the schematics that authored it was resolved from.
    ///
    /// This has no C++ counterpart, and is a deliberate extension rather than a
    /// gap being closed: `UsdStage::_GetAssetPathContext` yields no context for
    /// a fallback-sourced value, and `UsdSchemaRegistry` opens each
    /// `generatedSchema.usda` with `SdfLayer::OpenAsAnonymous`, so C++ has no
    /// location to anchor against in the first place. It stays opt-in — a
    /// family whose schematics layer resolved from nowhere — an anonymous one,
    /// as C++ always has — reads back exactly as C++ leaves it, since resolving
    /// an unanchored relative path
    /// would anchor it at the process working directory and invent a
    /// location the author never named.
    ///
    /// No variable scope is supplied: a schema layer belongs to no layer stack,
    /// so an expression-valued fallback is left unevaluated and unresolved, and
    /// reports nothing — there are no variables in scope for it to be wrong
    /// about. With nothing to evaluate, nothing can fail either, so the error
    /// sink has nothing to collect.
    ///
    /// A value holding no asset paths passes through untouched, so the caller
    /// need only gate on the type when it has its own reason to.
    pub(crate) fn resolve_schema_asset(&self, source: &Schematics, value: vt::Value) -> vt::Value {
        let Some(anchor) = source.resolved_location() else {
            return value;
        };
        let registry = self.composition.layer_registry();
        let mut failures = Vec::new();
        let value = sdf::resolve_asset_paths(&registry, Some(anchor), None, value, &mut failures);
        debug_assert!(
            failures.is_empty(),
            "a schema fallback evaluates nothing, so nothing can fail"
        );
        value
    }
}

/// Which of a prim's composed answers a stage query reads. C++ keeps a
/// prim's source index (`Usd_PrimData::GetSourcePrimIndex`) apart from the
/// index its opinions are read through (`GetPrimIndex`), and the two differ
/// only for a prototype root, whose opinions read empty.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reads {
    /// Children, validity, flags and instancing, from the source index.
    Source,
    /// Values, metadata, properties and stacks, which a prototype root lacks.
    Opinions,
}

impl Reads {
    /// What a spec query at `path` reads: a property is one of its prim's
    /// opinions, and the prim's own spec is part of its source.
    fn spec_of(path: &sdf::Path) -> Self {
        match path.is_property() {
            true => Reads::Opinions,
            false => Reads::Source,
        }
    }
}

/// Per-prim schema type handles, valid as of one pair of composition epochs.
///
/// This is the stage-local half of prim type resolution: the registry caches
/// definitions by type identity, and this remembers which identity each prim
/// currently has.
///
/// Two epochs stamp it, because a prim's identity moves in two unrelated ways.
/// Authoring `typeName`, `apiSchemas`, or the stage's `fallbackPrimTypes` moves
/// it directly, which is the type-opinion epoch; and any structural change —
/// a reference, a variant switch, muting, a load rule, a prim removal — can
/// change which opinion wins without authoring a type field at all, which is
/// exactly what the population epoch already tracks. Neither covers the other,
/// and a value-only edit advances neither, which is the point.
///
/// A move of either drops the whole memo — cheap, since re-deriving one prim's
/// identity is two composed reads, and it keeps the map bounded by the prims
/// queried since the last one.
#[derive(Default, PartialEq, Eq, Clone, Copy)]
struct TypeEpochs {
    /// See [`pcp::IndexCache::type_opinion_epoch`].
    opinions: u64,
    /// See [`pcp::IndexCache::population_epoch`].
    population: u64,
}

#[derive(Default)]
pub(super) struct PrimTypeMemo {
    epochs: TypeEpochs,
    types: sdf::PathMap<Arc<PrimTypeInfo>>,
}

impl PrimTypeMemo {
    /// The remembered type of a prim, if it was resolved under the epochs still
    /// in effect.
    fn lookup(&self, epochs: TypeEpochs, path: &sdf::Path) -> Option<Arc<PrimTypeInfo>> {
        if self.epochs != epochs {
            return None;
        }
        self.types.get(path).cloned()
    }

    /// Remembers a prim's type, discarding everything resolved under earlier
    /// epochs.
    fn remember(&mut self, epochs: TypeEpochs, path: sdf::Path, info: Arc<PrimTypeInfo>) {
        if self.epochs != epochs {
            self.types.clear();
            self.epochs = epochs;
        }
        self.types.insert(path, info);
    }
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::rc::Rc;
    use std::sync::atomic::Ordering;
    use std::{error, fs};

    use crate::usd::stage::tests::{
        Events, clip_fixture, clip_x, composition_path, define_raw, hooked_stage, in_memory_stage, layer_named,
        set_clip_x, set_hook,
    };
    use crate::usd::stage::{InitialLoadSet, LoadPolicy};

    use super::*;

    /// Querying a field that isn't authored should return None.
    #[test]
    fn field_not_authored() -> Result<()> {
        let path = composition_path("active.usda");
        let stage = Stage::open(&path)?;

        let active = stage.field::<vt::Value>("/World", sdf::FieldKey::Active)?;
        assert_eq!(active, None);

        Ok(())
    }

    /// A prim's schema identity is composed, so a structural edit can move it
    /// without authoring a type field anywhere: adding a reference brings the
    /// target's `typeName` in. The memo of identities must not answer from
    /// before the arc existed.
    #[test]
    fn type_memo_follows_reference() -> Result<()> {
        let stage = in_memory_stage()?;
        stage.define_prim("/Source")?.set_type_name("Xform")?;
        let prim = stage.define_prim("/A")?;
        assert_eq!(
            stage.prim_type_info_composed("/A")?.id().type_name().as_str(),
            "",
            "/A authors no type of its own"
        );

        prim.set_metadata(
            sdf::FieldKey::References.as_str(),
            vt::Value::ReferenceListOp(sdf::ReferenceListOp::prepended([sdf::Reference {
                prim_path: sdf::path("/Source")?,
                ..Default::default()
            }])),
        )?;

        assert_eq!(
            stage.prim_type_info_composed("/A")?.id().type_name().as_str(),
            "Xform",
            "the reference brought a type in, and no type field was authored on /A"
        );
        Ok(())
    }

    /// Authoring `typeName` restales the memo through its own channel: the edit
    /// restructures nothing, so no index is dropped and no population epoch
    /// moves.
    #[test]
    fn type_memo_follows_edit() -> Result<()> {
        let stage = in_memory_stage()?;
        let prim = stage.define_typed_prim("/A", "Scope")?;
        assert_eq!(stage.prim_type_info_composed("/A")?.id().type_name().as_str(), "Scope");

        prim.set_type_name("Xform")?;

        assert_eq!(stage.prim_type_info_composed("/A")?.id().type_name().as_str(), "Xform");
        Ok(())
    }

    /// An edit to a clip layer reaches the value it sources.
    #[test]
    fn clip_edit_reaches_value() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = Stage::open(clip_fixture(dir.path(), "clip.usda")?)?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        set_clip_x(&stage, 7.0)?;
        assert_eq!(clip_x(&stage)?, Some(7.0));
        Ok(())
    }

    /// An edit pointing a clip set at another clip after a read is read by
    /// the next read, and so is the edit pointing it back.
    #[test]
    fn clip_asset_edit_rereads() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = Stage::open(clip_fixture(dir.path(), "clip.usda")?)?;
        fs::write(
            dir.path().join("other.usda"),
            "#usda 1.0\ndef \"M\" {\n    double x.timeSamples = {\n        0: 9,\n    }\n}\n",
        )?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        let clips = usd::ClipsAPI::from_prim_unchecked(stage.prim("/A")?);
        clips.set_clip_asset_paths("default", [sdf::AssetPath::new("./other.usda")])?;
        assert_eq!(clip_x(&stage)?, Some(9.0));
        clips.set_clip_asset_paths("default", [sdf::AssetPath::new("./clip.usda")])?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        Ok(())
    }

    /// One relative clip path authored in two directories names a clip in
    /// each: muting the layer whose opinion wins after a read reads the other
    /// directory's clip, and unmuting it reads its own again.
    #[test]
    fn clip_anchor_mute() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let clips = "(\n    clips = {\n        dictionary default = {\n            \
                     asset[] assetPaths = [@./clip.usda@]\n            string primPath = \"/M\"\n            \
                     double2[] active = [(0, 0)]\n        }\n    }\n)";
        let clip = |value: f64| format!("#usda 1.0\ndef \"M\" {{\n    double x.timeSamples = {{ 0: {value} }}\n}}\n");
        fs::create_dir(dir.path().join("sub"))?;
        fs::write(
            dir.path().join("sub/strong.usda"),
            format!("#usda 1.0\nover \"A\" {clips} {{}}\n"),
        )?;
        fs::write(dir.path().join("sub/clip.usda"), clip(7.0))?;
        fs::write(
            dir.path().join("weak.usda"),
            format!("#usda 1.0\nover \"A\" {clips} {{}}\n"),
        )?;
        fs::write(dir.path().join("clip.usda"), clip(5.0))?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            "#usda 1.0\n(\n    subLayers = [@./sub/strong.usda@, @./weak.usda@]\n)\ndef \"A\" {\n    double x\n}\n",
        )?;
        let stage = Stage::open(root.to_str().expect("utf-8 path"))?;
        assert_eq!(clip_x(&stage)?, Some(7.0));
        let strong = layer_named(&stage, "strong.usda");
        stage.mute_layer(strong.as_str());
        assert_eq!(clip_x(&stage)?, Some(5.0), "the weaker opinion's clip");
        stage.unmute_layer(&strong);
        assert_eq!(clip_x(&stage)?, Some(7.0));
        Ok(())
    }

    /// Muting a layer held for a clip alone takes it from no layer stack,
    /// so the clip still sources the value, before and after the mute.
    #[test]
    fn clip_layer_mute() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = Stage::open(clip_fixture(dir.path(), "clip.usda")?)?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        let clip = layer_named(&stage, "clip.usda");
        stage.mute_layer(clip.as_str());
        assert_eq!(clip_x(&stage)?, Some(5.0));
        stage.unmute_layer(&clip);
        assert_eq!(clip_x(&stage)?, Some(5.0));
        Ok(())
    }

    /// Stages on one registry read a clip layer once, and an edit to it
    /// through one reaches the other's clip value.
    #[test]
    fn shared_clip_one_read() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = clip_fixture(dir.path(), "clip.usda")?;
        let (registry, opens) = sdf::layer_registry::tests::counting_registry();
        let a = Stage::builder().registry(registry.clone()).open(&root)?;
        let b = Stage::builder().registry(registry).open(&root)?;
        assert_eq!(clip_x(&a)?, Some(5.0));
        assert_eq!(clip_x(&b)?, Some(5.0));
        assert_eq!(
            opens.load(Ordering::Relaxed),
            2,
            "the root and the clip, each read once"
        );
        set_clip_x(&b, 7.0)?;
        assert_eq!(clip_x(&a)?, Some(7.0), "the edit through the other stage");
        Ok(())
    }

    /// A layer read first as a clip and then referenced composes its
    /// sublayers into the reference.
    #[test]
    fn clip_then_reference() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = clip_fixture(dir.path(), "clip.usda")?;
        let mut text = fs::read_to_string(&root)?;
        text.push_str("def \"R\" (references = @./clip.usda@</M>) {}\n");
        fs::write(&root, text)?;
        fs::write(
            dir.path().join("clip.usda"),
            "#usda 1.0\n(\n    subLayers = [@./sub.usda@]\n)\ndef \"M\" {\n    double x.timeSamples = {\n        \
             0: 5,\n    }\n}\n",
        )?;
        fs::write(
            dir.path().join("sub.usda"),
            "#usda 1.0\nover \"M\" {\n    def \"Child\" {}\n}\n",
        )?;
        let stage = Stage::open(&root)?;
        assert_eq!(clip_x(&stage)?, Some(5.0), "read as a clip first");
        assert!(
            stage.prim("/R/Child")?.is_valid()?,
            "the reference reaches its sublayer"
        );
        Ok(())
    }

    /// A clip layer leaves the stage with the payload holding its clip set,
    /// and the next read once the payload loads opens it again.
    #[test]
    fn clip_reopens_after_unload() -> Result<()> {
        let dir = tempfile::tempdir()?;
        clip_fixture(dir.path(), "clip.usda")?;
        fs::rename(dir.path().join("root.usda"), dir.path().join("payload.usda"))?;
        let root = dir.path().join("root.usda");
        fs::write(&root, "#usda 1.0\ndef \"P\" (payload = @./payload.usda@</A>) {}\n")?;
        let stage = Stage::builder()
            .load(InitialLoadSet::LoadNone)
            .open(root.to_str().expect("utf-8 path"))?;
        let x = |stage: &Stage| stage.attribute("/P.x")?.get_at::<f64>(usd::TimeCode::new(0.0));
        stage.load("/P", LoadPolicy::WithDescendants)?;
        assert_eq!(x(&stage)?, Some(5.0));
        assert_eq!(stage.layer_count(), 3, "the root, the payload and the clip");
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 1, "the clip left with the payload");
        stage.load("/P", LoadPolicy::WithDescendants)?;
        assert_eq!(x(&stage)?, Some(5.0), "the clip is read again");
        assert_eq!(stage.layer_count(), 3);
        Ok(())
    }

    /// Opening a clip leaves the diagnostics of earlier reads standing.
    #[test]
    fn clip_read_keeps_errors() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = clip_fixture(dir.path(), "clip.usda")?;
        let mut text = fs::read_to_string(&root)?;
        text.push_str("def \"B\" {\n    asset t = @`if(`@\n}\n");
        fs::write(&root, text)?;
        let stage = Stage::open(&root)?;
        let _ = stage.attribute("/B.t")?.get::<sdf::AssetPath>();
        let before = stage.composition_errors().len();
        assert!(before > 0, "the malformed expression is reported");
        assert_eq!(clip_x(&stage)?, Some(5.0));
        assert_eq!(stage.composition_errors().len(), before);
        Ok(())
    }

    /// A clip layer's relocates are reported only while composition uses the
    /// layer: not while it serves a clip alone, then once a payload composes
    /// it, and no longer once the payload unloads and leaves it to the clip.
    #[test]
    fn clip_relocates_follow_composition() -> Result<()> {
        let invalid = |stage: &Stage| {
            stage
                .composition_errors()
                .iter()
                .any(|error| matches!(error, pcp::CompositionDiagnostic::InvalidRelocate { .. }))
        };
        let dir = tempfile::tempdir()?;
        let root = clip_fixture(dir.path(), "clip.usda")?;
        let mut text = fs::read_to_string(&root)?;
        text.push_str("def \"P\" (payload = @./clip.usda@</M>) {}\n");
        fs::write(&root, text)?;
        fs::write(
            dir.path().join("clip.usda"),
            "#usda 1.0\n(\n    relocates = { </M/C/D>: </M> }\n)\ndef \"M\" {\n    double x.timeSamples = {\n        \
             0: 5,\n    }\n}\n",
        )?;
        let stage = Stage::builder().load(InitialLoadSet::LoadNone).open(&root)?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        assert!(!invalid(&stage), "the clip alone reports nothing");
        stage.load("/P", LoadPolicy::WithDescendants)?;
        assert!(stage.prim("/P")?.is_valid()?);
        assert!(invalid(&stage), "composed, the layer's relocates are validated");
        stage.unload("/P")?;
        assert_eq!(stage.layer_count(), 2, "the clip keeps the layer");
        assert!(!invalid(&stage), "the clip alone reports nothing again");
        assert_eq!(clip_x(&stage)?, Some(5.0));
        Ok(())
    }

    /// A sublayer composition leaves while a clip reads it, under a parent
    /// that stays, composes its own sublayers again once composition reaches
    /// it: the parent's entry no longer names it until it rejoins.
    #[test]
    fn demoted_sublayer_rejoins() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = clip_fixture(dir.path(), "x.usda")?;
        let mut text = fs::read_to_string(&root)?;
        // `/Q` holds y.usda in composition, so only x.usda changes.
        text.push_str("def \"P\" (payload = @./r.usda@</M>) {}\ndef \"Q\" (references = @./y.usda@</M>) {}\n");
        fs::write(&root, text)?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write(
            "r.usda",
            "#usda 1.0\n(\n    subLayers = [@./x.usda@]\n)\ndef \"M\" {}\n",
        )?;
        write(
            "x.usda",
            "#usda 1.0\n(\n    subLayers = [@./y.usda@]\n)\ndef \"M\" {\n    double x.timeSamples = {\n        \
             0: 5,\n    }\n}\n",
        )?;
        write("y.usda", "#usda 1.0\nover \"M\" {\n    def \"Child\" {}\n}\n")?;
        let stage = Stage::builder().load(InitialLoadSet::LoadNone).open(&root)?;
        assert_eq!(clip_x(&stage)?, Some(5.0), "x.usda serves the clip alone");
        assert!(stage.prim("/Q/Child")?.is_valid()?);
        stage.load("/P", LoadPolicy::WithDescendants)?;
        assert!(stage.prim("/P/Child")?.is_valid()?, "x.usda composes its sublayer");
        // Unsaved edits keep r.usda once its payload unloads.
        stage.edit_layer(&layer_named(&stage, "r.usda"), |e| {
            sdf::PrimSpec::new(e.data_mut(), "/M/Edited", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        stage.unload("/P")?;
        assert_eq!(
            stage.layer_count(),
            4,
            "the root, r.usda, x.usda for the clip and y.usda"
        );
        assert_eq!(clip_x(&stage)?, Some(5.0));
        stage.load("/P", LoadPolicy::WithDescendants)?;
        assert!(stage.prim("/P/Edited")?.is_valid()?);
        assert!(
            stage.prim("/P/Child")?.is_valid()?,
            "x.usda composes its sublayer again"
        );
        Ok(())
    }

    /// A value read that must load a clip fails with
    /// [`sdf::LayerError::Busy`] from inside an edit of the registry's layers,
    /// as an arc load does. A borrowed layer leaves the clip free to load.
    #[test]
    fn clip_load_busy() -> Result<()> {
        let busy = |result: &Result<Option<f64>>| match result {
            Err(crate::Error::Query(error)) => error.is_busy(),
            _ => false,
        };
        let dir = tempfile::tempdir()?;
        let stage = Stage::open(clip_fixture(dir.path(), "clip.usda")?)?;
        let root = stage.root_layer();
        let unloaded = sdf::layer_store::tests::inside_edit(&root, || clip_x(&stage));
        assert!(busy(&unloaded), "{unloaded:?}");
        let guard = root.try_borrow()?;
        assert_eq!(clip_x(&stage)?, Some(5.0), "beside a borrow, the clip loads");
        drop(guard);
        let loaded = sdf::layer_store::tests::inside_edit(&root, || clip_x(&stage));
        assert!(
            busy(&loaded),
            "inside an edit, a loaded clip is not read either: {loaded:?}"
        );
        Ok(())
    }

    /// A clip that cannot be read fails the value read of a set with an
    /// authored manifest, with the load error as its source.
    #[test]
    fn clip_load_keeps_source() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = clip_fixture(dir.path(), "clip.usda")?;
        let text = fs::read_to_string(&root)?.replace(
            "string primPath",
            "asset manifestAssetPath = @./manifest.usda@\n            string primPath",
        );
        fs::write(&root, text)?;
        fs::write(
            dir.path().join("manifest.usda"),
            "#usda 1.0\nover \"M\" {\n    double x\n}\n",
        )?;
        fs::write(dir.path().join("clip.usda"), "#usda 1.0\ndef \"M\" {\n")?;
        let stage = Stage::open(&root)?;
        let Err(crate::Error::Query(pcp::QueryError::ClipLoad(load))) = clip_x(&stage) else {
            panic!("an unreadable clip fails the read");
        };
        assert!(error::Error::source(&*load).is_some(), "the parse error is kept");
        assert!(clip_x(&stage).is_err(), "the failure is remembered");
        Ok(())
    }

    /// A gap filled by interpolating across clips opens the clips it reads,
    /// the nearest later one with a sample, and none beyond it.
    #[test]
    fn interpolate_opens_neighbour() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text);
        write(
            "root.usda",
            "#usda 1.0\ndef \"A\" (\n    clips = {\n        dictionary default = {\n            \
             asset[] assetPaths = [@./a.usda@, @./b.usda@, @./c.usda@]\n            \
             asset manifestAssetPath = @./manifest.usda@\n            string primPath = \"/M\"\n            \
             double2[] active = [(0, 0), (10, 1), (20, 2)]\n            \
             bool interpolateMissingClipValues = 1\n        }\n    }\n)\n{\n    double x\n}\n",
        )?;
        write("manifest.usda", "#usda 1.0\nover \"M\" {\n    double x\n}\n")?;
        write("a.usda", "#usda 1.0\ndef \"M\" {}\n")?;
        for (name, value) in [("b.usda", 7), ("c.usda", 9)] {
            write(
                name,
                &format!("#usda 1.0\ndef \"M\" {{\n    double x.timeSamples = {{\n        0: {value},\n    }}\n}}\n"),
            )?;
        }
        let stage = Stage::open(dir.path().join("root.usda").to_str().expect("utf-8 path"))?;
        assert_eq!(clip_x(&stage)?, Some(7.0), "the gap holds b.usda's sample");
        let opened = stage.layer_identifiers();
        assert!(
            !opened.iter().any(|identifier| identifier.ends_with("c.usda")),
            "{opened:?}"
        );
        Ok(())
    }

    /// A clip whose file appears after a read found it missing is read on
    /// the next read.
    #[test]
    fn clip_appears_later() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = clip_fixture(dir.path(), "late.usda")?;
        let stage = Stage::open(&root)?;
        assert_eq!(clip_x(&stage)?, None);
        fs::copy(dir.path().join("clip.usda"), dir.path().join("late.usda"))?;
        assert_eq!(clip_x(&stage)?, Some(5.0), "the clip is read once it resolves");
        Ok(())
    }

    /// A clip whose asset does not resolve sources nothing, and the read
    /// finds no value.
    #[test]
    fn missing_clip_no_value() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = Stage::open(clip_fixture(dir.path(), "absent.usda")?)?;
        assert_eq!(clip_x(&stage)?, None);
        assert_eq!(clip_x(&stage)?, None, "the failure is remembered");
        assert_eq!(stage.layer_count(), 1);
        Ok(())
    }

    /// A prototype root is a prim with no properties: its own spec answers,
    /// and each property's does not, while its child's property still does.
    #[test]
    fn prototype_root_specs() -> Result<()> {
        let stage = Stage::open(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/fixtures/instancing_root_empty.usda"
        ))?;
        let proto = stage.prim("/A")?.prototype()?.expect("A is an instance");

        assert!(stage.has_spec(&proto)?);
        assert_eq!(stage.spec_type(proto.clone())?, Some(sdf::SpecType::Prim));
        let animated = proto.append_property("animated")?;
        assert!(!stage.has_spec(&animated)?);
        assert_eq!(stage.spec_type(animated)?, None);
        let size = proto.append_path("Child")?.append_property("size")?;
        assert!(stage.has_spec(&size)?);
        assert_eq!(stage.spec_type(size)?, Some(sdf::SpecType::Attribute));
        Ok(())
    }
    /// A sink delivered to while `Stage::prototypes` walks, between its
    /// prims, reads a prototype the walk registered and changes the
    /// interpolation mode: the prototype is named discovered ahead of the
    /// interpolation change, and not again when the walk returns.
    #[test]
    fn interpolation_mid_walk() -> Result<()> {
        /// Records as [`Events`] does, and on hearing a commit reads `/I`'s
        /// prototype and changes the interpolation mode.
        struct Interpolating(Events);
        impl usd::StageSink for Interpolating {
            fn interests(&self) -> usd::Interests {
                self.0.interests()
            }
            fn objects_changed(&self, stage: &Stage, change: &usd::ObjectsChanged<'_>) {
                self.0.objects_changed(stage, change);
                if let usd::Cause::Commit(_) = change.cause {
                    let prim = stage.prim("/I").expect("a prim path");
                    let prototype = prim.prototype().expect("/I reads");
                    assert!(prototype.is_some(), "/I is an instance");
                    stage.set_interpolation(usd::InterpolationType::Held);
                }
            }
        }
        let dir = tempfile::tempdir()?;
        let root = "#usda 1.0\ndef \"I\" (\n    instanceable = true\n    references = </A>\n) {}\ndef \"A\"\n{\n    def \"C\" {}\n}\ndef \"Z\" (references = @c.usda@) {}\ndef \"Y\" {}\n";
        let stage = hooked_stage(
            dir.path(),
            root,
            &[("c.usda", "#usda 1.0\n(\n    defaultPrim = \"C\"\n)\ndef \"C\" {}\n")],
            "c.usda",
        )?;
        let layer = stage.root_layer();
        set_hook(move || define_raw(&layer, "/Later"));
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Interpolating(Events(Rc::clone(&events), true)))?;

        let prototypes = stage.prototypes()?;
        stage.flush()?;
        let [prototype] = prototypes.as_slice() else {
            panic!("one prototype: {prototypes:?}");
        };
        assert_eq!(
            *events.borrow(),
            [
                ("commit", vec![sdf::path("/Later")?]),
                ("discovered", vec![prototype.clone()]),
                ("recomposed", vec![sdf::Path::abs_root()]),
            ]
        );
        Ok(())
    }
}
