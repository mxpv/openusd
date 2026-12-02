//! Opening a stage: [`Stage::open`] and [`Stage::create`], and the
//! [`StageBuilder`] that configures and assembles one.

use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::mem;
use std::rc::Rc;
use std::sync::Arc;

use crate::usd::composition::StageComposition;
use crate::usd::interp::InterpolationType;
use crate::usd::{SchemaRegistry, StagePopulationMask};
use crate::{Result, ar, pcp, sdf, tf, vt};

use super::{ColorConfigFallbacks, EditTarget, InitialLoadSet, Stage, StageInner, TxnTable};

/// Builder for configuring and opening a [`Stage`].
///
/// Created via [`Stage::builder`]. Configures the [`sdf::LayerRegistry`] layers
/// load through (resolver + file formats) and composition options.
pub struct StageBuilder {
    registry: sdf::LayerRegistry,
    /// Where the registry the stage opens over comes from.
    source: RegistrySource,
    /// The scheme resolvers [`uri_resolver`](Self::uri_resolver) named, given
    /// to the registry made when the stage opens.
    uri_resolvers: Vec<Box<dyn ar::Resolver>>,
    /// The formats [`format`](Self::format) named, added to the registry
    /// when the stage opens.
    formats: Vec<&'static dyn sdf::FileFormat>,
    variant_fallbacks: pcp::VariantFallbackMap,
    session_layer: Option<String>,
    initial_load_set: InitialLoadSet,
    population_mask: StagePopulationMask,
    interpolation: InterpolationType,
    muted: HashSet<String>,
    schema_registry: Option<Arc<SchemaRegistry>>,
    color_config_fallbacks: ColorConfigFallbacks,
}

/// Where the registry a [`StageBuilder`] opens its stage over comes from.
enum RegistrySource {
    /// A registry made over the [`ar::DefaultResolver`].
    Default,
    /// The builder's registry, handed to it whole, resolvers and all.
    Given,
    /// A registry made over the resolver [`StageBuilder::resolver`] named.
    Resolver(Box<dyn ar::Resolver>),
}

/// Why a [`StageBuilder`] cannot open its stage as configured.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum StageBuilderError {
    /// Scheme resolvers ([`StageBuilder::uri_resolver`]) were named for a
    /// stage opened over a registry handed to the builder
    /// ([`StageBuilder::registry`]), whose resolvers are fixed when it is
    /// made ([`sdf::LayerRegistry::with_uri_resolvers`]).
    #[error("scheme resolvers are given to a registry when it is made, not to a stage opened over one")]
    UriResolversOverRegistry,
}

/// What a stack open collected: its layers, the diagnostics of the
/// sublayers it could not load, and those failures as the graph records
/// them, so the stage reports each without opening it again.
#[derive(Default)]
struct CollectedLayers {
    layers: Vec<sdf::LoadedLayer>,
    diagnostics: pcp::Diagnostics,
    failures: Vec<pcp::LoadFailureSeed>,
}

impl StageBuilder {
    fn new() -> Self {
        Self {
            registry: sdf::LayerRegistry::default(),
            source: RegistrySource::Default,
            uri_resolvers: Vec::new(),
            formats: Vec::new(),
            variant_fallbacks: pcp::VariantFallbackMap::new(),
            session_layer: None,
            initial_load_set: InitialLoadSet::LoadAll,
            population_mask: StagePopulationMask::all(),
            interpolation: InterpolationType::default(),
            muted: HashSet::new(),
            schema_registry: None,
            color_config_fallbacks: ColorConfigFallbacks::default(),
        }
    }

    /// Sets the [`LayerRegistry`](sdf::LayerRegistry) the stage loads layers
    /// through and holds them in. Stages on one registry share each layer: a
    /// layer one of them holds is read once, and an edit through any of them
    /// reaches the others.
    ///
    /// Opening a stage from inside an edit of the registry's layers, or from
    /// user code (a resolver, a file format) a stage's composition runs, fails
    /// with [`sdf::LayerError::Busy`].
    ///
    /// The registry's resolvers are the ones it was made with: naming a
    /// scheme resolver ([`uri_resolver`](Self::uri_resolver)) as well fails
    /// the open with [`StageBuilderError::UriResolversOverRegistry`]. A
    /// [`resolver`](Self::resolver) named after this takes its place.
    pub fn registry(mut self, registry: sdf::LayerRegistry) -> Self {
        self.registry = registry;
        self.source = RegistrySource::Given;
        self
    }

    /// Sets a custom asset resolver, the primary one of the
    /// [`sdf::LayerRegistry`] the stage opens over, which takes the place of
    /// a [`registry`](Self::registry) named before it.
    pub fn resolver<R: ar::Resolver + 'static>(mut self, resolver: R) -> Self {
        self.source = RegistrySource::Resolver(Box::new(resolver));
        self
    }

    /// Resolves every path that opens with one of the URI schemes `resolver`
    /// declares ([`uri_schemes`](ar::Resolver::uri_schemes)) through it, and
    /// every other path through the primary [`resolver`](Self::resolver) (C++
    /// the URI resolvers `ArGetResolver` dispatches to). A package on one of
    /// the schemes is read through the stage, so the resolver serves only the
    /// package file. A location the resolver
    /// resolves a path to keeps the scheme, so the asset there opens through
    /// it too. Calls add up.
    ///
    /// The open fails with [`ar::SchemeError`] on schemes that cannot be
    /// routed, such as `file`, which the default primary resolver serves
    /// itself, and with [`StageBuilderError::UriResolversOverRegistry`] over
    /// a [`registry`](Self::registry) handed to the builder.
    pub fn uri_resolver<R: ar::Resolver + 'static>(mut self, resolver: R) -> Self {
        self.uri_resolvers.push(Box::new(resolver));
        self
    }

    /// The builder over the registry the stage opens over: the one handed
    /// to it, or one made from the resolvers it names, with the formats it
    /// names added.
    fn settle(mut self) -> Result<Self> {
        let uri_resolvers = mem::take(&mut self.uri_resolvers);
        let resolver: Option<Box<dyn ar::Resolver>> = match mem::replace(&mut self.source, RegistrySource::Given) {
            RegistrySource::Given if !uri_resolvers.is_empty() => {
                return Err(StageBuilderError::UriResolversOverRegistry.into());
            }
            RegistrySource::Given => None,
            RegistrySource::Default if uri_resolvers.is_empty() => None,
            RegistrySource::Default => Some(Box::new(ar::DefaultResolver::new())),
            RegistrySource::Resolver(resolver) => Some(resolver),
        };
        if let Some(resolver) = resolver {
            self.registry = sdf::LayerRegistry::with_uri_resolvers(resolver, uri_resolvers)?;
        }
        for &format in &self.formats {
            self.registry.add_format(format);
        }
        Ok(self)
    }

    /// Reads layers in `format` too, beside the built-in formats, so a
    /// reference, payload or sublayer naming one of its files composes, and
    /// so does a root layer of it. Calls add up, in any order with
    /// [`registry`](Self::registry) and [`resolver`](Self::resolver).
    ///
    /// The format is added to the stage's registry when the stage opens
    /// ([`sdf::LayerRegistry::add_format`]). Every stage on that registry
    /// reads it from then on.
    pub fn format(mut self, format: &'static dyn sdf::FileFormat) -> Self {
        self.formats.push(format);
        self
    }

    /// Sets the stage-level interpolation mode for time-sampled attribute
    /// queries through [`Attribute::get`](crate::usd::Attribute::get). Default
    /// per AOUSD §12.5 is [`InterpolationType::Linear`].
    pub fn interpolation(mut self, mode: InterpolationType) -> Self {
        self.interpolation = mode;
        self
    }

    /// Sets the schemas the stage resolves fallback values against.
    ///
    /// Defaults to [`SchemaRegistry::global`](SchemaRegistry::global), the
    /// process-wide registry. Supply one built through
    /// [`SchemaRegistry::builder`](SchemaRegistry::builder) to give a stage
    /// schemas the process does not have; that carries the core `usd` family
    /// too, and
    /// [`SchemaRegistryBuilder::empty`](crate::usd::SchemaRegistryBuilder::empty)
    /// is what gives a stage none. The registry is pinned for the stage's life.
    pub fn schema_registry(mut self, registry: Arc<SchemaRegistry>) -> Self {
        self.schema_registry = Some(registry);
        self
    }

    /// Sets the session layer for the stage.
    ///
    /// The session layer provides the strongest opinions in the composition,
    /// stronger than even the root layer. It is typically used for temporary,
    /// non-persistent overrides such as variant selections, visibility toggles,
    /// or LOD settings.
    ///
    /// The session layer and its sublayers are collected and prepended to the
    /// layer stack before the root layer.
    ///
    /// # Example
    ///
    /// ```no_run
    /// use openusd::usd;
    ///
    /// let stage = usd::Stage::builder()
    ///     .session_layer("session.usda")
    ///     .open("scene.usda")
    ///     .unwrap();
    ///
    /// assert!(stage.has_session_layer());
    /// ```
    pub fn session_layer(mut self, path: impl Into<String>) -> Self {
        self.session_layer = Some(path.into());
        self
    }

    /// Mutes the given layer identifiers at open time, so they contribute no
    /// opinions to the stage's first composition (see
    /// [`Stage::mute_layer`]). The root layer cannot be muted and a request to
    /// mute it is ignored. C++ has no open-time mute; this mirrors how
    /// [`variant_fallbacks`](Self::variant_fallbacks) and the population mask are
    /// threaded into the initial build.
    ///
    /// # Example
    ///
    /// ```no_run
    /// use openusd::usd;
    ///
    /// let stage = usd::Stage::builder()
    ///     .mute(["override.usda"])
    ///     .open("scene.usda")
    ///     .unwrap();
    /// ```
    pub fn mute(mut self, identifiers: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.muted.extend(identifiers.into_iter().map(Into::into));
        self
    }

    /// Sets the variant fallback map for the stage.
    ///
    /// When a prim has a variant set but no authored selection, the
    /// composition engine tries each fallback in order. The first fallback
    /// matching an existing variant in the set is used; if none match, the
    /// first variant in the set is used as default.
    ///
    /// # Example
    ///
    /// ```no_run
    /// use openusd::usd;
    /// use openusd::pcp::VariantFallbackMap;
    ///
    /// let fallbacks = VariantFallbackMap::new()
    ///     .add("shadingComplexity", ["full", "simple"]);
    ///
    /// let stage = usd::Stage::builder()
    ///     .variant_fallbacks(fallbacks)
    ///     .open("scene.usda")
    ///     .unwrap();
    /// ```
    pub fn variant_fallbacks(mut self, fallbacks: pcp::VariantFallbackMap) -> Self {
        self.variant_fallbacks = fallbacks;
        self
    }

    /// The site's color configuration, which
    /// [`Stage::color_configuration`] reports where the stage's layers author
    /// none (C++ `UsdStage::SetColorConfigFallbacks`, the
    /// `UsdColorConfigFallbacks` entry of a `plugInfo.json`). Unset by
    /// default; an empty path leaves it as it was, as in C++.
    // TODO: read the site's fallbacks from a `plugInfo.json`
    // `UsdColorConfigFallbacks` entry. `usd::SchemaRegistry` reads only each
    // schema's own plug info, and has no site-wide plugin info to hold it.
    pub fn color_configuration_fallback(mut self, config: impl Into<sdf::AssetPath>) -> Self {
        let config = config.into();
        if !config.authored_path.is_empty() {
            self.color_config_fallbacks.configuration = Some(config);
        }
        self
    }

    /// The site's color management system, which
    /// [`Stage::color_management_system`] reports where the stage's layers
    /// author none (C++ `UsdStage::SetColorConfigFallbacks`). Unset by
    /// default; an empty name leaves it as it was, as in C++.
    pub fn color_management_system_fallback(mut self, cms: impl Into<tf::Token>) -> Self {
        let cms = cms.into();
        if !cms.is_empty() {
            self.color_config_fallbacks.management_system = Some(cms);
        }
        self
    }

    /// Sets the initial payload loading behavior.
    pub fn load(mut self, load_set: InitialLoadSet) -> Self {
        self.initial_load_set = load_set;
        self
    }

    /// Sets the stage population mask.
    pub fn mask(mut self, mask: StagePopulationMask) -> Self {
        self.population_mask = mask;
        self
    }

    /// Opens a stage from a root layer file.
    ///
    /// Session layers (if any) are prepended at the front of the layer stack
    /// so they hold the strongest opinions.
    pub fn open(self, root_path: impl AsRef<str>) -> Result<Stage> {
        // One cache scope spans the open. A packaged root is opened once for
        // its default-layer lookup, its probes and its entry reads.
        let _scope = ar::CacheScope::begin();
        let builder = self.settle()?;
        let root = builder
            .registry
            .prepare_root(root_path.as_ref(), ar::ResolverContext::empty())?;
        builder.open_root(root)
    }

    /// Opens a stage on a new, empty root layer written to `root_path` (C++
    /// `UsdStage::CreateNew`), as [`sdf::LayerRegistry::create`] creates it.
    /// [`Stage::root_layer`]'s `save` writes the authored scene back there.
    pub fn create(self, root_path: impl AsRef<str>) -> Result<Stage> {
        let _scope = ar::CacheScope::begin();
        let builder = self.settle()?;
        let root = builder.registry.create(root_path)?;
        builder.open_root(root.into())
    }

    /// Opens a stage whose root is `layer`, a layer already read (C++
    /// `UsdStage::Open(SdfLayerHandle)`). The layer's data is the stage's root
    /// as it stands, unsaved edits included, and its sublayers open through
    /// the builder's registry, as [`open`](Self::open)'s do.
    ///
    /// The root keeps the layer's identifier as given. The builder's registry
    /// takes the layer, sinks and all, and holds it for every stage on the
    /// registry. Fails with [`sdf::LayerError::Duplicate`] when the registry
    /// already holds a layer with its identifier or read from its file.
    pub fn open_layer(self, layer: sdf::Layer) -> Result<Stage> {
        let _scope = ar::CacheScope::begin();
        let builder = self.settle()?;
        let root = builder.registry.adopt(layer).map_err(|refused| refused.error)?;
        builder.open_root(root.into())
    }

    /// Opens a stage over `root`, a root layer the builder's registry holds,
    /// with the session layer the builder names.
    fn open_root(self, root: sdf::LoadedLayer) -> Result<Stage> {
        // The stage root stack is one layer stack whose single expression-variable
        // context (C++ `PcpExpressionVariables`) — the root layer's own variables
        // overlaid by the session root's own — resolves the `${VAR}` sublayers of
        // both the session region and the root region. Compose it once, up front,
        // and collect both regions against it: a session sublayer can then reference
        // a variable authored on the stage root layer (and a root sublayer one on the
        // session), and composition later resolves each `${VAR}` sublayer to the same
        // layer this collection opened.
        let session = self.prepare_session()?;
        let root_stack_vars = self.root_stack_expression_variables(&root, session.as_ref())?;
        // The requested mutes as the identifiers the open meets, the root's
        // left out: muting the root is ignored.
        let anchor = root.handle.anchor_location();
        let mut muted: HashSet<String> = self
            .muted
            .iter()
            .map(|m| self.registry.absolute_path(anchor, m, ar::ResolverContext::empty()))
            .collect();
        muted.remove(&root.identifier);
        muted.remove(root.handle.identifier());
        let session = session
            .map(|session| self.collect_layers(session, &root_stack_vars, &muted))
            .transpose()?
            .unwrap_or_default();
        let root = self.collect_layers(root, &root_stack_vars, &muted)?;
        let session_layer_count = session.layers.len();
        let layers = session.layers.into_iter().chain(root.layers).collect();
        let diagnostics = session.diagnostics.into_iter().chain(root.diagnostics).collect();
        let failures = session.failures.into_iter().chain(root.failures).collect();
        Ok(self.assemble(layers, session_layer_count, diagnostics, failures))
    }

    /// Create an in-memory stage backed by a single writable anonymous root
    /// layer. Mirrors C++ `UsdStage::CreateInMemory`.
    ///
    /// If a session layer was configured on the builder, it is loaded from
    /// disk and prepended just like in [`StageBuilder::open`].
    ///
    /// # Example
    ///
    /// ```
    /// use openusd::usd;
    ///
    /// let stage = usd::Stage::builder()
    ///     .in_memory("anon.usda")
    ///     .unwrap();
    /// stage.define_typed_prim("/World", "Xform").unwrap();
    /// ```
    pub fn in_memory(self, identifier: impl Into<String>) -> Result<Stage> {
        self.open_layer(sdf::Layer::new_anonymous(identifier.into()))
    }

    /// The configured session layer, held ahead of its stack, or `None` when
    /// the builder has none.
    fn prepare_session(&self) -> Result<Option<sdf::LoadedLayer>> {
        Ok(self
            .session_layer
            .as_deref()
            .map(|path| self.registry.prepare_root(path, ar::ResolverContext::empty()))
            .transpose()?)
    }

    /// Opens the sublayer stack of `root`, a root layer
    /// [`LayerRegistry::prepare_root`](sdf::LayerRegistry::prepare_root) holds.
    ///
    /// References and payloads are not followed here — composition opens those
    /// target layers on demand (see [`Stage::with_cache`]), so the population
    /// mask prunes them naturally: a culled prim is never composed, so its arc
    /// targets are never demanded. A missing sublayer is recorded as an
    /// [`UnresolvedSublayer`](pcp::CompositionDiagnostic::UnresolvedSublayer) collection error
    /// rather than aborting the open; one under a muted branch is filtered out
    /// later, once the muted-aware graph exists (see
    /// [`StageBuilder::assemble`](Self::assemble)). A sublayer the builder
    /// mutes, one of the identifiers in `muted`, is not read.
    fn collect_layers(
        &self,
        root: sdf::LoadedLayer,
        ancestor_expr_vars: &HashMap<String, vt::Value>,
        muted: &HashSet<String>,
    ) -> Result<CollectedLayers> {
        let diagnostics = RefCell::new(pcp::Diagnostics::default());
        let failures = RefCell::new(Vec::new());
        // `ancestor_expr_vars` are the expression variables the enclosing context
        // contributes: the session layers' composed set for the root stack, empty
        // for the session stack itself (nothing sublayers it).
        let layers = self.registry.open_prepared_stack(
            root,
            ar::ResolverContext::empty(),
            ancestor_expr_vars,
            false,
            &|error| {
                failures.borrow_mut().extend(pcp::load_failure_seed(&error));
                diagnostics.borrow_mut().report(error.into());
                Ok(())
            },
            &|identifier| {
                if muted.contains(identifier) {
                    sdf::Presence::Excluded
                } else {
                    sdf::Presence::Absent
                }
            },
        )?;
        Ok(CollectedLayers {
            layers,
            diagnostics: diagnostics.into_inner(),
            failures: failures.into_inner(),
        })
    }

    /// Whether the builder's requested mutes name `identifier`, each spelling
    /// anchored against `root`, the root layer's anchor, by
    /// [`LayerRegistry::absolute_path`](sdf::LayerRegistry::absolute_path):
    /// resolved to the identifier its layer interns under. Any spelling of
    /// one layer therefore matches. Lets collection test an interned
    /// identifier for muting before the graph exists.
    fn mutes(&self, root: Option<&ar::ResolvedPath>, identifier: &str) -> bool {
        self.muted
            .iter()
            .any(|m| self.registry.absolute_path(root, m, ar::ResolverContext::empty()) == identifier)
    }

    /// The stage root stack's single expression-variable context (C++
    /// `PcpExpressionVariables`): the stage root layer's own `expressionVariables`
    /// overlaid by the session root's own (session wins), a muted session root
    /// contributing none. Read shallowly from the two root layers — their sublayers
    /// contribute nothing — since it is the fixed context both the session region's
    /// and the root region's `${VAR}` sublayers resolve against.
    fn root_stack_expression_variables(
        &self,
        root: &sdf::LoadedLayer,
        session: Option<&sdf::LoadedLayer>,
    ) -> Result<HashMap<String, vt::Value>> {
        let own = |layer: &sdf::LoadedLayer| -> Result<HashMap<String, vt::Value>> {
            Ok(layer
                .handle
                .read(|layer| sdf::expr::read_variables(layer.data()).map(Cow::into_owned))??)
        };
        let mut vars = own(root)?;
        if let Some(session) = session
            && !self.mutes(root.handle.anchor_location(), &session.identifier)
        {
            let session_own = own(session)?;
            sdf::expr::compose_over(&mut vars, &session_own);
        }
        Ok(vars)
    }

    /// Assemble a [`Stage`] from collected layers: the construction tail every
    /// open of the builder ends in. Any new `Stage` field must be wired in here
    /// once.
    fn assemble(
        self,
        layers: Vec<sdf::LoadedLayer>,
        session_layer_count: usize,
        collection_diagnostics: pcp::Diagnostics,
        failures: Vec<pcp::LoadFailureSeed>,
    ) -> Stage {
        let load_rules = match self.initial_load_set {
            InitialLoadSet::LoadAll => pcp::LoadRules::all(),
            InitialLoadSet::LoadNone => pcp::LoadRules::none(),
        };
        // The root layer stack's identity, from the collected inputs: the root is
        // the first non-session layer, the session layer the first of any. The
        // graph below is populated layer by layer, so this is read from the inputs
        // rather than the (initially empty) graph.
        let root_layer = layers[session_layer_count].handle.clone();
        let session_layer = (session_layer_count > 0).then(|| layers[0].handle.clone());
        let layer_stack_id = pcp::LayerStackIdentifier {
            root_layer: root_layer.location().to_owned(),
            session_layer: session_layer.as_ref().map(|layer| layer.location().to_owned()),
            resolver: self.registry.resolver().identity(),
        };
        // The root layer is the strongest authoring target by default.
        let edit_target = EditTarget::bound(&root_layer, pcp::MapFunction::identity(), layer_stack_id.clone());
        // The graph keeps its own regenerable diagnostics (sublayer cycles,
        // invalid relocates); the cache holds only the one-shot collection errors.
        // `Stage::composition_errors` concatenates the two.
        let stage = Stage(Rc::new(StageInner {
            root_layer,
            session_layer,
            composition: StageComposition::new(
                pcp::LayerGraph::new(self.registry),
                pcp::IndexCache::new(
                    self.variant_fallbacks,
                    load_rules,
                    self.population_mask,
                    collection_diagnostics,
                ),
            ),
            initial_load_set: self.initial_load_set,
            prototypes_discovered: Cell::new(None),
            interpolation: Cell::new(self.interpolation),
            edit_target: RefCell::new(edit_target),
            saved_edit_targets: RefCell::default(),
            layer_stack_id,
            sinks: RefCell::default(),
            groups: Cell::new(0),
            listeners: Cell::default(),
            sinks_changed: Cell::new(false),
            observers: RefCell::default(),
            edit_attribution: TxnTable::default(),
            editor: sdf::EditorId::next(),
            schema_registry: self.schema_registry.unwrap_or_else(|| SchemaRegistry::global().clone()),
            prim_types: RefCell::default(),
            color_config_fallbacks: self.color_config_fallbacks,
        }));
        stage
            .composition
            .initialize(layers, session_layer_count, self.muted, failures, &stage);
        stage
    }
}

impl Stage {
    /// Opens a stage from a root layer file using the [`ar::DefaultResolver`].
    ///
    /// An error opening the root layer fails. Recoverable composition errors in
    /// transitive dependencies are available through
    /// [`Stage::composition_errors`].
    pub fn open(root_path: impl AsRef<str>) -> Result<Self> {
        Self::builder().open(root_path)
    }

    /// Opens a stage on a new, empty root layer written to `root_path` (C++
    /// `UsdStage::CreateNew`); see [`StageBuilder::create`].
    pub fn create(root_path: impl AsRef<str>) -> Result<Self> {
        Self::builder().create(root_path)
    }

    /// Creates a [`StageBuilder`] for configuring how the stage is opened.
    ///
    /// # Example
    ///
    /// ```no_run
    /// use openusd::usd;
    ///
    /// let stage = usd::Stage::builder().open("scene.usda").unwrap();
    /// ```
    pub fn builder() -> StageBuilder {
        StageBuilder::new()
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::atomic::Ordering;

    use crate::tf::par::tests::on_threads;
    use crate::tf::par::*;
    use crate::usd;
    use crate::usd::sink::StageSink;
    use crate::usd::stage::PrimPredicate;
    use crate::usd::stage::tests::{MakeStage, read_ax, shared_fixture, sublayer_layers};

    use super::*;

    /// A stage composes a package of a format added to its registry, the
    /// paths authored inside it anchored in it. Its stack identity is the
    /// resolver's as the stage opened: one opened on the registry before the
    /// format was added keeps its own.
    #[test]
    fn package_format_composes() -> Result<()> {
        use crate::sdf::layer_registry::tests::{BUNDLE, bundle};
        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("x.bundle"),
            bundle(&[
                (
                    "dir/root.usda",
                    b"#usda 1.0\ndef \"A\" (\n    references = @child.usda@</C>\n)\n{\n}\n",
                ),
                ("dir/child.usda", b"#usda 1.0\ndef \"C\" {\n    def \"Leaf\" {}\n}\n"),
            ]),
        )?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            "#usda 1.0\ndef \"S\" (\n    references = @x.bundle@</A>\n)\n{\n}\n",
        )?;
        let registry = sdf::LayerRegistry::default();
        let early = Stage::builder()
            .registry(registry.clone())
            .open(root.to_str().unwrap())?;
        let token = early.layer_stack_id().resolver.clone();
        let stage = Stage::builder()
            .registry(registry.clone())
            .format(&BUNDLE)
            .open(root.to_str().unwrap())?;
        assert!(stage.prim("/S/Leaf")?.is_valid()?, "the bundle's sibling composes");
        assert_ne!(stage.layer_stack_id().resolver, token);
        assert_eq!(early.layer_stack_id().resolver, token);
        Ok(())
    }

    /// A reference into a file of a format the builder adds composes, through
    /// a resolver set after the format.
    #[test]
    fn builder_format_composes() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("lib.planted"), "Thing\n")?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            "#usda 1.0\ndef \"W\" (references = @./lib.planted@</Thing>)\n{\n}\n",
        )?;
        let stage = Stage::builder()
            .format(&sdf::layer_registry::tests::PLANTED)
            .resolver(ar::DefaultResolver::new())
            .open(root.to_str().expect("utf-8 path"))?;
        let prim = stage.prim("/W")?;
        assert_eq!(prim.type_name()?.as_ref().map(|t| t.as_str()), Some("Scope"));
        Ok(())
    }

    /// A format added before the registry is set is added to that registry,
    /// so a second stage on it composes the format's files too.
    #[test]
    fn builder_format_then_registry() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("lib.planted"), "Thing\n")?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            "#usda 1.0\ndef \"W\" (references = @./lib.planted@</Thing>)\n{\n}\n",
        )?;
        let root = root.to_str().expect("utf-8 path");
        let registry = sdf::LayerRegistry::default();
        let first = Stage::builder()
            .format(&sdf::layer_registry::tests::PLANTED)
            .registry(registry.clone())
            .open(root)?;
        assert_eq!(
            first.prim("/W")?.type_name()?.as_ref().map(|t| t.as_str()),
            Some("Scope")
        );
        drop(first);
        let second = Stage::builder().registry(registry).open(root)?;
        assert_eq!(
            second.prim("/W")?.type_name()?.as_ref().map(|t| t.as_str()),
            Some("Scope")
        );
        Ok(())
    }

    /// Stages opened on one registry read each layer once.
    #[test]
    fn shared_registry_one_read() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = shared_fixture(dir.path())?;
        let (registry, opens) = sdf::layer_registry::tests::counting_registry();
        let a = Stage::builder().registry(registry.clone()).open(&path)?;
        assert_eq!(opens.load(Ordering::Relaxed), 2, "the root and its sublayer");
        let b = Stage::builder().registry(registry).open(&path)?;
        assert_eq!(opens.load(Ordering::Relaxed), 2, "the second stage finds both layers");
        assert!(a.prim("/Sub")?.is_valid()?);
        assert!(b.prim("/Sub")?.is_valid()?);
        Ok(())
    }

    /// An edit through one stage on a registry reaches another stage's
    /// composed reads, even ones it cached, and its sinks, as an edit the
    /// other stage did not make.
    #[test]
    fn shared_registry_fans_out() -> Result<()> {
        struct Own(Rc<RefCell<Vec<bool>>>);
        impl StageSink for Own {
            fn after_commit(&self, _: &Stage, change: &usd::CommittedChange<'_>) {
                self.0.borrow_mut().push(change.is_own());
            }
        }

        let dir = tempfile::tempdir()?;
        let path = shared_fixture(dir.path())?;
        let registry = sdf::LayerRegistry::default();
        let a = Stage::builder().registry(registry.clone()).open(&path)?;
        let b = Stage::builder().registry(registry).open(&path)?;
        let (seen_a, seen_b) = (Rc::new(RefCell::new(Vec::new())), Rc::new(RefCell::new(Vec::new())));
        let _sink = a.add_sink(Own(Rc::clone(&seen_a)))?;
        let _sink = b.add_sink(Own(Rc::clone(&seen_b)))?;
        assert!(!b.prim("/A/B")?.is_valid()?);

        a.define_prim("/A/B")?;
        assert_eq!(*seen_a.borrow(), [true]);
        assert_eq!(
            *seen_b.borrow(),
            [false],
            "B's sink hears A's edit as it commits, as foreign"
        );
        assert!(b.prim("/A/B")?.is_valid()?, "B composes A's edit");

        let sub = b.layer(&b.sub_layers(b.root_layer().identifier())[0])?;
        sub.expect("B holds the sublayer").edit(|e| {
            sdf::PrimSpec::new(e.data_mut(), "/Direct", sdf::Specifier::Def, "")?;
            Ok(())
        })?;
        assert_eq!(*seen_b.borrow(), [false, false], "B hears a handle edit as it commits");
        assert!(a.prim("/Direct")?.is_valid()?, "A composes a direct handle edit");
        assert_eq!(*seen_a.borrow(), [true, false], "a handle edit is no stage's own");
        Ok(())
    }

    /// A stage opened on a registry composes the layers it already holds as
    /// they stand, unsaved edits included.
    #[test]
    fn open_finds_unsaved_edit() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = shared_fixture(dir.path())?;
        let (registry, opens) = sdf::layer_registry::tests::counting_registry();
        let a = Stage::builder().registry(registry.clone()).open(&path)?;
        a.define_prim("/Unsaved")?;
        let b = Stage::builder().registry(registry).open(&path)?;
        assert!(b.prim("/Unsaved")?.is_valid()?);
        assert_eq!(opens.load(Ordering::Relaxed), 2, "nothing is read again");
        Ok(())
    }

    /// A registry holds a layer while any stage on it does.
    #[test]
    fn shared_layer_outlives_stage() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = shared_fixture(dir.path())?;
        let registry = sdf::LayerRegistry::default();
        let a = Stage::builder().registry(registry.clone()).open(&path)?;
        let b = Stage::builder().registry(registry.clone()).open(&path)?;
        drop(a);
        assert!(registry.find(&path, None)?.is_some(), "B still holds the root");
        drop(b);
        assert!(registry.find(&path, None)?.is_none(), "no stage holds the root");

        let sub = dir.path().join("sub.usda").to_str().expect("utf-8 path").to_owned();
        let a = Stage::builder().registry(registry.clone()).open(&path)?;
        let b = Stage::builder().registry(registry.clone()).open(&sub)?;
        drop(a);
        assert!(registry.find(&path, None)?.is_none(), "only A held the root");
        assert!(registry.find(&sub, None)?.is_some(), "B holds the sublayer");
        drop(b);
        Ok(())
    }

    /// A stage opened from inside an edit of its registry's layers fails with
    /// [`sdf::LayerError::Busy`].
    #[test]
    fn open_inside_edit_busy() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = shared_fixture(dir.path())?;
        let registry = sdf::LayerRegistry::default();
        let a = Stage::builder().registry(registry.clone()).open(&path)?;
        let opened = sdf::layer_store::tests::inside_edit(&a.root_layer(), || {
            Stage::builder().registry(registry.clone()).open(&path).map(drop)
        });
        assert!(
            matches!(opened, Err(crate::Error::Layer(sdf::LayerError::Busy))),
            "{opened:?}"
        );
        Ok(())
    }

    /// A stage opened over a layer the registry takes refuses a layer whose
    /// identifier the registry already holds.
    #[test]
    fn open_layer_refuses_duplicate() -> Result<()> {
        let registry = sdf::LayerRegistry::default();
        let held = registry
            .adopt(sdf::Layer::new_in_memory("root.usda"))
            .map_err(|refused| refused.error)?;
        let opened = Stage::builder()
            .registry(registry)
            .open_layer(sdf::Layer::new_in_memory("root.usda"));
        assert!(matches!(
            opened,
            Err(crate::Error::Layer(sdf::LayerError::Duplicate { .. }))
        ));
        drop(held);
        Ok(())
    }

    /// An anonymous layer's sublayer entry that names no asset reports an
    /// [`UnresolvedSublayer`](pcp::CompositionDiagnostic::UnresolvedSublayer)
    /// diagnostic rather than vanishing (C++ `PcpErrorInvalidSublayerPath`).
    #[test]
    fn anon_missing_sublayer_reports() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let missing = dir.path().join("missing.usda");
        let stage = Stage::builder().in_memory("root.usda")?;
        let root_id = stage.root_layer().identifier().to_string();
        stage.edit_layer(&root_id, |e| {
            e.pseudo_root_mut()?
                .set_sublayers([missing.to_str().expect("utf-8 path")]);
            Ok(())
        })?;
        assert!(
            stage
                .composition_errors()
                .iter()
                .any(|error| matches!(error, pcp::CompositionDiagnostic::UnresolvedSublayer { .. })),
            "the missing sublayer reports"
        );
        Ok(())
    }

    /// A builder-requested mute takes effect on the first composition, and a
    /// builder mute of the root layer is dropped.
    #[test]
    fn builder_mute_at_open() -> Result<()> {
        let stage = Stage::builder().mute(["strong.usda", "root.usda"]).make_stage(
            sublayer_layers(&[("strong.usda", 9.0), ("weak.usda", 5.0)])?,
            0,
            pcp::Diagnostics::default(),
        );
        assert!(stage.is_layer_muted("strong.usda"));
        assert!(
            !stage.is_layer_muted("root.usda"),
            "a builder mute of the root is dropped"
        );
        assert_eq!(
            read_ax(&stage)?,
            Some(5.0),
            "the muted sublayer is excluded from the start"
        );
        Ok(())
    }

    /// Stages opened on the pool's own threads, each loading its layers
    /// through the read-ahead, all compose: the thread waiting for a
    /// read-ahead's decodes runs them itself when no other thread is free.
    #[test]
    fn pool_thread_reads() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut root = String::from("#usda 1.0\n");
        for name in ["a", "b", "c", "d"] {
            fs::write(
                dir.path().join(format!("{name}.usda")),
                format!("#usda 1.0\ndef \"{name}\" {{\n    def \"Child\" {{}}\n}}\n"),
            )?;
            root.push_str(&format!("def \"{name}\" (references = @{name}.usda@</{name}>) {{}}\n"));
        }
        let root_path = dir.path().join("root.usda");
        fs::write(&root_path, root)?;
        let root_path = root_path.to_string_lossy().into_owned();
        let composed = |_: usize| -> Result<usize> {
            let stage = Stage::open(&root_path)?;
            let mut prims = 0;
            stage.traverse(PrimPredicate::DEFAULT, |_| prims += 1)?;
            Ok(prims)
        };
        on_threads(2, || {
            let counts: Vec<usize> = (0..8).maybe_into_par_iter().map(composed).collect::<Result<_>>()?;
            // Each stage visits the four prims and the child each reference
            // brings.
            assert!(counts.iter().all(|&prims| prims == 8), "{counts:?}");
            Ok(())
        })
    }

    impl MakeStage for StageBuilder {
        fn make_stage(
            self,
            layers: Vec<sdf::Layer>,
            session_layer_count: usize,
            collection_diagnostics: pcp::Diagnostics,
        ) -> Stage {
            let store = self.registry.store();
            let layers = layers
                .into_iter()
                .map(|layer| sdf::layer_registry::tests::hold(&store, layer))
                .collect();
            self.assemble(layers, session_layer_count, collection_diagnostics, Vec::new())
        }
    }
}
