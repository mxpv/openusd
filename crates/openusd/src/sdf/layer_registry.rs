//! Layer loading and the format registry.
//!
//! [`LayerRegistry`] owns the [`ar::Resolver`] and load policy a stage opens
//! layers with, and the file formats it reads them in: the built-in ones and
//! any added with [`add_format`](LayerRegistry::add_format). It dispatches
//! ([`find_by_extension`](LayerRegistry::find_by_extension) /
//! [`find_by_id`](LayerRegistry::find_by_id)) to the
//! [`FileFormat`](super::FileFormat) claiming each layer's extension. It is the
//! Rust seam for C++ `Sdf_LayerRegistry` and `SdfFileFormat::FindByExtension`,
//! with the format plugins C++ discovers process-wide held per registry: it
//! holds the layers [`find_or_open`](LayerRegistry::find_or_open) opens, one
//! per identifier, shared through [`sdf::LayerHandle`]s.
//!
//! References and payloads are not followed here. Composition opens each
//! reference/payload target layer on demand when it reaches the arc (see
//! [`crate::pcp`]), so an un-visited subtree never loads its layers. Only the
//! sublayer stack is opened eagerly, since a layer's sublayers contribute
//! opinions to its own namespace and so must be present whenever the layer is
//! (spec 10.3.1.1).

use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
#[cfg(not(feature = "rayon"))]
use std::marker::PhantomData;
use std::panic::{self, AssertUnwindSafe};
use std::rc::{Rc, Weak};
use std::sync::{Arc, LazyLock, Mutex};

use crate::sdf::usda::UsdaFileFormat;
use crate::sdf::usdc::UsdcFileFormat;
use crate::sdf::usdz::UsdzFileFormat;
use crate::sdf::{self, expr};
use crate::{ar, tf, vt};

static USDA: UsdaFileFormat = UsdaFileFormat;
static USDC: UsdcFileFormat = UsdcFileFormat;
static USDZ: UsdzFileFormat = UsdzFileFormat;
static USD: sdf::UsdFileFormat = sdf::UsdFileFormat;

/// The built-in formats, in lookup order: the formats C++ `Sdf` itself
/// registers. Every [`LayerRegistry`] reads these; one may add others after
/// them ([`LayerRegistry::add_format`]).
pub(crate) static BUILTIN_FORMATS: &[&dyn sdf::FileFormat] = &[&USDA, &USDC, &USDZ, &USD];

/// A file format of a registry's set.
type Format = &'static dyn sdf::FileFormat;

/// The formats a [`LayerRegistry`] reads layers in, in lookup order: the
/// built-in ones, then those added to it. A clone is the same set, which the
/// registry's clones and the layers it holds share.
#[derive(Clone)]
pub(crate) struct FormatSet(Rc<RefCell<Rc<[Format]>>>);

impl Default for FormatSet {
    /// The built-in formats.
    fn default() -> Self {
        Self(Rc::new(RefCell::new(Rc::from(BUILTIN_FORMATS))))
    }
}

impl FormatSet {
    /// The formats as they stand, for a lookup to run over while a format it
    /// calls into is free to reach the set.
    pub(crate) fn list(&self) -> Rc<[Format]> {
        Rc::clone(&self.0.borrow())
    }

    /// Adds `format` after the others, unless the set holds one with its
    /// [`format_id`](sdf::FileFormat::format_id). Returns whether it was
    /// added.
    fn add(&self, format: Format) -> bool {
        let formats = self.list();
        let known = by_id(&formats, &format.format_id()).is_some();
        if !known {
            self.0.replace(formats.iter().copied().chain([format]).collect());
        }
        !known
    }
}

/// An error encountered while opening a layer's sublayer stack that may be
/// recoverable.
///
/// A missing sublayer can be tolerated so loading continues; the `on_error`
/// callback passed to [`LayerRegistry::open_stack`] configures that policy.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub(crate) enum Error {
    /// A sublayer asset path could not be resolved to a physical location.
    #[error("failed to resolve sublayer asset: {asset_path} (referenced by {referencing_layer})")]
    UnresolvedAsset {
        /// The sublayer asset path that could not be resolved.
        asset_path: String,
        /// The layer that declared the sublayer.
        referencing_layer: String,
    },

    /// A sublayer resolved to a physical location but could not be read or
    /// parsed. Only the bad sublayer is dropped; the layer that declared it (and
    /// the rest of the stack) still loads, matching C++ `SdfLayer`, which opens
    /// the parent and reports the unreadable sublayer.
    #[error("failed to read sublayer asset: {asset_path} (referenced by {referencing_layer})")]
    UnreadableAsset {
        /// The sublayer asset path that resolved but could not be read.
        asset_path: String,
        /// The layer that declared the sublayer.
        referencing_layer: String,
        /// The underlying read or parse error, shared with the stage's record
        /// of the failure.
        #[source]
        source: Arc<LoadError>,
    },

    /// An expression-valued (`${VAR}`) sublayer path failed to evaluate, so the
    /// entry selects nothing and only this sublayer is dropped. Converts to the
    /// same composition diagnostic the layer graph regenerates for the entry on
    /// each stack rebuild, so the two report one failure identically.
    #[error("invalid sublayer expression {expression} in {referencing_layer}: {reason}")]
    InvalidExpression {
        /// The raw, unevaluated backtick expression.
        expression: String,
        /// The layer that declared the sublayer.
        referencing_layer: String,
        /// The evaluator's errors, joined.
        reason: String,
    },
}

/// Operational failure that aborts a registry load.
///
/// Recoverable per-sublayer problems are reported as [`Error`] values through
/// the caller's `on_error` handler and never travel through this type.
#[derive(Debug, thiserror::Error)]
pub(crate) enum LoadError {
    /// The asset did not resolve to a physical location.
    #[error("failed to resolve asset path: {asset_path}")]
    Unresolved {
        /// The asset path that did not resolve.
        asset_path: String,
    },

    /// No registered file format claims the resolved location.
    #[error("no file format registered for {resolved}")]
    UnsupportedFormat {
        /// The resolved location.
        resolved: String,
    },

    /// The chosen format failed to read the asset.
    #[error(transparent)]
    Format(#[from] sdf::FormatError),

    /// Reading a field out of an opened layer's data failed.
    #[error(transparent)]
    Data(#[from] sdf::DataError),

    /// The caller's `on_error` handler declined to recover from a sublayer
    /// load failure, aborting the load with it.
    #[error(transparent)]
    Rejected(#[from] Error),

    /// The registry refused to hold a layer it read, or its layers were in use.
    #[error(transparent)]
    Layer(#[from] sdf::LayerError),
}

/// Projects a load failure onto the public [`crate::Error`]: resolution and
/// format-dispatch failures map to the root variants that name them, layer
/// read failures convert transparently, and a rejected sublayer failure rides
/// whole — Display and typed source intact — as a decode failure of the stack
/// being loaded.
impl From<LoadError> for crate::Error {
    fn from(error: LoadError) -> Self {
        match error {
            LoadError::Unresolved { asset_path } => crate::Error::UnresolvedAsset(asset_path),
            LoadError::UnsupportedFormat { resolved } => crate::Error::UnsupportedFormat(resolved),
            LoadError::Format(error) => error.into(),
            LoadError::Data(error) => error.into(),
            LoadError::Rejected(error) => crate::Error::Format(sdf::FormatError::Decode(Box::new(error))),
            LoadError::Layer(error) => error.into(),
        }
    }
}

/// Owns layer loading for a stage: the [`ar::Resolver`] that finds and opens
/// layers, the formats it reads them in, and whether payload arcs are expanded.
///
/// The `pcp::LayerGraph` holds one and opens reference and payload targets on
/// demand through it. The resolver is private: every path that resolves and
/// reads a layer is a method here, and the registry stands in as the
/// [`ar::Resolver`] it fronts where one is asked for, with the identifier
/// rules below applied. This is the Rust analog of C++ `Sdf_LayerRegistry`.
///
/// The registry also holds layers, shared through [`sdf::LayerHandle`]s:
/// [`find_or_open`](Self::find_or_open) returns the layer already open at an
/// identifier under an [`ar::ResolverContext`], unsaved edits included, and
/// opens it only when none is (C++ `SdfLayer::FindOrOpen`). Cloning the
/// registry shares its resolver, its formats and the layers it holds. Every
/// stage opened on the registry holds its layers here, so stages on one
/// registry share each layer and see each other's edits.
///
/// An identifier such as the search path `lib/a.usda` may name another file
/// under each context, so the registry holds a layer read from an asset by
/// the identifier and the context it was read under. A lookup under a
/// context finds the layer that context bound the identifier to first, so
/// a held layer stays the one it returns while it is held, though another
/// file comes first in the search or its own file is deleted. Failing that,
/// the identifier resolves under the context, and a layer held from that
/// location is returned, so contexts that reach one file share its layer;
/// one asking for the layer's own identifier is bound to it from then on.
/// A shared layer is read under the context that opened it, and reloads
/// under that context (see [`sdf::FileFormat::read`]). A layer read from no
/// asset, anonymous or built in memory, is found by its identifier alone,
/// under every context.
///
/// A layer stays held while any handle to it exists. Once its last handle
/// drops, it is freed at the next [`sweep`](Self::sweep), or at once when no
/// handle into the registry remains. The registry itself refers to its layers
/// weakly, as C++ `Sdf_LayerRegistry` does. An edit through one handle
/// borrows the registry's layers whole, so it conflicts with any other access
/// to them (see [`sdf::LayerHandle`]).
#[derive(Clone)]
pub struct LayerRegistry {
    /// The dispatcher every layer the registry holds resolves through.
    resolver: Arc<ar::Dispatcher>,
    /// The formats layers are read in, shared by every clone of the
    /// registry, so the stages holding layers in one store read them in one
    /// set of formats.
    formats: FormatSet,
    /// The store of the layers handles share, shared by every clone of the
    /// registry. Weak: the handles own the store, and the registry starts a
    /// new one when it next holds a layer after the last handle has dropped.
    store: Rc<Cell<Weak<sdf::LayerStore>>>,
    /// The layers a [`ReadAhead`] read that no load has taken yet, by
    /// identifier, shared by every clone of the registry.
    ahead: Rc<RefCell<HashMap<String, AheadLayer>>>,
}

/// Where a [`LayerRegistry`] lookup of an asset path ends.
enum Located {
    /// At a layer open in the registry that the lookup's context finds under
    /// the path's identifier.
    Open(sdf::LayerHandle),
    /// At a layer open in the registry read from the location the path
    /// resolves to, which the lookup's context does not find under the
    /// path's identifier.
    Reached(sdf::LayerHandle),
    /// At a location no open layer was read from.
    Closed {
        /// The canonical identifier the path names.
        identifier: String,
        /// The location it resolves to.
        resolved: ar::ResolvedPath,
    },
    /// Nowhere: the path does not resolve, or names an anonymous layer that
    /// is not open.
    Unresolved,
}

/// A layer as the registry reads it: its canonical identifier,
/// the location it resolved to, and its parsed data, ahead of the
/// [`sdf::Layer`] or sublayer walk built from it.
pub(crate) struct PreparedLayer {
    /// The layer's canonical identifier.
    pub identifier: String,
    /// Where the layer was found.
    pub resolved: ar::ResolvedPath,
    /// The layer's data.
    pub data: sdf::LayerData,
    /// The format the data was read in, or `None` for data that was never
    /// read in one (a layer built in memory).
    pub format: Option<&'static dyn sdf::FileFormat>,
    /// When the asset was modified, taken before its content was read, so a
    /// change made while it was read is not mistaken for the content read.
    pub modified: sdf::layer::AssetTime,
    /// The other assets the data was read from ([`sdf::Read::dependencies`]),
    /// each with when it was modified. A format lists them as it reads, so
    /// their times are taken after the read, as C++ `SdfLayer` takes them,
    /// and a change made to one while it was read goes unnoticed until its
    /// next change.
    pub dependencies: Box<[(ar::ResolvedPath, sdf::layer::AssetTime)]>,
}

/// A layer a load reached, with the identifier the load asked for it under.
/// That is another spelling of the layer's own identifier when the registry
/// held the file under the layer's, so the graph can record it as an alias.
pub(crate) struct LoadedLayer {
    /// The identifier the load asked for.
    pub(crate) identifier: String,
    /// The layer, which the registry holds.
    pub(crate) handle: sdf::LayerHandle,
}

/// What the caller of a stack open has of a layer the open reaches, by
/// canonical identifier.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Presence {
    /// The caller does not hold it: the open reads and emits it.
    Absent,
    /// The caller holds it: the open does not emit it, and walks it again only
    /// in a reload.
    Held,
    /// The caller leaves it out: the open does not read a sublayer it
    /// excludes, and reads and emits an excluded root without walking below
    /// it.
    Excluded,
}

impl From<sdf::LayerHandle> for LoadedLayer {
    /// The layer `handle` names, asked for under its own identifier.
    fn from(handle: sdf::LayerHandle) -> Self {
        Self {
            identifier: handle.identifier().to_owned(),
            handle,
        }
    }
}

impl Default for LayerRegistry {
    /// A registry over the filesystem [`DefaultResolver`](ar::DefaultResolver)
    /// and the built-in formats — what [`Stage::builder`](crate::usd::Stage)
    /// uses unless a registry is configured.
    fn default() -> Self {
        Self::new(Box::new(ar::DefaultResolver::new()))
    }
}

impl LayerRegistry {
    /// A registry resolving asset paths through `resolver`, and the paths
    /// into the built-in package formats through an [`ar::Dispatcher`] over
    /// it.
    pub fn new(resolver: Box<dyn ar::Resolver>) -> Self {
        Self::with_dispatcher(dispatcher(resolver, Vec::new()).expect("no scheme resolver to refuse"))
    }

    /// A registry resolving asset paths through `resolver`, and each path
    /// that opens with a URI scheme one of `uri_resolvers` declares
    /// ([`uri_schemes`](ar::Resolver::uri_schemes)) through that one. Fails
    /// with [`ar::SchemeError`], also for a scheme `resolver` serves itself,
    /// as [`ar::DefaultResolver`] serves `file`.
    pub fn with_uri_resolvers(
        resolver: Box<dyn ar::Resolver>,
        uri_resolvers: Vec<Box<dyn ar::Resolver>>,
    ) -> Result<Self, ar::SchemeError> {
        Ok(Self::with_dispatcher(dispatcher(resolver, uri_resolvers)?))
    }

    /// A registry resolving asset paths through `dispatcher`.
    fn with_dispatcher(dispatcher: ar::Dispatcher) -> Self {
        Self {
            resolver: Arc::new(dispatcher),
            formats: FormatSet::default(),
            store: Rc::default(),
            ahead: Rc::default(),
        }
    }

    /// The resolver the registry resolves asset paths through: the
    /// [`ar::Dispatcher`] over the one it was made with. It knows nothing of
    /// anonymous layers, whose identifiers the registry answers for itself.
    pub fn resolver(&self) -> &dyn ar::Resolver {
        self.resolver.as_ref()
    }

    /// [`resolver`](Self::resolver) as the dispatcher it is, which tells what
    /// a cache scope keeps of its answers.
    pub(crate) fn dispatcher(&self) -> &ar::Dispatcher {
        &self.resolver
    }

    /// [`resolver`](Self::resolver), to hold beside the registry and share
    /// with other threads.
    pub(crate) fn shared_resolver(&self) -> Arc<dyn ar::Resolver> {
        Arc::clone(&self.resolver) as Arc<dyn ar::Resolver>
    }

    /// Reads layers in `format` too, after the formats the registry already
    /// reads. Every clone of the registry reads it from then on, and so does
    /// every layer the registry holds, as C++ registers a `SdfFileFormat`
    /// plugin for the whole process.
    ///
    /// Returns whether the format was added: one whose
    /// [`format_id`](sdf::FileFormat::format_id) the registry already reads is
    /// not, nor a package format whose reader's
    /// [`identity`](ar::PackageResolver::identity) another reader the
    /// registry holds has. Formats of distinct extensions may share a reader.
    /// A lookup takes the first format claiming an extension, so `format`
    /// cannot take over one a built-in format claims.
    ///
    /// A package format's reader
    /// ([`package_resolver`](sdf::FileFormat::package_resolver)) joins the
    /// registry's resolver, so its packages are resolved, opened and anchored
    /// into, and the resolver's [`identity`](ar::Resolver::identity) names it.
    ///
    /// Add a format before the registry opens the layers that need it. A
    /// stage already open does not compose again when a format is added: a
    /// layer it failed to read stays unread until the stage reloads.
    pub fn add_format(&self, format: &'static dyn sdf::FileFormat) -> bool {
        let reader = format.package_resolver();
        if reader.is_some_and(|reader| self.resolver.holds_other_package(reader)) {
            return false;
        }
        let added = self.formats.add(format);
        if added && let Some(reader) = reader {
            // The reader serves only the extensions its format wins, so a
            // format added later never takes over a layer an earlier one
            // reads.
            for extension in won_extensions(&self.formats.list(), format) {
                self.resolver.add_package(extension, reader);
            }
        }
        added
    }

    /// This registry after [`add_format`](Self::add_format), for a registry
    /// built in one expression. Its clones read the format too.
    pub fn with_format(self, format: &'static dyn sdf::FileFormat) -> Self {
        self.add_format(format);
        self
    }

    /// The formats this registry reads layers in, in lookup order.
    pub fn formats(&self) -> Rc<[&'static dyn sdf::FileFormat]> {
        self.formats.list()
    }

    /// The layer open in this registry at `asset_path` under `context`, if
    /// any, unsaved edits included (C++ `SdfLayer::Find`). `None` is the
    /// empty context. The path is identified first, as
    /// [`find_or_open`](Self::find_or_open) does, and a layer read from the
    /// file it resolves to under another identifier is found too. Fails with
    /// [`LayerError::Busy`](sdf::LayerError::Busy) when called from inside an
    /// edit on this registry.
    pub fn find<'a>(
        &self,
        asset_path: impl AsRef<str>,
        context: impl Into<Option<&'a ar::ResolverContext>>,
    ) -> Result<Option<sdf::LayerHandle>, sdf::LayerError> {
        let context = context.into().unwrap_or(ar::ResolverContext::empty());
        let identifier = sdf::absolute_path_at(self.view(context), None, asset_path.as_ref());
        Ok(match self.locate(identifier, context)? {
            Located::Open(handle) | Located::Reached(handle) => Some(handle),
            Located::Closed { .. } | Located::Unresolved => None,
        })
    }

    /// The layer open in this registry at `asset_path` under `context`, or
    /// else that layer read under it and held here, or `None` when the path
    /// does not resolve (C++ `SdfLayer::FindOrOpen`). `None` is the empty
    /// context. A layer already open is returned as it is, with any edits not
    /// yet saved; a changed file is read again only by a reload.
    /// Only the layer itself is opened: the sublayers, references and payloads
    /// it declares stay the asset paths it authored. Fails with
    /// [`LayerError::Busy`](sdf::LayerError::Busy), before reading anything,
    /// when it would have to open a layer from inside an edit on this registry,
    /// or from a resolver a stage calls while it reads the registry's layers.
    pub fn find_or_open<'a>(
        &self,
        asset_path: impl AsRef<str>,
        context: impl Into<Option<&'a ar::ResolverContext>>,
    ) -> crate::Result<Option<sdf::LayerHandle>> {
        let context = context.into().unwrap_or(ar::ResolverContext::empty());
        let _scope = ar::CacheScope::begin();
        let identifier = sdf::absolute_path_at(self.view(context), None, asset_path.as_ref());
        Ok(self.find_or_read(&identifier, context)?.map(|layer| layer.handle))
    }

    /// A new, empty layer at `asset_path`, written there and held here (C++
    /// `SdfLayer::CreateNew`). The resolver names the new asset
    /// ([`create_identifier_for_new_asset`](ar::Resolver::create_identifier_for_new_asset))
    /// and the location it is written at
    /// ([`resolve_for_new_asset`](ar::Resolver::resolve_for_new_asset)), and
    /// the identifier's extension names its format, which may not be a
    /// package. A file already there is replaced.
    ///
    /// Fails with [`Error::UnresolvedAsset`](crate::Error::UnresolvedAsset)
    /// when the resolver gives the asset no location, with
    /// [`LayerError::Duplicate`](sdf::LayerError::Duplicate) when a layer open
    /// here already has the identifier or location, with
    /// [`LayerError::Busy`](sdf::LayerError::Busy) from inside an edit on this
    /// registry, and with the [`sdf::ExportError`] of the write.
    pub fn create(&self, asset_path: impl AsRef<str>) -> crate::Result<sdf::LayerHandle> {
        let resolver = self.resolver();
        let identifier = resolver.create_identifier_for_new_asset(asset_path.as_ref(), None);
        let resolved = resolver
            .resolve_for_new_asset(&identifier)
            .ok_or_else(|| crate::Error::UnresolvedAsset(identifier.clone()))?;
        // A package is written by the tools that pack it, so none is created
        // here (C++ `Sdf_IsPackageOrPackagedLayer`).
        let format = Self::export_format(&self.formats.list(), &identifier, &resolver.extension(&identifier))?;
        if format.is_package() || ar::is_package_relative_path(&identifier) {
            return Err(sdf::ExportError::NotEditable {
                identifier,
                format: format.format_id(),
            }
            .into());
        }
        self.ensure_writable()?;
        let prepared = PreparedLayer {
            identifier,
            resolved,
            data: Box::new(sdf::Data::rooted()),
            format: Some(format),
            modified: sdf::layer::AssetTime::Unread,
            dependencies: Box::default(),
        };
        let layer = sdf::Layer::new_resolved(
            prepared,
            self.resolver.clone(),
            self.formats.clone(),
            ar::ResolverContext::new(),
        );
        let packages = self.package_listings(layer.real_path());
        let handle = self.store().insert(layer, packages).map_err(|refused| refused.error)?;
        handle.save()?;
        Ok(handle)
    }

    /// The registry's resolver under `context`.
    pub(crate) fn view<'a>(&'a self, context: &'a ar::ResolverContext) -> ar::ResolverView<'a> {
        ar::ResolverView::new(self.resolver(), context)
    }

    /// Where the canonical `identifier` leads under `context`: to a layer
    /// open here that `context` finds under it ([`sdf::LayerStore::find`]) or
    /// read from the location it resolves to, or to that location, or
    /// nowhere. An anonymous layer is found by identifier only. Binds
    /// nothing.
    fn locate(&self, identifier: String, context: &ar::ResolverContext) -> Result<Located, sdf::LayerError> {
        let store = self.held();
        if let Some(store) = &store
            && let Some(handle) = store.find(&identifier, context, None)?
        {
            return Ok(Located::Open(handle));
        }
        if sdf::Layer::is_anonymous_identifier(&identifier) {
            return Ok(Located::Unresolved);
        }
        let Some(resolved) = self.resolve_layer(&identifier, context) else {
            return Ok(Located::Unresolved);
        };
        // The resolver may have held a layer under the identifier meanwhile,
        // in a store it started.
        if let Some(store) = &self.held() {
            if let Some(handle) = store.find(&identifier, context, None)? {
                return Ok(Located::Open(handle));
            }
            if let Some(handle) = store.read_from(resolved.as_str())? {
                return Ok(Located::Reached(handle));
            }
        }
        Ok(Located::Closed { identifier, resolved })
    }

    /// The store, while any handle keeps it.
    fn held(&self) -> Option<Rc<sdf::LayerStore>> {
        let weak = self.store.take();
        let store = weak.upgrade();
        self.store.set(weak);
        store
    }

    /// Fails with [`LayerError::Busy`](sdf::LayerError::Busy) while a
    /// composition read or an edit holds the registry's layers. A load that
    /// joins its layers to a stage checks first, as the stage subscribes to
    /// each layer, held already or not.
    fn ensure_writable(&self) -> Result<(), sdf::LayerError> {
        self.held().map_or(Ok(()), |store| store.ensure_writable())
    }

    /// The store, started anew when no handle keeps one.
    pub(crate) fn store(&self) -> Rc<sdf::LayerStore> {
        self.held().unwrap_or_else(|| {
            let store = Rc::default();
            self.store.set(Rc::downgrade(&store));
            store
        })
    }

    /// Hold `layer` here, where [`find`](Self::find) returns it, and return a
    /// handle to it. Any edit it has staged is committed, without notifying its
    /// sinks, and the registry's resolver anchors, reads and saves it from then
    /// on, as it does a layer the registry reads. Fails, handing the layer back
    /// in the [`sdf::AdoptError`], with
    /// [`LayerError::Duplicate`](sdf::LayerError::Duplicate) when a layer read
    /// from its file is already open here, or one found by its identifier
    /// under the context it was read under (under any context, for a layer
    /// read from no asset), and with
    /// [`LayerError::Busy`](sdf::LayerError::Busy) from inside an edit on this
    /// registry, or from a resolver a stage calls while it reads the registry's
    /// layers, and with [`LayerError::Misnamed`](sdf::LayerError::Misnamed)
    /// when the registry's resolver spells its identifier otherwise.
    pub fn adopt(&self, mut layer: sdf::Layer) -> Result<sdf::LayerHandle, sdf::AdoptError> {
        let named = self.in_memory_identifier(layer.identifier());
        if named != layer.identifier() {
            let error = sdf::LayerError::Misnamed {
                identifier: layer.identifier().to_owned(),
                named: named.into_owned(),
            };
            return Err(sdf::AdoptError {
                error,
                layer: Box::new(layer),
            });
        }
        let (resolver, formats) = layer.set_registry(Some(self.resolver.clone()), Some(self.formats.clone()));
        let packages = self.package_listings(layer.real_path());
        self.store().insert(layer, packages).map_err(|mut refused| {
            refused.layer.set_registry(resolver, formats);
            refused
        })
    }

    /// What the package `package` holds, a package nested in another named
    /// by its packaged path (`outer.usdz[inner.usdz]`), while a layer open
    /// here lies in it or in a package whose root layer descends into it.
    /// Fails with
    /// [`LayerError::Busy`](sdf::LayerError::Busy) when called from inside an
    /// edit on this registry.
    pub fn package_files(&self, package: &str) -> Result<Option<ar::PackageFiles>, sdf::LayerError> {
        let Some(store) = self.held() else {
            return Ok(None);
        };
        Ok(store
            .read()?
            .package(package)
            .and_then(|held| held.files())
            .map(|files| ar::PackageFiles::clone(files)))
    }

    /// The packages a layer read from `real_path` holds
    /// ([`sdf::held_packages`]), outermost first, each with what it holds:
    /// the listing the store holds, or else the one its format reads. Empty
    /// while the store is borrowed, where holding the layer fails.
    fn package_listings(&self, real_path: &str) -> sdf::PackageListings {
        let store = self.held();
        let read = match store.as_deref().map(sdf::LayerStore::read).transpose() {
            Ok(read) => read,
            Err(_) => return Vec::new(),
        };
        let packages = read.as_ref().map(sdf::StoreRead::packages);
        sdf::held_packages(real_path, &mut sdf::ReadListing::new(self.resolver(), packages))
    }

    /// What the package at `package` holds, as its reader lists it
    /// ([`ar::PackageResolver::files`]), or `None` where no reader of
    /// `resolver` reads it or it cannot be opened, so it holds nothing to
    /// anchor at.
    pub(crate) fn list_package(resolver: &dyn ar::Resolver, package: &str) -> Option<ar::PackageFiles> {
        resolver
            .package(package)?
            .files(resolver, &ar::ResolvedPath::new(package))
    }

    /// Free the layers whose last handle has dropped. A dropped handle leaves
    /// its layer in memory until a sweep, which
    /// [`find_or_open`](Self::find_or_open) and [`adopt`](Self::adopt) run
    /// before they add a layer, unless it was the last handle into the
    /// registry, which frees every layer it held. A no-op while an edit on this
    /// registry is in progress, while a resolver a stage calls as it reads the
    /// registry's layers runs, or while a stage on it holds its composition
    /// borrowed or is delivering its notifications, the end of which sweeps.
    ///
    /// Under the `rayon` feature the freed layers' data can go to another
    /// thread, and an array in it that views a mapped file keeps the file
    /// mapped until that thread has freed it.
    pub fn sweep(&self) {
        if let Some(store) = self.held() {
            store.sweep();
        }
    }

    /// The identifier an in-memory layer is interned under when `asset_path`
    /// names it, by the resolver's
    /// [`in_memory_identifier`](ar::Resolver::in_memory_identifier). An
    /// anonymous layer identifier is its own, as it is for
    /// [`sdf::absolute_path_at`].
    pub(crate) fn in_memory_identifier<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        if sdf::Layer::is_anonymous_identifier(asset_path) {
            return Cow::Borrowed(asset_path);
        }
        self.resolver().in_memory_identifier(asset_path)
    }

    /// Whether the resolver calls `asset_path`
    /// [context dependent](ar::Resolver::is_context_dependent_path). An
    /// anonymous layer identifier never is: it names the one layer.
    pub(crate) fn is_context_dependent_path(&self, asset_path: &str) -> bool {
        !sdf::Layer::is_anonymous_identifier(asset_path) && self.resolver().is_context_dependent_path(asset_path)
    }

    /// Resolves the layer the composition graph should open at `identifier`.
    ///
    /// This is [`resolve`](ar::Resolver::resolve) deferred to the selected format's
    /// [`resolve_layer`](sdf::FileFormat::resolve_layer): a package
    /// (`pkg.usdz`) resolves to its root layer, its first entry followed into a
    /// package nested there (`pkg.usdz[root.usd]`), so it composes as an
    /// ordinary layer stack and the sublayers and references authored inside
    /// it anchor in-package, while
    /// an ordinary format keeps the resolved location. Generic
    /// [`resolve`](ar::Resolver::resolve) stays package-agnostic for asset-value
    /// resolution and the resolvability probe, which want the package path
    /// itself rather than a layer inside it. A resolved location no registered
    /// format claims passes through unchanged, so [`read`](Self::read) reports
    /// the missing format.
    ///
    /// The format is chosen by extension alone, with no bytes read. The `.usd`
    /// format [delegates](sdf::FileFormat::delegate) a layer to its encoding
    /// only once its bytes are read, and keeps the identity default here, so
    /// the real path does not depend on the encoding.
    pub(crate) fn resolve_layer(&self, identifier: &str, context: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
        Self::resolve_layer_with(&self.formats.list(), self.view(context), identifier)
    }

    /// [`resolve_layer`](Self::resolve_layer) through `resolver`, under its
    /// context, choosing among `formats`.
    pub(crate) fn resolve_layer_with(
        formats: &[Format],
        resolver: ar::ResolverView<'_>,
        identifier: &str,
    ) -> Option<ar::ResolvedPath> {
        let resolved = resolver.resolve(identifier)?;
        match by_extension(formats, &resolver.resolver.extension(resolved.as_str())) {
            Some(format) => format.resolve_layer(resolver.resolver, &resolved),
            None => Some(resolved),
        }
    }

    /// Decodes `bytes` as a layer, choosing the registered format whose
    /// [`matches_content`](sdf::FileFormat::matches_content) claims what they
    /// begin with (C++ `SdfFileFormat::CanRead`).
    ///
    /// This is the door for layer bytes that never came from an asset — a layer
    /// compiled into a program, or one a host hands over — where there is no
    /// extension to dispatch on. Content is therefore the only evidence, and
    /// bytes no format recognizes are
    /// [`Unrecognized`](sdf::FormatError::Unrecognized) rather than guessed at.
    /// A package has no content signature, so a `.usdz` is read from its asset
    /// rather than from bytes. `source_name` names their origin, for
    /// diagnostics that quote a location.
    ///
    /// Returns the data with the format that read it.
    pub fn read_bytes(
        &self,
        bytes: ar::AssetBuffer,
        source_name: &str,
    ) -> Result<(sdf::LayerData, &'static dyn sdf::FileFormat), sdf::FormatError> {
        read_bytes_in(&self.formats.list(), bytes, source_name)
    }

    /// Find the format of this registry claiming `ext` (without the leading
    /// dot, case-insensitive), e.g. `"usda"` or `"usd"`. C++
    /// `SdfFileFormat::FindByExtension`.
    pub fn find_by_extension(&self, ext: &str) -> Option<&'static dyn sdf::FileFormat> {
        by_extension(&self.formats.list(), ext)
    }

    /// The format that writes a layer at `filename`: the first of `formats`
    /// claiming `ext`, the extension read from it, which must be able to
    /// write, with the error an export reports otherwise.
    pub(crate) fn export_format(formats: &[Format], filename: &str, ext: &str) -> Result<Format, sdf::ExportError> {
        let format = by_extension(formats, ext).ok_or_else(|| match ext {
            "" => sdf::ExportError::NoExtension {
                filename: filename.to_owned(),
            },
            other => sdf::ExportError::UnsupportedExtension {
                extension: other.to_owned(),
            },
        })?;
        if !format.caps().can_write() {
            return Err(sdf::ExportError::NotWritable {
                format: format.format_id(),
            });
        }
        Ok(format)
    }

    /// `asset_path`, authored in a layer anchored at `anchor`, as an
    /// identifier through this registry under `context`
    /// ([`sdf::absolute_path_at`]), the packages its rules read listed as the
    /// registry holds them, or else from their assets.
    pub(crate) fn absolute_path(
        &self,
        anchor: Option<&ar::ResolvedPath>,
        asset_path: &str,
        context: &ar::ResolverContext,
    ) -> String {
        let store = self.held();
        let read = store.as_deref().and_then(|store| store.read().ok());
        sdf::absolute_path_with(
            self.view(context),
            anchor,
            asset_path,
            &mut sdf::ReadListing::new(self.resolver(), read.as_ref().map(sdf::StoreRead::packages)),
        )
    }

    /// Drops what the calling thread's cache scope keeps of the packages a
    /// layer read from `real_path` lies in, those nested in them included
    /// ([`ar::PackageResolver::forget`]), so the scope's next read of them
    /// opens them as they are now.
    ///
    /// The outermost package is forgotten through every reader, so a chain
    /// of packages of different formats (`x.bundle[in.usdz[root.usda]]`) is
    /// forgotten at every level, siblings of the layer's own chain included.
    pub(crate) fn forget_packages(resolver: &dyn ar::Resolver, real_path: &str) {
        let outermost = ar::enclosing_packages(real_path)
            .into_iter()
            .next()
            .or_else(|| resolver.package(real_path).is_some().then(|| real_path.to_owned()));
        if let Some(package) = outermost {
            resolver.forget(&package);
        }
    }

    /// Find the format of this registry with the given
    /// [`format_id`](sdf::FileFormat::format_id), e.g. `"usdc"`. C++
    /// `SdfFileFormat::FindById`.
    pub fn find_by_id(&self, id: &str) -> Option<&'static dyn sdf::FileFormat> {
        by_id(&self.formats.list(), id)
    }

    /// The layer the registry holds under the canonical `identifier` for
    /// `context`, or read from the file it resolves to under `context`,
    /// unsaved edits included, or else that layer read under `context` and
    /// held from then on, or `None` when it does not resolve. A layer found
    /// by location whose identifier is `identifier` is bound to it under
    /// `context` from then on ([`sdf::LayerStore::bind`]). Fails with
    /// [`LayerError::Busy`](sdf::LayerError::Busy), before reading anything,
    /// when it would have to hold a layer from inside a composition read or
    /// an edit on this registry.
    pub(crate) fn find_or_read(
        &self,
        identifier: &str,
        context: &ar::ResolverContext,
    ) -> Result<Option<LoadedLayer>, LoadError> {
        let _scope = ar::CacheScope::begin();
        let handle = match self.locate(identifier.to_owned(), context)? {
            Located::Open(handle) => handle,
            Located::Reached(handle) => {
                if handle.identifier() == identifier {
                    self.store().bind(&handle, context)?;
                }
                handle
            }
            Located::Closed { identifier, resolved } => {
                self.ensure_writable()?;
                let layer = self.read_layer(&identifier, context, resolved)?;
                let packages = self.package_listings(layer.real_path());
                self.store().insert(layer, packages).map_err(|refused| refused.error)?
            }
            Located::Unresolved => return Ok(None),
        };
        Ok(Some(LoadedLayer {
            identifier: identifier.to_owned(),
            handle,
        }))
    }

    /// Opens the layer at `identifier` under `context` as an [`sdf::Layer`]
    /// anchored at the location it resolved to, which for a package is its
    /// packaged root layer, or `None` when it does not resolve. The registry
    /// does not hold it.
    pub(crate) fn open_layer(
        &self,
        identifier: &str,
        context: &ar::ResolverContext,
    ) -> Result<Option<sdf::Layer>, LoadError> {
        let _scope = ar::CacheScope::begin();
        let Some(resolved) = self.resolve_layer(identifier, context) else {
            return Ok(None);
        };
        self.read_layer(identifier, context, resolved).map(Some)
    }

    /// The literal sublayers of a layer read ahead
    /// ([`AheadLayer::sublayers`]), anchored at its location under
    /// `context`. Anchoring runs the resolver, which may reach the registry,
    /// so it runs with the layers read ahead released.
    fn literal_sublayers(
        &self,
        sublayers: Option<(ar::ResolvedPath, Vec<String>)>,
        context: &ar::ResolverContext,
    ) -> Vec<String> {
        let Some((resolved, paths)) = sublayers else {
            return Vec::new();
        };
        paths
            .iter()
            .filter(|sublayer| !expr::is_expression(sublayer))
            .map(|sublayer| self.absolute_path(Some(&resolved), sublayer, context))
            .collect()
    }

    /// The layer at `identifier`, which resolved to `resolved` under
    /// `context`: the one read ahead for it, or else read from its asset
    /// under `context`. The layer records `context` as the one it was read
    /// under.
    pub(crate) fn read_layer(
        &self,
        identifier: &str,
        context: &ar::ResolverContext,
        resolved: ar::ResolvedPath,
    ) -> Result<sdf::Layer, LoadError> {
        // TODO(perf): one more stat of the file per layer read; the asset the
        // read opens could carry its modification time.
        // A layer read ahead from another location, under another context,
        // stays for the load that resolves there.
        let ahead = {
            let mut ahead = self.ahead.borrow_mut();
            let taken = ahead.get(identifier).is_some_and(|ahead| ahead.resolved == resolved);
            taken.then(|| ahead.remove(identifier)).flatten()
        };
        let prepared = if let Some(ahead) = ahead {
            ahead.layer?
        } else {
            let modified = sdf::layer::asset_time(self.resolver.as_ref(), identifier, &resolved);
            Self::read(
                &self.formats.list(),
                self.view(context),
                identifier.to_owned(),
                resolved,
                modified,
                &[],
            )?
        };
        Ok(sdf::Layer::new_resolved(
            prepared,
            self.resolver.clone(),
            self.formats.clone(),
            context.clone(),
        ))
    }

    /// The layer at `asset_path`, the one the registry holds or else one read
    /// and held from then on, without opening
    /// its sublayers: the shallow read the stage root stack needs to compose
    /// its root and session layers' own expression variables into one context
    /// before either region's sublayer subtree is collected. The layer is then
    /// handed to [`open_prepared_stack`](Self::open_prepared_stack), and a
    /// sublayer walk that reaches it finds it held, so the layer is parsed
    /// once at open. A path that does not resolve, the empty path
    /// among them, is [`Unresolved`](LoadError::Unresolved); a read failure
    /// propagates.
    pub(crate) fn prepare_root(
        &self,
        asset_path: &str,
        context: &ar::ResolverContext,
    ) -> Result<LoadedLayer, LoadError> {
        self.ensure_writable()?;
        let identifier = sdf::absolute_path_at(self.view(context), None, asset_path);
        let unresolved = || LoadError::Unresolved {
            asset_path: asset_path.to_owned(),
        };
        if identifier.is_empty() {
            return Err(unresolved());
        }
        self.find_or_read(&identifier, context)?.ok_or_else(unresolved)
    }

    /// Opens the layer at `identifier` — a canonical identifier, as
    /// [`create_identifier`](crate::ar::Resolver::create_identifier) produces — together with
    /// its sublayer stack, root (strongest) layer first. Taking the identifier
    /// rather than an asset path keeps a search-path identifier (`lib/x.usda`,
    /// resolved through the search directories) from being re-anchored here.
    ///
    /// Following stops at references and payloads: composition opens those target
    /// layers on demand when it reaches the arc, so an un-visited subtree never
    /// loads them. Only `subLayers` edges are walked, since a layer's sublayer
    /// stack contributes opinions to its own namespace and so must be present
    /// whenever the layer is (spec 10.3.1.1). `presence` reports what the
    /// caller has of a layer (by canonical identifier), so a sublayer shared
    /// with the graph is neither re-read nor re-emitted, and one the caller
    /// excludes is not read.
    ///
    /// A root that does not resolve returns `Ok(None)`; one that resolves but
    /// cannot be read propagates as `Err` — the caller decides how to frame
    /// each. A sublayer that fails to resolve, or that resolves but cannot be
    /// read, is routed to `on_error` and skipped, so one bad sublayer never
    /// fails the whole stack (C++ `SdfLayer` opens the root and reports the bad
    /// sublayer).
    ///
    /// `ancestor_expr_vars` are the overrides the stack that brought the layer
    /// in supplies (the session root's own variables for the stage root stack, a
    /// reference/payload arc's composed set for a target). They overlay the root
    /// layer's own `expressionVariables` — the overrides win — to form the one
    /// context the whole stack resolves its expression-valued `subLayers` paths
    /// against (C++ `PcpExpressionVariables`). Sublayers of the root contribute no
    /// variables, so the context is fixed for the whole walk.
    ///
    /// With `reload`, an already-interned root and its held sublayers are
    /// walked again, as the registry holds them, but not re-emitted. A re-open
    /// under a new expression-variable context then loads the `${VAR}`
    /// sublayers that context resolves, including ones nested below a literal
    /// sublayer, which a first, variable-free open left unresolved. The caller
    /// only reloads for that case.
    ///
    /// The loader reports every load failure raw (a missing or unreadable
    /// sublayer, at whatever site reaches it). Whether such a failure is a
    /// stage diagnostic depends on composition reachability (a failure under a
    /// muted branch contributes nothing), which the composition layer decides
    /// once the muted-aware graph exists (see
    /// [`Stage`](crate::usd::Stage)'s construction).
    pub(crate) fn open_stack(
        &self,
        identifier: &str,
        context: &ar::ResolverContext,
        ancestor_expr_vars: &HashMap<String, vt::Value>,
        reload: bool,
        on_error: &dyn Fn(Error) -> Result<(), Error>,
        presence: &dyn Fn(&str) -> Presence,
    ) -> Result<Option<Vec<LoadedLayer>>, LoadError> {
        self.ensure_writable()?;
        if identifier.is_empty() {
            return Ok(None);
        }
        self.find_or_read(identifier, context)?
            .map(|root| self.open_prepared_stack(root, context, ancestor_expr_vars, reload, on_error, presence))
            .transpose()
    }

    /// [`open_stack`](Self::open_stack) from a root layer
    /// [`prepare_root`](Self::prepare_root) holds.
    pub(crate) fn open_prepared_stack(
        &self,
        root: LoadedLayer,
        context: &ar::ResolverContext,
        ancestor_expr_vars: &HashMap<String, vt::Value>,
        reload: bool,
        on_error: &dyn Fn(Error) -> Result<(), Error>,
        presence: &dyn Fn(&str) -> Presence,
    ) -> Result<Vec<LoadedLayer>, LoadError> {
        let mut layers = Vec::new();
        let mut visited = HashSet::from([root.identifier.clone()]);

        // The whole stack resolves its `${VAR}` sublayers against one context (C++
        // `PcpExpressionVariables`): the root layer's own `expressionVariables`
        // overlaid by the inherited overrides. Sublayers contribute nothing, so it
        // is fixed for the walk.
        let stack_vars = root
            .handle
            .read(|layer| expr::stack_variables(layer.data(), ancestor_expr_vars))??;

        let walk = Walk {
            context,
            stack_vars: &stack_vars,
            reload,
            on_error,
            presence,
        };
        self.open_sublayers(root, &walk, &mut visited, &mut layers)?;
        Ok(layers)
    }

    /// Opens the layer at `identifier` — the canonical identifier a composed
    /// stack's `subLayers` entry resolved to — together with its own sublayer
    /// subtree, strongest first, for a layer joining an already-composed stack
    /// on demand (a `SublayerDemand` in [`crate::pcp`]).
    ///
    /// Unlike [`open_stack`](Self::open_stack), which treats its asset as a new
    /// stack root and composes that layer's own `expressionVariables` into the
    /// context, the subtree opened here joins the enclosing stack, so
    /// `stack_vars` — that stack's composed variables — resolve the whole walk
    /// unchanged: a sublayer contributes no variables (C++
    /// `PcpExpressionVariables`).
    ///
    /// Like [`open_stack`](Self::open_stack), this is a pure loader that knows
    /// nothing of who demanded the layer: a root that does not resolve returns
    /// `Ok(None)` and one that resolves but cannot be read propagates as
    /// `Err`, leaving the caller — who knows the referring layer and authored
    /// entry — to frame the diagnostic. A failure nested inside the subtree is
    /// skipped; it surfaces once the tree is wired into its stack, whose
    /// recompose re-derives the failing entry as its own demand.
    pub(crate) fn open_sublayer_tree(
        &self,
        identifier: &str,
        context: &ar::ResolverContext,
        stack_vars: &HashMap<String, vt::Value>,
        presence: &dyn Fn(&str) -> Presence,
    ) -> Result<Option<Vec<LoadedLayer>>, LoadError> {
        self.ensure_writable()?;
        let Some(layer) = self.find_or_read(identifier, context)? else {
            return Ok(None);
        };
        let mut layers = Vec::new();
        let mut visited = HashSet::from([identifier.to_string()]);
        let walk = Walk {
            context,
            stack_vars,
            reload: false,
            on_error: &|_| Ok(()),
            presence,
        };
        self.open_sublayers(layer, &walk, &mut visited, &mut layers)?;
        Ok(Some(layers))
    }

    /// Reads the layer `identifier` resolved to at `resolved` through
    /// `resolver`, under its context, with the format of `formats` claiming
    /// its extension (C++ `SdfFileFormat::FindByExtension`), or the one it
    /// [delegates](sdf::FileFormat::delegate) the layer's bytes to.
    /// `modified` is the asset's modification time, taken before the read,
    /// and `known` the times of external dependencies taken before it, which
    /// a dependency the read lists again keeps. Each dependency is listed
    /// once, in the order the format first lists it.
    pub(crate) fn read(
        formats: &[Format],
        resolver: ar::ResolverView<'_>,
        identifier: String,
        resolved: ar::ResolvedPath,
        modified: sdf::layer::AssetTime,
        known: &[(ar::ResolvedPath, sdf::layer::AssetTime)],
    ) -> Result<PreparedLayer, LoadError> {
        let path = resolved.as_str();
        let format = chosen_format(formats, resolver.resolver, path)?;
        let (data, dependencies, format) = if format.reads_own_bytes() {
            let bytes = resolver
                .resolver
                .open_asset(&resolved)
                .and_then(|asset| asset.into_buffer())
                .map_err(sdf::FormatError::from)?;
            let (data, format) = decode(format, bytes, path)?;
            (data, Box::default(), format)
        } else {
            let read = format.read(resolver, &resolved)?;
            let mut listed = HashSet::new();
            let dependencies = read
                .dependencies
                .into_iter()
                .filter(|path| listed.insert(path.clone()))
                .map(|path| {
                    let time = known
                        .iter()
                        .find_map(|(known, time)| (*known == path).then_some(*time))
                        .unwrap_or_else(|| sdf::layer::dependency_time(resolver.resolver, &path));
                    (path, time)
                })
                .collect();
            (read.data, dependencies, format)
        };
        Ok(PreparedLayer {
            identifier,
            resolved,
            data,
            format: Some(format),
            modified,
            dependencies,
        })
    }

    /// Emits an already-read layer and recursively opens its sublayers.
    ///
    /// `layer` is read by the caller (the root in
    /// [`open_prepared_stack`](Self::open_prepared_stack), each sublayer in
    /// the loop below) so a sublayer's read failure is routed to `on_error`
    /// while the root's propagates.
    ///
    /// `walk` is what the whole stack opens under, unchanged down the walk:
    /// its expression variables are the root layer's own
    /// `expressionVariables` overlaid by the inherited overrides, computed
    /// once in [`open_prepared_stack`](Self::open_prepared_stack). This
    /// layer's own `expressionVariables` do not contribute; only the stack
    /// root's do (C++ `PcpExpressionVariables`).
    fn open_sublayers(
        &self,
        layer: LoadedLayer,
        walk: &Walk<'_>,
        visited: &mut HashSet<String>,
        layers: &mut Vec<LoadedLayer>,
    ) -> Result<(), LoadError> {
        let Walk {
            context,
            stack_vars,
            reload,
            on_error,
            presence,
        } = *walk;
        let anchor = layer.handle.anchor_location().cloned();
        let identifier = layer.identifier.clone();
        let held = presence(&identifier);
        // An excluded layer reaches here only as the root of the open, which the
        // caller asked for: it is emitted, and nothing beneath it is walked.
        if held == Presence::Excluded {
            layers.push(layer);
            return Ok(());
        }
        let sub_paths = layer.handle.read(|layer| Self::sublayer_paths(layer.data()))?;

        // Emit this layer ahead of its sublayers so the collected stack is
        // strongest-first: a layer overrides the layers it sublayers, and earlier
        // entries in a `subLayers` list override later ones (spec 10.3.1.1). In a
        // reload pass an already-interned layer is re-walked (to reach a `${VAR}`
        // sublayer the new context now resolves) but not re-emitted.
        if held == Presence::Absent {
            layers.push(layer);
        }

        // Failed sublayer identifiers already reported for *this* layer, so a layer
        // that authors the same missing/unreadable sublayer twice reports it once.
        // Kept per referrer (not shared with the pass-wide `visited`) so a failure
        // suppressed here never hides the same sublayer's diagnostic at another,
        // active referrer.
        let mut failed: HashSet<String> = HashSet::new();

        // Sublayers (and references) reached from inside a `.usdz` resolve
        // in-package: a package root is anchored to its first layer, so this
        // layer's `resolved` is already package-relative and its sublayer paths
        // anchor against it the same way any other layer's do.
        for sub_path in sub_paths {
            // Evaluate an expression-valued sublayer path. An unevaluable
            // expression drops only this sublayer — like an unresolved or
            // unreadable one — rather than failing the whole stack open. It has no
            // resolved identifier to key on, so it deduplicates per referrer by its
            // authored path, keeping the three load-failure branches consistent. An
            // expression evaluating to `None` contributes no sublayer and no error
            // (C++ skips it silently).
            let sub_asset = if expr::is_expression(&sub_path) {
                let evaluated = expr::evaluate_string(&sub_path, stack_vars);
                match evaluated.value {
                    Some(evaluated) => evaluated,
                    None if evaluated.errors.is_empty() => continue,
                    None => {
                        if failed.insert(sub_path.clone()) {
                            on_error(Error::InvalidExpression {
                                expression: sub_path,
                                referencing_layer: identifier.clone(),
                                reason: evaluated.errors.join("; "),
                            })?;
                        }
                        continue;
                    }
                }
            } else {
                sub_path
            };

            let sub_id = self.absolute_path(anchor.as_ref(), &sub_asset, context);
            // A sublayer already opened this pass is skipped, and so is one the
            // caller excludes. One the caller holds is skipped too, except in a
            // reload pass, where it is re-walked to reach the `${VAR}` sublayers
            // the new context now resolves below it (it is not re-emitted; see
            // the push above). A failure this layer already reported is skipped
            // too. An empty/degenerate identifier falls through to the resolve
            // below as `UnresolvedAsset`.
            let skipped = match presence(&sub_id) {
                Presence::Absent => false,
                Presence::Held => !reload,
                Presence::Excluded => true,
            };
            if skipped || visited.contains(&sub_id) || failed.contains(&sub_id) {
                continue;
            }
            // Find or read the sublayer. A missing one is a raw load failure reported at
            // this referencing site. It is a leaf (no subtree to walk), so it is not
            // added to the pass-wide `visited`: each referencing layer records its own
            // edge, so a shared missing layer reached from several layers is reported
            // once per referrer and the composition layer can suppress by referrer.
            // A resolved-but-unreadable one is a raw load failure like a missing one,
            // reported at this referencing site and, being a leaf, left out of
            // `visited` (dropping only this layer; the root's read failure propagated
            // from `open_stack`).
            let sublayer = match self.find_or_read(&sub_id, context) {
                Ok(Some(sublayer)) => sublayer,
                Ok(None) => {
                    on_error(Error::UnresolvedAsset {
                        asset_path: sub_asset,
                        referencing_layer: identifier.clone(),
                    })?;
                    failed.insert(sub_id);
                    continue;
                }
                // A borrow conflict is not the sublayer's failure: the load fails.
                Err(LoadError::Layer(sdf::LayerError::Busy)) => return Err(sdf::LayerError::Busy.into()),
                Err(reason) => {
                    on_error(Error::UnreadableAsset {
                        asset_path: sub_asset,
                        referencing_layer: identifier.clone(),
                        source: Arc::new(reason),
                    })?;
                    failed.insert(sub_id);
                    continue;
                }
            };
            // A readable layer is interned and its subtree walked once; claim it in
            // `visited` before recursing so a diamond or cycle does not re-emit it.
            visited.insert(sub_id);

            self.open_sublayers(sublayer, walk, visited, layers)?;
        }

        Ok(())
    }

    /// A layer's `subLayers` asset paths (empty when it declares none).
    pub(crate) fn sublayer_paths(data: &dyn sdf::AbstractData) -> Vec<String> {
        sdf::PseudoRootSpecRef::get(data)
            .and_then(|root| root.sublayers())
            .unwrap_or_default()
    }
}

/// What a sublayer walk ([`LayerRegistry::open_sublayers`]) opens the
/// layers of one stack under, the same for every layer it reaches.
#[derive(Clone, Copy)]
struct Walk<'a> {
    /// The context the sublayers are anchored, resolved and read under.
    context: &'a ar::ResolverContext,
    /// The expression variables the stack's `${VAR}` sublayers evaluate
    /// against.
    stack_vars: &'a HashMap<String, vt::Value>,
    /// Whether layers the caller holds are walked again (see
    /// [`LayerRegistry::open_stack`]).
    reload: bool,
    /// Where a sublayer's load failure goes.
    on_error: &'a dyn Fn(Error) -> Result<(), Error>,
    /// What the caller has of a layer, by canonical identifier.
    presence: &'a dyn Fn(&str) -> Presence,
}

/// The layers one load pass reads ahead in a registry, for the loads of the
/// pass to take ([`LayerRegistry::read_layer`]). Dropped, it has the
/// registry forget those no load took. It is made before anything is read,
/// so a read that unwinds leaves nothing behind.
///
/// TODO: the layers read ahead live in the registry, which every clone
/// shares, and the large ones a query leaves decoding in its
/// [`LargeLayers`]. The query could own both, as one store by canonical
/// identifier, and hand them to its loads: a stack open that reaches a large
/// layer left decoding through an expression sublayer reads it again. The
/// registry's stack open could decode each wave of sublayers itself,
/// leaving one walk of the sublayer rules (muting, expression sublayers)
/// where there are two.
pub(crate) struct ReadAhead {
    /// The registry the layers are read into.
    registry: LayerRegistry,
    /// The context the pass's loads open their layers under, which the
    /// layers read ahead are resolved and anchored under.
    context: ar::ResolverContext,
    /// The identifiers this pass read layers for. A load pass can run inside
    /// another on the same registry, so a pass forgets only its own layers.
    read: Vec<String>,
}

impl ReadAhead {
    /// A read-ahead into `registry` for loads under `context`, which has
    /// read nothing yet.
    pub(crate) fn new(registry: LayerRegistry, context: ar::ResolverContext) -> Self {
        Self {
            registry,
            context,
            read: Vec::new(),
        }
    }

    /// Reads the layers `identifiers` name and the sublayers below them that
    /// the registry does not hold, when there are threads to decode them on
    /// ([`tf::par::is_parallel`]). Each asset is resolved and opened here,
    /// on the calling thread and in the order given, as a load opens it, and
    /// its bytes are decoded on the thread pool, twice as many at once as the
    /// pool has threads, which bounds the bytes held. The sublayers the
    /// decoded layers name by a literal path make the next wave.
    ///
    /// With `large`, a large layer `identifiers` names, of a format that
    /// decodes eagerly
    /// ([`FileFormat::decodes_eagerly`](sdf::FileFormat::decodes_eagerly)),
    /// decodes in the query's scope while the pass goes on, as many at once
    /// as half the pool's threads, and its load waits for a later pass
    /// ([`LargeReads::is_deferred`]); one past that waits, unread, for the
    /// next scope. A layer asked for whose literal sublayers reach one of
    /// those waits with it, and the layer read for it is kept for the next
    /// scope. A large layer an earlier scope decoded
    /// is taken here with the others, and one whose decode panicked is left
    /// to its load. The rest decode before it returns.
    ///
    /// `presence` is how the caller holds a layer, and only a layer it
    /// reports [`Absent`](Presence::Absent) and the registry does not hold
    /// is read. A layer is read only in a format that decodes its own bytes
    /// ([`FileFormat::reads_own_bytes`](sdf::FileFormat::reads_own_bytes)),
    /// the one [`LayerRegistry::read`] would choose. A layer that does not
    /// resolve or cannot be opened is left for the load that asks for it to
    /// report, and one that does not decode is kept with its failure, which
    /// that load reports. One whose decode panics is read by the load that
    /// asks for it.
    pub(crate) fn read<'a>(
        &mut self,
        identifiers: impl IntoIterator<Item = &'a str>,
        presence: &dyn Fn(&str) -> Presence,
        mut large: Option<&mut LargeReads<'_, '_>>,
    ) {
        if !tf::par::is_parallel() {
            return;
        }
        let threads = tf::par::threads();
        let registry = &self.registry;
        let context = &self.context;
        let formats = registry.formats.list();
        // The identifiers asked for, and the canonical ones read.
        let mut seen = HashSet::new();
        let mut canonical = HashSet::new();
        // The canonical identifiers of the layers this read leaves decoding.
        let mut spawned = HashSet::new();
        // The canonical identifier each layer `identifiers` names was read
        // under, by the identifier asked for.
        let mut read_as: HashMap<String, String> = HashMap::new();
        // The layers read that name each literal sublayer, each by the
        // identifier it was asked as, kept when a layer can be left decoding
        // ([`postpone`](Self::postpone)).
        let mut parents_of: HashMap<String, Vec<String>> = HashMap::new();
        let tracked = large.is_some();
        // Admits the layer read for `asked_as` under `identifier`, whose
        // literal sublayers make the next wave. They are read off before the
        // layer joins the layers read ahead: a backend's read may reach the
        // registry.
        let mut admit = |asked_as: &String, identifier: String, read: AheadLayer, next: &mut Vec<String>| {
            let sublayers = read.sublayers();
            // A layer it replaces drops once the map is released.
            let _replaced = registry.ahead.borrow_mut().insert(identifier, read);
            let anchored = registry.literal_sublayers(sublayers, context);
            if tracked {
                for sublayer in &anchored {
                    parents_of.entry(sublayer.clone()).or_default().push(asked_as.clone());
                }
            }
            next.extend(anchored);
        };
        let mut wave: Vec<String> = identifiers.into_iter().map(str::to_owned).collect();
        // Only a layer the caller asks for is left decoding: a sublayer is
        // read by the stack open of the layer above it.
        let mut asked = true;
        while !wave.is_empty() {
            let mut next = Vec::new();
            if let Some(large) = large.as_deref_mut().filter(|_| asked) {
                for identifier in &wave {
                    let Some(decoded) = large.take(identifier) else {
                        continue;
                    };
                    // One whose decode panicked is read by its load.
                    seen.insert(identifier.clone());
                    let Some((taken, read)) = decoded else {
                        continue;
                    };
                    // Recorded first, so a resolver that unwinds while the
                    // sublayers are anchored leaves nothing behind.
                    self.read.push(taken.clone());
                    canonical.insert(taken.clone());
                    read_as.insert(identifier.clone(), taken.clone());
                    admit(identifier, taken, read, &mut next);
                }
            }
            wave.retain(|identifier| {
                presence(identifier) == Presence::Absent
                    && !registry.ahead.borrow().contains_key(identifier)
                    && !large.as_deref().is_some_and(|large| large.is_deferred(identifier))
                    && seen.insert(identifier.clone())
            });
            for chunk in wave.chunks(2 * threads) {
                // What each layer of the chunk decodes to, in the order given.
                let mut decoded: Vec<Option<(String, AheadLayer)>> = chunk.iter().map(|_| None).collect();
                // Opens the layer `identifier` names and returns its source
                // for this pass to decode: `None` for one left decoding in
                // the query's scope, or not read.
                let mut open = |identifier: &String| -> Option<AheadSource> {
                    // Past as many large layers decoding as half the pool's
                    // threads, one waits, unread, for the next scope.
                    let crowded = asked
                        && large
                            .as_deref()
                            .is_some_and(|large| large.spawned >= threads.div_ceil(2));
                    let source = match AheadSource::open(registry, &formats, identifier, context, crowded) {
                        Opened::Source(source) => source,
                        Opened::Crowded => {
                            if let Some(large) = large.as_deref_mut() {
                                large.decoding.insert(identifier.clone());
                            }
                            return None;
                        }
                        Opened::Unread => return None,
                    };
                    // Another spelling of a layer already read, which waits
                    // with it while it decodes.
                    if registry.ahead.borrow().contains_key(&source.identifier)
                        || !canonical.insert(source.identifier.clone())
                    {
                        if let Some(large) = large.as_deref_mut()
                            && spawned.contains(&source.identifier)
                        {
                            large.decoding.insert(identifier.clone());
                        }
                        return None;
                    }
                    match large.as_deref_mut() {
                        Some(large) if asked && source.large && !crowded => {
                            spawned.insert(source.identifier.clone());
                            large.spawn(identifier.clone(), source);
                            None
                        }
                        _ => {
                            self.read.push(source.identifier.clone());
                            if asked {
                                read_as.insert(identifier.clone(), source.identifier.clone());
                            }
                            Some(source)
                        }
                    }
                };
                // Each decode starts on the pool as its asset opens, while the
                // next opens here, and writes the slot of its own layer. The
                // chunk's scope ends once they all have.
                #[cfg(feature = "rayon")]
                rayon::in_place_scope(|scope| {
                    for (identifier, slot) in chunk.iter().zip(&mut decoded) {
                        if let Some(source) = open(identifier) {
                            scope.spawn(move |_| *slot = source.decode_caught());
                        }
                    }
                });
                // A build without the `rayon` feature reads nothing ahead
                // ([`tf::par::is_parallel`]); here it would decode in order.
                #[cfg(not(feature = "rayon"))]
                for (identifier, slot) in chunk.iter().zip(&mut decoded) {
                    if let Some(source) = open(identifier) {
                        *slot = source.decode_caught();
                    }
                }
                for (asked_as, read) in chunk.iter().zip(decoded) {
                    if let Some((identifier, read)) = read {
                        admit(asked_as, identifier, read, &mut next);
                    }
                }
            }
            wave = next;
            asked = false;
        }
        if let Some(large) = large {
            self.postpone(large, &read_as, &parents_of);
        }
    }

    /// Leaves for the next scope each layer asked for (a key of `read_as`)
    /// above a layer left decoding, whose stack open would read that layer
    /// again. It climbs from the layers left decoding that this read reaches
    /// as sublayers to the layers naming each (`parents_of`), so a layer it
    /// leaves leaves the ones above it too. The layer read for each it
    /// leaves is kept for the next scope, so a later round does not read it
    /// again.
    ///
    /// TODO(perf): the sublayers read under a layer it postpones are
    /// forgotten with the pass and read again in the next round, a large one
    /// it reaches only as a sublayer among them. Keeping them needs the one
    /// store by canonical identifier the [`ReadAhead`] TODO names, since a
    /// layer that opens now may share them.
    fn postpone(
        &self,
        large: &mut LargeReads<'_, '_>,
        read_as: &HashMap<String, String>,
        parents_of: &HashMap<String, Vec<String>>,
    ) {
        let mut climbing: Vec<&String> = parents_of.keys().filter(|layer| large.is_deferred(layer)).collect();
        let mut reached: HashSet<&String> = climbing.iter().copied().collect();
        while let Some(layer) = climbing.pop() {
            for parent in parents_of.get(layer).into_iter().flatten() {
                if !reached.insert(parent) {
                    continue;
                }
                climbing.push(parent);
                let Some(identifier) = read_as.get(parent) else {
                    continue;
                };
                let kept = self.registry.ahead.borrow_mut().remove(identifier);
                if let Some(layer) = kept {
                    tf::lock(&large.layers.0).insert(parent.clone(), Some((identifier.clone(), layer)));
                }
                large.decoding.insert(parent.clone());
            }
        }
    }
}

impl Drop for ReadAhead {
    fn drop(&mut self) {
        // The layers drop at the end, once the map is released, so a layer
        // whose drop reaches the registry finds the map free.
        let _forgotten: Vec<AheadLayer> = {
            let mut ahead = self.registry.ahead.borrow_mut();
            self.read
                .iter()
                .filter_map(|identifier| ahead.remove(identifier))
                .collect()
        };
    }
}

/// The layers one query's load passes leave for a later scope
/// ([`LargeReads`]): the large ones it decodes while the passes go on, and
/// those whose stack waits for one. Each is under the identifier asked for,
/// with its canonical identifier, or `None` when its decode panicked.
/// It outlives the scopes the decodes run in, so the passes after a scope
/// closes take what decoded in it; those no pass takes drop with it.
#[derive(Default)]
pub(crate) struct LargeLayers(Mutex<HashMap<String, Option<(String, AheadLayer)>>>);

/// The large layers decoding in one scope of the thread pool
/// (`rayon::in_place_scope`), which a query's load passes leave for a later
/// pass. Closing the scope waits for them, and the passes of the next take
/// them from the [`LargeLayers`]. Without the `rayon` feature nothing is
/// left decoding ([`ReadAhead::read`] reads ahead only on a pool).
pub(crate) struct LargeReads<'a, 's> {
    /// The scope the decodes run in.
    #[cfg(feature = "rayon")]
    scope: &'a rayon::Scope<'s>,
    /// The lifetime the pool's scope is borrowed for.
    #[cfg(not(feature = "rayon"))]
    scope: PhantomData<&'a ()>,
    /// Where each decode leaves its layer.
    layers: &'s LargeLayers,
    /// The identifiers asked for of the layers decoding in this scope, or
    /// waiting for the next: unread, or naming one decoding as a sublayer.
    decoding: HashSet<String>,
    /// How many decodes the scope runs.
    spawned: usize,
}

impl<'a, 's> LargeReads<'a, 's> {
    /// The large layers decoding in `scope` into `layers`, none yet.
    #[cfg(feature = "rayon")]
    pub(crate) fn new(scope: &'a rayon::Scope<'s>, layers: &'s LargeLayers) -> Self {
        Self {
            scope,
            layers,
            decoding: HashSet::new(),
            spawned: 0,
        }
    }

    /// The large layers decoding into `layers`, none yet.
    #[cfg(not(feature = "rayon"))]
    pub(crate) fn new(layers: &'s LargeLayers) -> Self {
        Self {
            scope: PhantomData,
            layers,
            decoding: HashSet::new(),
            spawned: 0,
        }
    }

    /// Whether the layer `identifier` names decodes in this scope: a load
    /// pass leaves it for a pass of the next scope.
    pub(crate) fn is_deferred(&self, identifier: &str) -> bool {
        self.decoding.contains(identifier)
    }

    /// Whether any layer decodes in this scope.
    pub(crate) fn is_waiting(&self) -> bool {
        !self.decoding.is_empty()
    }

    /// Decodes `source`, asked for as `identifier`, in the scope, and here
    /// without the `rayon` feature.
    fn spawn(&mut self, identifier: String, source: AheadSource) {
        self.decoding.insert(identifier.clone());
        self.spawned += 1;
        let layers = self.layers;
        let decode = move || {
            let decoded = source.decode_caught();
            tf::lock(&layers.0).insert(identifier, decoded);
        };
        #[cfg(feature = "rayon")]
        self.scope.spawn(move |_| decode());
        #[cfg(not(feature = "rayon"))]
        decode();
    }

    /// Takes what an earlier scope decoded for `identifier`: the layer with
    /// its canonical identifier, or `None` when its decode panicked.
    // Three states: nothing decoded, a decode that panicked, a layer.
    #[allow(clippy::option_option)]
    fn take(&self, identifier: &str) -> Option<Option<(String, AheadLayer)>> {
        if self.is_deferred(identifier) {
            return None;
        }
        tf::lock(&self.layers.0).remove(identifier)
    }
}

/// What a [`ReadAhead`] read of one layer, for the load that asks for the
/// layer to take.
struct AheadLayer {
    /// Where the layer was found.
    resolved: ar::ResolvedPath,
    /// The layer, or why its bytes did not decode.
    layer: Result<PreparedLayer, sdf::FormatError>,
}

impl AheadLayer {
    /// The sublayer paths the layer authors, with where it was found to
    /// anchor them at ([`LayerRegistry::literal_sublayers`]), or `None` when
    /// it did not decode.
    fn sublayers(&self) -> Option<(ar::ResolvedPath, Vec<String>)> {
        let prepared = self.layer.as_ref().ok()?;
        Some((
            prepared.resolved.clone(),
            LayerRegistry::sublayer_paths(prepared.data.as_ref()),
        ))
    }
}

/// A layer a [`ReadAhead`] opened, ahead of decoding its bytes.
struct AheadSource {
    /// The layer's canonical identifier.
    identifier: String,
    /// Where the layer was found.
    resolved: ar::ResolvedPath,
    /// The format [`LayerRegistry::read`] decodes it with.
    format: Format,
    /// When the asset was modified, taken before it was opened.
    modified: sdf::layer::AssetTime,
    /// The asset's bytes.
    bytes: ar::AssetBuffer,
    /// Whether the layer is large: a load pass with other layers to open
    /// does not wait for it.
    large: bool,
}

/// What [`AheadSource::open`] made of a layer.
enum Opened {
    /// The layer, opened to decode.
    Source(AheadSource),
    /// A layer that may be large, left unread while as many large layers
    /// decode as may.
    Crowded,
    /// A layer not to read ahead.
    Unread,
}

impl AheadSource {
    /// Opens the layer at `identifier` in `registry` to read ahead, as a
    /// load under `context` would find it. A layer the registry holds, that
    /// does not resolve or open, or whose format reads more than its own
    /// bytes is not read. When `crowded`, a layer that may be large is not
    /// read either.
    fn open(
        registry: &LayerRegistry,
        formats: &[Format],
        identifier: &str,
        context: &ar::ResolverContext,
        crowded: bool,
    ) -> Opened {
        let Ok(Located::Closed { identifier, resolved }) = registry.locate(identifier.to_owned(), context) else {
            return Opened::Unread;
        };
        let resolver = registry.resolver();
        let Ok(format) = chosen_format(formats, resolver, resolved.as_str()) else {
            return Opened::Unread;
        };
        if !format.reads_own_bytes() {
            return Opened::Unread;
        }
        let modified = sdf::layer::asset_time(resolver, &identifier, &resolved);
        let Ok(asset) = resolver.open_asset(&resolved) else {
            return Opened::Unread;
        };
        // TODO(perf): a layer whose format delegates to the one its bytes are
        // in is taken as that format says here; its content prefix would tell
        // a crate apart.
        if crowded && format.decodes_eagerly() && asset.size().is_ok_and(|size| size >= LARGE_LAYER as u64) {
            return Opened::Crowded;
        }
        let Ok(bytes) = asset.into_buffer() else {
            return Opened::Unread;
        };
        let large = bytes.len() >= LARGE_LAYER && format.delegate(&bytes).unwrap_or(format).decodes_eagerly();
        Opened::Source(Self {
            identifier,
            resolved,
            format,
            modified,
            bytes,
            large,
        })
    }

    /// [`decode`](Self::decode), or `None` when the decode panics: the load
    /// that asks for the layer reads it.
    fn decode_caught(self) -> Option<(String, AheadLayer)> {
        panic::catch_unwind(AssertUnwindSafe(|| self.decode())).ok()
    }

    /// Decodes the bytes, on whichever thread runs it, into the layer read
    /// ahead under the layer's identifier.
    fn decode(self) -> (String, AheadLayer) {
        let layer = decode(self.format, self.bytes, self.resolved.as_str()).map(|(data, format)| PreparedLayer {
            identifier: self.identifier.clone(),
            resolved: self.resolved.clone(),
            data,
            format: Some(format),
            modified: self.modified,
            dependencies: Box::default(),
        });
        let ahead = AheadLayer {
            resolved: self.resolved,
            layer,
        };
        (self.identifier, ahead)
    }
}

/// The size in bytes from which a layer of a format that decodes eagerly is
/// large: a load pass with other layers to open leaves one decoding and
/// composes what it has.
const LARGE_LAYER: usize = 8 << 20;

/// The first of `formats` whose
/// [`matches_content`](sdf::FileFormat::matches_content) claims what `bytes`
/// begin with.
pub(crate) fn content_match(formats: &[Format], bytes: &[u8]) -> Option<Format> {
    formats.iter().copied().find(|format| format.matches_content(bytes))
}

/// The first of `formats` claiming `ext` (without the leading dot,
/// case-insensitive).
pub(crate) fn by_extension(formats: &[Format], ext: &str) -> Option<Format> {
    formats
        .iter()
        .copied()
        .find(|f| f.extensions().iter().any(|e| e.eq_ignore_ascii_case(ext)))
}

/// The first of `formats` with the given
/// [`format_id`](sdf::FileFormat::format_id).
pub(crate) fn by_id(formats: &[Format], id: &str) -> Option<Format> {
    formats.iter().copied().find(|f| f.format_id() == id)
}

/// The built-in format claiming `ext`, for the `usdz` archive's own entries,
/// which the USDZ specification has be native USD layers or packages.
pub(crate) fn builtin_format(ext: &str) -> Option<Format> {
    by_extension(BUILTIN_FORMATS, ext)
}

/// The format [`LayerRegistry::read`] reads the layer at `path` with: the
/// one its extension names among `formats`.
fn chosen_format(formats: &[Format], resolver: &dyn ar::Resolver, path: &str) -> Result<Format, LoadError> {
    by_extension(formats, &resolver.extension(path)).ok_or_else(|| LoadError::UnsupportedFormat {
        resolved: path.to_string(),
    })
}

/// Decodes `bytes`, read out of `path`, as a layer of `format`: in the format
/// `format` [delegates](sdf::FileFormat::delegate) them to, or else in
/// `format` itself. Returns the data with the format that read it, which the
/// layer records.
pub(crate) fn decode(
    format: Format,
    bytes: ar::AssetBuffer,
    path: &str,
) -> Result<(sdf::LayerData, Format), sdf::FormatError> {
    let format = format.delegate(&bytes).unwrap_or(format);
    Ok((format.read_bytes(bytes, path)?, format))
}

/// Decodes `bytes` as a layer in the first of `formats` whose
/// [`matches_content`](sdf::FileFormat::matches_content) claims what they
/// begin with ([`LayerRegistry::read_bytes`]).
pub(crate) fn read_bytes_in(
    formats: &[Format],
    bytes: ar::AssetBuffer,
    source_name: &str,
) -> Result<(sdf::LayerData, Format), sdf::FormatError> {
    let format = content_match(formats, &bytes).ok_or_else(|| sdf::FormatError::Unrecognized(source_name.into()))?;
    decode(format, bytes, source_name)
}

/// The [`ar::Dispatcher`] over `primary` and the scheme resolvers `schemed`
/// that reads the built-in package formats.
fn dispatcher(
    primary: Box<dyn ar::Resolver>,
    schemed: Vec<Box<dyn ar::Resolver>>,
) -> Result<ar::Dispatcher, ar::SchemeError> {
    let readers: Vec<(&str, &'static dyn ar::PackageResolver)> = BUILTIN_FORMATS
        .iter()
        .filter_map(|&format| Some((format, format.package_resolver()?)))
        .flat_map(|(format, reader)| won_extensions(BUILTIN_FORMATS, format).map(move |extension| (extension, reader)))
        .collect();
    ar::Dispatcher::new(primary, schemed, &readers)
}

/// The extensions of `format` it wins among `formats`: those no format ahead
/// of it claims.
fn won_extensions<'a>(formats: &'a [Format], format: Format) -> impl Iterator<Item = &'static str> + 'a {
    format.extensions().iter().copied().filter(move |&extension| {
        by_extension(formats, extension).is_some_and(|winner| winner.format_id() == format.format_id())
    })
}

/// The dispatcher over a [`DefaultResolver`](ar::DefaultResolver) with no
/// search paths that reads the built-in package formats, shared by every
/// caller: what a layer read through no registry anchors its asset paths
/// through.
pub(crate) fn default_resolver() -> &'static ar::Dispatcher {
    static DEFAULT: LazyLock<ar::Dispatcher> = LazyLock::new(|| {
        dispatcher(Box::new(ar::DefaultResolver::new()), Vec::new()).expect("no scheme resolver to refuse")
    });
    &DEFAULT
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::Result;
    use crate::sdf::FileFormatCaps;
    use crate::sdf::layer::tests::{rewrite, touch_later};
    use crate::sdf::layer_store::tests::{document, documentation};
    use crate::sdf::usdz::UsdzResolver;
    use crate::sdf::usdz::tests::package;
    use crate::tf;
    use crate::tf::par::tests::on_threads;
    use std::ffi::OsString;
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::SystemTime;
    use std::{fs, io, str};

    /// A dispatcher over a [`DefaultResolver`](ar::DefaultResolver) that
    /// reads the built-in package formats, as a registry resolves asset
    /// paths.
    pub(crate) fn dispatcher() -> ar::Dispatcher {
        super::dispatcher(Box::new(ar::DefaultResolver::new()), Vec::new()).expect("no scheme resolver to refuse")
    }

    /// `layer` held in `store`, or the live layer already carrying its
    /// identifier or real path, which a fixture repeating a layer collapses
    /// onto. It is asked for under `layer`'s identifier.
    pub(crate) fn hold(store: &Rc<sdf::LayerStore>, layer: sdf::Layer) -> LoadedLayer {
        let identifier = layer.identifier().to_owned();
        let handle = match store.insert(layer, Vec::new()) {
            Ok(handle) => handle,
            Err(refused) => store
                .find(
                    refused.layer.identifier(),
                    ar::ResolverContext::empty(),
                    Some(refused.layer.real_path()),
                )
                .expect("the store is free")
                .expect("a refused duplicate is held"),
        };
        LoadedLayer { identifier, handle }
    }

    /// A registry over a filesystem resolver, with the count of the assets it
    /// has opened.
    pub(crate) fn counting_registry() -> (LayerRegistry, Arc<AtomicUsize>) {
        let opens = Arc::new(AtomicUsize::new(0));
        let count = Arc::clone(&opens);
        let resolver = HookResolver::new(move |_| {
            count.fetch_add(1, Ordering::Relaxed);
        });
        (LayerRegistry::new(Box::new(resolver)), opens)
    }

    /// A filesystem resolver that calls its hooks before opening each asset
    /// and before identifying each asset path: user code a layer load, or a
    /// sublayer's resolution, runs.
    pub(crate) struct HookResolver {
        inner: ar::DefaultResolver,
        hook: Box<dyn Fn(&ar::ResolvedPath) + Send + Sync>,
        identify: Box<dyn Fn(&str) + Send + Sync>,
    }

    impl HookResolver {
        /// A resolver calling `hook` with each asset's resolved path before
        /// opening it.
        pub(crate) fn new(hook: impl Fn(&ar::ResolvedPath) + Send + Sync + 'static) -> Self {
            Self {
                inner: ar::DefaultResolver::new(),
                hook: Box::new(hook),
                identify: Box::new(|_| {}),
            }
        }

        /// The resolver calling `identify` with each asset path before
        /// creating its identifier.
        pub(crate) fn on_identify(self, identify: impl Fn(&str) + Send + Sync + 'static) -> Self {
            Self {
                identify: Box::new(identify),
                ..self
            }
        }
    }

    impl ar::Resolver for HookResolver {
        fn create_identifier(
            &self,
            asset_path: &str,
            anchor: Option<&ar::ResolvedPath>,
            context: &ar::ResolverContext,
        ) -> String {
            (self.identify)(asset_path);
            self.inner.create_identifier(asset_path, anchor, context)
        }

        fn resolve(&self, asset_path: &str, context: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
            self.inner.resolve(asset_path, context)
        }

        fn create_default_context(&self) -> ar::ResolverContext {
            self.inner.create_default_context()
        }

        fn create_default_context_for_asset(&self, asset_path: &str) -> ar::ResolverContext {
            self.inner.create_default_context_for_asset(asset_path)
        }

        fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ar::ResolvedPath> {
            self.inner.resolve_for_new_asset(asset_path)
        }

        fn open_asset(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
            (self.hook)(resolved_path);
            self.inner.open_asset(resolved_path)
        }

        fn modification_timestamp(&self, asset_path: &str, resolved_path: &ar::ResolvedPath) -> Option<SystemTime> {
            self.inner.modification_timestamp(asset_path, resolved_path)
        }

        fn open_asset_for_write(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
            self.inner.open_asset_for_write(resolved_path)
        }
    }

    /// Opens a root layer and the full transitive closure of its sublayers,
    /// references, and payloads — the layer set a fully-composed (and fully-
    /// traversed) stage would have loaded on demand.
    ///
    /// The `pcp` composition tests build a fully-resolved layer graph from this
    /// without the stage's on-demand load loop; eager arc following lives only
    /// here, off the production path.
    pub(crate) fn collect_with_arcs(registry: &LayerRegistry, root_path: &str) -> Result<Vec<sdf::Layer>, LoadError> {
        let mut layers = Vec::new();
        let mut visited = HashSet::new();
        collect_with_arcs_in(registry, root_path, None, &HashMap::new(), &mut layers, &mut visited)?;
        layers.reverse();
        Ok(layers)
    }

    fn collect_with_arcs_in(
        registry: &LayerRegistry,
        asset_path: &str,
        anchor: Option<&ar::ResolvedPath>,
        ancestor_expr_vars: &HashMap<String, vt::Value>,
        layers: &mut Vec<sdf::Layer>,
        visited: &mut HashSet<String>,
    ) -> Result<(), LoadError> {
        let identifier = sdf::absolute_path_at(registry.view(ar::ResolverContext::empty()), anchor, asset_path);
        if identifier.is_empty() || visited.contains(&identifier) {
            return Ok(());
        }
        let Some(resolved) = registry.resolve_layer(&identifier, ar::ResolverContext::empty()) else {
            return Ok(());
        };
        visited.insert(identifier.clone());
        let modified = sdf::layer::AssetTime::Unknown;
        let layer = LayerRegistry::read(
            &registry.formats(),
            registry.view(ar::ResolverContext::empty()),
            identifier,
            resolved,
            modified,
            &[],
        )?;
        let (data, resolved) = (layer.data.as_ref(), &layer.resolved);
        // Resolve this layer's arc/sublayer paths against its stack context (root
        // own overlaid by the inherited overrides). This eager test closure loads a
        // superset of what any one stack references; the `LayerGraph` re-derives the
        // actual per-stack membership with the same stack-level context, so a layer
        // reached here that no stack includes is simply an unused node.
        let stack_vars = expr::stack_variables(data, ancestor_expr_vars)?;
        for dep in arc_dependencies(data)? {
            // An unevaluable dependency loads nothing, mirroring the graph's
            // drop-the-edge handling.
            let Some(dep_asset) = expr::evaluate_string(&dep, &stack_vars).value else {
                continue;
            };
            collect_with_arcs_in(registry, &dep_asset, Some(resolved), &stack_vars, layers, visited)?;
        }
        layers.push(sdf::Layer::new_resolved(
            layer,
            registry.resolver.clone(),
            registry.formats.clone(),
            ar::ResolverContext::new(),
        ));
        Ok(())
    }

    /// Every sublayer, reference, and payload asset path authored in a layer.
    fn arc_dependencies(data: &dyn sdf::AbstractData) -> Result<Vec<String>, sdf::DataError> {
        let mut deps = LayerRegistry::sublayer_paths(data);
        let mut queue = vec![sdf::Path::abs_root()];
        while let Some(path) = queue.pop() {
            if !data.has_spec(&path) {
                continue;
            }
            if let Some(value) = data.try_field(&path, sdf::FieldKey::References.as_str())?
                && let vt::Value::ReferenceListOp(list_op) = value.as_ref()
            {
                deps.extend(
                    list_op
                        .iter()
                        .filter(|r| !r.asset_path.is_empty())
                        .map(|r| r.asset_path.clone()),
                );
            }
            if let Some(value) = data.try_field(&path, sdf::FieldKey::Payload.as_str())? {
                match value.as_ref() {
                    vt::Value::Payload(p) if !p.asset_path.is_empty() => deps.push(p.asset_path.clone()),
                    vt::Value::PayloadListOp(list_op) => {
                        deps.extend(
                            list_op
                                .iter()
                                .filter(|p| !p.asset_path.is_empty())
                                .map(|p| p.asset_path.clone()),
                        );
                    }
                    _ => {}
                }
            }
            if let Some(value) = data.try_field(&path, sdf::ChildrenKey::PrimChildren.as_str())?
                && let vt::Value::TokenVec(children) = value.into_owned()
            {
                for name in children.iter().rev() {
                    if let Ok(child) = path.append_child(name) {
                        queue.push(child);
                    }
                }
            }
            if let Some(value) = data.try_field(&path, sdf::ChildrenKey::VariantSetChildren.as_str())?
                && let vt::Value::TokenVec(set_names) = value.into_owned()
            {
                for set_name in &set_names {
                    // An invalid authored set or variant name cannot address
                    // variant storage; there is nothing to visit under it.
                    let Ok(set_path) = path.append_variant_selection(set_name, "") else {
                        continue;
                    };
                    if let Some(value) = data.try_field(&set_path, sdf::ChildrenKey::VariantChildren.as_str())?
                        && let vt::Value::TokenVec(variant_names) = value.into_owned()
                    {
                        for variant_name in &variant_names {
                            if let Ok(variant_path) = path.append_variant_selection(set_name, variant_name) {
                                queue.push(variant_path);
                            }
                        }
                    }
                }
            }
        }
        Ok(deps)
    }

    const VENDOR_COMPOSITION: &str = concat!(
        env!("CARGO_WORKSPACE_DIR"),
        "vendor/usd-wg-assets/test_assets/foundation/stage_composition"
    );

    fn manifest_dir() -> String {
        std::env::var("CARGO_MANIFEST_DIR").unwrap()
    }

    fn composition_path(relative: &str) -> String {
        format!("{VENDOR_COMPOSITION}/{relative}")
    }

    fn fixture_path(relative: &str) -> String {
        format!("{}/fixtures/{}", manifest_dir(), relative)
    }

    /// A registry over the default filesystem resolver.
    fn registry() -> LayerRegistry {
        LayerRegistry::default()
    }

    /// A read-only format for `.planted` files, a prim name per line, each
    /// read as a `def Scope`: a format another crate would add to a registry.
    pub(crate) struct Planted;

    /// The one [`Planted`] a registry is given.
    pub(crate) static PLANTED: Planted = Planted;

    impl sdf::FileFormat for Planted {
        fn format_id(&self) -> tf::Token {
            "planted".into()
        }

        fn extensions(&self) -> &[&str] {
            &["planted"]
        }

        fn caps(&self) -> FileFormatCaps {
            FileFormatCaps::READ
        }

        fn read_bytes(&self, bytes: ar::AssetBuffer, _: &str) -> Result<sdf::LayerData, sdf::FormatError> {
            let text = str::from_utf8(&bytes).map_err(|error| sdf::FormatError::Decode(Box::new(error)))?;
            let mut data = sdf::Data::rooted();
            for name in text.lines().filter(|line| !line.is_empty()) {
                let path = sdf::Path::abs_root()
                    .append_child(name)
                    .map_err(|error| sdf::FormatError::Decode(Box::new(error)))?;
                sdf::PrimSpec::new(&mut data, path, sdf::Specifier::Def, "Scope")
                    .map_err(|error| sdf::FormatError::Decode(Box::new(error)))?;
            }
            Ok(Box::new(data))
        }

        fn write(
            &self,
            _: &dyn sdf::AbstractData,
            _: &mut dyn sdf::WriteSeek,
            _: &sdf::FileFormatArgs,
        ) -> Result<(), sdf::FormatError> {
            Err(sdf::FormatError::Encode {
                reason: "planted is read-only".into(),
            })
        }
    }

    /// A read-only format for `.joined` files, a file name per line, each
    /// naming a file beside it that holds a prim name, read as a `def
    /// Scope`. The files it names are the layer's external dependencies.
    struct Joined;

    /// The one [`Joined`] a registry is given.
    static JOINED: Joined = Joined;

    impl sdf::FileFormat for Joined {
        fn format_id(&self) -> tf::Token {
            "joined".into()
        }

        fn extensions(&self) -> &[&str] {
            &["joined"]
        }

        fn caps(&self) -> FileFormatCaps {
            FileFormatCaps::READ
        }

        fn read_bytes(&self, _: ar::AssetBuffer, _: &str) -> Result<sdf::LayerData, sdf::FormatError> {
            unreachable!("a joined layer is read with the files it names")
        }

        fn read(
            &self,
            resolver: ar::ResolverView<'_>,
            resolved: &ar::ResolvedPath,
        ) -> Result<sdf::Read, sdf::FormatError> {
            let text = |path: &ar::ResolvedPath| -> Result<String, sdf::FormatError> {
                let bytes = resolver.resolver.open_asset(path)?.into_buffer()?;
                Ok(String::from_utf8_lossy(&bytes).into_owned())
            };
            let mut names = String::new();
            let mut dependencies = Vec::new();
            for name in text(resolved)?.lines() {
                let identifier = resolver.create_identifier(name, Some(resolved));
                let path = resolver
                    .resolve(&identifier)
                    .ok_or_else(|| sdf::FormatError::Io(io::Error::from(io::ErrorKind::NotFound)))?;
                names.push_str(&text(&path)?);
                names.push('\n');
                dependencies.push(path);
            }
            Ok(sdf::Read {
                data: PLANTED.read_bytes(names.into_bytes().into(), resolved.as_str())?,
                dependencies,
            })
        }

        fn write(
            &self,
            _: &dyn sdf::AbstractData,
            _: &mut dyn sdf::WriteSeek,
            _: &sdf::FileFormatArgs,
        ) -> Result<(), sdf::FormatError> {
            Err(sdf::FormatError::Encode {
                reason: "joined is read-only".into(),
            })
        }
    }

    /// An unforced reload reads a layer again when an asset its format
    /// read besides its own changed, and the assets the new read lists are
    /// the ones the next reload asks. A reload whose dependency was removed
    /// fails, leaving the layer as it was.
    #[test]
    fn reload_dependency_changed() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (a, b) = (dir.path().join("a.txt"), dir.path().join("b.txt"));
        fs::write(&a, "A")?;
        fs::write(&b, "B")?;
        let path = dir.path().join("x.joined");
        fs::write(&path, "a.txt\n")?;
        let registry = registry().with_format(&JOINED);
        let layer = registry
            .find_or_open(path.to_str().expect("utf-8 path"), None)?
            .expect("resolves");
        let names = |layer: &sdf::LayerHandle| -> Vec<OsString> {
            layer
                .borrow()
                .external_dependencies()
                .map(|path| Path::new(path.as_str()).file_name().expect("a file").to_owned())
                .collect()
        };
        assert_eq!(names(&layer), ["a.txt"]);
        assert!(!layer.reload(false)?, "nothing changed");
        rewrite(&a, "C")?;
        assert!(layer.reload(false)?, "the file it names changed");
        assert!(layer.borrow().prim("/C")?.is_some());
        rewrite(&path, "b.txt\n")?;
        assert!(layer.reload(false)?);
        assert_eq!(names(&layer), ["b.txt"]);
        touch_later(&a)?;
        assert!(!layer.reload(false)?, "a file it no longer names changed");
        touch_later(&b)?;
        assert!(layer.reload(false)?);
        fs::remove_file(&b)?;
        assert!(layer.reload(false).is_err());
        assert!(layer.borrow().prim("/B")?.is_some());
        Ok(())
    }

    /// A format added to a registry reads its files; one without it does not.
    #[test]
    fn added_format_reads() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("a.planted");
        fs::write(&path, "A\nB\n")?;
        let path = path.to_str().expect("utf-8 path");

        let added = registry().with_format(&PLANTED);
        let layer = added.find_or_open(path, None)?.expect("resolves");
        assert!(layer.borrow().prim("/B")?.is_some());
        assert!(registry().find_or_open(path, None).is_err(), "no format reads it");
        Ok(())
    }

    /// A package format of a container of its own, not a zip: `BUNDLE` on a
    /// line, then each entry's name and length on a line and its bytes. The
    /// usdz reader cannot read it, so package code that reads every package
    /// as a zip fails on it. It opens at its root layer through the default
    /// [`resolve_layer`](sdf::FileFormat::resolve_layer).
    pub(crate) struct Bundle;

    /// The one [`Bundle`] a registry is given.
    pub(crate) static BUNDLE: Bundle = Bundle;

    /// The reader of [`Bundle`] packages, under the identity it holds.
    struct BundleReader(&'static str);

    /// The [`BundleReader`] the format names.
    static BUNDLE_READER: BundleReader = BundleReader("bundle");

    /// A format with the id and extensions it holds, reading packages
    /// through the reader it holds, if any, and no layer.
    struct Stub {
        id: &'static str,
        extensions: &'static [&'static str],
        reader: Option<&'static dyn ar::PackageResolver>,
    }

    impl sdf::FileFormat for Stub {
        fn format_id(&self) -> tf::Token {
            self.id.into()
        }

        fn extensions(&self) -> &[&str] {
            self.extensions
        }

        fn package_resolver(&self) -> Option<&'static dyn ar::PackageResolver> {
            self.reader
        }

        fn read_bytes(&self, _: ar::AssetBuffer, _: &str) -> Result<sdf::LayerData, sdf::FormatError> {
            Err(sdf::FormatError::Encode {
                reason: "unread".into(),
            })
        }

        fn write(
            &self,
            _: &dyn sdf::AbstractData,
            _: &mut dyn sdf::WriteSeek,
            _: &sdf::FileFormatArgs,
        ) -> Result<(), sdf::FormatError> {
            Err(sdf::FormatError::Encode {
                reason: "unwritten".into(),
            })
        }
    }

    /// The bytes of a bundle holding `entries`, in order.
    pub(crate) fn bundle(entries: &[(&str, &[u8])]) -> Vec<u8> {
        let mut bytes = b"BUNDLE\n".to_vec();
        for (name, data) in entries {
            bytes.extend_from_slice(format!("{name} {}\n", data.len()).as_bytes());
            bytes.extend_from_slice(data);
        }
        bytes
    }

    impl BundleReader {
        /// The entries of the bundle at `package`, each with its bytes, or
        /// `None` where it cannot be read.
        fn entries(resolver: &dyn ar::Resolver, package: &ar::ResolvedPath) -> Option<Vec<(String, Vec<u8>)>> {
            let bytes = resolver.open_asset(package).ok()?.read_all().ok()?;
            let mut rest = bytes.strip_prefix(b"BUNDLE\n")?;
            let mut entries = Vec::new();
            while !rest.is_empty() {
                let end = rest.iter().position(|&byte| byte == b'\n')?;
                let (name, len) = str::from_utf8(&rest[..end]).ok()?.rsplit_once(' ')?;
                let len: usize = len.parse().ok()?;
                let data = rest.get(end + 1..end + 1 + len)?;
                entries.push((name.to_owned(), data.to_vec()));
                rest = &rest[end + 1 + len..];
            }
            Some(entries)
        }
    }

    impl ar::PackageResolver for BundleReader {
        fn identity(&self) -> &str {
            self.0
        }

        fn resolve(&self, resolver: &dyn ar::Resolver, package: &ar::ResolvedPath, packaged: &str) -> Option<String> {
            let entries = Self::entries(resolver, package)?;
            entries
                .iter()
                .any(|(name, _)| name == packaged)
                .then(|| packaged.to_owned())
        }

        fn open_asset(
            &self,
            resolver: &dyn ar::Resolver,
            package: &ar::ResolvedPath,
            packaged: &str,
        ) -> io::Result<Box<dyn ar::Asset>> {
            let (_, data) = Self::entries(resolver, package)
                .and_then(|entries| entries.into_iter().find(|(name, _)| name == packaged))
                .ok_or(io::ErrorKind::NotFound)?;
            Ok(Box::new(io::Cursor::new(data)))
        }

        fn files(&self, resolver: &dyn ar::Resolver, package: &ar::ResolvedPath) -> Option<ar::PackageFiles> {
            let files: Vec<String> = Self::entries(resolver, package)?
                .into_iter()
                .map(|(name, _)| name)
                .collect();
            let root = files.first().cloned();
            Some(ar::PackageFiles { files, root })
        }
    }

    impl sdf::FileFormat for Bundle {
        fn format_id(&self) -> tf::Token {
            "bundle".into()
        }

        fn extensions(&self) -> &[&str] {
            &["bundle"]
        }

        fn caps(&self) -> FileFormatCaps {
            FileFormatCaps::READ
        }

        fn package_resolver(&self) -> Option<&'static dyn ar::PackageResolver> {
            Some(&BUNDLE_READER)
        }

        fn read_bytes(&self, _: ar::AssetBuffer, source_name: &str) -> Result<sdf::LayerData, sdf::FormatError> {
            Err(sdf::FormatError::Decode(Box::new(io::Error::other(format!(
                "{source_name} is a bundle, read at its root layer"
            )))))
        }

        fn write(
            &self,
            _: &dyn sdf::AbstractData,
            _: &mut dyn sdf::WriteSeek,
            _: &sdf::FileFormatArgs,
        ) -> Result<(), sdf::FormatError> {
            Err(sdf::FormatError::Encode {
                reason: "bundle is read-only".into(),
            })
        }
    }

    /// A package format added to a registry brings its reader: a bundle
    /// opens at its root layer, a path names an entry inside it, and a path
    /// authored inside it is anchored in it.
    #[test]
    fn package_format_reads() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("x.bundle");
        fs::write(
            &path,
            bundle(&[
                ("dir/root.usda", b"#usda 1.0\ndef \"Root\" {}\n"),
                ("dir/child.usda", b"#usda 1.0\ndef \"Child\" {}\n"),
            ]),
        )?;
        let path = path.canonicalize()?.to_string_lossy().into_owned();
        let child = format!("{path}[dir/child.usda]");
        let registry = registry();
        assert!(
            registry.find_or_open(&child, None)?.is_none(),
            "no reader reads a bundle yet"
        );

        registry.add_format(&BUNDLE);
        assert!(
            sdf::FileFormat::is_package(&BUNDLE),
            "a format with a reader is a package"
        );
        let root = registry
            .find_or_open(&path, None)?
            .expect("the bundle opens at its root layer");
        assert!(root.borrow().prim("/Root")?.is_some());
        let entry = registry.find_or_open(&child, None)?.expect("the entry resolves");
        assert!(entry.borrow().prim("/Child")?.is_some());
        assert_eq!(root.borrow().absolute_path("child.usda"), child);
        Ok(())
    }

    /// A package format's reader serves only the extensions the format wins:
    /// one that also claims `.usda` reads no text layer as a package.
    #[test]
    fn package_reader_precedence() {
        static GREEDY_READER: BundleReader = BundleReader("greedy");
        static GREEDY: Stub = Stub {
            id: "greedy",
            extensions: &["greedy", "usda"],
            reader: Some(&GREEDY_READER),
        };
        let registry = registry();
        assert!(registry.add_format(&GREEDY));
        assert!(registry.resolver().package("/scene/a.greedy").is_some());
        assert!(
            registry.resolver().package("/scene/scene.usda").is_none(),
            "the text format wins `.usda`"
        );
    }

    /// A resolver's identity names which extension each reader serves:
    /// registering a package format and a layer format that share an
    /// extension in either order gives two identities, as the shared
    /// extension is a package in one and not in the other.
    #[test]
    fn package_bindings_identity() {
        static OTHER: Stub = Stub {
            id: "other",
            extensions: &["other"],
            reader: None,
        };
        static WIDE: Stub = Stub {
            id: "wide",
            extensions: &["bundle", "other"],
            reader: Some(&BUNDLE_READER),
        };
        let (package_first, layer_first) = (registry(), registry());
        package_first.add_format(&WIDE);
        package_first.add_format(&OTHER);
        layer_first.add_format(&OTHER);
        layer_first.add_format(&WIDE);
        assert!(package_first.resolver().package("/a.other").is_some());
        assert!(layer_first.resolver().package("/a.other").is_none());
        assert_ne!(package_first.resolver().identity(), layer_first.resolver().identity());
    }

    /// Registries whose package extensions select the same readers share an
    /// identity, whatever order the formats were added in.
    #[test]
    fn package_identity_order() {
        static PACK_READER: BundleReader = BundleReader("pack");
        static PACK: Stub = Stub {
            id: "pack",
            extensions: &["pack"],
            reader: Some(&PACK_READER),
        };
        let (bundle_first, pack_first) = (registry(), registry());
        bundle_first.add_format(&BUNDLE);
        bundle_first.add_format(&PACK);
        pack_first.add_format(&PACK);
        pack_first.add_format(&BUNDLE);
        assert_eq!(bundle_first.resolver().identity(), pack_first.resolver().identity());
    }

    /// A package format may share a reader the registry holds under an
    /// extension of its own, while a reader of another type claiming a held
    /// identity, which the resolver's identity could not tell apart, is
    /// refused whole.
    #[test]
    fn package_reader_collision() {
        /// A reader that is not the usdz one, claiming its identity.
        struct Impostor;

        impl ar::PackageResolver for Impostor {
            fn identity(&self) -> &str {
                "usdz"
            }

            fn resolve(&self, _: &dyn ar::Resolver, _: &ar::ResolvedPath, _: &str) -> Option<String> {
                None
            }

            fn open_asset(
                &self,
                _: &dyn ar::Resolver,
                _: &ar::ResolvedPath,
                _: &str,
            ) -> io::Result<Box<dyn ar::Asset>> {
                Err(io::ErrorKind::NotFound.into())
            }

            fn files(&self, _: &dyn ar::Resolver, _: &ar::ResolvedPath) -> Option<ar::PackageFiles> {
                None
            }
        }

        static IMPOSTOR: Impostor = Impostor;
        static PKGX: Stub = Stub {
            id: "pkgx",
            extensions: &["pkgx"],
            reader: Some(&UsdzResolver),
        };
        static IMP: Stub = Stub {
            id: "imp",
            extensions: &["imp"],
            reader: Some(&IMPOSTOR),
        };
        let registry = registry();
        assert!(registry.add_format(&PKGX), "the usdz reader serves `.pkgx` too");
        assert!(registry.resolver().package("/a.pkgx").is_some());
        assert!(!registry.add_format(&IMP));
        assert!(registry.find_by_id("imp").is_none(), "the format is not added");
    }

    /// A layer opened from a package is not saved over it, though its
    /// identifier's own extension names an editable layer format: the
    /// resolver that told it a package decides.
    #[test]
    fn package_save_refused() -> Result<()> {
        /// A filesystem resolver that reads `masked.usda` as a bundle.
        struct Masked(ar::DefaultResolver);

        impl ar::Resolver for Masked {
            fn create_identifier(
                &self,
                asset_path: &str,
                anchor: Option<&ar::ResolvedPath>,
                context: &ar::ResolverContext,
            ) -> String {
                self.0.create_identifier(asset_path, anchor, context)
            }

            fn resolve(&self, asset_path: &str, context: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
                self.0.resolve(asset_path, context)
            }

            fn create_default_context(&self) -> ar::ResolverContext {
                self.0.create_default_context()
            }

            fn create_default_context_for_asset(&self, asset_path: &str) -> ar::ResolverContext {
                self.0.create_default_context_for_asset(asset_path)
            }

            fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ar::ResolvedPath> {
                self.0.resolve_for_new_asset(asset_path)
            }

            fn open_asset(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
                self.0.open_asset(resolved_path)
            }

            fn extension<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
                if asset_path.ends_with("masked.usda") {
                    Cow::Borrowed("bundle")
                } else {
                    self.0.extension(asset_path)
                }
            }

            fn open_asset_for_write(&self, resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
                self.0.open_asset_for_write(resolved_path)
            }
        }

        let dir = tempfile::tempdir()?;
        let path = dir.path().join("masked.usda");
        let bytes = bundle(&[
            ("root.usda", b"#usda 1.0\ndef \"Root\" {}\n"),
            ("other.usda", b"#usda 1.0\n"),
        ]);
        fs::write(&path, &bytes)?;
        let registry = LayerRegistry::new(Box::new(Masked(ar::DefaultResolver::new()))).with_format(&BUNDLE);
        let root = registry
            .find_or_open(path.to_string_lossy(), None)?
            .expect("the archive opens at its root layer");
        assert!(root.borrow().prim("/Root")?.is_some());
        assert!(root.save().is_err());
        assert_eq!(fs::read(&path)?, bytes, "the archive keeps its entries");
        Ok(())
    }

    /// A resolver's identity names the package readers it holds: a package
    /// format added changes it, and a layer format or a repeated add does
    /// not. Registries built alike are alike, and a reader added gives a new
    /// cache id.
    #[test]
    fn package_format_identity() {
        let (one, two) = (registry(), registry());
        assert_eq!(one.resolver().identity(), two.resolver().identity());
        let bare = one.resolver().identity();
        let cache = one.resolver().cache_id("/a.usdz");
        one.add_format(&PLANTED);
        assert_eq!(one.resolver().identity(), bare, "a layer format brings no reader");
        assert_eq!(one.resolver().cache_id("/a.usdz"), cache);
        one.add_format(&BUNDLE);
        let read = one.resolver().identity();
        assert_ne!(read, bare);
        assert_ne!(
            one.resolver().cache_id("/a.usdz"),
            cache,
            "a cache scope keeps nothing from before the reader"
        );
        one.add_format(&BUNDLE);
        assert_eq!(one.resolver().identity(), read, "a repeated add changes nothing");
        two.add_format(&BUNDLE);
        assert_eq!(two.resolver().identity(), read, "registries built alike are alike");
    }

    /// A resolver that serves the one package it holds at every `repo://`
    /// location, reading an extension up to the query that versions it
    /// (`repo://models/scene.usdz?rev=2` is a `usdz`).
    pub(crate) struct Repo(pub(crate) Vec<u8>);

    impl ar::Resolver for Repo {
        fn create_identifier(
            &self,
            asset_path: &str,
            _anchor: Option<&ar::ResolvedPath>,
            _context: &ar::ResolverContext,
        ) -> String {
            asset_path.to_owned()
        }

        fn resolve(&self, asset_path: &str, _context: &ar::ResolverContext) -> Option<ar::ResolvedPath> {
            asset_path
                .starts_with("repo://")
                .then(|| ar::ResolvedPath::new(asset_path))
        }

        fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ar::ResolvedPath> {
            self.resolve(asset_path, ar::ResolverContext::empty())
        }

        fn open_asset(&self, _resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::Asset>> {
            Ok(Box::new(io::Cursor::new(self.0.clone())))
        }

        fn extension<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
            Cow::Borrowed(ar::extension(
                asset_path.split_once('?').map_or(asset_path, |(path, _)| path),
            ))
        }

        fn open_asset_for_write(&self, _resolved_path: &ar::ResolvedPath) -> io::Result<Box<dyn ar::AssetWrite>> {
            Err(io::ErrorKind::Unsupported.into())
        }
    }

    /// A layer opens in the format the resolver's extension hook names: a
    /// package served under a location that ends in a query is read as the
    /// usdz its resolver reports, and its root layer as its own entry.
    #[test]
    fn extension_hook_formats() -> Result<()> {
        let package = package(&[("root.usda", b"#usda 1.0\ndef \"A\" {}\n")]);
        let layer = sdf::Layer::open_with(Repo(package), "repo://models/scene.usdz?rev=2")?;
        assert!(layer.prim("/A")?.is_some());
        Ok(())
    }

    /// A format is looked up after the built-in ones, and added once.
    #[test]
    fn added_format_once() {
        let added = registry().with_format(&PLANTED);
        assert!(!added.add_format(&PLANTED), "its id is already read");
        assert_eq!(added.formats().len(), BUILTIN_FORMATS.len() + 1);
        assert_eq!(
            added.find_by_id("planted").map(|f| f.format_id()),
            Some("planted".into())
        );
        assert!(registry().find_by_extension("planted").is_none());
        assert_eq!(
            added.find_by_extension("usda").map(|f| f.format_id()),
            Some("usda".into())
        );
    }

    /// A format added through one clone of a registry is read through the
    /// others, which hold their layers in the same store.
    #[test]
    fn added_format_shared() {
        let registry = registry();
        let clone = registry.clone();
        registry.add_format(&PLANTED);
        assert!(clone.find_by_extension("planted").is_some());
    }

    /// A layer is exported in a format added to its registry when that
    /// format claims the destination's extension, so a read-only one refuses
    /// the write, and in a built-in format otherwise.
    #[test]
    fn added_format_exports() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("a.planted");
        fs::write(&path, "A\n")?;
        let layer = registry()
            .with_format(&PLANTED)
            .find_or_open(path.to_str().expect("utf-8 path"), None)?
            .expect("resolves");
        let copy = dir.path().join("b.planted");
        let refused = layer.borrow().export(copy.to_str().expect("utf-8 path"));
        assert!(matches!(refused, Err(sdf::ExportError::NotWritable { .. })));
        let text = dir.path().join("b.usda");
        layer.borrow().export(text.to_str().expect("utf-8 path"))?;
        assert!(fs::read_to_string(text)?.contains("def Scope \"A\""));
        Ok(())
    }

    /// A created layer replaces the file at its path at once, and a later
    /// open of the path finds the layer held here.
    #[test]
    fn create_replaces() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("new.usda");
        fs::write(&path, "#usda 1.0\ndef \"Old\" {}\n")?;
        let path = path.to_str().expect("utf-8 path");
        let registry = registry();
        let created = registry.create(path)?;
        assert!(sdf::Layer::open(path)?.prim("/Old")?.is_none(), "the file is replaced");
        let opened = registry.find_or_open(path, None)?.expect("resolves");
        assert_eq!(opened.identifier(), created.identifier());
        Ok(())
    }

    /// A layer created through one spelling of its path is the layer a later
    /// open through another spelling finds.
    #[test]
    fn create_spelling_shared() -> Result<()> {
        let dir = tempfile::tempdir()?;
        fs::create_dir(dir.path().join("sub"))?;
        let created = dir.path().join("sub").join("..").join("new.usda");
        let opened = dir.path().join("new.usda");
        let registry = registry();
        let created = registry.create(created.to_str().expect("utf-8 path"))?;
        let opened = registry
            .find_or_open(opened.to_str().expect("utf-8 path"), None)?
            .expect("resolves");
        assert_eq!(opened.identifier(), created.identifier());
        assert!(
            registry.create(opened.identifier()).is_err(),
            "the created layer is held"
        );
        Ok(())
    }

    /// Creating a layer the registry already holds is refused, and the held
    /// layer and its file are left as they are.
    #[test]
    fn create_refuses_held() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("held.usda");
        fs::write(&path, "#usda 1.0\ndef \"Kept\" {}\n")?;
        let path = path.to_str().expect("utf-8 path");
        let registry = registry();
        let _held = registry.find_or_open(path, None)?.expect("resolves");
        let error = registry.create(path).expect_err("already held");
        assert!(
            matches!(error, crate::Error::Layer(sdf::LayerError::Duplicate { .. })),
            "{error:?}"
        );
        assert!(sdf::Layer::open(path)?.prim("/Kept")?.is_some());
        Ok(())
    }

    /// A package format cannot be created through the registry.
    #[test]
    fn create_refuses_package() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("new.usdz");
        let error = registry()
            .create(path.to_str().expect("utf-8 path"))
            .expect_err("a package");
        assert!(
            matches!(error, crate::Error::Export(sdf::ExportError::NotEditable { .. })),
            "{error:?}"
        );
        assert!(!path.exists());
        Ok(())
    }

    /// A layer the registry refuses is handed back reading the formats it
    /// came with.
    #[test]
    fn adopt_refused_unbound() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("a.usda");
        fs::write(&path, "#usda 1.0\n")?;
        let path = path.to_str().expect("utf-8 path");
        let registry = registry().with_format(&PLANTED);
        let _held = registry.find_or_open(path, None)?.expect("resolves");
        let refused = registry.adopt(sdf::Layer::open(path)?).expect_err("already open");
        let copy = dir.path().join("b.planted");
        let export = refused.layer.export(copy.to_str().expect("utf-8 path"));
        assert!(matches!(export, Err(sdf::ExportError::UnsupportedExtension { .. })));
        Ok(())
    }

    /// An anonymous layer tagged with an added format's extension keeps its
    /// content through a reload, as that format asks.
    #[test]
    fn added_format_anonymous() -> Result<()> {
        let mut layer = sdf::Layer::new_anonymous("scratch.planted");
        layer.edit(|e| sdf::PrimSpec::new(e.data_mut(), "/A", sdf::Specifier::Def, "Scope").map(drop))?;
        let layer = registry()
            .with_format(&PLANTED)
            .adopt(layer)
            .map_err(|refused| refused.error)?;
        layer.reload(true)?;
        assert!(layer.borrow().prim("/A")?.is_some());
        Ok(())
    }

    /// A layer reloads in the format it was read in.
    #[test]
    fn added_format_reloads() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("a.planted");
        fs::write(&path, "A\n")?;
        let layer = registry()
            .with_format(&PLANTED)
            .find_or_open(path.to_str().expect("utf-8 path"), None)?
            .expect("resolves");
        fs::write(&path, "A\nC\n")?;
        assert!(layer.reload(true)?);
        assert!(layer.borrow().prim("/C")?.is_some());
        Ok(())
    }

    /// Bytes are dispatched by what they begin with: the crate magic, the
    /// `usda` header, and nothing else. A guess would decode one format's
    /// bytes as another's and report that format's parse error.
    #[test]
    fn content_picks_format() {
        let text = registry()
            .read_bytes(
                b"#usda 1.0
"
                .as_slice()
                .into(),
                "text",
            )
            .expect("text is recognized");
        assert!(text.0.has_spec(&sdf::Path::abs_root()));
        assert_eq!(text.1.format_id(), "usda");

        let unknown = registry().read_bytes(b"nothing claims this".as_slice().into(), "mystery");
        assert!(
            matches!(unknown, Err(sdf::FormatError::Unrecognized(_))),
            "unrecognized bytes are refused rather than guessed at"
        );

        // The lexer skips whitespace before the cookie, so detection must too.
        let indented = registry().read_bytes(b"\n#usda 1.0\n".as_slice().into(), "indented");
        assert!(indented.is_ok(), "a layer opening with a blank line is still text");
    }

    /// Opens a root layer and its sublayer stack, erroring on a missing sublayer
    /// or an unresolvable root.
    fn open_stack(path: &str) -> Result<Vec<LoadedLayer>> {
        let registry = registry();
        let identifier = sdf::absolute_path_at(registry.view(ar::ResolverContext::empty()), None, path);
        Ok(registry
            .open_stack(
                &identifier,
                ar::ResolverContext::empty(),
                &HashMap::new(),
                false,
                &Err,
                &|_| Presence::Absent,
            )?
            .expect("root did not resolve"))
    }

    #[test]
    fn lookup_by_extension() {
        assert_eq!(registry().find_by_extension("usda").unwrap().format_id(), "usda");
        assert_eq!(registry().find_by_extension("usdc").unwrap().format_id(), "usdc");
        assert_eq!(registry().find_by_extension("usd").unwrap().format_id(), "usd");
        assert_eq!(registry().find_by_extension("USDA").unwrap().format_id(), "usda");
        assert_eq!(registry().find_by_extension("usdz").unwrap().format_id(), "usdz");
        assert!(registry().find_by_extension("xyz").is_none());
        assert!(registry().find_by_extension("").is_none());
    }

    #[test]
    fn lookup_by_id() {
        assert_eq!(registry().find_by_id("usdc").unwrap().extensions(), &["usdc"]);
        assert_eq!(registry().find_by_id("usd").unwrap().extensions(), &["usd"]);
    }

    #[test]
    fn builtin_capabilities() {
        for id in ["usda", "usdc"] {
            let caps = registry().find_by_id(id).unwrap().caps();
            assert_eq!(caps, FileFormatCaps::all(), "{id} should read, write, and edit");
        }
        // usdz is a package format: writable as a new archive, but not editable
        // (savable) in place.
        let usdz = registry().find_by_id("usdz").unwrap().caps();
        assert!(usdz.can_read() && usdz.can_write());
        assert!(!usdz.can_edit(), "usdz should not be editable in place");
    }

    // References and payloads are not followed here — composition opens those
    // targets on demand — so loading walks only the root and its sublayer stack.
    // The binary-`.usd` round-trip is covered by
    // `sdf::layer::tests::export_usd_writes_binary`.

    #[test]
    fn expression_sublayer() -> Result<()> {
        let layers = open_stack(&fixture_path("expr_sublayer.usda"))?;
        assert_eq!(layers.len(), 2, "root + 1 expression-resolved sublayer");
        assert!(layers[0].identifier.contains("expr_sublayer.usda"));
        assert!(layers[1].identifier.contains("expr_sublayer_target.usda"));
        Ok(())
    }

    #[test]
    fn sublayer_same_folder() -> Result<()> {
        let layers = open_stack(&composition_path("subLayer/sublayer_same_folder.usda"))?;
        assert_eq!(layers.len(), 2, "root + 1 sublayer");
        assert!(layers[0].identifier.contains("sublayer_same_folder.usda"));
        assert!(layers[1].identifier.contains("_stage.usda"));
        Ok(())
    }

    #[test]
    fn sublayer_child_folder() -> Result<()> {
        let layers = open_stack(&composition_path("subLayer/sublayer_child_folder.usda"))?;
        assert_eq!(layers.len(), 2);
        assert!(layers[1].identifier.contains("_child_stage.usda"));
        Ok(())
    }

    #[test]
    fn sublayer_parent_folder() -> Result<()> {
        let layers = open_stack(&composition_path("subLayer/sublayer_parent_folder.usda"))?;
        assert_eq!(layers.len(), 2);
        assert!(layers[1].identifier.contains("_parent_stage.usda"));
        Ok(())
    }

    /// A reference target is not opened by the loader; only the root and its
    /// sublayers load. (Composition opens the reference on demand.)
    #[test]
    fn reference_not_followed() -> Result<()> {
        let layers = open_stack(&composition_path("references/reference_same_folder.usda"))?;
        assert_eq!(layers.len(), 1, "only the root; the reference is composed lazily");
        assert!(layers[0].identifier.contains("reference_same_folder.usda"));
        Ok(())
    }

    /// Sibling sublayers load in authored order, strongest first (spec 10.3.1.1):
    /// a layer overrides the layers it sublayers, and an earlier `subLayers` entry
    /// overrides a later one. Guards against reversing sibling subtrees.
    #[test]
    fn sublayer_sibling_order() -> Result<()> {
        let root = format!(
            "{}vendor/usd-wg-assets/test_assets/RelationshipEncapsulationTests/SublayeredInternalReferenceTest.usda",
            env!("CARGO_WORKSPACE_DIR")
        );
        let names: Vec<String> = open_stack(&root)?.iter().map(|l| l.identifier.clone()).collect();
        assert_eq!(names.len(), 4, "root + 3 sublayers");
        assert!(names[0].contains("SublayeredInternalReferenceTest.usda"));
        assert!(names[1].contains("Environment.usda"));
        assert!(names[2].contains("hardware.shading.usda"));
        assert!(names[3].contains("hardware.modeling.usda"));
        Ok(())
    }

    /// The default handler errors on an unresolvable sublayer.
    #[test]
    fn strict_errors_on_missing_sublayer() {
        assert!(open_stack(&composition_path("subLayer/sublayer_invalid.usda")).is_err());
    }

    /// A custom handler receives the missing sublayer's asset path.
    #[test]
    fn handler_receives_sublayer_error() -> Result<()> {
        let errors = std::cell::RefCell::new(Vec::new());
        let registry = registry();
        let layers = registry
            .open_stack(
                &sdf::absolute_path_at(
                    registry.view(ar::ResolverContext::empty()),
                    None,
                    &composition_path("subLayer/sublayer_invalid.usda"),
                ),
                ar::ResolverContext::empty(),
                &HashMap::new(),
                false,
                &|e| {
                    errors.borrow_mut().push(e);
                    Ok(())
                },
                &|_| Presence::Absent,
            )?
            .expect("root resolves");

        // The root still loads despite the missing sublayer.
        assert_eq!(layers.len(), 1);
        assert!(layers[0].identifier.contains("sublayer_invalid.usda"));

        let errors = errors.into_inner();
        assert_eq!(errors.len(), 1);
        let Error::UnresolvedAsset { referencing_layer, .. } = &errors[0] else {
            panic!("expected UnresolvedAsset, got {:?}", errors[0]);
        };
        assert!(referencing_layer.contains("sublayer_invalid.usda"));
        Ok(())
    }

    /// Writes `lib/a.usda` beneath `dir`'s directory `name`, its `/P`
    /// documented as `name`, and returns that directory.
    fn shelf(dir: &Path, name: &str) -> Result<PathBuf> {
        let shelf = dir.join(name);
        shelve(&shelf, name)?;
        Ok(shelf)
    }

    /// Writes `lib/a.usda` beneath `shelf`, its `/P` documented as `text`.
    fn shelve(shelf: &Path, text: &str) -> Result<()> {
        fs::create_dir_all(shelf.join("lib"))?;
        let layer = format!("#usda 1.0\n\ndef \"P\" (\n    doc = \"{text}\"\n)\n{{\n}}\n");
        fs::write(shelf.join("lib/a.usda"), layer)?;
        Ok(())
    }

    /// A context searching `dirs`, in order.
    fn searching(dirs: &[&Path]) -> ar::ResolverContext {
        ar::ResolverContext::new().with(ar::DefaultResolverContext::new(dirs.iter().copied()))
    }

    /// Two contexts that resolve one search path to two files hold two
    /// layers under the one identifier, each found again under its own
    /// context and saving to its own file.
    #[test]
    fn contexts_split_layer() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (one, two) = (shelf(dir.path(), "one")?, shelf(dir.path(), "two")?);
        let (in_one, in_two) = (searching(&[&one]), searching(&[&two]));
        let registry = LayerRegistry::default();

        let a = registry.find_or_open("lib/a.usda", &in_one)?.expect("found in one");
        let b = registry.find_or_open("lib/a.usda", &in_two)?.expect("found in two");
        assert_ne!(a, b);
        assert_eq!((a.identifier(), b.identifier()), ("lib/a.usda", "lib/a.usda"));
        assert_eq!(documentation(&a).as_deref(), Some("one"));
        assert_eq!(documentation(&b).as_deref(), Some("two"));
        assert_eq!(registry.find_or_open("lib/a.usda", &in_one)?.as_ref(), Some(&a));
        assert_eq!(registry.find("lib/a.usda", &in_two)?.as_ref(), Some(&b));
        assert_eq!(registry.find("lib/a.usda", None)?, None, "nothing searches the shelves");

        let untouched = fs::read(two.join("lib/a.usda"))?;
        document(&a, "saved")?;
        a.save()?;
        assert!(fs::read_to_string(one.join("lib/a.usda"))?.contains("saved"));
        assert_eq!(fs::read(two.join("lib/a.usda"))?, untouched);
        Ok(())
    }

    /// A context that reaches by location the layer another context opened
    /// shares it and is held to it, though a composition read holds the store
    /// as it does: a file appearing earlier in its search, read ahead for or
    /// not, leaves it the layer the context finds.
    #[test]
    fn contexts_share_layer() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            let one = shelf(dir.path(), "one")?;
            let shadow = dir.path().join("shadow");
            let (first, second) = (searching(&[&one]), searching(&[&shadow, &one]));
            let registry = LayerRegistry::default();

            let a = registry.find_or_open("lib/a.usda", &first)?.expect("found in one");
            // The binding is recorded inside a composition read of the store.
            let store = registry.store();
            let read = store.read()?;
            let b = registry.find_or_open("lib/a.usda", &second)?.expect("found in one");
            drop(read);
            assert_eq!(a, b, "one file, one layer");

            shelve(&shadow, "shadow")?;
            let mut ahead = ReadAhead::new(registry.clone(), second.clone());
            ahead.read(["lib/a.usda"], &|_| Presence::Absent, None);
            assert!(registry.ahead.borrow().is_empty(), "the held layer is not read ahead");
            drop(ahead);
            assert_eq!(registry.find_or_open("lib/a.usda", &second)?.as_ref(), Some(&a));
            assert_eq!(documentation(&a).as_deref(), Some("one"));
            Ok(())
        })
    }

    /// A held layer stays the one its context finds while a file earlier in
    /// the search shadows it or its own file is gone, and saves to the file
    /// it was read from.
    #[test]
    fn held_layer_stays() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let one = shelf(dir.path(), "one")?;
        let shadow = dir.path().join("shadow");
        let context = searching(&[&shadow, &one]);
        let registry = LayerRegistry::default();

        let held = registry.find_or_open("lib/a.usda", &context)?.expect("found in one");
        shelve(&shadow, "shadow")?;
        let untouched = fs::read(shadow.join("lib/a.usda"))?;
        assert_eq!(registry.find_or_open("lib/a.usda", &context)?.as_ref(), Some(&held));
        document(&held, "saved")?;
        held.save()?;
        assert!(fs::read_to_string(one.join("lib/a.usda"))?.contains("saved"));
        assert_eq!(fs::read(shadow.join("lib/a.usda"))?, untouched);

        fs::remove_file(one.join("lib/a.usda"))?;
        fs::remove_file(shadow.join("lib/a.usda"))?;
        assert_eq!(registry.find_or_open("lib/a.usda", &context)?.as_ref(), Some(&held));
        assert_eq!(registry.find("lib/a.usda", &context)?.as_ref(), Some(&held));
        Ok(())
    }

    /// A layer opened by its absolute path and then found through a search
    /// path that resolves to it is not bound to the search path: once a file
    /// earlier in the search appears, the search path opens that one.
    #[test]
    fn absolute_first_unbound() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let low = shelf(dir.path(), "low")?.canonicalize()?;
        let high = dir.path().join("high");
        let resolver = ar::DefaultResolver::with_search_paths([&high, &low]);
        let registry = LayerRegistry::new(Box::new(resolver));

        let path = low.join("lib/a.usda");
        let absolute = registry.find_or_open(path.to_string_lossy(), None)?.expect("resolves");
        let searched = registry.find_or_open("lib/a.usda", None)?.expect("found in low");
        assert_eq!(searched, absolute, "found by the file it was read from");

        shelve(&high, "high")?;
        let shadowing = registry.find_or_open("lib/a.usda", None)?.expect("found in high");
        assert_ne!(shadowing, absolute);
        assert_eq!(documentation(&shadowing).as_deref(), Some("high"));
        Ok(())
    }

    /// A layer read under a context anchors the paths it authors under that
    /// context: a search path its `file` URI root names is the `file` URI of
    /// the file the context's search directory holds.
    #[test]
    fn absolute_path_context() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let one = shelf(dir.path(), "one")?;
        let root = dir.path().join("root.usda");
        fs::write(
            &root,
            "#usda 1.0
",
        )?;
        // The default resolver serves `file` beneath a primary resolver.
        let registry = || {
            let schemes: Vec<Box<dyn ar::Resolver>> = vec![Box::new(ar::DefaultResolver::new())];
            LayerRegistry::with_uri_resolvers(Box::new(Repo(Vec::new())), schemes).expect("serves `file`")
        };
        let root = ar::tests::uri_of(&root);

        let (searched, unbound) = (registry(), registry());
        let layer = searched.find_or_open(&root, &searching(&[&one]))?.expect("resolves");
        let anchored = layer.borrow().absolute_path("lib/a.usda");
        assert_eq!(anchored, ar::tests::uri_of(&one.join("lib/a.usda")));
        let layer = unbound.find_or_open(&root, None)?.expect("resolves");
        let beside = layer.borrow().absolute_path("lib/a.usda");
        assert_ne!(beside, anchored, "the empty context finds no search directory");
        Ok(())
    }

    /// A load pass under a context reads ahead the search-path sublayer that
    /// context finds, and the stack open under it takes the layer read ahead.
    #[cfg(feature = "rayon")]
    #[test]
    fn read_ahead_context() -> Result<()> {
        on_threads(2, || {
            let dir = tempfile::tempdir()?;
            let one = shelf(dir.path(), "one")?;
            let root = dir.path().join("root.usda");
            fs::write(
                &root,
                "#usda 1.0
(
    subLayers = [@lib/a.usda@]
)
",
            )?;
            let context = searching(&[&one]);
            let registry = LayerRegistry::default();
            let identifier = sdf::absolute_path_at(registry.view(&context), None, &root.to_string_lossy());

            let mut ahead = ReadAhead::new(registry.clone(), context.clone());
            ahead.read([identifier.as_str()], &|_| Presence::Absent, None);
            let resolved = registry
                .ahead
                .borrow()
                .get("lib/a.usda")
                .map(|read| read.resolved.clone());
            assert_eq!(resolved, registry.resolve_layer("lib/a.usda", &context));
            // The stack open takes what was read ahead, not the file as it is
            // now.
            shelve(&one, "rewritten")?;
            let layers = registry
                .open_stack(&identifier, &context, &HashMap::new(), false, &Err, &|_| {
                    Presence::Absent
                })?
                .expect("root resolves");
            let sublayer = &layers[1].handle;
            assert_eq!(sublayer.identifier(), "lib/a.usda");
            assert_eq!(documentation(sublayer).as_deref(), Some("one"));
            assert!(registry.ahead.borrow().is_empty());
            Ok(())
        })
    }
}
