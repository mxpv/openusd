//! The resolver a registry holds (C++ `ArDispatchingResolver`): it routes a
//! path by its URI scheme and serves package-relative paths above the
//! resolvers it routes to.

use super::*;

/// The URI scheme `asset_path` opens with, the part before its first `:`,
/// or `None` where that part is not a scheme ([`is_scheme`]). A one-letter
/// scheme counts only before `//`, since one letter and a colon open a
/// Windows drive (AOUSD core spec 9.9): `x://catalog/a.usda` opens with the
/// scheme `x`, and `C:\tex\a.png` and `C:/tex/a.png` with a drive.
pub(crate) fn uri_scheme(asset_path: &str) -> Option<&str> {
    let (scheme, rest) = asset_path.split_once(':')?;
    let drive = scheme.len() == 1 && !rest.starts_with("//");
    (is_scheme(scheme) && !drive).then_some(scheme)
}

/// Whether `scheme` is a URI scheme (C++ `_ValidateResourceIdentifierScheme`):
/// an ASCII letter, then letters, digits, `+`, `-` or `.`.
fn is_scheme(scheme: &str) -> bool {
    let mut chars = scheme.chars();
    chars.next().is_some_and(|first| first.is_ascii_alphabetic())
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'))
}

/// The resolver that hands each asset path to the resolver that serves it
/// (C++ `ArDispatchingResolver`, the resolver `ArGetResolver` returns).
///
/// A path that opens with a URI scheme a scheme resolver declares goes to
/// that resolver, and every other path to the primary one. A package-relative
/// path (`pkg.usdz[layer.usda]`) is served here: its outermost package through
/// the resolver its scheme picks, and each packaged path inside it through the
/// [`PackageResolver`] for its package's extension. A resolver written for one
/// storage therefore never sees a package-relative path, nor a path of another
/// resolver's scheme.
pub struct Dispatcher {
    primary: Box<dyn Resolver>,
    /// The scheme resolvers, each serving the schemes it declares.
    schemed: Vec<Box<dyn Resolver>>,
    /// The package readers and the cache id they are served under.
    packages: RwLock<Packages>,
}

/// The package readers of a [`Dispatcher`].
struct Packages {
    /// Each package extension served, lowercase, with its reader, in the
    /// order they were added.
    bindings: Vec<(String, &'static dyn PackageResolver)>,
    /// The dispatcher's [`cache_id`](Resolver::cache_id), taken anew when a
    /// reader is added.
    id: u64,
}

/// Why a scheme resolver cannot be given to a [`Dispatcher`].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SchemeError {
    /// The resolver declares no [`uri_schemes`](Resolver::uri_schemes), so
    /// no path would reach it.
    #[error("a scheme resolver declares no URI scheme")]
    NoScheme,
    /// The scheme is not one a URI can open with: an ASCII letter, then
    /// letters, digits, `+`, `-` or `.`.
    #[error("`{0}` is not a URI scheme")]
    Invalid(String),
    /// Two resolvers declare the scheme: two scheme resolvers, or a scheme
    /// resolver and the primary one.
    #[error("the URI scheme `{0}` is declared twice")]
    Duplicate(String),
}

impl Dispatcher {
    /// A dispatcher over `primary` and the scheme resolvers `schemed`, each
    /// serving the [`uri_schemes`](Resolver::uri_schemes) it declares, that
    /// reads each package extension of `packages` through its reader. Fails
    /// with [`SchemeError`].
    pub(crate) fn new(
        primary: Box<dyn Resolver>,
        schemed: Vec<Box<dyn Resolver>>,
        packages: &[(&str, &'static dyn PackageResolver)],
    ) -> Result<Self, SchemeError> {
        let schemed: Vec<Box<dyn Resolver>> = schemed
            .into_iter()
            .map(|resolver| resolver.scheme_resolver().unwrap_or(resolver))
            .collect();
        let mut declared: Vec<&str> = primary.uri_schemes().to_vec();
        for resolver in &schemed {
            if resolver.uri_schemes().is_empty() {
                return Err(SchemeError::NoScheme);
            }
            for &scheme in resolver.uri_schemes() {
                if !is_scheme(scheme) {
                    return Err(SchemeError::Invalid(scheme.to_owned()));
                }
                if declared.iter().any(|known| known.eq_ignore_ascii_case(scheme)) {
                    return Err(SchemeError::Duplicate(scheme.to_ascii_lowercase()));
                }
                declared.push(scheme);
            }
        }
        Ok(Self {
            primary,
            schemed,
            packages: RwLock::new(Packages {
                bindings: packages
                    .iter()
                    .map(|&(extension, reader)| (extension.to_ascii_lowercase(), reader))
                    .collect(),
                id: crate::next_id(),
            }),
        })
    }

    /// Reads packages with the file extension `extension` through `reader`,
    /// unless a reader serves it already. A reader added gives the
    /// dispatcher a new [`cache_id`](Resolver::cache_id), taken with the
    /// readers, so nothing a cache scope kept from before, a failed open
    /// included, answers for it.
    pub(crate) fn add_package(&self, extension: &str, reader: &'static dyn PackageResolver) {
        let mut packages = self.packages.write().unwrap_or_else(PoisonError::into_inner);
        if packages
            .bindings
            .iter()
            .all(|(served, _)| !served.eq_ignore_ascii_case(extension))
        {
            packages.id = crate::next_id();
            packages.bindings.push((extension.to_ascii_lowercase(), reader));
        }
    }

    /// Whether a reader of another type than `reader` holds its
    /// [`identity`](PackageResolver::identity), which the dispatcher's
    /// identity could not tell from it.
    pub(crate) fn holds_other_package(&self, reader: &'static dyn PackageResolver) -> bool {
        let (identity, kind) = (reader.identity(), (reader as &dyn Any).type_id());
        self.bindings()
            .iter()
            .any(|&(_, held)| held.identity() == identity && (held as &dyn Any).type_id() != kind)
    }

    /// The package extensions served with their readers, copied out so that
    /// no reader runs while the lock is held.
    fn bindings(&self) -> Vec<(String, &'static dyn PackageResolver)> {
        self.packages
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .bindings
            .clone()
    }

    /// Each reader held, once, in the order it was first added.
    fn readers(&self) -> Vec<&'static dyn PackageResolver> {
        let mut readers: Vec<&'static dyn PackageResolver> = Vec::new();
        for (_, reader) in self.bindings() {
            if readers.iter().all(|held| held.identity() != reader.identity()) {
                readers.push(reader);
            }
        }
        readers
    }

    /// The scheme resolver for the scheme `path` opens with, if one serves
    /// it.
    fn schemed(&self, path: &str) -> Option<&dyn Resolver> {
        if self.schemed.is_empty() {
            return None;
        }
        self.schemed
            .iter()
            .map(AsRef::as_ref)
            .find(|resolver| resolver.is_uri(path))
    }

    /// The contexts `context` gives for the primary resolver and each scheme
    /// resolver, merged in that order, so the primary's object of a type
    /// wins.
    fn merged(&self, context: impl Fn(&dyn Resolver) -> ResolverContext) -> ResolverContext {
        self.schemed
            .iter()
            .fold(context(self.primary.as_ref()), |merged, resolver| {
                merged.merge(&context(resolver.as_ref()))
            })
    }

    /// The resolver that serves `path`: the scheme resolver for its scheme,
    /// else the primary one.
    fn route(&self, path: &str) -> &dyn Resolver {
        self.schemed(path).unwrap_or(self.primary.as_ref())
    }

    /// `asset_path` authored at `anchor` as `identify` names it through the
    /// [`identifying`](Self::identifying) resolver (C++
    /// `_CreateIdentifierHelper`). A packaged anchor anchors at its outer
    /// package, and a package-relative path has its package identified and
    /// keeps its entry.
    fn identify(
        &self,
        asset_path: &str,
        anchor: Option<&ResolvedPath>,
        identify: impl Fn(&dyn Resolver, &str, Option<&ResolvedPath>) -> String,
    ) -> String {
        let resolver = self.identifying(asset_path, anchor);
        let outer = anchor
            .map(ResolvedPath::as_str)
            .and_then(outer_package)
            .map(ResolvedPath::new);
        let anchor = outer.as_ref().or(anchor);
        match split_authored_package(asset_path) {
            Some((package, entry)) => join_package_relative_path(&identify(resolver, &package, anchor), &entry),
            None => identify(resolver, asset_path, anchor),
        }
    }

    /// The resolver that identifies `asset_path` authored at `anchor`: the
    /// scheme resolver for the path's scheme, the primary one for a URI it
    /// serves, else the one serving the anchor.
    fn identifying(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> &dyn Resolver {
        match self.schemed(asset_path) {
            Some(resolver) => resolver,
            None if self.primary.is_uri(asset_path) => self.primary.as_ref(),
            None => anchor
                .and_then(|anchor| self.schemed(anchor.as_str()))
                .unwrap_or(self.primary.as_ref()),
        }
    }

    /// Whether a [`CacheScope`] keeps what [`resolve`](Resolver::resolve)
    /// answers for `asset_path`: whether the resolver serving it gives a
    /// [`cache_id`](Resolver::cache_id) for it, or, for a path into a
    /// package, for the package. Where none is kept, each ask runs the
    /// resolver again.
    pub(crate) fn caches_resolve(&self, asset_path: &str) -> bool {
        let package = split_authored_package(asset_path).map(|(package, _)| package);
        let path = package.as_deref().unwrap_or(asset_path);
        self.route(path).cache_id(path).is_some()
    }

    /// Whether a [`CacheScope`] keeps the identifier
    /// [`create_identifier`](Resolver::create_identifier) gives for
    /// `asset_path` authored at `anchor`, as
    /// [`caches_resolve`](Self::caches_resolve) does for a resolution.
    pub(crate) fn caches_identifier(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> bool {
        let package = split_authored_package(asset_path).map(|(package, _)| package);
        let path = package.as_deref().unwrap_or(asset_path);
        self.identifying(asset_path, anchor).cache_id(path).is_some()
    }

    /// `asset_path`, a path into no package, resolved under `context` by the
    /// resolver its scheme picks. Within a [`CacheScope`], each path a
    /// resolver with a [`cache_id`](Resolver::cache_id) for it resolves is
    /// resolved once, a path that does not resolve included (C++
    /// `ArDispatchingResolver::_Resolve`, which keeps what each resolver
    /// implementing no scoped cache of its own resolves).
    fn resolve_routed(&self, asset_path: &str, context: &ResolverContext) -> Option<ResolvedPath> {
        let resolver = self.route(asset_path);
        let Some(id) = resolver.cache_id(asset_path) else {
            return resolver.resolve(asset_path, context);
        };
        let kept = CacheScope::with(|kept: &Resolutions| kept.0.get(id, context, None, asset_path));
        match kept {
            Some(Some(resolved)) => resolved,
            // The resolver runs outside the cache: two threads asking for
            // one path may both resolve it, and either answer is the one
            // kept.
            Some(None) => {
                let resolved = resolver.resolve(asset_path, context);
                CacheScope::with(|kept: &Resolutions| kept.0.insert(id, context, None, asset_path, resolved.clone()))
                    .unwrap_or(resolved)
            }
            None => resolver.resolve(asset_path, context),
        }
    }
}

impl Resolver for Dispatcher {
    /// `asset_path` as an identifier, through the resolver its scheme picks,
    /// else the one `anchor`'s scheme picks (C++ `_CreateIdentifierHelper`):
    /// a scheme resolver identifies the relative paths authored in its
    /// layers, and the local paths they name too. A URI the primary resolver
    /// declares is the primary resolver's wherever it is authored.
    ///
    /// The anchor is `anchor`'s outer package: a packaged anchor
    /// (`pkg.usdz[layer.usda]`) anchors at the package file, not at the layer
    /// inside it. A package-relative `asset_path` (`pkg.usdz[entry]`) anchors
    /// its package and keeps the entry it names, its packaged path normalized
    /// to the entry name (`pkg.usdz[tex\stone.png]` names `tex/stone.png`,
    /// where C++ leaves it as authored).
    fn create_identifier(&self, asset_path: &str, anchor: Option<&ResolvedPath>, context: &ResolverContext) -> String {
        self.identify(asset_path, anchor, |resolver, path, anchor| {
            identify_routed(resolver, path, anchor, context)
        })
    }

    /// A new asset's identifier, routed and anchored as
    /// [`create_identifier`](Self::create_identifier) routes and anchors an
    /// identifier (C++ `ArDispatchingResolver::_CreateIdentifierForNewAsset`).
    fn create_identifier_for_new_asset(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> String {
        self.identify(asset_path, anchor, |resolver, path, anchor| {
            resolver.create_identifier_for_new_asset(path, anchor)
        })
    }

    /// Resolves the outermost package of a package-relative path through the
    /// resolver its scheme picks, then each packaged path inside it in turn,
    /// from the outside in (C++ `_ResolveHelper`). The path is unresolved
    /// when any level is missing: a missing entry is reported as a missing
    /// asset, not as a malformed layer. Every resolver is handed the whole
    /// `context`, and each reads the objects it knows.
    fn resolve(&self, asset_path: &str, context: &ResolverContext) -> Option<ResolvedPath> {
        let Some((package, packaged)) = split_authored_package(asset_path) else {
            return self.resolve_routed(asset_path, context);
        };
        let mut resolved = self.resolve_routed(&package, context)?;
        // The levels of a nested path share this call's scope when the caller
        // holds none: each package is opened once.
        let _scope = is_package_relative_path(&packaged).then(CacheScope::begin);
        for level in package_levels(packaged) {
            let found = self.package(resolved.as_str())?.resolve(self, &resolved, &level)?;
            resolved = ResolvedPath::new(join_package_relative_path(resolved.as_str(), &found));
        }
        Some(resolved)
    }

    /// The default contexts of the primary resolver and of each scheme
    /// resolver, merged in that order, so the primary's object of a type
    /// wins (C++ `ArDispatchingResolver::_CreateDefaultContext`).
    fn create_default_context(&self) -> ResolverContext {
        self.merged(|resolver| resolver.create_default_context())
    }

    /// The default contexts for `asset_path` of the primary resolver and of
    /// each scheme resolver, merged in that order. A package-relative path
    /// is asked about as its outer package
    /// (C++ `ArDispatchingResolver::_CreateDefaultContextForAsset`).
    fn create_default_context_for_asset(&self, asset_path: &str) -> ResolverContext {
        let package = outer_package(asset_path);
        let asset_path = package.as_deref().unwrap_or(asset_path);
        self.merged(|resolver| resolver.create_default_context_for_asset(asset_path))
    }

    /// A new asset inside a package is placed in the new location of its
    /// outer package.
    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
        let Some((package, packaged)) = split_authored_package(asset_path) else {
            return self.route(asset_path).resolve_for_new_asset(asset_path);
        };
        let package = self.route(&package).resolve_for_new_asset(&package)?;
        Some(ResolvedPath::new(join_package_relative_path(
            package.as_str(),
            &packaged,
        )))
    }

    /// Writes a plain resolved location through the resolver its scheme
    /// picks. An asset inside a package is not written in place: the
    /// package is written whole.
    fn open_asset_for_write(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
        let path = resolved_path.as_str();
        if is_package_relative_path(path) {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                format!("{path} is inside a package, which is written whole"),
            ));
        }
        self.route(path).open_asset_for_write(resolved_path)
    }

    /// Opens a plain resolved location through the resolver its scheme
    /// picks, and an asset inside a package through the package resolver of
    /// its innermost package, which opens that package through this
    /// dispatcher in turn. The path is followed from the outside in, as
    /// [`resolve`](Self::resolve) follows it, so an entry whose name holds
    /// brackets (`tile[0].png`) stays one entry.
    fn open_asset(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn Asset>> {
        let path = resolved_path.as_str();
        let Some((outer, packaged)) = split_package_relative_path_outer(path) else {
            return self.route(path).open_asset(resolved_path);
        };
        let mut levels: Vec<String> = package_levels(packaged).collect();
        let packaged = levels.pop().unwrap_or_default();
        let package = ResolvedPath::new(
            levels
                .iter()
                .fold(outer, |package, level| join_package_relative_path(&package, level)),
        );
        let reader = self.package(package.as_str()).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::Unsupported,
                format!("no package resolver reads {package}"),
            )
        })?;
        reader.open_asset(self, &package, &packaged)
    }

    /// The extension of the innermost packaged path, as the resolver the
    /// path's scheme picks reads it.
    fn extension<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        self.route(asset_path)
            .extension(&asset_path[innermost_span(asset_path)])
    }

    /// The reader serving the extension of `location`'s innermost path.
    fn package(&self, location: &str) -> Option<&'static dyn PackageResolver> {
        let extension = self.extension(location);
        let packages = self.packages.read().unwrap_or_else(PoisonError::into_inner);
        packages
            .bindings
            .iter()
            .find(|(served, _)| served.eq_ignore_ascii_case(&extension))
            .map(|&(_, reader)| reader)
    }

    /// Forgets `package` through every reader held, so what any of them
    /// keeps of a package nested in it, of whatever format, is dropped too.
    fn forget(&self, package: &str) {
        for reader in self.readers() {
            reader.forget(self, package);
        }
    }

    /// Whether `asset_path` opens with a scheme a scheme resolver serves, or
    /// one the primary resolver declares.
    fn is_uri(&self, asset_path: &str) -> bool {
        self.schemed(asset_path).is_some() || self.primary.is_uri(asset_path)
    }

    /// Whether the outer package of a package-relative path is context
    /// dependent, as the resolver its scheme picks answers.
    fn is_context_dependent_path(&self, asset_path: &str) -> bool {
        match outer_package(asset_path) {
            Some(package) => self.route(&package).is_context_dependent_path(&package),
            None => self.route(asset_path).is_context_dependent_path(asset_path),
        }
    }

    /// The outer package of a package-relative path as the resolver its
    /// scheme picks interns it, and its packaged path as the entry name it
    /// reaches.
    fn in_memory_identifier<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        match split_authored_package(asset_path) {
            Some((package, packaged)) => Cow::Owned(join_package_relative_path(
                &self.route(&package).in_memory_identifier(&package),
                &packaged,
            )),
            None => self.route(asset_path).in_memory_identifier(asset_path),
        }
    }

    /// An asset resolved inside a package has its outermost package's
    /// information, with the repository path led into the package as the
    /// resolved path is (C++ `_GetAssetInfo`). The resolved location decides,
    /// since a plain asset path can resolve into a package (a `.usdz` to its
    /// root layer).
    fn asset_info(&self, asset_path: &str, resolved_path: &ResolvedPath) -> AssetInfo {
        let resolver = self.route(asset_path);
        let Some((resolved, packaged)) = split_package_relative_path_outer(resolved_path.as_str()) else {
            return resolver.asset_info(asset_path, resolved_path);
        };
        let asset_path = outer_package(asset_path).map_or(Cow::Borrowed(asset_path), Cow::Owned);
        let mut info = resolver.asset_info(&asset_path, &ResolvedPath::new(resolved));
        if !info.repo_path.is_empty() {
            info.repo_path = join_package_relative_path(&info.repo_path, &packaged);
        }
        info
    }

    /// An asset inside a package (`pkg.usdz[layer.usda]`) has its outermost
    /// package's modification timestamp (C++ `_GetModificationTimestamp`),
    /// as the resolver the asset path's scheme picks reports it.
    fn modification_timestamp(&self, asset_path: &str, resolved_path: &ResolvedPath) -> Option<SystemTime> {
        let resolver = self.route(asset_path);
        let asset_path = outer_package(asset_path).map_or(Cow::Borrowed(asset_path), Cow::Owned);
        let package = outer_package(resolved_path.as_str()).map(ResolvedPath::new);
        resolver.modification_timestamp(&asset_path, package.as_ref().unwrap_or(resolved_path))
    }

    /// The primary resolver's identity, each scheme with its resolver's in
    /// scheme order, and each package extension with its reader's in
    /// extension order, each rendered losslessly so distinct configurations
    /// never share a token and equal ones, registered in any order, do.
    fn identity(&self) -> String {
        let mut schemes: Vec<(String, String)> = self
            .schemed
            .iter()
            .flat_map(|resolver| {
                let identity = resolver.identity();
                resolver
                    .uri_schemes()
                    .iter()
                    .map(move |scheme| (scheme.to_ascii_lowercase(), identity.clone()))
            })
            .collect();
        schemes.sort();
        let bindings = self.bindings();
        let mut readers: Vec<(&str, &str)> = bindings
            .iter()
            .map(|(extension, reader)| (extension.as_str(), reader.identity()))
            .collect();
        readers.sort_unstable();
        format!("{:?}{schemes:?}{readers:?}", self.primary.identity())
    }

    /// The dispatcher's own id, so a cache never answers it with what a
    /// resolver behind it opened alone, or `None` where the resolver that
    /// serves `location` caches nothing there. A location inside a package
    /// is asked about as its outermost package, the location that resolver
    /// serves, so what is nested there is cached as the package is.
    fn cache_id(&self, location: &str) -> Option<u64> {
        let package = outer_package(location);
        let location = package.as_deref().unwrap_or(location);
        // The resolver asked runs with the lock released.
        let id = self.packages.read().unwrap_or_else(PoisonError::into_inner).id;
        self.route(location).cache_id(location).map(|_| id)
    }
}

/// The levels of the packaged path `packaged`, from the outside in:
/// `inner.usdz[deep.usdz[a.usda]]` gives `inner.usdz`, `deep.usdz` and
/// `a.usda`. The path is split at its outermost bracket at each level, so an
/// entry whose name holds brackets (`tile[0].png`) stays one level.
fn package_levels(packaged: String) -> impl Iterator<Item = String> {
    let mut rest = Some(packaged);
    iter::from_fn(move || {
        let path = rest.take()?;
        Some(match split_package_relative_path_outer(&path) {
            Some((level, deeper)) => {
                rest = Some(deeper);
                level
            }
            None => path,
        })
    })
}

/// What the resolvers a [`Dispatcher`] routes to resolved within one
/// [`CacheScope`].
#[derive(Default)]
struct Resolutions(Answers<Option<ResolvedPath>>);

/// The identifiers the resolvers a [`Dispatcher`] routes to gave within one
/// [`CacheScope`].
#[derive(Default)]
struct Identifiers(Answers<String>);

/// `asset_path`, a path into no package, as an identifier through
/// `resolver`, the one the [`Dispatcher`] routes it to, anchored at
/// `anchor`. Within a [`CacheScope`], each path a resolver with a
/// [`cache_id`](Resolver::cache_id) for it identifies at one anchor is
/// identified once: the default resolver asks the filesystem whether a
/// search path names a file beside the anchor.
fn identify_routed(
    resolver: &dyn Resolver,
    asset_path: &str,
    anchor: Option<&ResolvedPath>,
    context: &ResolverContext,
) -> String {
    let Some(id) = resolver.cache_id(asset_path) else {
        return resolver.create_identifier(asset_path, anchor, context);
    };
    let location = anchor.map(ResolvedPath::as_str);
    let kept = CacheScope::with(|kept: &Identifiers| kept.0.get(id, context, location, asset_path));
    match kept {
        Some(Some(identifier)) => identifier,
        // The resolver runs outside the cache: two threads asking for one
        // path may both identify it, and either answer is the one kept.
        Some(None) => {
            let identifier = resolver.create_identifier(asset_path, anchor, context);
            CacheScope::with(|kept: &Identifiers| kept.0.insert(id, context, location, asset_path, identifier.clone()))
                .unwrap_or(identifier)
        }
        None => resolver.create_identifier(asset_path, anchor, context),
    }
}

/// The outermost package of the package-relative `path`, or `None` for a
/// path that is not package-relative.
fn outer_package(path: &str) -> Option<String> {
    split_package_relative_path_outer(path).map(|(package, _)| package)
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::sdf::layer_registry::tests::dispatcher;
    use crate::sdf::usdz;
    use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};

    use crate::ar::tests::*;

    #[test]
    fn dispatch_nests_package_entry() {
        let resolver = dispatcher();
        let anchor = location(PathBuf::from("/scene/root.usda"));
        // A package-relative target anchors its outer package path to the
        // anchor's directory (not returned verbatim), then reattaches the inner
        // packaged path — the same identifier as anchoring the bare package.
        assert_eq!(
            resolver.create_identifier("model.usdz[geom.usd]", Some(&anchor), ResolverContext::empty()),
            join_package_relative_path(
                &resolver.create_identifier("model.usdz", Some(&anchor), ResolverContext::empty()),
                "geom.usd"
            ),
        );
    }

    #[test]
    fn packaged_path_join_forward_slash() {
        // Package entry names are `/`-separated regardless of host platform, and
        // `.`/`..` collapse since there is no filesystem inside the archive.
        assert_eq!(join_packaged_path("geom", "mesh.usd"), "geom/mesh.usd");
        assert_eq!(join_packaged_path("geom", "./mesh.usd"), "geom/mesh.usd");
        assert_eq!(join_packaged_path("geom", "../tex/foo.usda"), "tex/foo.usda");
        assert_eq!(join_packaged_path("", "geom/mesh.usd"), "geom/mesh.usd");
        // A back-slash spelling is normalized to forward slashes.
        assert_eq!(join_packaged_path("geom", r"sub\mesh.usd"), "geom/sub/mesh.usd");
    }

    /// A `..` climbing above the package root is kept, as C++ `TfNormPath`
    /// keeps it, and the path names no entry.
    #[test]
    fn dotdot_above_package() {
        assert_eq!(join_packaged_path("", "../a.usda"), "../a.usda");
        assert_eq!(join_packaged_path("geom", "../../a.usda"), "../a.usda");
        assert_eq!(join_packaged_path("a", "../../../b/../c"), "../../c");
        assert_eq!(join_within_package("geom", "../../a.usda"), None);
        assert_eq!(join_within_package("geom", "../a.usda").as_deref(), Some("a.usda"));

        let dir = tempfile::tempdir().unwrap();
        let package = dir.path().join("pkg.usdz");
        let mut writer = usdz::ArchiveWriter::create(&package).unwrap();
        writer.add_layer("root.usda", b"#usda 1.0\n").unwrap();
        writer.add_layer("a.usda", b"#usda 1.0\n").unwrap();
        writer.finish().unwrap();
        let resolver = dispatcher();
        let package = package.to_string_lossy();
        let climbed = join_package_relative_path(&package, &join_packaged_path("", "../a.usda"));
        assert_eq!(climbed, format!("{package}[../a.usda]"));
        assert!(
            resolver.resolve(&climbed, ResolverContext::empty()).is_none(),
            "{climbed} names no entry"
        );
    }

    /// Within a cache scope, a path resolves and a search path is identified
    /// as it first did, a file removed since included; once the scope ends,
    /// each answers as the filesystem is.
    #[test]
    fn answers_kept_in_scope() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("x.usda");
        fs::write(&file, "#usda 1.0\n").unwrap();
        let resolver = dispatcher();
        let anchor = ResolvedPath::new(dir.path().join("root.usda").to_string_lossy());
        let path = file.to_string_lossy().into_owned();
        let identify = || resolver.create_identifier("x.usda", Some(&anchor), ResolverContext::empty());
        let resolve = || resolver.resolve(&path, ResolverContext::empty());
        let beside = {
            let _scope = CacheScope::begin();
            let beside = identify();
            assert!(resolve().is_some());
            fs::remove_file(&file).unwrap();
            assert_eq!(identify(), beside, "the identifier is kept");
            assert!(resolve().is_some(), "the resolution is kept");
            beside
        };
        assert_ne!(identify(), beside, "a search path with no file beside stays bare");
        assert!(resolve().is_none());
    }

    /// A primary resolver that places every new asset inside a package
    /// already, and caches nothing.
    struct Packaged;

    impl Resolver for Packaged {
        fn create_identifier(
            &self,
            asset_path: &str,
            _anchor: Option<&ResolvedPath>,
            _context: &ResolverContext,
        ) -> String {
            asset_path.to_owned()
        }

        fn resolve(&self, _asset_path: &str, _context: &ResolverContext) -> Option<ResolvedPath> {
            None
        }

        fn resolve_for_new_asset(&self, _asset_path: &str) -> Option<ResolvedPath> {
            Some(ResolvedPath::new("outer.usdz[inner.usdz]"))
        }

        fn open_asset(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn Asset>> {
            Err(io::ErrorKind::NotFound.into())
        }

        fn open_asset_for_write(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
            Err(io::ErrorKind::Unsupported.into())
        }
    }

    /// A new asset inside a package the primary resolver places in a
    /// package nests into the innermost one.
    #[test]
    fn dispatch_nests_new_asset() {
        let resolver = Dispatcher::new(Box::new(Packaged), Vec::new(), &[]).unwrap();
        assert_eq!(
            resolver.resolve_for_new_asset("alias.usdz[new.usda]"),
            Some(ResolvedPath::new("outer.usdz[inner.usdz[new.usda]]"))
        );
    }

    /// A location is cached as the resolver serving it caches it, and one
    /// inside a package as that package is: the scheme resolver's opt-out
    /// holds for what is nested in the package, whatever the primary
    /// resolver caches.
    #[test]
    fn cache_follows_server() {
        let resolver = Dispatcher::new(Box::new(DefaultResolver::new()), vec![Box::new(Uncached)], &[]).unwrap();
        assert_eq!(resolver.cache_id("mem://node/volatile.usdz"), None);
        assert_eq!(
            resolver.cache_id("mem://node/volatile.usdz[inner.usdz[stamp.txt]]"),
            None
        );
        assert!(resolver.cache_id("mem://node/stable.usdz[inner.usdz]").is_some());
        assert!(resolver.cache_id("/local/model.usdz").is_some());
    }

    /// A one-letter scheme opens a path only before `//`, so a drive path
    /// never reads as a URI.
    #[test]
    fn scheme_or_drive() {
        assert_eq!(uri_scheme("x://catalog/model.usda"), Some("x"));
        assert_eq!(uri_scheme("mem:model.usda"), Some("mem"));
        assert_eq!(uri_scheme(r"C:\tex\a.png"), None);
        assert_eq!(uri_scheme("C:/tex/a.png"), None);
        assert_eq!(uri_scheme("1x://model.usda"), None);
        assert_eq!(uri_scheme("tex/a:b.png"), None);
    }

    /// A reader that counts what it is asked to forget.
    struct Forgetful {
        identity: &'static str,
        forgot: AtomicUsize,
    }

    impl PackageResolver for Forgetful {
        fn identity(&self) -> &str {
            self.identity
        }

        fn resolve(&self, _: &dyn Resolver, _: &ResolvedPath, _: &str) -> Option<String> {
            None
        }

        fn open_asset(&self, _: &dyn Resolver, _: &ResolvedPath, _: &str) -> io::Result<Box<dyn Asset>> {
            Err(io::ErrorKind::NotFound.into())
        }

        fn files(&self, _: &dyn Resolver, _: &ResolvedPath) -> Option<PackageFiles> {
            None
        }

        fn forget(&self, _: &dyn Resolver, _: &str) {
            self.forgot.fetch_add(1, AtomicOrdering::Relaxed);
        }
    }

    /// A package is forgotten through every reader, so a package of another
    /// format nested in it is forgotten too.
    #[test]
    fn forget_every_reader() {
        static OUTER: Forgetful = Forgetful {
            identity: "outer",
            forgot: AtomicUsize::new(0),
        };
        static INNER: Forgetful = Forgetful {
            identity: "inner",
            forgot: AtomicUsize::new(0),
        };
        let resolver = Dispatcher::new(
            Box::new(DefaultResolver::new()),
            Vec::new(),
            &[("outer", &OUTER), ("inner", &INNER)],
        )
        .unwrap();
        resolver.forget("/scene/x.outer");
        assert_eq!(OUTER.forgot.load(AtomicOrdering::Relaxed), 1);
        assert_eq!(INNER.forgot.load(AtomicOrdering::Relaxed), 1);
    }

    /// A dispatcher caches only for a primary resolver that caches, and its
    /// identity names the package readers it holds.
    #[test]
    fn dispatch_identity_cache() {
        assert_eq!(
            Dispatcher::new(Box::new(Packaged), Vec::new(), &[])
                .unwrap()
                .cache_id(""),
            None
        );
        let bare = Dispatcher::new(Box::new(DefaultResolver::new()), Vec::new(), &[]).unwrap();
        assert!(bare.cache_id("").is_some());
        assert_ne!(bare.identity(), dispatcher().identity());
        assert_eq!(dispatcher().identity(), dispatcher().identity());
    }

    /// The dispatcher anchors at a packaged anchor's outer package, beside the
    /// package file, as C++ `_CreateIdentifierHelper` does.
    #[test]
    fn dispatch_strips_package_anchor() {
        let resolver = dispatcher();
        let package = location(PathBuf::from("/scene/pkg.usdz"));
        let packaged = location(PathBuf::from("/scene/pkg.usdz[geom/scene.usda]"));
        assert_eq!(
            resolver.create_identifier("./tex.png", Some(&packaged), ResolverContext::empty()),
            resolver.create_identifier("./tex.png", Some(&package), ResolverContext::empty()),
        );
    }

    /// A dispatcher's default contexts merge its primary resolver's and each
    /// scheme resolver's, the primary's object of a type winning, and a
    /// package-relative asset is asked about as its outer package.
    #[test]
    fn dispatch_default_context() {
        #[derive(Debug, PartialEq, Eq, Hash)]
        struct Tag(&'static str);

        #[derive(Debug, PartialEq, Eq, Hash)]
        struct Asset(String);

        #[derive(Debug, PartialEq, Eq, Hash)]
        struct Schemed;

        /// A resolver whose default contexts carry its tag, the asset asked
        /// about, and, for a scheme resolver, a [`Schemed`] marker.
        struct Contexts(&'static str, &'static [&'static str]);

        impl Contexts {
            fn context(&self) -> ResolverContext {
                let context = ResolverContext::new().with(Tag(self.0));
                if self.1.is_empty() {
                    context
                } else {
                    context.with(Schemed)
                }
            }
        }

        impl Resolver for Contexts {
            fn create_identifier(&self, asset_path: &str, _: Option<&ResolvedPath>, _: &ResolverContext) -> String {
                asset_path.to_owned()
            }

            fn resolve(&self, _: &str, _: &ResolverContext) -> Option<ResolvedPath> {
                None
            }

            fn create_default_context(&self) -> ResolverContext {
                self.context()
            }

            fn create_default_context_for_asset(&self, asset_path: &str) -> ResolverContext {
                self.context().with(Asset(asset_path.to_owned()))
            }

            fn resolve_for_new_asset(&self, _: &str) -> Option<ResolvedPath> {
                None
            }

            fn open_asset(&self, _: &ResolvedPath) -> io::Result<Box<dyn super::Asset>> {
                Err(io::ErrorKind::NotFound.into())
            }

            fn open_asset_for_write(&self, _: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
                Err(io::ErrorKind::Unsupported.into())
            }

            fn uri_schemes(&self) -> &[&str] {
                self.1
            }
        }

        let resolver = Dispatcher::new(
            Box::new(Contexts("primary", &[])),
            vec![Box::new(Contexts("schemed", &["mem"]))],
            &[],
        )
        .unwrap();
        let context = resolver.create_default_context();
        assert_eq!(context.get::<Tag>(), Some(&Tag("primary")));
        assert_eq!(context.get::<Schemed>(), Some(&Schemed));

        let context = resolver.create_default_context_for_asset("shot/pkg.usdz[geom/a.usda]");
        assert_eq!(context.get::<Tag>(), Some(&Tag("primary")));
        assert_eq!(context.get::<Asset>(), Some(&Asset("shot/pkg.usdz".to_owned())));
        assert_eq!(context.get::<Schemed>(), Some(&Schemed));
    }
}
