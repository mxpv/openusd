//! Asset resolution framework.
//!
//! USD layers reference external assets through asset paths — the `@...@` syntax in
//! `.usda` files. These paths appear in sublayers, references, payloads, and asset-valued
//! attributes. An asset path is a logical identifier that may be relative, absolute, or
//! use package-relative notation (`Model.usdz[Geom.usd]`).
//!
//! This module resolves those logical paths to physical locations that can be opened
//! and read. It corresponds to the C++ Ar (Asset Resolution) module:
//! <https://openusd.org/dev/api/ar_page_front.html>
//!
//! The [`Resolver`] trait defines the resolution interface. The [`DefaultResolver`]
//! provides a filesystem-based implementation that searches configurable directories
//! for matching files. Custom resolvers can map asset paths to databases, cloud storage,
//! or other backends.
//!
//! A [`Dispatcher`] serves package-relative paths above any resolver: it
//! resolves and opens the outermost package through the resolver, and the
//! assets inside it through a [`PackageResolver`].
//!
//! # Example
//!
//! ```no_run
//! use openusd::ar::{DefaultResolver, Resolver, ResolverContext};
//!
//! let resolver = DefaultResolver::new();
//! if let Some(resolved) = resolver.resolve("model.usda", ResolverContext::empty()) {
//!     let mut asset = resolver.open_asset(&resolved).unwrap();
//!     let data = asset.read_all().unwrap();
//! }
//! ```

use std::any::{Any, TypeId};
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashMap;
use std::env;
use std::ffi::OsStr;
use std::fmt;
use std::fs;
use std::hash::{Hash, Hasher};
use std::io::{self, Read, Seek, Write};
use std::iter;
use std::marker::PhantomData;
use std::ops::{Deref, Range, RangeInclusive};
use std::path::{self, Component, Path, PathBuf, Prefix};
use std::sync::{Arc, Mutex, PoisonError, RwLock};
use std::time::SystemTime;

use percent_encoding::{AsciiSet, NON_ALPHANUMERIC, percent_decode_str, utf8_percent_encode};

use crate::tf;

mod asset;
mod cache;
mod context;
mod default_resolver;
mod dispatcher;
mod file_uri;
mod package;
mod udim;

pub use asset::*;
pub use cache::*;
pub use context::*;
pub use default_resolver::*;
pub use dispatcher::*;
pub use file_uri::*;
pub use package::*;
pub use udim::*;

/// The location a resolver resolved an asset path to (C++ `ArResolvedPath`):
/// a filesystem path, a `file` URI, or any spelling a resolver gives its
/// locations, held as text. An empty resolved path indicates that the asset
/// could not be found.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ResolvedPath(String);

impl ResolvedPath {
    /// Creates a new resolved path.
    pub fn new(location: impl Into<String>) -> Self {
        Self(location.into())
    }

    /// The location as text.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Returns `true` if the resolved path is empty (resolution failed).
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl From<ResolvedPath> for String {
    fn from(path: ResolvedPath) -> Self {
        path.0
    }
}

impl fmt::Display for ResolvedPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Metadata about a resolved asset.
#[derive(Debug, Default, Clone)]
pub struct AssetInfo {
    /// Version of the asset, if known.
    pub version: String,
    /// Display name for the asset.
    pub asset_name: String,
    /// Repository path, if the asset is managed by a version control system.
    pub repo_path: String,
    /// Additional resolver-specific metadata.
    pub resolver_info: HashMap<String, String>,
}

/// Interface for resolving asset paths to physical locations.
///
/// Implementations of this trait map logical asset paths (as authored in USD
/// layers) to resolved paths that can be opened and read. The default
/// implementation, [`DefaultResolver`], performs filesystem-based resolution
/// with configurable search paths.
///
/// A resolver is `Send + Sync`, so one instance can serve every thread, as
/// the one resolver C++ `ArGetResolver` constructs does.
///
/// # Correspondence
///
/// This trait corresponds to `ArResolver` in the C++ USD API:
/// <https://openusd.org/dev/api/class_ar_resolver.html>
pub trait Resolver: Send + Sync {
    /// The identifier of an asset path: the spelling a registry keys the
    /// asset's layer by.
    ///
    /// The `anchor` path, if provided, is used to resolve relative paths. Two
    /// asset paths that spell the same location produce the same identifier;
    /// two spellings of one file, such as a link and its target, or names
    /// that differ in case on a filesystem that ignores it, may not.
    ///
    /// Both are plain paths, neither package-relative (C++
    /// `ArResolver::_CreateIdentifier`). A caller with a package-relative
    /// one goes through a [`Dispatcher`].
    ///
    /// The identifier is made under `context`, the state of the consumer
    /// asking, which C++ binds around the call (`ArResolverContextBinder`).
    fn create_identifier(&self, asset_path: &str, anchor: Option<&ResolvedPath>, context: &ResolverContext) -> String;

    /// The identifier of a new asset at `asset_path`, anchored at `anchor`
    /// where it is relative (C++ `ArResolver::CreateIdentifierForNewAsset`).
    /// The asset need not exist, so the identifier names the location it
    /// will be created at, whatever the resolver would find for the path
    /// today. The base trait answers as
    /// [`create_identifier`](Self::create_identifier) does under the empty
    /// context; a resolver whose identifiers depend on what already exists
    /// overrides it, and one that wraps another forwards it.
    fn create_identifier_for_new_asset(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> String {
        self.create_identifier(asset_path, anchor, ResolverContext::empty())
    }

    /// Resolves an asset path to a physical location under `context`, the
    /// state of the consumer asking (C++ `ArResolver::Resolve` under the
    /// bound context).
    ///
    /// Returns [`Some`] with the resolved path if the asset exists,
    /// or [`None`] if the asset cannot be found.
    fn resolve(&self, asset_path: &str, context: &ResolverContext) -> Option<ResolvedPath>;

    /// The context a consumer resolves under when it names none (C++
    /// `ArResolver::CreateDefaultContext`). The base trait gives the empty
    /// context. A resolver that wraps another forwards this to it.
    fn create_default_context(&self) -> ResolverContext {
        ResolverContext::new()
    }

    /// The context a consumer resolves under when it names none and opens
    /// the asset at `asset_path`, such as a stage opening its root layer
    /// (C++ `ArResolver::CreateDefaultContextForAsset`). The base trait
    /// gives the empty context. A resolver that wraps another forwards this
    /// to it.
    fn create_default_context_for_asset(&self, asset_path: &str) -> ResolverContext {
        let _ = asset_path;
        ResolverContext::new()
    }

    /// Resolves an asset path for creating a new asset.
    ///
    /// Unlike [`resolve`](Resolver::resolve), the asset need not exist yet.
    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath>;

    /// Opens a resolved asset for reading.
    fn open_asset(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn Asset>>;

    /// Opens the asset at `resolved_path` for writing, its content to be
    /// replaced when the asset is [committed](AssetWrite::commit), and
    /// created if it does not exist (C++ `ArResolver::OpenAssetForWrite` with
    /// `WriteMode::Replace`). A resolver that writes no assets refuses with
    /// [`io::ErrorKind::Unsupported`]; one that wraps another forwards it.
    fn open_asset_for_write(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>>;

    /// The file extension of `asset_path`, without the leading dot, or `""`
    /// when it has none. The path is a plain one, not package-relative (C++
    /// `ArResolver::_GetExtension`): a [`Dispatcher`] asks about the
    /// innermost packaged path of one.
    fn extension<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        Cow::Borrowed(file_extension(asset_path))
    }

    /// The URI schemes the resolver itself declares, lowercase and without
    /// the `:` (C++ the `uriSchemes` a resolver plugin declares). Whether a
    /// path names an asset identified whole is [`is_uri`](Self::is_uri)'s
    /// answer.
    ///
    /// The base trait declares none. A resolver that wraps another forwards
    /// this to it.
    fn uri_schemes(&self) -> &[&str] {
        &[]
    }

    /// The resolver this one serves its [`uri_schemes`](Self::uri_schemes)
    /// through when a [`Dispatcher`] holds it beside another primary
    /// resolver, or `None` to serve them itself. A resolver that rewrites a
    /// URI into a path of no scheme, which the dispatcher would hand to its
    /// primary resolver, returns one whose identifiers and resolved
    /// locations keep the scheme, as [`DefaultResolver`] returns a
    /// [`FileResolver`].
    fn scheme_resolver(&self) -> Option<Box<dyn Resolver>> {
        None
    }

    /// Whether `asset_path` opens with one of the
    /// [`uri_schemes`](Self::uri_schemes) followed by `:`, so it names an
    /// asset identified whole, wherever it is authored (C++ the dispatching
    /// resolver's `_GetURIResolver`). The scheme matches case-insensitively,
    /// and a declared scheme that is not one ([`SchemeError::Invalid`])
    /// matches no path.
    fn is_uri(&self, asset_path: &str) -> bool {
        uri_scheme(asset_path).is_some_and(|scheme| {
            self.uri_schemes()
                .iter()
                .any(|known| known.eq_ignore_ascii_case(scheme))
        })
    }

    /// Drops what the calling thread's [`CacheScope`] keeps of the package
    /// at `package` and of every package nested in it, whatever reads them,
    /// so the scope's next read of them opens them as they are now. The base
    /// trait keeps nothing; a [`Dispatcher`] asks each of its readers.
    fn forget(&self, _package: &str) {}

    /// The reader of the package at `location`, a resolved path, or `None`
    /// where it is no package this resolver reads into. The base trait reads
    /// none; a [`Dispatcher`] answers with its readers.
    fn package(&self, _location: &str) -> Option<&'static dyn PackageResolver> {
        None
    }

    /// Whether the asset `asset_path` names depends on more than the path
    /// itself, such as the directories a search consults or what exists
    /// beside the layer that authors it (C++
    /// `ArResolver::IsContextDependentPath`). An identifier made from such a
    /// path can change while the path stays the same.
    ///
    /// The base trait answers `false`: every identifier is stable. A
    /// resolver that wraps another forwards this to it, or the wrapped
    /// resolver's context-dependent paths are taken for stable ones.
    fn is_context_dependent_path(&self, _asset_path: &str) -> bool {
        false
    }

    /// The identifier an in-memory layer is interned under when `asset_path`
    /// names it. A layer that was never read from an asset has no location
    /// to anchor against, so this is the one spelling it is found by.
    ///
    /// It differs from [`create_identifier`](Self::create_identifier) with
    /// no anchor, which names a location: [`DefaultResolver`] places a
    /// relative path under the working directory there.
    ///
    /// The base trait returns `asset_path` as written, so `./sub.usda` and
    /// `sub.usda` are two identifiers. A resolver whose paths have segments
    /// overrides this to give equivalent spellings one identifier, and a
    /// resolver that wraps another forwards this to it.
    fn in_memory_identifier<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        Cow::Borrowed(asset_path)
    }

    /// Returns metadata about a resolved asset.
    fn asset_info(&self, _asset_path: &str, _resolved_path: &ResolvedPath) -> AssetInfo {
        AssetInfo::default()
    }

    /// The time the asset `asset_path` resolved to at `resolved_path` was
    /// last modified, or `None` when it is unknown (C++
    /// `ArResolver::GetModificationTimestamp`). A resolver that wraps another
    /// forwards this to it.
    fn modification_timestamp(&self, _asset_path: &str, _resolved_path: &ResolvedPath) -> Option<SystemTime> {
        None
    }

    /// A stable token identifying this resolver's configuration, used as the
    /// resolver component of a composed stack's
    /// [`LayerStackIdentifier`](crate::pcp::LayerStackIdentifier).
    ///
    /// Two resolvers that resolve every asset path identically must return the
    /// same token, and two that may resolve some path differently must return
    /// different tokens — so two stages opened under different resolver
    /// configurations are distinguished (the cross-stage edit-target guard).
    ///
    /// The base trait reports an empty token, meaning "indistinguishable from
    /// any other unconfigured resolver". Any implementation whose resolution can
    /// differ from another's — a different backend, or configuration such as
    /// search paths, a base URL, or a repository revision — must override this
    /// to render that distinguishing identity; otherwise it collides with the
    /// empty default and the guard treats the two as the same composition input.
    /// It is read once per stage, so computing it on demand is fine.
    fn identity(&self) -> String {
        String::new()
    }

    /// An id unique to this resolver among every resolver the process has
    /// made, under which a [`CacheScope`] keeps what was opened through it at
    /// the resolved `location`, and what it resolved or identified for the
    /// asset path `location` a [`Dispatcher`] routed to it, or `None` for a
    /// location nothing is cached for.
    ///
    /// A cache keyed by it never answers one resolver with what another
    /// opened, whatever the two have in common. A resolver that forwards
    /// to another may answer with that one's id.
    fn cache_id(&self, _location: &str) -> Option<u64> {
        None
    }
}

#[cfg(test)]
pub(crate) mod tests {

    use super::*;

    pub(crate) use super::asset::tests::{AdviceLog, recording_source};

    /// A resolver under which every asset path resolves to itself and opens
    /// to what `open` gives, standing in for the storage underneath a
    /// resolved asset.
    pub(crate) struct TestResolver<F>(pub(crate) F);

    impl<F: Fn() -> io::Result<Box<dyn Asset>> + Send + Sync> Resolver for TestResolver<F> {
        fn create_identifier(
            &self,
            asset_path: &str,
            _anchor: Option<&ResolvedPath>,
            _context: &ResolverContext,
        ) -> String {
            asset_path.to_string()
        }

        fn resolve(&self, asset_path: &str, _context: &ResolverContext) -> Option<ResolvedPath> {
            Some(ResolvedPath::new(asset_path))
        }

        fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
            Some(ResolvedPath::new(asset_path))
        }

        fn open_asset(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn Asset>> {
            (self.0)()
        }

        fn open_asset_for_write(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
            DefaultResolver::new().open_asset_for_write(resolved_path)
        }
    }

    #[test]
    fn resolved_path_empty() {
        let p = ResolvedPath::new("");
        assert!(p.is_empty());
    }

    #[test]
    fn resolved_path_display() {
        let p = ResolvedPath::new("/tmp/model.usda");
        assert_eq!(format!("{}", p), "/tmp/model.usda");
        assert!(!p.is_empty());
    }

    #[test]
    fn resolved_path_text() {
        let p = ResolvedPath::new("some/path/model.usda");
        assert_eq!(p.as_str(), "some/path/model.usda");
    }

    #[test]
    fn resolver_identity_renders_search_paths() {
        // No search paths → empty identity (no distinguishing configuration).
        assert!(DefaultResolver::new().identity().is_empty());

        // Same search paths → equal identity; different → distinct.
        let a = DefaultResolver::with_search_paths(["/show/assets", "/lib"]);
        let b = DefaultResolver::with_search_paths(["/show/assets", "/lib"]);
        let c = DefaultResolver::with_search_paths(["/other"]);
        assert_eq!(a.identity(), b.identity());
        assert_ne!(a.identity(), c.identity());

        // Equivalent spellings canonicalize to one identity: a relative path
        // anchors to the cwd, and `.` lexical noise is collapsed.
        let cwd = env::current_dir().unwrap();
        let rel = DefaultResolver::with_search_paths(["assets"]);
        let abs = DefaultResolver::with_search_paths([cwd.join("assets")]);
        assert_eq!(rel.identity(), abs.identity());

        let plain = DefaultResolver::with_search_paths([cwd.join("lib")]);
        let noisy = DefaultResolver::with_search_paths([cwd.join("lib").join(".")]);
        assert_eq!(plain.identity(), noisy.identity());

        // The encoding is injective: a single path embedding a separator must
        // not collide with two distinct paths. `["a\nb"]` and `["a", "b"]` key
        // different stacks, keeping the cross-stage guard sound.
        let embedded = DefaultResolver::with_search_paths([cwd.join("a\nb")]);
        let split = DefaultResolver::with_search_paths([cwd.join("a"), cwd.join("b")]);
        assert_ne!(embedded.identity(), split.identity());
    }

    /// The location of the file at the UTF-8 `path`.
    pub(crate) fn location(path: impl AsRef<Path>) -> ResolvedPath {
        ResolvedPath::new(path.as_ref().to_str().expect("a UTF-8 path"))
    }

    /// The `file` URI of `path`, made absolute without following links.
    pub(crate) fn uri_of(path: &Path) -> String {
        file_uri(&path::absolute(path).unwrap()).expect("the path has a URI")
    }

    /// A scheme resolver serving `mem://` locations that caches every one but
    /// `mem://node/volatile.usdz`.
    pub(crate) struct Uncached;

    impl Resolver for Uncached {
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
            None
        }

        fn open_asset(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn Asset>> {
            Err(io::ErrorKind::NotFound.into())
        }

        fn uri_schemes(&self) -> &[&str] {
            &["mem"]
        }

        fn cache_id(&self, location: &str) -> Option<u64> {
            (location != "mem://node/volatile.usdz").then_some(1)
        }

        fn open_asset_for_write(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
            Err(io::ErrorKind::Unsupported.into())
        }
    }

    /// A resolver whose identifiers carry a revision query that the
    /// locations they resolve to do not, and under which tile 1001 alone
    /// exists.
    pub(crate) struct Revised;

    impl Resolver for Revised {
        fn create_identifier(
            &self,
            asset_path: &str,
            _anchor: Option<&ResolvedPath>,
            _context: &ResolverContext,
        ) -> String {
            format!("{asset_path}?rev=7")
        }

        fn resolve(&self, asset_path: &str, _context: &ResolverContext) -> Option<ResolvedPath> {
            let path = asset_path.strip_suffix("?rev=7").unwrap_or(asset_path);
            path.contains("1001").then(|| ResolvedPath::new(path))
        }

        fn resolve_for_new_asset(&self, _asset_path: &str) -> Option<ResolvedPath> {
            None
        }

        fn open_asset(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn Asset>> {
            Err(io::ErrorKind::NotFound.into())
        }

        fn open_asset_for_write(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
            Err(io::ErrorKind::Unsupported.into())
        }
    }
}
