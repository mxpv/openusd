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
//! use openusd::ar::{DefaultResolver, Resolver};
//!
//! let resolver = DefaultResolver::new();
//! if let Some(resolved) = resolver.resolve("model.usda") {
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
use std::io::{self, Read, Seek, Write};
use std::iter;
use std::marker::PhantomData;
use std::ops::{Deref, Range, RangeInclusive};
use std::path::{self, Component, Path, PathBuf, Prefix};
use std::sync::{Arc, Mutex, PoisonError, RwLock};
use std::time::SystemTime;

use percent_encoding::{AsciiSet, NON_ALPHANUMERIC, percent_decode_str, utf8_percent_encode};

use crate::tf;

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

/// Readable asset handle returned by [`Resolver::open_asset`].
///
/// This trait abstracts over the underlying storage mechanism (filesystem,
/// in-memory buffer, archive entry, etc.) and provides random-access reading.
pub trait Asset: Read + Seek + Send {
    /// Returns the total size of the asset in bytes.
    fn size(&self) -> io::Result<u64>;

    /// Reads the entire asset into a byte buffer.
    fn read_all(&mut self) -> io::Result<Vec<u8>> {
        let mut buf = Vec::with_capacity(usize::try_from(self.size()?).unwrap_or(0));
        self.read_to_end(&mut buf)?;
        Ok(buf)
    }

    /// Returns a shared view of the complete asset without consuming it,
    /// or `None` if the asset must be read into a buffer (C++
    /// `ArAsset::GetBuffer`).
    ///
    /// The view starts at offset zero and matches the bytes exposed through
    /// [`Read`] and [`Seek`] for the asset's lifetime.
    fn shared_buffer(&self) -> Option<SharedBuffer> {
        None
    }

    /// The complete asset as a buffer, consuming the asset: the view
    /// [`shared_buffer`](Self::shared_buffer) returns when it returns one,
    /// otherwise what [`read_all`](Self::read_all) reads. An asset that owns
    /// its buffer hands it over.
    fn into_buffer(mut self: Box<Self>) -> io::Result<AssetBuffer> {
        match self.shared_buffer() {
            Some(view) => Ok(AssetBuffer::Shared(view)),
            None => self.read_all().map(AssetBuffer::Owned),
        }
    }
}

/// The bytes a layer decodes from: an asset's complete contents, as
/// [`Asset::into_buffer`] yields them, or bytes that never were an asset,
/// compiled into the program or handed over by a host. They live as long as
/// the layer because a decoder may keep reading them: the crate format
/// indexes into the buffer in place, while the text format copies out what
/// it keeps.
#[derive(Debug, Clone)]
pub enum AssetBuffer {
    /// Bytes the caller owns outright.
    Owned(Vec<u8>),
    /// A view of bytes somebody else holds: a buffer a host resolver keeps,
    /// bytes compiled into the program, or a mapped file.
    Shared(SharedBuffer),
}

impl AssetBuffer {
    /// This buffer as a view, sharing its bytes from then on: an `Owned`
    /// buffer becomes the source of a view over all of it, without copying,
    /// and a `Shared` one is returned as it is.
    pub fn into_shared(self) -> SharedBuffer {
        match self {
            AssetBuffer::Owned(bytes) => SharedBuffer::new(bytes),
            AssetBuffer::Shared(view) => view,
        }
    }
}

impl Deref for AssetBuffer {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            AssetBuffer::Owned(bytes) => bytes,
            AssetBuffer::Shared(view) => view,
        }
    }
}

impl AsRef<[u8]> for AssetBuffer {
    fn as_ref(&self) -> &[u8] {
        self
    }
}

/// Bytes compiled into the program are shared as they are.
impl From<&'static [u8]> for AssetBuffer {
    fn from(bytes: &'static [u8]) -> Self {
        AssetBuffer::Shared(SharedBuffer::new(bytes))
    }
}

impl From<Vec<u8>> for AssetBuffer {
    fn from(bytes: Vec<u8>) -> Self {
        AssetBuffer::Owned(bytes)
    }
}

impl From<Arc<[u8]>> for AssetBuffer {
    fn from(bytes: Arc<[u8]>) -> Self {
        AssetBuffer::Shared(SharedBuffer::new(bytes))
    }
}

impl From<SharedBuffer> for AssetBuffer {
    fn from(view: SharedBuffer) -> Self {
        AssetBuffer::Shared(view)
    }
}

/// A view of bytes a [`SharedSource`] holds: the range of the source it
/// covers, which it never outgrows. A clone shares the source, and
/// [`slice`](Self::slice) narrows the range without copying. A package entry
/// is therefore a view of its package, and a layer's bytes a view of its
/// asset.
///
/// A source's bytes have a fixed length and fixed contents for as long as
/// any view of it lives. The sources are a sealed set that each guarantee
/// that on their own, which keeps the range recorded here within the source
/// and a view from ever reading past it.
#[derive(Clone)]
pub struct SharedBuffer {
    source: Arc<dyn SharedSource>,
    range: Range<usize>,
}

impl SharedBuffer {
    /// A view of the whole of `source`.
    pub fn new(source: impl SharedSource + 'static) -> Self {
        let len = source.bytes().len();
        SharedBuffer {
            source: Arc::new(source),
            range: 0..len,
        }
    }

    /// The view of `range` within this view, sharing the source, or `None`
    /// when `range` reaches past it.
    pub fn slice(&self, range: Range<usize>) -> Option<SharedBuffer> {
        self.get(range.clone())?;
        Some(SharedBuffer {
            source: Arc::clone(&self.source),
            range: self.range.start + range.start..self.range.start + range.end,
        })
    }

    /// Tells the source how `range` of this view is about to be read. The
    /// part of `range` past the view is left out. Advice is a hint: a
    /// source that takes none ignores it, and it changes no bytes.
    pub fn advise(&self, range: Range<usize>, advice: Advice) {
        let end = range.end.min(self.len());
        if range.start < end {
            self.source
                .advise(self.range.start + range.start..self.range.start + end, advice);
        }
    }

    /// Whether the view is of a file mapping, as against bytes held in
    /// memory.
    pub fn is_mapping(&self) -> bool {
        self.source.is_mapping()
    }
}

/// How a range of shared bytes is about to be read, for a source that can
/// prepare for it (C++ `ArchMemAdvice`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Advice {
    /// No particular pattern, the platform's default.
    Normal,
    /// Reads at scattered offsets, which reading ahead does not serve.
    Random,
    /// The whole range, soon.
    WillNeed,
}

impl Deref for SharedBuffer {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.source.bytes()[self.range.clone()]
    }
}

impl AsRef<[u8]> for SharedBuffer {
    fn as_ref(&self) -> &[u8] {
        self
    }
}

impl fmt::Debug for SharedBuffer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SharedBuffer")
            .field("range", &self.range)
            .field("source_len", &self.source.bytes().len())
            .finish()
    }
}

/// The backing a [`SharedBuffer`] views: bytes whose length and contents
/// are fixed for as long as the source lives. The trait is sealed since every
/// view relies on that promise; the sources are `&'static [u8]`, `Vec<u8>`,
/// `Arc<[u8]>` and, with the `mmap` feature, a read-only file mapping, whose
/// promise is the one [`DefaultResolver::map_files`] has its caller make.
pub trait SharedSource: sealed::Sealed + Send + Sync {
    /// The whole of the source's bytes.
    fn bytes(&self) -> &[u8];

    /// Takes `advice` about how `range` of the bytes is about to be read.
    /// A source held in memory has nothing to prepare.
    fn advise(&self, _range: Range<usize>, _advice: Advice) {}

    /// Whether the source is a file mapping.
    fn is_mapping(&self) -> bool {
        false
    }
}

impl SharedSource for &'static [u8] {
    fn bytes(&self) -> &[u8] {
        self
    }
}

impl SharedSource for Vec<u8> {
    fn bytes(&self) -> &[u8] {
        self
    }
}

impl SharedSource for Arc<[u8]> {
    fn bytes(&self) -> &[u8] {
        self
    }
}

#[cfg(feature = "mmap")]
impl SharedSource for memmap2::Mmap {
    fn bytes(&self) -> &[u8] {
        self
    }

    /// Passes the advice to the platform where it takes any (`madvise` on
    /// Unix). C++ `ArchMemAdvise` likewise does nothing on Windows.
    ///
    /// TODO(perf): `PrefetchVirtualMemory` is the Windows call that would
    /// serve [`Advice::WillNeed`]; it needs a measurement on a cold file to
    /// say what it buys.
    #[cfg_attr(not(unix), allow(unused_variables))]
    fn advise(&self, range: Range<usize>, advice: Advice) {
        #[cfg(unix)]
        {
            let advice = match advice {
                Advice::Normal => memmap2::Advice::Normal,
                Advice::Random => memmap2::Advice::Random,
                Advice::WillNeed => memmap2::Advice::WillNeed,
            };
            // A hint the platform refuses costs nothing but the hint.
            let _ = self.advise_range(advice, range.start, range.len());
        }
    }

    fn is_mapping(&self) -> bool {
        true
    }
}

mod sealed {
    use std::sync::Arc;

    pub trait Sealed {}

    impl Sealed for &'static [u8] {}
    impl Sealed for Vec<u8> {}
    impl Sealed for Arc<[u8]> {}
    #[cfg(feature = "mmap")]
    impl Sealed for memmap2::Mmap {}
}

impl Asset for fs::File {
    fn size(&self) -> io::Result<u64> {
        self.metadata().map(|m| m.len())
    }
}

impl Asset for io::Cursor<Vec<u8>> {
    fn size(&self) -> io::Result<u64> {
        Ok(self.get_ref().len() as u64)
    }

    /// Hands the buffer over.
    fn into_buffer(self: Box<Self>) -> io::Result<AssetBuffer> {
        Ok(AssetBuffer::Owned(self.into_inner()))
    }
}

/// An asset over a buffer already in hand, as a package entry, a mapped file
/// or the bytes a host keeps in memory are served.
impl Asset for io::Cursor<AssetBuffer> {
    fn size(&self) -> io::Result<u64> {
        Ok(self.get_ref().len() as u64)
    }

    fn shared_buffer(&self) -> Option<SharedBuffer> {
        match self.get_ref() {
            AssetBuffer::Shared(view) => Some(view.clone()),
            AssetBuffer::Owned(_) => None,
        }
    }

    /// Hands the buffer over.
    fn into_buffer(self: Box<Self>) -> io::Result<AssetBuffer> {
        Ok(self.into_inner())
    }
}

/// An asset open for writing ([`Resolver::open_asset_for_write`], C++
/// `ArWritableAsset`). What is written replaces the asset's content only at
/// [`commit`](Self::commit): an asset dropped without it is left as it was.
pub trait AssetWrite: Write + Seek + Send {
    /// Makes what was written the asset's content, the one step that
    /// replaces it (C++ `ArWritableAsset::Close`). A failure leaves the
    /// asset as it was.
    fn commit(self: Box<Self>) -> io::Result<()>;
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
    /// Canonicalizes an asset path into a stable identifier.
    ///
    /// The `anchor` path, if provided, is used to resolve relative paths.
    /// Two asset paths that refer to the same asset must produce the same identifier.
    ///
    /// Both are plain paths, neither package-relative (C++
    /// `ArResolver::_CreateIdentifier`). A caller with a package-relative
    /// one goes through a [`Dispatcher`].
    fn create_identifier(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> String;

    /// Resolves an asset path to a physical location.
    ///
    /// Returns [`Some`] with the resolved path if the asset exists,
    /// or [`None`] if the asset cannot be found.
    fn resolve(&self, asset_path: &str) -> Option<ResolvedPath>;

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
    /// the resolved `location`, or `None` for a location nothing is cached
    /// for.
    ///
    /// A cache keyed by it never answers one resolver with what another
    /// opened, whatever the two have in common. A resolver that forwards
    /// to another may answer with that one's id.
    fn cache_id(&self, _location: &str) -> Option<u64> {
        None
    }
}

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

/// A reader of one kind of package, the assets inside a package file
/// (C++ `ArPackageResolver`). A [`Dispatcher`] hands it each level of a
/// package-relative path whose package has an extension it serves.
///
/// Each call is given the resolver that opens the package itself, which for
/// a package nested in another is an entry of the package around it.
pub trait PackageResolver: Any + Send + Sync {
    /// A token naming this reader, part of the [`identity`](Resolver::identity)
    /// of a dispatcher that holds it: two readers that read any package
    /// differently return different tokens.
    fn identity(&self) -> &str;

    /// The packaged path `packaged` names inside the package resolved at
    /// `package`, or `None` when the package holds no such asset (C++
    /// `ArPackageResolver::Resolve`).
    fn resolve(&self, resolver: &dyn Resolver, package: &ResolvedPath, packaged: &str) -> Option<String>;

    /// Opens the asset `packaged` names inside the package resolved at
    /// `package` (C++ `ArPackageResolver::OpenAsset`).
    fn open_asset(&self, resolver: &dyn Resolver, package: &ResolvedPath, packaged: &str)
    -> io::Result<Box<dyn Asset>>;

    /// What the package resolved at `package` holds, with its root layer, or
    /// `None` for a package that cannot be opened. The files are spelled as
    /// [`resolve`](Self::resolve) accepts them, byte for byte: the anchoring
    /// rules match an authored path against the listing without asking the
    /// reader, so a reader that resolves other spellings too lists them the
    /// way it would resolve them.
    fn files(&self, resolver: &dyn Resolver, package: &ResolvedPath) -> Option<PackageFiles>;

    /// Drops what the calling thread's cache scope keeps of the package at
    /// `package` and of the packages nested in it, so the scope's next read
    /// of them opens them as they are now. The default keeps nothing in a
    /// scope.
    fn forget(&self, _resolver: &dyn Resolver, _package: &str) {}
}

/// What a package holds: its files in the order they are stored, and its
/// root layer.
///
/// A package nested in another has files of its own, keyed by its packaged
/// path (`outer.usdz[inner.usdz]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageFiles {
    /// The file names, in the order they are stored.
    pub files: Vec<String>,
    /// The file that is the package's root layer (C++
    /// `SdfFileFormat::GetPackageRootLayerPath`), or `None` for a package
    /// with none.
    pub root: Option<String>,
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

    /// The resolver that serves `path`: the scheme resolver for its scheme,
    /// else the primary one.
    fn route(&self, path: &str) -> &dyn Resolver {
        self.schemed(path).unwrap_or(self.primary.as_ref())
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
    fn create_identifier(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> String {
        let spelled = anchor.map(ResolvedPath::as_str);
        let outer = spelled.and_then(outer_package).map(ResolvedPath::new);
        let resolver = match self.schemed(asset_path) {
            Some(resolver) => resolver,
            None if self.primary.is_uri(asset_path) => self.primary.as_ref(),
            None => spelled
                .and_then(|anchor| self.schemed(anchor))
                .unwrap_or(self.primary.as_ref()),
        };
        let anchor = outer.as_ref().or(anchor);
        match split_authored_package(asset_path) {
            Some((package, entry)) => nest_packaged_path(&resolver.create_identifier(&package, anchor), &entry),
            None => resolver.create_identifier(asset_path, anchor),
        }
    }

    /// Resolves the outermost package of a package-relative path through the
    /// resolver its scheme picks, then each packaged path inside it in turn,
    /// from the outside in (C++ `_ResolveHelper`). The path is unresolved
    /// when any level is missing: a missing entry is reported as a missing
    /// asset, not as a malformed layer.
    fn resolve(&self, asset_path: &str) -> Option<ResolvedPath> {
        let Some((package, packaged)) = split_authored_package(asset_path) else {
            return self.route(asset_path).resolve(asset_path);
        };
        let mut resolved = self.route(&package).resolve(&package)?;
        // The levels of a nested path share this call's scope when the caller
        // holds none: each package is opened once.
        let _scope = is_package_relative_path(&packaged).then(CacheScope::begin);
        for level in package_levels(packaged) {
            let found = self.package(resolved.as_str())?.resolve(self, &resolved, &level)?;
            resolved = ResolvedPath::new(nest_packaged_path(resolved.as_str(), &found));
        }
        Some(resolved)
    }

    /// A new asset inside a package is placed in the new location of its
    /// outer package.
    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
        let Some((package, packaged)) = split_authored_package(asset_path) else {
            return self.route(asset_path).resolve_for_new_asset(asset_path);
        };
        let package = self.route(&package).resolve_for_new_asset(&package)?;
        Some(ResolvedPath::new(nest_packaged_path(package.as_str(), &packaged)))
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
                .fold(outer, |package, level| nest_packaged_path(&package, level)),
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
            Some((package, packaged)) => Cow::Owned(nest_packaged_path(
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
            info.repo_path = nest_packaged_path(&info.repo_path, &packaged);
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

/// The outermost package of the package-relative `path`, or `None` for a
/// path that is not package-relative.
fn outer_package(path: &str) -> Option<String> {
    split_package_relative_path_outer(path).map(|(package, _)| package)
}

/// A cache scope (C++ `ArResolverScopedCache`): a span, on one thread,
/// over which work that asks for the same asset several times keeps what
/// it opened, such as a package's directory. The scope ends when the guard
/// drops.
///
/// A scope begun while another is open on the thread shares that scope's
/// cache: an operation holds one without asking whether its caller does.
/// A scope belongs to the thread that began it and the guard stays on that
/// thread; [`handle`](Self::handle) gives the cache for a scope on another
/// thread to share.
pub struct CacheScope {
    handle: CacheHandle,
    /// Keeps the guard on its thread.
    thread: PhantomData<*const ()>,
}

impl CacheScope {
    /// Begins a scope on the calling thread. It shares the cache of the
    /// innermost scope open on the thread, and starts an empty one when
    /// there is none.
    pub fn begin() -> Self {
        Self::begin_shared(&Self::current().unwrap_or_default())
    }

    /// Begins a scope on the calling thread that shares `handle`'s cache,
    /// the cache of a scope open on another thread.
    ///
    /// TODO(rayon): nothing shares a cache across threads yet. A parallel
    /// load would begin each worker's scope with the handle of the scope
    /// its caller holds.
    pub fn begin_shared(handle: &CacheHandle) -> Self {
        SCOPES.with_borrow_mut(|scopes| scopes.push(handle.clone()));
        CacheScope {
            handle: handle.clone(),
            thread: PhantomData,
        }
    }

    /// The scope's cache.
    pub fn handle(&self) -> CacheHandle {
        self.handle.clone()
    }

    /// The cache of the innermost scope open on the calling thread.
    pub fn current() -> Option<CacheHandle> {
        SCOPES.with_borrow(|scopes| scopes.last().cloned())
    }
}

impl Drop for CacheScope {
    fn drop(&mut self) {
        // The innermost scope sharing this cache is the one removed: scopes
        // on one cache are interchangeable, which keeps guards dropped out
        // of the order they were begun in exact. A guard outliving its
        // thread's storage has nothing left to remove.
        let _ = SCOPES.try_with(|scopes| {
            let mut scopes = scopes.borrow_mut();
            if let Some(at) = scopes.iter().rposition(|open| Arc::ptr_eq(&open.0, &self.handle.0)) {
                scopes.remove(at);
            }
        });
    }
}

thread_local! {
    /// The caches of the scopes open on this thread, innermost last.
    static SCOPES: RefCell<Vec<CacheHandle>> = const { RefCell::new(Vec::new()) };
}

/// A cache scope's cache, by reference: clones share the one cache, and
/// the cache is released when the last of them drops.
///
/// The cache holds one value of each type asked of it. Each kind of work
/// keeps its own, such as the package cache of [`crate::usdz`].
#[derive(Clone, Default)]
pub struct CacheHandle(Arc<Mutex<HashMap<TypeId, Arc<dyn Any + Send + Sync>>>>);

impl CacheHandle {
    /// The cache of type `T` this scope keeps, made empty when first asked
    /// for.
    ///
    /// TODO(rayon): every lookup on every thread sharing the handle takes
    /// this one lock before the cache's own. A lookup only reads once the
    /// cache exists; a read lock would let them run together.
    pub fn cache<T: Any + Default + Send + Sync>(&self) -> Arc<T> {
        let mut caches = tf::lock(&self.0);
        let cache = caches
            .entry(TypeId::of::<T>())
            .or_insert_with(|| Arc::new(T::default()));
        Arc::clone(cache)
            .downcast()
            .expect("a cache is kept under its own type")
    }
}

/// Default filesystem-based asset resolver.
///
/// Resolves asset paths by searching the filesystem using a configurable
/// list of search directories. Resolution proceeds in order:
///
/// 1. If the path is absolute and the file exists, return it directly.
/// 2. Search the resolver's configured search directories.
/// 3. Search relative to the current working directory.
///
/// # Correspondence
///
/// This corresponds to `ArDefaultResolver` in the C++ USD API:
/// <https://openusd.org/dev/api/class_ar_default_resolver.html>
///
/// A file asset is read into memory unless the resolver was told to map
/// files ([`map_files`](Self::map_files)), in which case it is served from a
/// read-only memory mapping and a layer holds no copy of its file.
///
/// The resolver serves the `file` URI scheme of
/// [RFC 8089](https://datatracker.ietf.org/doc/html/rfc8089), which the
/// specification recommends: `file:///scene/a.usda`, `file:/scene/a.usda`
/// and `file://localhost/scene/a.usda` name the file `/scene/a.usda`, and
/// `file:///C:/scene/a.usda` a file on drive `C:`. A URI is identified and
/// resolved as the file it names, so it opens the same layer as the
/// file's path. Beside another primary resolver, it serves `file` URIs
/// through its [`scheme_resolver`](Resolver::scheme_resolver).
pub struct DefaultResolver {
    search_paths: Vec<PathBuf>,
    /// This resolver's [`cache_id`](Resolver::cache_id).
    id: u64,
    /// Whether a file asset is served from a memory mapping.
    #[cfg(feature = "mmap")]
    map_files: bool,
}

impl DefaultResolver {
    /// Creates a new default resolver with no search paths.
    pub fn new() -> Self {
        Self {
            search_paths: Vec::new(),
            id: crate::next_id(),
            #[cfg(feature = "mmap")]
            map_files: false,
        }
    }

    /// Serves every file asset from a read-only memory mapping of it. A
    /// layer then holds no copy of its file, and only the pages a read
    /// touches are loaded. An empty file, or one the platform cannot map, is
    /// read into memory.
    ///
    /// # Safety
    ///
    /// A mapped file must not be modified, by this process or any other,
    /// while anything read from it is alive: a layer, a package index, or an
    /// [`AssetBuffer`] view. The caller guarantees that for every file this
    /// resolver serves. The library upholds its half by never writing into a
    /// file it holds a view of: [`Layer::save`](crate::sdf::Layer::save)
    /// writes beside the file and renames over it, which unlinks the mapped
    /// file and leaves its bytes as they are. On Windows the mapped file is
    /// opened with write sharing denied, which keeps other handles from
    /// opening it for writing meanwhile and refuses to open a file a handle
    /// already has open for writing, and with delete sharing allowed, which
    /// lets a rename over it go through. Neither establishes the guarantee.
    /// If it is broken, a read faults the process when the file has shrunk
    /// and is undefined behaviour otherwise.
    #[cfg(feature = "mmap")]
    // Declaring the opt-in `unsafe` is what puts the promise on the caller;
    // the method itself does nothing unsafe, which is why the crate's ban on
    // unsafe code is lifted for its declaration alone.
    #[allow(unsafe_code)]
    pub unsafe fn map_files(mut self) -> Self {
        self.map_files = true;
        self
    }

    /// Creates a new default resolver with the given search paths.
    ///
    /// Each path is canonicalized to a stable spelling — relative paths are
    /// anchored to the current working directory and lexical noise (`.`
    /// components, redundant and trailing separators) is collapsed — so that
    /// directories named equivalently resolve, and render via
    /// [`identity`](Self::identity), identically.
    pub fn with_search_paths(paths: impl IntoIterator<Item = impl Into<PathBuf>>) -> Self {
        let mut resolver = Self::new();
        resolver.search_paths = paths.into_iter().map(|p| normalize_search_path(p.into())).collect();
        resolver
    }
}

impl Default for DefaultResolver {
    fn default() -> Self {
        Self::new()
    }
}

impl Resolver for DefaultResolver {
    /// Anchors a relative `asset_path` against `anchor`'s directory, with the
    /// look-here-first rule of C++ `ArDefaultResolver::_CreateIdentifier`: a
    /// search path (relative, not spelled from `.` or `..`) whose anchored
    /// candidate does not exist keeps its bare normalized spelling, so
    /// resolving the identifier goes through the search directories and a
    /// `@usd/schema.usda@` sublayer is found beside any layer that names it.
    /// With no anchor, the current working directory is the anchor directory.
    ///
    /// A relative path is read with `\` as a separator on every host, the
    /// rule C++ `ArchNormPath` applies on Windows, so a layer authored there
    /// (`@tex\stone.png@`) names the same asset everywhere. That departs
    /// from C++ in three ways:
    ///
    /// - C++ on a POSIX host keeps `\` as a file-name byte. Here a relative
    ///   asset path cannot name a file whose name contains `\`, and
    ///   `tex\stone.png` names `tex/stone.png` when both exist.
    /// - `.\sub.usda` and `..\sub.usda` are file-relative. C++
    ///   `_IsFileRelative` recognizes the `/` spellings only, so on Windows
    ///   it searches for `.\sub.usda`.
    /// - A letter and a colon open a Windows drive on every host, so
    ///   `a:b.usda` is absolute. C++ on a POSIX host reads it as a relative
    ///   path to a file of that name. A longer prefix (`ab:c.usda`) is an
    ///   ordinary file name.
    ///
    /// A path absolute for another platform (`C:\tex\a.png` or `a:b.usda` on
    /// Unix) names no location on this host and is returned unchanged.
    ///
    /// The anchor is a plain path, as the trait has it: a layer inside a
    /// package is anchored through a [`Dispatcher`], which anchors at its
    /// package file.
    ///
    /// A `file` URI is identified as the rooted path it names would be.
    ///
    /// A file whose path would read as a package-relative one (`/tex/a[1]`)
    /// is spelled as its `file` URI (`file:///tex/a%5B1%5D`) in an
    /// identifier and in the location it resolves to.
    fn create_identifier(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> String {
        identify(asset_path, anchor.and_then(file_location).as_deref())
    }

    /// Tries the path against the resolver's search directories, then the
    /// current working directory. A file whose canonical path is not UTF-8
    /// has no location.
    fn resolve(&self, asset_path: &str) -> Option<ResolvedPath> {
        if asset_path.is_empty() {
            return None;
        }
        let rel_path = &*host_path(asset_path)?;

        // If the path is absolute, just check existence.
        if rel_path.is_absolute() {
            return rel_path.canonicalize().ok().and_then(file_location_of);
        }

        // The first of the search directories, then the current working
        // directory, that holds the file.
        let candidate = self
            .search_paths
            .iter()
            .map(|dir| dir.join(rel_path))
            .chain(iter::once_with(|| env::current_dir().ok().map(|cwd| cwd.join(rel_path))).flatten())
            .find(|candidate| candidate.exists())?;
        candidate.canonicalize().ok().and_then(file_location_of)
    }

    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
        if asset_path.is_empty() {
            return None;
        }

        let path = host_path(asset_path)?;

        let path = if path.is_absolute() {
            path.into_owned()
        } else {
            // Resolve relative to the current working directory.
            env::current_dir().ok()?.join(path)
        };
        if is_file_uri(asset_path) {
            return file_location_of(path);
        }
        utf8(path).map(ResolvedPath::new)
    }

    /// Whether `asset_path` is a search path, the one form whose identifier
    /// follows the filesystem: it stays bare until an asset appears beside
    /// the layer that authors it (C++
    /// `ArDefaultResolver::_IsContextDependentPath`).
    fn is_context_dependent_path(&self, asset_path: &str) -> bool {
        !is_file_uri(asset_path) && is_search_path(asset_path)
    }

    /// A relative `asset_path` in its normalized spelling (`\` read as a
    /// separator, `.` segments and repeated separators dropped). So
    /// `sub\layer.usda`, `./sub/layer.usda` and `sub/layer.usda` all name
    /// the in-memory layer `sub/layer.usda`. An absolute path is returned
    /// unchanged, and a `file` URI is the path it names.
    fn in_memory_identifier<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        if is_file_uri(asset_path) {
            let Some(path) = file_uri_path(asset_path).filter(|path| path.to_str().is_some()) else {
                return Cow::Borrowed(asset_path);
            };
            let absolute = path::absolute(&path).map(|path| lexically_normalize(&path));
            let kept = absolute.ok().and_then(|absolute| kept_uri(&absolute));
            return Cow::Owned(kept.unwrap_or_else(|| path.to_string_lossy().into_owned()));
        }
        normalize_if_relative(asset_path)
    }

    /// The extension of a `file` URI is read from the file name it names.
    fn extension<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        if is_file_uri(asset_path) {
            return file_uri_extension(asset_path);
        }
        Cow::Borrowed(file_extension(asset_path))
    }

    /// A [`FileResolver`] over a resolver of this one's search paths and
    /// file reads, under a [`cache_id`](Resolver::cache_id) of its own.
    fn scheme_resolver(&self) -> Option<Box<dyn Resolver>> {
        Some(Box::new(FileResolver(Self {
            search_paths: self.search_paths.clone(),
            id: crate::next_id(),
            #[cfg(feature = "mmap")]
            map_files: self.map_files,
        })))
    }

    /// The `file` scheme.
    fn uri_schemes(&self) -> &[&str] {
        &[FILE_SCHEME]
    }

    /// Renders the canonicalized search paths as the resolver's identity token,
    /// so two `DefaultResolver`s with different search roots key distinct stacks.
    ///
    /// Each path is rendered via [`Debug`](std::fmt::Debug), which escapes
    /// losslessly — including newlines and non-UTF-8 bytes that
    /// [`to_string_lossy`](std::path::Path::to_string_lossy) would flatten — and
    /// wraps each segment in quotes. The concatenation is therefore injective:
    /// distinct path lists never collapse to the same token.
    fn identity(&self) -> String {
        self.search_paths.iter().map(|p| format!("{p:?}")).collect()
    }

    fn cache_id(&self, _location: &str) -> Option<u64> {
        Some(self.id)
    }

    /// The file's modification time, as C++ `ArDefaultResolver` reads it
    /// through `ArFilesystemAsset::GetModificationTimestamp`.
    fn modification_timestamp(&self, _asset_path: &str, resolved_path: &ResolvedPath) -> Option<SystemTime> {
        let path = file_location(resolved_path)?;
        fs::metadata(path).and_then(|m| m.modified()).ok()
    }

    /// Opens the file as an asset: over a mapping of it when the resolver
    /// maps files, over the file itself otherwise. A package is opened the
    /// same way, so its entries are views of the mapping too.
    fn open_asset(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn Asset>> {
        let path = file_location(resolved_path).ok_or(io::ErrorKind::NotFound)?;
        #[cfg(feature = "mmap")]
        if self.map_files {
            return open_mapped(&path);
        }
        Ok(Box::new(fs::File::open(path)?))
    }

    /// Writes the file beside its own and renames it over the file at
    /// [commit](AssetWrite::commit), which keeps the file's permissions
    /// (C++ `ArFilesystemWritableAsset`, over `TfSafeOutputFile`). The file
    /// is therefore never half written, and a view a reader holds of it is
    /// never written into. Directories the file lies in are created, where
    /// a link it is reaches, and stay when the write fails, as C++
    /// `TfMakeDirs` leaves them. The location is a path, relative to the
    /// current working directory or absolute, or a `file` URI. One of
    /// another scheme, or one inside a package, is not a file this resolver
    /// writes.
    fn open_asset_for_write(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
        let location = resolved_path.as_str();
        let foreign = is_package_relative_path(location) || (!is_file_uri(location) && uri_scheme(location).is_some());
        // Absolute, so the file stays where it was opened if the current
        // directory changes before the commit.
        let path = file_location(resolved_path)
            .filter(|_| !foreign)
            .and_then(|path| path::absolute(path).ok())
            .ok_or_else(|| io::Error::new(io::ErrorKind::Unsupported, format!("{location} names no file to write")))?;
        let destination = tf::real_path(&path);
        if let Some(dir) = destination.parent().filter(|dir| !dir.as_os_str().is_empty()) {
            fs::create_dir_all(dir)?;
        }
        Ok(Box::new(tf::SafeOutputFile::create(&path)?))
    }
}

/// A file a [`DefaultResolver`] writes ([`Resolver::open_asset_for_write`]).
impl AssetWrite for tf::SafeOutputFile {
    fn commit(self: Box<Self>) -> io::Result<()> {
        self.persist()
    }
}

/// The resolver of `file` URIs over a [`DefaultResolver`]'s files, as a
/// scheme resolver beside a primary resolver of other paths
/// ([`Resolver::scheme_resolver`]). Its identifiers and the locations it
/// resolves keep the scheme, spelled as RFC 3986 normalizes them, so the
/// dispatcher hands each back to it: a `file` URI never reaches the primary
/// resolver, whatever that one makes of the path. A path authored in a layer
/// at a `file` URI is anchored in that layer's directory.
pub struct FileResolver(DefaultResolver);

impl FileResolver {
    /// The resolver of `file` URIs naming the files `files` reads.
    pub fn new(files: DefaultResolver) -> Self {
        Self(files)
    }
}

impl Resolver for FileResolver {
    /// A `file` URI in its normalized spelling, or a path authored in a
    /// layer at one as the URI of the file it names. A rooted path with no
    /// drive is on the drive of the layer at `anchor`, a `file` URI or an
    /// absolute path, else on the current one. A path relative to the layer
    /// is in the layer's directory. A search path is too where a file is
    /// there, else it is the file the
    /// [`DefaultResolver`] under this one finds through its search
    /// directories, as that resolver's look-here-first rule has it.
    fn create_identifier(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> String {
        let dir = anchor.and_then(|anchor| {
            let anchor = anchor.as_str();
            let anchor = host_path(anchor).filter(|anchor| anchor.is_absolute())?;
            anchor.parent().map(Path::to_path_buf)
        });
        let identifier = if is_file_uri(asset_path) {
            file_uri_path(asset_path).and_then(|path| uri_identifier(path, dir.as_deref()))
        } else {
            dir.zip(host_path(asset_path)).and_then(|(dir, path)| {
                let beside = dir.join(path);
                let found = (is_search_path(asset_path) && !beside.exists())
                    .then(|| self.0.resolve(asset_path))
                    .flatten();
                match found.as_ref().and_then(file_location) {
                    Some(found) => file_uri(&found),
                    None => uri_identifier(beside, None),
                }
            })
        };
        identifier.unwrap_or_else(|| asset_path.to_owned())
    }

    /// A search path, whose identifier follows what the filesystem holds
    /// beside the layer and in the search directories.
    fn is_context_dependent_path(&self, asset_path: &str) -> bool {
        self.0.is_context_dependent_path(asset_path)
    }

    fn resolve(&self, asset_path: &str) -> Option<ResolvedPath> {
        let path = file_uri_host_path(asset_path)?.canonicalize().ok()?;
        file_uri(&path).map(ResolvedPath::new)
    }

    /// The URI of the file in its parent directory as the filesystem finds
    /// that directory, so a `..` after a link climbs from the link's target.
    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
        file_uri(&real_path(file_uri_host_path(asset_path)?)).map(ResolvedPath::new)
    }

    /// A `file` URI in its normalized spelling.
    fn in_memory_identifier<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        file_uri_host_path(asset_path)
            .and_then(|path| file_uri(&lexically_normalize(&path)))
            .map_or(Cow::Borrowed(asset_path), Cow::Owned)
    }

    fn extension<'a>(&self, asset_path: &'a str) -> Cow<'a, str> {
        self.0.extension(asset_path)
    }

    fn uri_schemes(&self) -> &[&str] {
        &[FILE_SCHEME]
    }

    /// The identity of the [`DefaultResolver`] under it, marked as this
    /// resolver's: it serves `file` URIs alone, and keeps their scheme.
    fn identity(&self) -> String {
        format!("{FILE_SCHEME}:{}", self.0.identity())
    }

    fn cache_id(&self, location: &str) -> Option<u64> {
        self.0.cache_id(location)
    }

    /// The [`DefaultResolver`] under this one reads the file a `file` URI
    /// names.
    fn modification_timestamp(&self, asset_path: &str, resolved_path: &ResolvedPath) -> Option<SystemTime> {
        self.0.modification_timestamp(asset_path, resolved_path)
    }

    fn open_asset(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn Asset>> {
        self.0.open_asset(resolved_path)
    }

    fn open_asset_for_write(&self, resolved_path: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
        self.0.open_asset_for_write(resolved_path)
    }
}

/// The file at the location `resolved_path`: the path it spells, or the path
/// a `file` URI names.
fn file_location(resolved_path: &ResolvedPath) -> Option<Cow<'_, Path>> {
    let location = resolved_path.as_str();
    if is_file_uri(location) {
        return file_uri_host_path(location).map(Cow::Owned);
    }
    Some(Cow::Borrowed(Path::new(location)))
}

/// The `file` URI of the file at `path` where the path would read as a
/// package-relative one, the spelling a [`DefaultResolver`] gives that file.
fn kept_uri(path: &Path) -> Option<String> {
    is_package_relative_path(&path.to_string_lossy())
        .then(|| file_uri(path))
        .flatten()
}

/// The location a [`DefaultResolver`] gives the file at the absolute `path`
/// ([`file_identifier`]).
fn file_location_of(path: PathBuf) -> Option<ResolvedPath> {
    file_identifier(&path).map(ResolvedPath::new)
}

/// The identifier a [`DefaultResolver`] gives the file at `path`: the path,
/// or its [`kept_uri`]. `None` for a path that is not UTF-8, which no
/// identifier or location can spell.
fn file_identifier(path: &Path) -> Option<String> {
    let text = path.to_str()?;
    Some(kept_uri(path).unwrap_or_else(|| text.to_owned()))
}

/// The `file` URI identifying the file at `path`: its [`real_path`], in
/// `dir` where the path is relative or rooted on no drive (so on that
/// directory's drive), else on the current drive.
fn uri_identifier(path: PathBuf, dir: Option<&Path>) -> Option<String> {
    let path = match dir {
        Some(dir) => dir.join(path),
        None => path::absolute(path).ok()?,
    };
    file_uri(&real_path(path))
}

/// The absolute `path` as the filesystem finds it: the file's canonical
/// path, else its parent's joined with its name, else `path` with its `.`
/// segments dropped. A `..` stays until a directory the filesystem finds,
/// so it climbs from the target of a link before it.
fn real_path(path: PathBuf) -> PathBuf {
    if let Ok(found) = path.canonicalize() {
        return found;
    }
    match (path.parent().map(Path::canonicalize), path.file_name()) {
        (Some(Ok(dir)), Some(name)) => dir.join(name),
        _ => lexically_normalize(&path),
    }
}

/// Opens the file at `path` as an asset over a read-only mapping of it, or
/// over the file itself when it is empty (Windows cannot map zero bytes) or
/// the platform cannot map it.
#[cfg(feature = "mmap")]
// Mapping a file is `unsafe` in memmap2: a file changed underneath the map is
// undefined behaviour, which no code here can rule out. The crate denies
// `unsafe_code` everywhere else; the exemption stops at this call, whose
// promise the caller of `DefaultResolver::map_files` makes.
#[allow(unsafe_code)]
fn open_mapped(path: &Path) -> io::Result<Box<dyn Asset>> {
    #[cfg(windows)]
    let file = {
        use std::os::windows::fs::OpenOptionsExt;
        // `FILE_SHARE_READ | FILE_SHARE_DELETE` from the Windows SDK: readers
        // and a rename may share the file, a writer may not, for as long as
        // the handle or a mapping made from it lives.
        fs::OpenOptions::new().read(true).share_mode(0x1 | 0x4).open(path)?
    };
    #[cfg(not(windows))]
    let file = fs::File::open(path)?;
    let Some(len) = usize::try_from(file.metadata()?.len()).ok().filter(|&len| len > 0) else {
        return Ok(Box::new(file));
    };
    // SAFETY: the mapping is read-only, and `DefaultResolver::map_files`, the
    // only way here, is `unsafe` so that its caller promises the file is not
    // modified while anything read from it is alive.
    match unsafe { memmap2::MmapOptions::new().len(len).map(&file) } {
        Ok(map) => Ok(Box::new(io::Cursor::new(AssetBuffer::Shared(SharedBuffer::new(map))))),
        Err(_) => Ok(Box::new(file)),
    }
}

/// Lexically normalizes `path`: drops `.` components (including a leading one)
/// and collapses redundant separators, with no filesystem access. `..` is
/// preserved, since collapsing it lexically could change meaning across
/// symlinks. C++ `TfNormPath` collapses it.
fn lexically_normalize(path: &Path) -> PathBuf {
    path.components().filter(|c| !matches!(c, Component::CurDir)).collect()
}

/// The characters that separate the segments of an authored asset path, on
/// every host.
const SEPARATORS: [char; 2] = ['/', '\\'];

/// Whether the authored `asset_path` is relative, as C++ `TfIsRelativePath`
/// reads it on Windows: it opens with neither a separator nor a drive, one
/// ASCII letter and a colon (`C:`). The answer is the same on every host, so
/// on Unix a file named `a:b.usda` is not reached by a relative path, while
/// `ab:c.usda` is.
pub(crate) fn is_relative_path(asset_path: &str) -> bool {
    let drive = matches!(asset_path.as_bytes(), [letter, b':', ..] if letter.is_ascii_alphabetic());
    !asset_path.starts_with(SEPARATORS) && !drive
}

/// Whether the authored `asset_path` is file-relative: it opens with a `.`
/// or `..` segment, so it is spelled from the directory of the layer that
/// authors it and is looked up there and nowhere else. The segment may end in
/// either separator: `.\sub.usda` is file-relative here, where C++
/// `_IsFileRelative` recognizes `./` and `../` alone.
pub(crate) fn is_file_relative_path(asset_path: &str) -> bool {
    matches!(asset_path.split(SEPARATORS).next(), Some("." | ".."))
}

/// Whether the authored `asset_path` is a search path (C++ `_IsSearchPath`):
/// relative, and not [file-relative](is_file_relative_path).
fn is_search_path(asset_path: &str) -> bool {
    is_relative_path(asset_path) && !is_file_relative_path(asset_path)
}

/// The relative `asset_path` with `/` between its segments, its `.` segments
/// dropped and its repeated or trailing separators collapsed: `tex\a.png`,
/// `./tex/a.png` and `tex//a.png` all become `tex/a.png`, as C++ `_NormPath`
/// collapses them. `..` segments stay, for the reason [`lexically_normalize`]
/// keeps them. A path already in this spelling is borrowed.
fn normalize_asset_path(asset_path: &str) -> Cow<'_, str> {
    let dropped = |segment: &str| segment.is_empty() || segment == ".";
    if !asset_path.contains('\\') && !asset_path.split('/').any(dropped) {
        return Cow::Borrowed(asset_path);
    }
    let kept: Vec<&str> = asset_path
        .split(SEPARATORS)
        .filter(|segment| !dropped(segment))
        .collect();
    Cow::Owned(kept.join("/"))
}

/// The authored `asset_path` in the spelling [`DefaultResolver`] gives it
/// before any anchoring: a relative path normalized, an absolute one as
/// written.
fn normalize_if_relative(asset_path: &str) -> Cow<'_, str> {
    if is_relative_path(asset_path) {
        normalize_asset_path(asset_path)
    } else {
        Cow::Borrowed(asset_path)
    }
}

/// The authored `asset_path` as a path on this host, or `None` for one that
/// is absolute for another platform and names no location here: `C:\tex\a.png`
/// and `\\server\share\a.png` on Unix, which the host's [`Path`] would read as
/// a single file name. A relative path comes back normalized
/// ([`normalize_asset_path`]), one the host roots keeps its spelling, and a
/// `file` URI is the path it names ([`file_uri_path`]).
fn host_path(asset_path: &str) -> Option<Cow<'_, Path>> {
    if is_file_uri(asset_path) {
        return file_uri_host_path(asset_path).map(Cow::Owned);
    }
    if is_relative_path(asset_path) {
        return Some(match normalize_asset_path(asset_path) {
            Cow::Borrowed(path) => Cow::Borrowed(Path::new(path)),
            Cow::Owned(path) => Cow::Owned(PathBuf::from(path)),
        });
    }
    let path = Path::new(asset_path);
    matches!(
        path.components().next(),
        Some(Component::Prefix(_) | Component::RootDir)
    )
    .then_some(Cow::Borrowed(path))
}

/// The URI scheme of files
/// ([RFC 8089](https://datatracker.ietf.org/doc/html/rfc8089)).
const FILE_SCHEME: &str = "file";

/// Whether `asset_path` is a `file` URI.
fn is_file_uri(asset_path: &str) -> bool {
    uri_scheme(asset_path).is_some_and(|scheme| scheme.eq_ignore_ascii_case(FILE_SCHEME))
}

/// The characters a path segment of a `file` URI spells as they are: the
/// unreserved ones, the sub-delimiters, `:` and `@` (RFC 3986 `pchar`).
const SEGMENT: &AsciiSet = &NON_ALPHANUMERIC
    .remove(b'-')
    .remove(b'.')
    .remove(b'_')
    .remove(b'~')
    .remove(b'!')
    .remove(b'$')
    .remove(b'&')
    .remove(b'\'')
    .remove(b'(')
    .remove(b')')
    .remove(b'*')
    .remove(b'+')
    .remove(b',')
    .remove(b';')
    .remove(b'=')
    .remove(b':')
    .remove(b'@');

/// Appends `segment` to `uri`, each character escaped where [`SEGMENT`] does
/// not spell it, but for a UDIM pattern (`<UDIM>`), which stays one.
fn push_segment(uri: &mut String, segment: &str) {
    for (index, part) in segment.split(UDIM_PATTERN).enumerate() {
        if index > 0 {
            uri.push_str(UDIM_PATTERN);
        }
        uri.extend(utf8_percent_encode(part, SEGMENT));
    }
}

/// The path on this host the `file` URI `uri` names, or `None` for one that
/// names no location here or is no `file` URI. The authority is empty or
/// `localhost` for a local file, and any other host names a UNC share on
/// Windows
/// (`file://server/share/a.usda` is `\\server\share\a.usda`). A drive letter
/// may follow the root or stand in its place (`file:///C:/a.usda`,
/// `file:C:/a.usda`), and names no location off Windows. A query or fragment
/// is dropped. The authority and each segment are decoded on their own
/// ([`decode_segment`]), so an escaped separator never splits a segment.
fn file_uri_path(uri: &str) -> Option<PathBuf> {
    if !is_file_uri(uri) {
        return None;
    }
    let rest = without_query(&uri[FILE_SCHEME.len() + 1..]);
    let (host, path) = match rest.strip_prefix("//") {
        Some(authority) if is_drive(authority) => ("", authority),
        Some(authority) => authority.split_at(authority.find('/').unwrap_or(authority.len())),
        None => ("", rest),
    };
    let host = decode_segment(host)?;
    let path = decode_path(path)?;
    if !host.is_empty() && !host.eq_ignore_ascii_case("localhost") {
        if !cfg!(windows) || path.is_empty() {
            return None;
        }
        return rooted(PathBuf::from(format!(r"\\{host}{}", path.replace('/', "\\"))));
    }
    let unrooted = path.strip_prefix('/').unwrap_or(&path);
    if is_drive(unrooted) {
        let tail = Some(&unrooted[2..]).filter(|tail| !tail.is_empty()).unwrap_or("/");
        return cfg!(windows)
            .then(|| PathBuf::from(format!("{}:{tail}", &unrooted[..1])))
            .and_then(rooted);
    }
    path.starts_with('/').then(|| PathBuf::from(path)).and_then(rooted)
}

/// `path` where it opens with the root, a drive, or a share with a server
/// and a name. A path opening with a device or verbatim prefix, as
/// `\\.\` and `\\?\` do on Windows, names no file a `file` URI can name.
fn rooted(path: PathBuf) -> Option<PathBuf> {
    let rooted = match path.components().next() {
        Some(Component::RootDir) => true,
        Some(Component::Prefix(prefix)) => match prefix.kind() {
            Prefix::Disk(_) => true,
            Prefix::UNC(server, name) => !server.is_empty() && !name.is_empty(),
            _ => false,
        },
        _ => false,
    };
    rooted.then_some(path)
}

/// Whether the path of a `file` URI opens with a drive letter, `C:` or the
/// legacy `C|`, followed by its root or nothing (RFC 8089 Appendix E.2).
/// The non-standard `file://C:/a.usda` puts it where the authority would be.
fn is_drive(path: &str) -> bool {
    matches!(path.as_bytes(), [letter, b':' | b'|', rest @ ..]
        if letter.is_ascii_alphabetic() && rest.first().is_none_or(|&byte| byte == b'/'))
}

/// The absolute path the `file` URI `uri` names ([`file_uri_path`]). A path
/// with a root but no drive is on the current drive on Windows.
fn file_uri_host_path(uri: &str) -> Option<PathBuf> {
    let path = file_uri_path(uri)?;
    if path.is_absolute() {
        return Some(path);
    }
    path::absolute(path).ok()
}

/// The `file` URI of the absolute `path`, each segment escaped where
/// [`SEGMENT`] does not spell it ([`push_segment`]) and `.` segments
/// dropped, or `None` for a path that is relative, names a device, or is not
/// UTF-8. A `..` segment stays, as the filesystem reads it.
pub(crate) fn file_uri(path: &Path) -> Option<String> {
    let mut uri = String::from("file://");
    let mut segments: Vec<&str> = Vec::new();
    let mut rooted = false;
    for component in path.components() {
        match component {
            Component::Prefix(prefix) => match prefix.kind() {
                Prefix::Disk(letter) | Prefix::VerbatimDisk(letter) => {
                    uri.push('/');
                    uri.push(char::from(letter).to_ascii_uppercase());
                    uri.push(':');
                }
                Prefix::UNC(server, share) | Prefix::VerbatimUNC(server, share) => {
                    push_segment(&mut uri, server.to_str()?);
                    uri.push('/');
                    push_segment(&mut uri, share.to_str()?);
                }
                _ => return None,
            },
            Component::RootDir => rooted = true,
            Component::Normal(name) => segments.push(name.to_str()?),
            Component::CurDir => {}
            Component::ParentDir => segments.push(".."),
        }
    }
    if !rooted {
        return None;
    }
    if segments.is_empty() {
        uri.push('/');
    }
    for segment in segments {
        uri.push('/');
        push_segment(&mut uri, segment);
    }
    Some(uri)
}

/// The file name `name`, cut from the plain location `location`, as the file
/// is named: its percent escapes decoded where the location is a `file` URI.
pub(crate) fn file_name_of<'a>(location: &str, name: &'a str) -> Cow<'a, str> {
    if !is_file_uri(location) || is_package_relative_path(location) {
        return Cow::Borrowed(name);
    }
    decode_path(name).map_or(Cow::Borrowed(name), Cow::Owned)
}

/// The `/`-separated `path` of a `file` URI with each segment decoded on its
/// own ([`decode_segment`]), or `None` where one names no file name.
fn decode_path(path: &str) -> Option<String> {
    let segments: Vec<Cow<'_, str>> = path.split('/').map(decode_segment).collect::<Option<_>>()?;
    Some(segments.join("/"))
}

/// The extension of the file the `file` URI `uri` names, read from its
/// decoded name, so `look%2Eusda` and `look.us%64a` are both `usda`.
fn file_uri_extension(uri: &str) -> Cow<'_, str> {
    let path = without_query(uri);
    let name = &path[path.rfind('/').map_or(0, |slash| slash + 1)..];
    if !name.contains('%') {
        return Cow::Borrowed(file_extension(name));
    }
    decode_segment(name).map_or(Cow::Borrowed(""), |name| Cow::Owned(file_extension(&name).to_owned()))
}

/// `uri` up to its query or fragment.
fn without_query(uri: &str) -> &str {
    uri.find(['?', '#']).map_or(uri, |end| &uri[..end])
}

/// The segment of a `file` URI with its percent escapes decoded, or `None`
/// for a malformed escape, bytes that are not UTF-8, or a segment that
/// decodes to a separator or a NUL and so names no single file name.
fn decode_segment(segment: &str) -> Option<Cow<'_, str>> {
    let escapes_whole = segment.split('%').skip(1).all(|after| {
        after
            .as_bytes()
            .get(..2)
            .is_some_and(|hex| hex.iter().all(u8::is_ascii_hexdigit))
    });
    if !escapes_whole {
        return None;
    }
    let decoded = percent_decode_str(segment).decode_utf8().ok()?;
    let separator = |c: char| c == '/' || c == '\0' || (cfg!(windows) && c == '\\');
    (!decoded.contains(separator)).then_some(decoded)
}

/// The identifier of `asset_path` authored in the file at `anchor`
/// ([`Resolver::create_identifier`]).
fn identify(asset_path: &str, anchor: Option<&Path>) -> String {
    if asset_path.is_empty() {
        return String::new();
    }
    if is_file_uri(asset_path) {
        // A URI naming no file, or one whose path is not UTF-8, has no
        // other spelling.
        let path = file_uri_path(asset_path);
        return match path.as_deref().and_then(Path::to_str) {
            Some(path) => {
                let identifier = identify(path, anchor);
                kept_uri(Path::new(&identifier)).unwrap_or(identifier)
            }
            None => asset_path.to_string(),
        };
    }

    let Some(path) = host_path(asset_path) else {
        return asset_path.to_string();
    };

    // Absolute paths are their own identifier.
    if path.is_absolute() {
        return canonical_identifier(path.into_owned()).unwrap_or_else(|| asset_path.to_string());
    }

    // Anchor relative paths.
    if let Some(dir) = anchor.and_then(Path::parent) {
        return anchor_in(dir, &path, asset_path);
    }

    // Without an anchor, the current working directory is the anchor
    // directory. C++ `ArDefaultResolver::_Resolve` looks there first for
    // a relative path.
    if let Ok(cwd) = env::current_dir() {
        return anchor_in(&cwd, &path, asset_path);
    }

    asset_path.to_string()
}

/// The identifier of the relative `path` (the host spelling of `asset_path`)
/// anchored in `dir`, under the look-here-first rule: a search path keeps its
/// bare spelling unless the asset exists in `dir`. Resolving the bare
/// spelling goes through the search directories.
fn anchor_in(dir: &Path, path: &Path, asset_path: &str) -> String {
    let anchored = dir.join(path);
    if is_search_path(asset_path) {
        return match anchored.canonicalize() {
            // A file beside the layer whose path is not UTF-8 keeps the
            // spelling that names it there, which has no location.
            Ok(found) => file_identifier(&found)
                .or_else(|| utf8(lexically_normalize(&anchored)))
                .unwrap_or_else(|| asset_path.to_owned()),
            Err(_) => path.to_string_lossy().into_owned(),
        };
    }
    canonical_identifier(anchored).unwrap_or_else(|| asset_path.to_owned())
}

/// Renders `path` as a stable layer identifier: its filesystem-canonical
/// spelling (collapsing equivalent spellings and following symlinks) as a
/// [`file_identifier`] where it resolves to a UTF-8 path, else the
/// [`lexically_normalize`]d path, or `None` where that is not UTF-8.
///
/// `.` components are dropped either way, matching C++
/// [`ArResolver::CreateIdentifier`], which normalizes via `TfNormPath` without
/// touching the filesystem. So a target authored `./foo.usda` produces the same
/// identifier as `foo.usda` even when it is an in-memory layer that cannot be
/// canonicalized, and the registry's exact-identifier lookup still finds it.
///
/// [`ArResolver::CreateIdentifier`]: https://openusd.org/release/api/class_ar_resolver.html
fn canonical_identifier(path: PathBuf) -> Option<String> {
    path.canonicalize()
        .ok()
        .and_then(|found| file_identifier(&found))
        .or_else(|| utf8(lexically_normalize(&path)))
}

/// `path` as text, or `None` where it is not UTF-8 and so has no spelling
/// an identifier or location could hold.
fn utf8(path: PathBuf) -> Option<String> {
    path.into_os_string().into_string().ok()
}

/// Canonicalizes a search-path spelling for [`DefaultResolver`].
///
/// Relative paths are anchored to the current working directory, then lexical
/// noise is collapsed (see [`lexically_normalize`]). The result resolves
/// candidates identically to the input while giving equivalent directories one
/// canonical rendering.
fn normalize_search_path(path: PathBuf) -> PathBuf {
    let path = if path.is_relative() {
        env::current_dir().unwrap_or_default().join(path)
    } else {
        path
    };
    lexically_normalize(&path)
}

/// The tile numbers a UDIM path stands for.
const UDIM_TILES: RangeInclusive<u16> = 1001..=1100;

/// What a UDIM path carries in place of a tile number.
const UDIM_PATTERN: &str = "<UDIM>";

/// The digits of a tile number.
const UDIM_TILE_DIGITS: usize = 4;

/// A texture path naming a set of UDIM tiles, `<prefix><UDIM><suffix>`,
/// which stands for the tiles `1001` to `1100` (C++ `UsdShadeUdimUtils`). A
/// tile's own path has its number where the pattern is: `tex.<UDIM>.exr`
/// stands for `tex.1001.exr`, `tex.1002.exr` and so on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UdimPath {
    prefix: String,
    suffix: String,
}

/// A tile of a [`UdimPath`] a resolver found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UdimTile {
    /// The tile's number, `1001` to `1100`.
    pub number: u16,
    /// Where the tile resolved.
    pub path: ResolvedPath,
}

impl UdimPath {
    /// Split `path` at its `<UDIM>` pattern, `None` where it carries none
    /// (C++ `IsUdimIdentifier`). A path that is only the pattern names
    /// nothing and is `None` too.
    pub fn parse(path: &str) -> Option<Self> {
        let (prefix, suffix) = path.split_once(UDIM_PATTERN)?;
        if prefix.is_empty() && suffix.is_empty() {
            return None;
        }
        Some(Self {
            prefix: prefix.to_owned(),
            suffix: suffix.to_owned(),
        })
    }

    /// The path of tile `number`: the pattern replaced by it (C++
    /// `ReplaceUdimPattern`).
    pub fn tile(&self, number: u16) -> String {
        format!("{}{number}{}", self.prefix, self.suffix)
    }

    /// The path up to the pattern.
    pub fn prefix(&self) -> &str {
        &self.prefix
    }

    /// Every tile `resolver` finds, in tile order, each probed as the path of
    /// its number, passed through `anchored` where one is given: the way the
    /// authoring layer anchors the relative asset paths it authors (C++
    /// `ResolveUdimTilePaths`, which anchors through
    /// `SdfComputeAssetPathRelativeToLayer`). `anchored` anchors through
    /// `resolver`, as [`Layer::absolute_path`](crate::sdf::Layer::absolute_path)
    /// does for a layer read through that resolver. The probes share one
    /// cache scope. A packaged set opens its package once.
    ///
    /// TODO(perf): a hundred probes, each a resolution and, anchored, an
    /// identifier. A `Resolver` method listing the names under a prefix,
    /// defaulted to this loop and answered by `DefaultResolver` with one
    /// directory read, would find the tiles in one call.
    pub fn resolve_tiles(&self, resolver: &dyn Resolver, anchored: Option<&dyn Fn(&str) -> String>) -> Vec<UdimTile> {
        let _scope = CacheScope::begin();
        self.tiles(resolver, anchored).collect()
    }

    /// The path in resolved form: the first tile's resolved path with the
    /// pattern put back where its number is, inside the packaged part where
    /// a plain path resolved into a package (C++ `ResolveUdimPath`). Each
    /// tile is probed as [`resolve_tiles`](Self::resolve_tiles) probes it,
    /// through `anchored` where one is given. The resolved path is matched
    /// against the path as its identifier spells it, else as authored. `None`
    /// where no tile resolves, or where the first tile's resolved path ends
    /// with neither suffix.
    pub fn resolve(&self, resolver: &dyn Resolver, anchored: Option<&dyn Fn(&str) -> String>) -> Option<String> {
        let _scope = CacheScope::begin();
        let first = self.tiles(resolver, anchored).next()?;
        self.identified_pattern(&self.identified(resolver, anchored), first.path.as_str())
    }

    /// The path as its identifier spells it, through `anchored` where one is
    /// given, with the pattern in place: the spelling an identified or
    /// resolved tile path ends with, where a resolver normalizes it (a
    /// `file` URI's escapes). The path itself where the identifier has no
    /// pattern.
    pub(crate) fn identified(&self, resolver: &dyn Resolver, anchored: Option<&dyn Fn(&str) -> String>) -> Self {
        let pattern = format!("{}{UDIM_PATTERN}{}", self.prefix, self.suffix);
        let identifier = match anchored {
            Some(anchored) => anchored(&pattern),
            None => resolver.create_identifier(&pattern, None),
        };
        Self::parse(&identifier).unwrap_or_else(|| self.clone())
    }

    /// [`with_pattern`](Self::with_pattern) through the path as `identified`
    /// spells it ([`identified`](Self::identified)), else as authored: a
    /// resolver may spell an identified or resolved tile path either way (a
    /// `file` URI with its escapes normalized, a location with no query the
    /// identifier carries).
    pub(crate) fn identified_pattern(&self, identified: &Self, tile_path: &str) -> Option<String> {
        identified
            .with_pattern(tile_path)
            .or_else(|| self.with_pattern(tile_path))
    }

    /// `tile_path`, the path of one tile, with the pattern put back where
    /// its number is, inside however many packages the path leads into;
    /// `None` where the path does not end with the suffix preceded by a tile
    /// number. The suffix matches across separators, and the path keeps its
    /// own.
    pub fn with_pattern(&self, tile_path: &str) -> Option<String> {
        self.pattern_of(tile_path).or_else(|| {
            let (package, inner) = split_package_relative_path_outer(tile_path)?;
            Some(nest_packaged_path(&package, &self.with_pattern(&inner)?))
        })
    }

    /// [`with_pattern`](Self::with_pattern) for a path leading into no
    /// package.
    fn pattern_of(&self, tile_path: &str) -> Option<String> {
        let (numbered, suffix) = tile_path.split_at_checked(tile_path.len().checked_sub(self.suffix.len())?)?;
        let same_but_separators = suffix.chars().zip(self.suffix.chars()).all(|(found, expected)| {
            found == expected || (SEPARATORS.contains(&found) && SEPARATORS.contains(&expected))
        });
        if suffix.chars().count() != self.suffix.chars().count() || !same_but_separators {
            return None;
        }
        let (prefix, number) = numbered.split_at_checked(numbered.len().checked_sub(UDIM_TILE_DIGITS)?)?;
        number
            .bytes()
            .all(|byte| byte.is_ascii_digit())
            .then(|| format!("{prefix}{UDIM_PATTERN}{suffix}"))
    }

    /// The tiles `resolver` finds, probed in tile order as the iterator is
    /// driven, each as [`resolve_tiles`](Self::resolve_tiles) finds it, under
    /// the caller's cache scope.
    pub fn tiles<'a>(
        &'a self,
        resolver: &'a dyn Resolver,
        anchored: Option<&'a dyn Fn(&str) -> String>,
    ) -> impl Iterator<Item = UdimTile> + 'a {
        UDIM_TILES.filter_map(move |number| {
            let tile = self.tile(number);
            let asset_path = match anchored {
                Some(anchored) => anchored(&tile),
                None => tile,
            };
            let path = resolver.resolve(&asset_path)?;
            Some(UdimTile { number, path })
        })
    }
}

// ---------------------------------------------------------------------------
// Package-relative path utilities
// ---------------------------------------------------------------------------

/// Returns `true` if the path contains a package-relative component (bracket syntax).
///
/// Package-relative paths reference assets inside package files (e.g., USDZ archives)
/// using bracket notation: `Model.usdz[Geom.usd]`. The path ends with a `]`
/// that a `[` matches (C++ `ArIsPackageRelativePath`).
pub fn is_package_relative_path(path: &str) -> bool {
    outermost_brackets(path).is_some()
}

/// Whether `path` reads back as itself as the packaged path of a package:
/// it is not package-relative, and a package path around it splits back
/// into that package and `path`. `a[1]`, `a[.png` and `a].png` are not.
pub(crate) fn is_entry_path(path: &str) -> bool {
    const PACKAGE: &str = "p.usdz";
    !is_package_relative_path(path)
        && split_package_relative_path_outer(&join_package_relative_path(PACKAGE, path))
            .is_some_and(|(package, packaged)| package == PACKAGE && packaged == path)
}

/// The byte offsets of the `[` and `]` around the outermost packaged path of
/// `path`: its final `]` and the `[` matching it.
fn outermost_brackets(path: &str) -> Option<(usize, usize)> {
    let close = path.strip_suffix(']')?.len();
    Some((matching_open(path, close)?, close))
}

/// The byte offsets of the `[` and `]` around the innermost packaged path of
/// the package-relative `path`: the first `]` of the run that ends it and
/// the `[` matching it.
fn innermost_brackets(path: &str) -> Option<(usize, usize)> {
    outermost_brackets(path)?;
    let close = path.trim_end_matches(']').len();
    Some((matching_open(path, close)?, close))
}

/// The byte offset of the `[` matching the `]` at `close`, counting the
/// brackets between them back from it (C++ `_FindMatchingOpeningDelimiter`).
/// A bracket in the package path before the match (`shot[1]/a.usdz[b.usda]`)
/// is part of that path.
fn matching_open(path: &str, close: usize) -> Option<usize> {
    let mut open_needed = 1usize;
    path.as_bytes()[..close].iter().rposition(|&byte| {
        match byte {
            b']' => open_needed += 1,
            b'[' => open_needed -= 1,
            _ => {}
        }
        open_needed == 0
    })
}

/// Splits a package-relative path at the outermost bracket.
///
/// Returns the outer package path and the inner packaged path.
///
/// # Examples
///
/// ```
/// use openusd::ar::split_package_relative_path_outer;
///
/// let result = split_package_relative_path_outer("Model.usdz[Geom.usd]");
/// assert_eq!(result, Some(("Model.usdz".to_string(), "Geom.usd".to_string())));
///
/// let nested = split_package_relative_path_outer("Outer.usdz[Inner.usdz[Geom.usd]]");
/// assert_eq!(nested, Some(("Outer.usdz".to_string(), "Inner.usdz[Geom.usd]".to_string())));
/// ```
pub fn split_package_relative_path_outer(path: &str) -> Option<(String, String)> {
    let (open, close) = outermost_brackets(path)?;
    Some((path[..open].to_string(), path[open + 1..close].to_string()))
}

/// Splits a package-relative path at the innermost bracket.
///
/// Returns the outer package path (potentially still package-relative) and the
/// innermost asset path.
///
/// # Examples
///
/// ```
/// use openusd::ar::split_package_relative_path_inner;
///
/// let result = split_package_relative_path_inner("Model.usdz[Geom.usd]");
/// assert_eq!(result, Some(("Model.usdz".to_string(), "Geom.usd".to_string())));
///
/// let nested = split_package_relative_path_inner("Outer.usdz[Inner.usdz[Geom.usd]]");
/// assert_eq!(nested, Some(("Outer.usdz[Inner.usdz]".to_string(), "Geom.usd".to_string())));
/// ```
pub fn split_package_relative_path_inner(path: &str) -> Option<(String, String)> {
    let (open, close) = innermost_brackets(path)?;
    // Outer is everything before the '[' plus everything after the ']'.
    let outer = format!("{}{}", &path[..open], &path[close + 1..]);
    Some((outer, path[open + 1..close].to_string()))
}

/// The packages `path` lies in, outermost first: `outer.usdz[inner.usdz[a]]`
/// lies in `outer.usdz` and `outer.usdz[inner.usdz]`. Empty for a path that
/// is not package-relative.
pub(crate) fn enclosing_packages(path: &str) -> Vec<String> {
    let outer = |path: &str| split_package_relative_path_inner(path).map(|(package, _)| package);
    let mut packages: Vec<_> = iter::successors(outer(path), |package| outer(package)).collect();
    packages.reverse();
    packages
}

/// Joins a package path and an inner path into a package-relative path.
///
/// # Examples
///
/// ```
/// use openusd::ar::join_package_relative_path;
///
/// assert_eq!(
///     join_package_relative_path("Model.usdz", "Geom.usd"),
///     "Model.usdz[Geom.usd]"
/// );
/// ```
pub fn join_package_relative_path(package_path: &str, packaged_path: &str) -> String {
    format!("{}[{}]", package_path, packaged_path)
}

/// The byte range of the innermost packaged path of `path`, or of the whole
/// of `path` when it is not package-relative: the part a file extension or
/// name is read from.
pub(crate) fn innermost_span(path: &str) -> Range<usize> {
    innermost_brackets(path).map_or(0..path.len(), |(open, close)| open + 1..close)
}

/// The file extension of `path` without its leading dot, read inside the
/// innermost package bracket (C++ `ArResolver::GetExtension`), or `""` when
/// there is none.
pub(crate) fn extension(path: &str) -> &str {
    file_extension(&path[innermost_span(path)])
}

/// The file extension of the plain `path` without its leading dot, or `""`
/// when there is none.
fn file_extension(path: &str) -> &str {
    Path::new(path).extension().and_then(OsStr::to_str).unwrap_or_default()
}

/// Splits `path` before its file name, read inside the innermost package
/// bracket: `pkg.usdz[dir/a.usda]` gives `("pkg.usdz[dir/", "a.usda")`, and a
/// plain path splits after its last separator.
pub(crate) fn split_file_name(path: &str) -> (&str, &str) {
    let span = innermost_span(path);
    let inner = &path[span.clone()];
    let name = inner.rfind(SEPARATORS).map_or(0, |i| i + 1);
    (&path[..span.start + name], &inner[name..])
}

/// Joins a package-internal directory with a relative reference authored inside
/// it, producing the entry name a packaged layer is stored under.
///
/// Package entry names are always `/`-separated and carry no filesystem
/// semantics, so unlike [`lexically_normalize`] this collapses `..` as well as
/// `.` and always emits forward slashes — the spelling
/// [`zip::ZipArchive::by_name`] matches against. `dir` is the directory of the
/// anchoring inner layer (empty for a layer at the package root); `rel` is the
/// relative path it references. A `..` that climbs above the package root is
/// kept, as C++ `TfNormPath` keeps it, and the path names no entry.
pub(crate) fn join_packaged_path(dir: &str, rel: &str) -> String {
    let mut components: Vec<&str> = dir.split('/').filter(|c| !c.is_empty()).collect();
    for part in rel.split(SEPARATORS) {
        match part {
            "" | "." => {}
            ".." if components.last().is_some_and(|last| *last != "..") => {
                components.pop();
            }
            other => components.push(other),
        }
    }
    components.join("/")
}

/// [`join_packaged_path`] for a reference that must stay inside the package:
/// `None` when a `..` in `rel` climbs above the package root.
pub(crate) fn join_within_package(dir: &str, rel: &str) -> Option<String> {
    let joined = join_packaged_path(dir, rel);
    (joined != ".." && !joined.starts_with("../")).then_some(joined)
}

/// Splits the authored package-relative `asset_path` at its outermost
/// bracket into the package path as written and the packaged path as the
/// entry name it reaches, or `None` for a path that is not package-relative.
pub(crate) fn split_authored_package(asset_path: &str) -> Option<(String, String)> {
    let (package, inner) = split_package_relative_path_outer(asset_path)?;
    Some((package, normalize_packaged_path(&inner)))
}

/// The authored packaged path `packaged` as the entry name it reaches from a
/// package's root, each level of a nested one (`inner.usdz[tex\a.png]`)
/// normalized on its own. A level that climbs above its package's root keeps
/// its leading `..` (`..\a.png` gives `../a.png`) and names no entry.
fn normalize_packaged_path(packaged: &str) -> String {
    let entry = |level: &str| join_packaged_path("", level);
    match split_authored_package(packaged) {
        Some((package, inner)) => join_package_relative_path(&entry(&package), &inner),
        None => entry(packaged),
    }
}

/// Attaches `leaf` as a packaged layer inside the deepest package of `base`.
///
/// For a plain `base` this is [`join_package_relative_path`]. When `base` is
/// itself package-relative — its outer package holds a nested package — the
/// `leaf` is nested into the innermost bracket so the result stays well-formed
/// (`pkg[inner[leaf]]`) rather than gaining a stray second bracket pair
/// (`pkg[inner][leaf]`), which no split or resolve step can interpret.
pub(crate) fn nest_packaged_path(base: &str, leaf: &str) -> String {
    match split_package_relative_path_outer(base) {
        Some((package, inner)) => join_package_relative_path(&package, &nest_packaged_path(&inner, leaf)),
        None => join_package_relative_path(base, leaf),
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use std::thread;

    use super::*;
    use crate::sdf::layer_registry::tests::dispatcher;
    use crate::usdz;
    #[cfg(all(unix, not(target_os = "macos")))]
    use std::ffi::OsStr;
    #[cfg(all(unix, not(target_os = "macos")))]
    use std::os::unix::ffi::OsStrExt;
    #[cfg(unix)]
    use std::os::unix::fs::symlink;
    use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};

    /// A resolver under which every asset path resolves to itself and opens
    /// to what `open` gives, standing in for the storage underneath a
    /// resolved asset.
    pub(crate) struct TestResolver<F>(pub(crate) F);

    impl<F: Fn() -> io::Result<Box<dyn Asset>> + Send + Sync> Resolver for TestResolver<F> {
        fn create_identifier(&self, asset_path: &str, _anchor: Option<&ResolvedPath>) -> String {
            asset_path.to_string()
        }

        fn resolve(&self, asset_path: &str) -> Option<ResolvedPath> {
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

    // -----------------------------------------------------------------------
    // ResolvedPath
    // -----------------------------------------------------------------------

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

    // -----------------------------------------------------------------------
    // Package-relative paths
    // -----------------------------------------------------------------------

    #[test]
    fn is_package_relative() {
        assert!(is_package_relative_path("Model.usdz[Geom.usd]"));
        assert!(is_package_relative_path("A.usdz[B.usdz[C.usd]]"));
        assert!(!is_package_relative_path("Model.usdz"));
        assert!(!is_package_relative_path("Model.usdz["));
        assert!(!is_package_relative_path("plain/path.usd"));
    }

    #[test]
    fn split_outer_simple() {
        let result = split_package_relative_path_outer("Model.usdz[Geom.usd]");
        assert_eq!(result, Some(("Model.usdz".to_string(), "Geom.usd".to_string())));
    }

    #[test]
    fn split_outer_nested() {
        let result = split_package_relative_path_outer("Outer.usdz[Inner.usdz[Geom.usd]]");
        assert_eq!(
            result,
            Some(("Outer.usdz".to_string(), "Inner.usdz[Geom.usd]".to_string()))
        );
    }

    #[test]
    fn split_inner_simple() {
        let result = split_package_relative_path_inner("Model.usdz[Geom.usd]");
        assert_eq!(result, Some(("Model.usdz".to_string(), "Geom.usd".to_string())));
    }

    #[test]
    fn split_inner_nested() {
        let result = split_package_relative_path_inner("Outer.usdz[Inner.usdz[Geom.usd]]");
        assert_eq!(
            result,
            Some(("Outer.usdz[Inner.usdz]".to_string(), "Geom.usd".to_string()))
        );
    }

    /// A package-relative path splits at the `[` matching its `]`: a bracket
    /// in the package path before it is part of that path, and one in an
    /// entry name stays in the entry.
    #[test]
    fn split_matched_brackets() {
        assert_eq!(
            split_package_relative_path_outer("/shot[1]/m.usdz[root.usda]"),
            Some(("/shot[1]/m.usdz".to_string(), "root.usda".to_string()))
        );
        assert_eq!(
            split_package_relative_path_inner("/shot[1]/a.usdz[tile[0].png]"),
            Some(("/shot[1]/a.usdz".to_string(), "tile[0].png".to_string()))
        );
        let path = "a.usdz[tile[0].png]";
        assert_eq!(&path[innermost_span(path)], "tile[0].png");
        assert!(!is_package_relative_path("x[y]]"), "the final `]` has no `[`");
        assert!(is_entry_path("tex[0].png") && is_entry_path("a.png"));
        for name in ["a[1]", "a[.png", "a].png", "a]b[.png"] {
            assert!(!is_entry_path(name), "{name}");
        }
        let unmatched = "x[y.usdz]]";
        assert_eq!(
            &unmatched[innermost_span(unmatched)],
            unmatched,
            "no entry is read from it"
        );
    }

    #[test]
    fn split_invalid() {
        assert_eq!(split_package_relative_path_outer("no_brackets"), None);
        assert_eq!(split_package_relative_path_inner("no_brackets"), None);
        assert_eq!(split_package_relative_path_outer("open[only"), None);
        assert_eq!(split_package_relative_path_inner("open[only"), None);
    }

    #[test]
    fn join_package_path() {
        assert_eq!(
            join_package_relative_path("Model.usdz", "Geom.usd"),
            "Model.usdz[Geom.usd]"
        );
    }

    // -----------------------------------------------------------------------
    // DefaultResolver
    // -----------------------------------------------------------------------

    #[test]
    fn resolver_empty_path() {
        let resolver = DefaultResolver::new();
        assert_eq!(resolver.resolve(""), None);
        assert_eq!(resolver.create_identifier("", None), "");
    }

    #[test]
    fn resolver_extension() {
        let resolver = DefaultResolver::new();
        assert_eq!(resolver.extension("model.usda"), "usda");
        assert_eq!(resolver.extension("archive.usdz"), "usdz");
        assert_eq!(resolver.extension("no_extension"), "");
        assert_eq!(resolver.extension("path/to/file.usdc"), "usdc");
        assert_eq!(dispatcher().extension("pkg.usdz[inner.usdz[a.usda]]"), "usda");
    }

    #[test]
    fn resolver_resolve_existing_file() {
        // Use Cargo.toml as a known existing file.
        let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        let resolver = DefaultResolver::with_search_paths([&manifest]);

        let resolved = resolver.resolve("Cargo.toml");
        assert!(resolved.is_some());
        let resolved = resolved.unwrap();
        assert!(!resolved.is_empty());
        assert!(Path::new(resolved.as_str()).exists());
    }

    #[test]
    fn resolver_resolve_nonexistent() {
        let resolver = DefaultResolver::new();
        assert_eq!(resolver.resolve("nonexistent_file_12345.usda"), None);
    }

    #[test]
    fn resolver_resolve_absolute_path() {
        let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        let abs_path = Path::new(&manifest).join("Cargo.toml");

        let resolver = DefaultResolver::new();
        let resolved = resolver.resolve(abs_path.to_str().unwrap());
        assert!(resolved.is_some());
    }

    #[test]
    fn resolver_create_identifier_absolute() {
        let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        let abs_path = Path::new(&manifest).join("Cargo.toml");
        let abs_str = abs_path.to_str().unwrap();

        let resolver = DefaultResolver::new();
        let id = resolver.create_identifier(abs_str, None);
        assert!(!id.is_empty());
    }

    /// With no anchor, the working directory is the anchor directory. A
    /// search path absent from it keeps its bare spelling and resolves
    /// through the search directories. A file-relative path anchors in it.
    #[test]
    fn resolver_create_identifier_unanchored() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(
            dir.path().join("only_in_search.usda"),
            "#usda 1.0
",
        )
        .unwrap();
        let resolver = DefaultResolver::with_search_paths([dir.path()]);
        let id = resolver.create_identifier("only_in_search.usda", None);
        assert_eq!(id, "only_in_search.usda");
        assert!(resolver.resolve(&id).is_some());

        let cwd = env::current_dir().unwrap();
        assert_eq!(
            resolver.create_identifier("./missing.usda", None),
            canonical_identifier(cwd.join("missing.usda")).unwrap()
        );
    }

    #[test]
    fn resolver_create_identifier_anchored() {
        let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        let anchor = location(PathBuf::from(&manifest).join("src/lib.rs"));

        let resolver = DefaultResolver::new();
        let id = resolver.create_identifier("ar.rs", Some(&anchor));
        // The identifier should resolve relative to the anchor's directory.
        assert!(id.contains("ar.rs"));
    }

    /// A `.`-relative asset path that cannot be canonicalized (the target does
    /// not exist on disk, as for an in-memory layer) still has its `.` components
    /// dropped lexically, matching C++ `ArResolver::CreateIdentifier`'s
    /// `TfNormPath`. So `./sub.usda` and `sub.usda` yield the same identifier and
    /// the registry's exact-identifier lookup resolves an in-memory sublayer.
    #[test]
    fn resolver_create_identifier_dot_relative() {
        let resolver = DefaultResolver::new();
        let anchor = location(PathBuf::from("root.usda"));
        assert_eq!(
            resolver.create_identifier("./sub.usda", Some(&anchor)),
            resolver.create_identifier("sub.usda", Some(&anchor)),
            "a leading `./` normalizes away when the target cannot be canonicalized"
        );
    }

    /// A search path keeps its bare spelling when nothing sits beside the
    /// anchor, so the identifier resolves through the search directories; the
    /// same path anchors normally once a file appears beside the anchor
    /// (look-here-first), and a `./` path anchors even when missing.
    #[test]
    fn search_path_identifier_falls_back() {
        let dir = tempfile::tempdir().unwrap();
        let scene = dir.path().join("scene");
        let library = dir.path().join("library");
        fs::create_dir_all(scene.join("lib")).unwrap();
        fs::create_dir_all(library.join("lib")).unwrap();
        fs::write(scene.join("root.usda"), "#usda 1.0\n").unwrap();
        fs::write(library.join("lib").join("sub.usda"), "#usda 1.0\n").unwrap();

        let resolver = DefaultResolver::with_search_paths([&library]);
        let anchor = location(scene.join("root.usda"));

        let id = resolver.create_identifier("lib/sub.usda", Some(&anchor));
        assert_eq!(id, "lib/sub.usda", "a search path keeps its `/`-spelled bare form");
        assert_eq!(
            resolver.create_identifier("lib/./sub.usda", Some(&anchor)),
            "lib/sub.usda",
            "interior `.` segments normalize away"
        );
        let resolved = resolver.resolve(&id).expect("found through the search directory");
        assert_eq!(
            Path::new(resolved.as_str()).canonicalize().unwrap(),
            library.join("lib/sub.usda").canonicalize().unwrap()
        );

        // A `./` path is file-relative: it anchors even though nothing is there.
        let dot = resolver.create_identifier("./lib/sub.usda", Some(&anchor));
        assert!(Path::new(&dot).is_absolute(), "file-relative path anchored: {dot}");
        assert!(resolver.resolve(&dot).is_none());

        // Look-here-first: a file beside the anchor wins over the search path.
        fs::write(scene.join("lib").join("sub.usda"), "#usda 1.0\n").unwrap();
        let beside = resolver.create_identifier("lib/sub.usda", Some(&anchor));
        assert_eq!(
            Path::new(&beside).canonicalize().unwrap(),
            scene.join("lib/sub.usda").canonicalize().unwrap()
        );
    }

    #[test]
    fn search_path_predicate() {
        assert!(is_search_path("lib/sub.usda"));
        assert!(is_search_path("sub.usda"));
        assert!(is_search_path(r"tex\a.png"));
        assert!(!is_search_path("./sub.usda"));
        assert!(!is_search_path("../sub.usda"));
        assert!(!is_search_path("/abs/sub.usda"));
        // File-relative in either separator.
        assert!(!is_search_path(r".\sub.usda"));
        assert!(!is_search_path(r"..\sub.usda"));
        // Absolute on every host.
        for absolute in [
            r"C:\a.usda",
            "C:/a.usda",
            r"\\server\a.usda",
            r"\\?\C:\a.usda",
            "a:b.usda",
        ] {
            assert!(!is_relative_path(absolute), "{absolute}");
        }
        // Only a single letter before the colon is a drive.
        assert!(is_search_path("ab:c.usda"));
        assert!(is_search_path("1:c.usda"));
    }

    /// A relative asset path is normalized to `/` separators with its `.`
    /// segments and repeated separators dropped, on every host.
    #[test]
    fn asset_path_normalized() {
        assert_eq!(&*normalize_asset_path("./sub.usda"), "sub.usda");
        assert_eq!(&*normalize_asset_path("././sub.usda"), "sub.usda");
        assert_eq!(&*normalize_asset_path("dir/./sub.usda"), "dir/sub.usda");
        assert_eq!(&*normalize_asset_path(r"tex\stone.png"), "tex/stone.png");
        assert_eq!(&*normalize_asset_path(r".\sub.usda"), "sub.usda");
        assert_eq!(&*normalize_asset_path(r"dir\.\sub.usda"), "dir/sub.usda");
        assert_eq!(&*normalize_asset_path("a//b"), "a/b");
        assert_eq!(&*normalize_asset_path(r"..\a"), "../a");
        for unchanged in ["sub.usda", "../a", "a/../b.usda"] {
            assert!(
                matches!(normalize_asset_path(unchanged), Cow::Borrowed(path) if path == unchanged),
                "{unchanged} is borrowed as written"
            );
        }
    }

    /// The in-memory identifier of a relative path is its normalized
    /// spelling, an absolute path its own, and a packaged path is normalized
    /// level by level.
    #[test]
    fn in_memory_identifier_normalized() {
        let resolver = DefaultResolver::new();
        assert_eq!(resolver.in_memory_identifier(r".\sub\layer.usda"), "sub/layer.usda");
        assert_eq!(resolver.in_memory_identifier("/abs/./a.usda"), "/abs/./a.usda");
        assert_eq!(resolver.in_memory_identifier(r"C:\dir\a.usda"), r"C:\dir\a.usda");
        assert_eq!(
            resolver.in_memory_identifier(r"pkg\m.usdz[in.usdz[tex\a.png]]"),
            "pkg/m.usdz[in.usdz[tex/a.png]]"
        );
        assert_eq!(
            resolver.in_memory_identifier(r"C:\dir\m.usdz[tex/a.png]"),
            r"C:\dir\m.usdz[tex/a.png]"
        );
    }

    /// A `\`-spelled relative path names the asset its `/` spelling names:
    /// beside the anchor when it is there, bare when it is not, and anchored
    /// regardless when it opens with `.`.
    #[test]
    fn backslash_identifier() {
        let dir = tempfile::tempdir().unwrap();
        let anchor = location(dir.path().join("root.usda"));
        let resolver = DefaultResolver::new();

        assert_eq!(
            resolver.create_identifier(r"tex\stone.png", Some(&anchor)),
            "tex/stone.png",
            "a missing search path keeps its bare normalized spelling"
        );
        let colon = resolver.create_identifier("./ab:c.usda", Some(&anchor));
        assert!(Path::new(&colon).is_absolute(), "a longer prefix is no drive: {colon}");
        let dot = resolver.create_identifier(r".\tex\stone.png", Some(&anchor));
        assert!(Path::new(&dot).is_absolute(), "file-relative path anchored: {dot}");
        assert_eq!(dot, resolver.create_identifier("./tex/stone.png", Some(&anchor)));

        fs::create_dir(dir.path().join("tex")).unwrap();
        fs::write(dir.path().join("tex").join("stone.png"), b"png").unwrap();
        let expected = resolver.create_identifier("tex/stone.png", Some(&anchor));
        assert!(Path::new(&expected).is_absolute());
        assert_eq!(resolver.create_identifier(r"tex\stone.png", Some(&anchor)), expected);
        assert_eq!(resolver.create_identifier(r".\tex\stone.png", Some(&anchor)), expected);
    }

    #[test]
    fn backslash_search_dir() {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("tex")).unwrap();
        fs::write(dir.path().join("tex").join("stone.png"), b"png").unwrap();

        let resolver = DefaultResolver::with_search_paths([dir.path()]);
        let resolved = resolver
            .resolve(r"tex\stone.png")
            .expect("found in the search directory");
        assert_eq!(
            Path::new(resolved.as_str()).canonicalize().unwrap(),
            dir.path().join("tex/stone.png").canonicalize().unwrap()
        );
    }

    /// A file whose canonical path is not UTF-8 has no location: a search
    /// that finds it first resolves to nothing, as does an identifier, which
    /// keeps the authored path. macOS refuses such a file name.
    #[cfg(all(unix, not(target_os = "macos")))]
    #[test]
    fn non_utf8_unresolved() {
        let first = tempfile::tempdir().unwrap();
        let second = tempfile::tempdir().unwrap();
        let odd = first.path().join(OsStr::from_bytes(b"odd\xff.usda"));
        fs::write(&odd, b"odd").unwrap();
        symlink(&odd, first.path().join("model.usda")).unwrap();
        fs::write(second.path().join("model.usda"), b"plain").unwrap();
        let resolver = DefaultResolver::with_search_paths([first.path(), second.path()]);
        assert_eq!(resolver.resolve("model.usda"), None, "the first directory holds it");

        let alias = first.path().join("model.usda");
        let identifier = resolver.create_identifier(alias.to_str().unwrap(), None);
        assert_eq!(identifier, alias.to_str().unwrap());
        assert!(resolver.resolve(&identifier).is_none());
    }

    #[test]
    fn backslash_new_asset() {
        let resolver = DefaultResolver::new();
        let forward = resolver.resolve_for_new_asset("sub/new.usda").unwrap();
        assert!(Path::new(forward.as_str()).is_absolute());
        assert_eq!(resolver.resolve_for_new_asset(r"sub\new.usda").unwrap(), forward);
        assert_eq!(resolver.resolve_for_new_asset(r".\sub\new.usda").unwrap(), forward);
        assert_eq!(
            resolver.resolve_for_new_asset(r"sub\new.usdz[tex\a.png]").unwrap(),
            resolver.resolve_for_new_asset("sub/new.usdz[tex/a.png]").unwrap()
        );
    }

    /// A path absolute for another platform is its own identifier and
    /// resolves to nothing, even beside a file whose name is that path.
    #[cfg(unix)]
    #[test]
    fn foreign_absolute_unresolved() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join(r"C:\x\a.png"), b"png").unwrap();
        fs::write(dir.path().join("root.usda"), "#usda 1.0\n").unwrap();
        let anchor = location(dir.path().join("root.usda"));
        let resolver = DefaultResolver::with_search_paths([dir.path()]);

        for foreign in [r"C:\x\a.png", "C:/x/a.png", r"\\server\x\a.png"] {
            assert_eq!(resolver.create_identifier(foreign, Some(&anchor)), foreign);
            assert_eq!(resolver.create_identifier(foreign, None), foreign);
            assert!(resolver.resolve(foreign).is_none(), "{foreign}");
            assert!(resolver.resolve_for_new_asset(foreign).is_none(), "{foreign}");
        }
    }

    /// With a file literally named `tex\stone.png` beside `tex/stone.png`,
    /// the authored `tex\stone.png` names the latter.
    #[cfg(unix)]
    #[test]
    fn backslash_file_name_shadowed() {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("tex")).unwrap();
        fs::write(dir.path().join("tex").join("stone.png"), b"nested").unwrap();
        fs::write(dir.path().join(r"tex\stone.png"), b"literal").unwrap();
        let anchor = location(dir.path().join("root.usda"));
        let resolver = DefaultResolver::new();

        let id = resolver.create_identifier(r"tex\stone.png", Some(&anchor));
        let resolved = resolver.resolve(&id).expect("resolves");
        assert_eq!(fs::read(resolved.as_str()).unwrap(), b"nested");
    }

    /// Each part of a package-relative path is normalized by its own rule:
    /// the package as a path beside the anchor, the packaged path as an
    /// entry name, at every level of nesting.
    #[test]
    fn backslash_package_relative() {
        let dir = tempfile::tempdir().unwrap();
        let packages = dir.path().join("packages");
        fs::create_dir(&packages).unwrap();
        let mut writer = usdz::ArchiveWriter::create(packages.join("model.usdz")).unwrap();
        writer.add_layer("root.usda", b"#usda 1.0\n").unwrap();
        writer.add_layer("tex/stone.png", b"png").unwrap();
        writer.finish().unwrap();

        let anchor = location(dir.path().join("root.usda"));
        let resolver = dispatcher();
        let package = resolver.create_identifier("packages/model.usdz", Some(&anchor));
        assert!(Path::new(&package).is_absolute());

        let id = resolver.create_identifier(r"packages\model.usdz[tex\stone.png]", Some(&anchor));
        assert_eq!(id, format!("{package}[tex/stone.png]"));
        let resolved = resolver.resolve(&id).expect("the entry is in the archive");
        assert_eq!(resolver.open_asset(&resolved).unwrap().read_all().unwrap(), b"png");
        assert!(
            resolver.resolve(&format!(r"{package}[tex\stone.png]")).is_some(),
            "the packaged path is normalized when resolving too"
        );

        assert_eq!(
            resolver.create_identifier(r"outer.usdz[inner.usdz[tex\stone.png]]", Some(&anchor)),
            "outer.usdz[inner.usdz[tex/stone.png]]",
            "a missing package keeps its bare spelling around the normalized entry"
        );
        assert!(
            resolver.resolve(&format!("{package}[../root.usda]")).is_none(),
            "a packaged path leading out of the package names no entry"
        );
        assert_eq!(
            resolver.create_identifier(r".\outer.usdz[inner.usdz[tex\stone.png]]", Some(&anchor)),
            format!(
                "{}[inner.usdz[tex/stone.png]]",
                resolver.create_identifier("./outer.usdz", Some(&anchor))
            )
        );
    }

    #[test]
    fn dispatch_nests_package_entry() {
        let resolver = dispatcher();
        let anchor = location(PathBuf::from("/scene/root.usda"));
        // A package-relative target anchors its outer package path to the
        // anchor's directory (not returned verbatim), then reattaches the inner
        // packaged path — the same identifier as anchoring the bare package.
        assert_eq!(
            resolver.create_identifier("model.usdz[geom.usd]", Some(&anchor)),
            join_package_relative_path(&resolver.create_identifier("model.usdz", Some(&anchor)), "geom.usd"),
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
        let climbed = nest_packaged_path(&package, &join_packaged_path("", "../a.usda"));
        assert_eq!(climbed, format!("{package}[../a.usda]"));
        assert!(resolver.resolve(&climbed).is_none(), "{climbed} names no entry");
    }

    /// A primary resolver that places every new asset inside a package
    /// already, and caches nothing.
    struct Packaged;

    impl Resolver for Packaged {
        fn create_identifier(&self, asset_path: &str, _anchor: Option<&ResolvedPath>) -> String {
            asset_path.to_owned()
        }

        fn resolve(&self, _asset_path: &str) -> Option<ResolvedPath> {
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

    /// A scheme resolver serving `mem://` locations that caches every one but
    /// `mem://node/volatile.usdz`.
    struct Uncached;

    impl Resolver for Uncached {
        fn create_identifier(&self, asset_path: &str, _anchor: Option<&ResolvedPath>) -> String {
            asset_path.to_owned()
        }

        fn resolve(&self, _asset_path: &str) -> Option<ResolvedPath> {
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
            resolver.create_identifier("./tex.png", Some(&packaged)),
            resolver.create_identifier("./tex.png", Some(&package)),
        );
    }

    #[test]
    fn nest_packaged_well_formed() {
        // A leaf nests into the innermost package rather than appending a stray
        // second bracket pair.
        assert_eq!(nest_packaged_path("pkg.usdz", "geom.usd"), "pkg.usdz[geom.usd]");
        assert_eq!(
            nest_packaged_path("pkg.usdz[model.usdz]", "geom.usd"),
            "pkg.usdz[model.usdz[geom.usd]]",
        );
        assert_eq!(
            nest_packaged_path("a.usdz[b.usdz[c.usdz]]", "d.usd"),
            "a.usdz[b.usdz[c.usdz[d.usd]]]",
        );
    }

    #[test]
    fn resolver_open_asset() {
        let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        let resolver = DefaultResolver::with_search_paths([&manifest]);

        let resolved = resolver.resolve("Cargo.toml").unwrap();
        let mut asset = resolver.open_asset(&resolved).unwrap();

        let size = asset.size().unwrap();
        assert!(size > 0);

        let data = asset.read_all().unwrap();
        assert_eq!(data.len() as u64, size);
        assert!(String::from_utf8_lossy(&data).contains("[package]"));
    }

    #[test]
    fn resolver_modification_timestamp() {
        let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        let resolver = DefaultResolver::with_search_paths([&manifest]);

        let resolved = resolver.resolve("Cargo.toml").unwrap();
        let ts = resolver.modification_timestamp("Cargo.toml", &resolved);
        assert!(ts.is_some());
    }

    #[test]
    fn resolve_for_new_asset_relative() {
        let resolver = DefaultResolver::new();
        let resolved = resolver.resolve_for_new_asset("new_file.usda");
        assert!(resolved.is_some());
        let resolved = resolved.unwrap();
        assert!(Path::new(resolved.as_str()).is_absolute());
    }

    // -----------------------------------------------------------------------
    // Asset impls
    // -----------------------------------------------------------------------

    #[test]
    fn cursor_asset_read() {
        let data = b"hello world".to_vec();
        let mut asset = io::Cursor::new(data.clone());

        assert_eq!(asset.size().unwrap(), 11);

        let result = asset.read_all().unwrap();
        assert_eq!(result, data);
    }

    /// Consuming a cursor asset hands its buffer over: an owned cursor moves
    /// it out and a shared one shares it. Reading the asset first leaves it
    /// intact.
    #[test]
    fn cursor_into_buffer() {
        let data = b"hello world".to_vec();
        let pointer = data.as_ptr();
        let mut asset: Box<dyn Asset> = Box::new(io::Cursor::new(data));
        assert_eq!(asset.read_all().unwrap(), b"hello world");
        assert_eq!(asset.size().unwrap(), 11);
        let AssetBuffer::Owned(moved) = asset.into_buffer().unwrap() else {
            panic!("an owned cursor moves its buffer out");
        };
        assert_eq!(moved.as_ptr(), pointer);

        let shared: Arc<[u8]> = b"hello world".to_vec().into();
        let asset: Box<dyn Asset> = Box::new(io::Cursor::new(AssetBuffer::from(shared.clone())));
        let AssetBuffer::Shared(view) = asset.into_buffer().unwrap() else {
            panic!("a shared cursor shares its buffer");
        };
        assert_eq!(view.as_ptr(), shared.as_ptr());
    }

    /// A view's bytes are the source's own, a slice of a slice composes the
    /// ranges, and a range past the view is refused.
    #[test]
    fn shared_slice() {
        let source: Arc<[u8]> = (0..32u8).collect::<Vec<_>>().into();
        let view = SharedBuffer::new(source.clone());
        assert_eq!(view.as_ptr(), source.as_ptr());
        let middle = view.slice(8..24).expect("within the view");
        assert_eq!(middle.as_ptr(), source[8..].as_ptr());
        assert_eq!(&*middle, &source[8..24]);
        let inner = middle.slice(4..8).expect("within the slice");
        assert_eq!(&*inner, &source[12..16]);
        assert!(middle.slice(8..17).is_none());
        let (start, end) = (5, 4);
        assert!(middle.slice(start..end).is_none());
        assert!(view.slice(32..32).is_some());
    }

    /// A file asset is read, and offers no view, unless the resolver maps
    /// files.
    #[test]
    fn file_asset_read() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("asset.bin");
        fs::write(&path, b"hello world")?;
        let asset = DefaultResolver::new().open_asset(&location(&path))?;
        assert!(asset.shared_buffer().is_none());
        let AssetBuffer::Owned(bytes) = asset.into_buffer()? else {
            panic!("a file asset is read");
        };
        assert_eq!(bytes, b"hello world");
        Ok(())
    }

    /// With the opt-in a file asset is a view of its mapping, as long as the
    /// file; an empty file, which cannot be mapped, is read.
    #[cfg(feature = "mmap")]
    #[test]
    // The opt-in is `unsafe` by contract, and this test, the only writer of
    // its directory, can make the promise.
    #[allow(unsafe_code)]
    fn file_asset_mapped() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("asset.bin");
        fs::write(&path, b"hello world")?;
        // SAFETY: nothing writes the files in this directory while they are
        // mapped.
        let resolver = unsafe { DefaultResolver::new().map_files() };
        let asset = resolver.open_asset(&location(&path))?;
        let view = asset.shared_buffer().expect("a mapped file offers its bytes");
        assert_eq!(view.len() as u64, fs::metadata(&path)?.len());
        assert_eq!(&*view, b"hello world");
        assert!(matches!(asset.into_buffer()?, AssetBuffer::Shared(_)));

        let empty = dir.path().join("empty.bin");
        fs::write(&empty, b"")?;
        let asset = resolver.open_asset(&location(&empty))?;
        assert!(asset.shared_buffer().is_none());
        assert!(matches!(asset.into_buffer()?, AssetBuffer::Owned(bytes) if bytes.is_empty()));
        Ok(())
    }

    /// Turning an owned buffer into a view keeps its allocation, and an
    /// in-memory asset's view is the whole asset from offset zero.
    #[test]
    fn shared_buffer_whole_asset() {
        let data = b"hello world".to_vec();
        let pointer = data.as_ptr();
        let view = AssetBuffer::Owned(data).into_shared();
        assert_eq!(view.as_ptr(), pointer);
        assert_eq!(&*view, b"hello world");

        let shared: Arc<[u8]> = b"hello world".to_vec().into();
        let mut asset = io::Cursor::new(AssetBuffer::from(shared.clone()));
        asset.seek(io::SeekFrom::Start(6)).unwrap();
        let view = asset.shared_buffer().expect("a shared cursor offers its bytes");
        asset.seek(io::SeekFrom::Start(0)).unwrap();
        assert_eq!(&*view, asset.read_all().unwrap().as_slice());

        let mut asset = io::Cursor::new(AssetBuffer::Shared(view));
        assert_eq!(
            asset.shared_buffer().expect("a view is offered").as_ptr(),
            shared.as_ptr()
        );
        assert_eq!(asset.read_all().unwrap(), b"hello world");
        assert!(
            io::Cursor::new(AssetBuffer::Owned(Vec::new()))
                .shared_buffer()
                .is_none()
        );
    }

    #[test]
    fn cursor_asset_seek() {
        let data = b"hello world".to_vec();
        let mut asset = io::Cursor::new(data);

        asset.seek(io::SeekFrom::Start(6)).unwrap();
        let mut buf = [0u8; 5];
        asset.read_exact(&mut buf).unwrap();
        assert_eq!(&buf, b"world");
    }

    // Cache scopes

    /// A value a test keeps in a scope's cache.
    #[derive(Default)]
    struct Kept(Mutex<Vec<u32>>);

    /// What the scope open on this thread has kept, `None` with no scope.
    fn kept() -> Option<Vec<u32>> {
        Some(CacheScope::current()?.cache::<Kept>().0.lock().unwrap().clone())
    }

    /// Keeps `value` in the scope open on this thread.
    fn keep(value: u32) {
        let handle = CacheScope::current().expect("a scope is open");
        handle.cache::<Kept>().0.lock().unwrap().push(value);
    }

    /// A scope begun inside another shares its cache; the next scope begun
    /// with none open starts empty.
    #[test]
    fn nested_scope_shares() {
        assert_eq!(kept(), None);
        {
            let _scope = CacheScope::begin();
            keep(1);
            {
                let _nested = CacheScope::begin();
                keep(2);
            }
            assert_eq!(kept(), Some(vec![1, 2]));
        }
        assert_eq!(kept(), None);
        let _sibling = CacheScope::begin();
        assert_eq!(kept(), Some(vec![]));
    }

    /// A scope on another thread has its own cache, and shares one when it
    /// is begun with that cache's handle.
    #[test]
    fn scope_per_thread() {
        let scope = CacheScope::begin();
        keep(1);
        let handle = scope.handle();
        thread::scope(|threads| {
            let own = threads.spawn(|| {
                let _own = CacheScope::begin();
                kept()
            });
            assert_eq!(own.join().unwrap(), Some(vec![]));

            let shared = threads.spawn(|| {
                let _shared = CacheScope::begin_shared(&handle);
                keep(2);
                kept()
            });
            assert_eq!(shared.join().unwrap(), Some(vec![1, 2]));
        });
        assert_eq!(kept(), Some(vec![1, 2]));
    }

    /// Guards dropped out of the order they were begun in leave the
    /// surviving scope open, and no scope once the last is gone.
    #[test]
    fn scope_drop_order() {
        let outer = CacheScope::begin();
        let inner = CacheScope::begin();
        keep(1);
        drop(outer);
        assert_eq!(kept(), Some(vec![1]), "the surviving scope keeps the cache");
        drop(inner);
        assert_eq!(kept(), None);
    }

    /// A cache is kept by its type: two kinds of work in one scope each
    /// have their own.
    #[test]
    fn cache_per_type() {
        #[derive(Default)]
        struct Other(Mutex<u32>);

        let scope = CacheScope::begin();
        keep(1);
        *scope.handle().cache::<Other>().0.lock().unwrap() = 7;
        assert_eq!(kept(), Some(vec![1]));
        assert_eq!(*scope.handle().cache::<Other>().0.lock().unwrap(), 7);
    }

    // Advice

    /// The advice a [`Recording`] source was given, in order.
    pub(crate) type AdviceLog = Arc<Mutex<Vec<(Range<usize>, Advice)>>>;

    /// Shared bytes that record the advice they are given, standing in for
    /// a mapping.
    struct Recording {
        bytes: Vec<u8>,
        log: AdviceLog,
        mapping: bool,
    }

    impl sealed::Sealed for Recording {}

    impl SharedSource for Recording {
        fn bytes(&self) -> &[u8] {
            &self.bytes
        }

        fn advise(&self, range: Range<usize>, advice: Advice) {
            self.log.lock().unwrap().push((range, advice));
        }

        fn is_mapping(&self) -> bool {
            self.mapping
        }
    }

    /// A view of all of `bytes` over a source that records its advice and
    /// answers `mapping` when asked whether it is a file mapping, with the
    /// record. The record is shared with the source and has a second
    /// holder for as long as a view of the source lives.
    pub(crate) fn recording_source(bytes: Vec<u8>, mapping: bool) -> (SharedBuffer, AdviceLog) {
        let log = AdviceLog::default();
        let source = Recording {
            bytes,
            log: Arc::clone(&log),
            mapping,
        };
        (SharedBuffer::new(source), log)
    }

    /// Advice on a view reaches the source as the range of the source the
    /// view covers, cut off at the view's end.
    #[test]
    fn advise_translates_range() {
        let (buffer, log) = recording_source(vec![7; 100], true);
        let view = buffer.slice(10..50).expect("in range");
        view.advise(5..100, Advice::WillNeed);
        view.advise(60..70, Advice::Random);
        view.advise(0..40, Advice::Normal);
        assert_eq!(
            *log.lock().unwrap(),
            [(15..50, Advice::WillNeed), (10..50, Advice::Normal)],
            "a range wholly past the view is dropped"
        );
        assert_eq!(&*view, [7; 40]);
    }

    /// Bytes held in memory take advice and do nothing with it.
    #[test]
    fn heap_ignores_advice() {
        let buffer = SharedBuffer::new(vec![1, 2, 3]);
        buffer.advise(0..3, Advice::WillNeed);
        buffer.advise(0..3, Advice::Random);
        assert!(!buffer.is_mapping());
        assert_eq!(&*buffer, [1, 2, 3]);
    }

    /// The fixture of the C++ `testUsdShadeUdimUtils` test: tiles in two
    /// spellings, a packaged set, and tiles past `1100` for the bound to
    /// leave out, resolved as a layer beside them would resolve them.
    struct UdimFixture {
        _dir: tempfile::TempDir,
        resolver: Dispatcher,
        anchor: ResolvedPath,
    }

    impl UdimFixture {
        fn new() -> Self {
            let dir = tempfile::tempdir().unwrap();
            for name in [
                "style_a.1001.exr",
                "style_a.1011.exr",
                "style_a.1101.exr",
                "style_b_1002.exr",
                "style_b_1021.exr",
                "style_b_1201.exr",
            ] {
                fs::write(dir.path().join(name), b"tile").unwrap();
            }
            let mut package = usdz::ArchiveWriter::create(dir.path().join("udims.usdz")).unwrap();
            package.add_layer("udims.usda", b"#usda 1.0\n").unwrap();
            for number in 1001..=1003 {
                package
                    .add_layer(&format!("udim_tex_{number}_.foo.bar.baz"), b"tile")
                    .unwrap();
            }
            package.finish().unwrap();
            let anchor = location(dir.path().join("layer.usda"));
            Self {
                _dir: dir,
                resolver: dispatcher(),
                anchor,
            }
        }

        /// Where `path`, anchored beside the tiles, resolves.
        fn at(&self, path: &str) -> ResolvedPath {
            self.resolver.resolve(&self.anchored(path)).expect(path)
        }

        /// `tile` anchored beside the tiles.
        fn anchored(&self, tile: &str) -> String {
            self.resolver.create_identifier(tile, Some(&self.anchor))
        }

        /// The tiles of the UDIM path `path`.
        fn tiles(&self, path: &str) -> Vec<UdimTile> {
            UdimPath::parse(path)
                .expect("a UDIM path")
                .resolve_tiles(&self.resolver, Some(&|tile: &str| self.anchored(tile)))
        }

        /// The UDIM path `path` in resolved form.
        fn resolved(&self, path: &str) -> Option<String> {
            UdimPath::parse(path)
                .expect("a UDIM path")
                .resolve(&self.resolver, Some(&|tile: &str| self.anchored(tile)))
        }

        /// Where the tile `tile` resolves, with its last `number` replaced by
        /// the pattern.
        fn pattern_at(&self, tile: &str, number: &str) -> String {
            let path = self.at(tile);
            let (prefix, suffix) = path.as_str().rsplit_once(number).unwrap();
            format!("{prefix}<UDIM>{suffix}")
        }
    }

    #[test]
    fn udim_parse_and_tile() {
        let udim = UdimPath::parse("style_a.<UDIM>.exr").expect("a UDIM path");
        assert_eq!(udim.tile(1011), "style_a.1011.exr");
        assert_eq!(UdimPath::parse("style_z.exr"), None);
        assert_eq!(UdimPath::parse("<UDIM>"), None);
        assert_eq!(
            udim.pattern_of("/x/style_a.1001.exr").as_deref(),
            Some("/x/style_a.<UDIM>.exr")
        );
        assert_eq!(udim.pattern_of("/x/style_a.exr"), None);
        assert_eq!(udim.pattern_of("/x/style_a.abcd.exr"), None);

        // A pattern in a directory matches a tile path spelled either way.
        let directory = UdimPath::parse("../textures/<UDIM>/diffuse.png").expect("a UDIM path");
        assert_eq!(
            directory.pattern_of(r"C:\x\textures\1001\diffuse.png").as_deref(),
            Some(r"C:\x\textures\<UDIM>\diffuse.png")
        );
        assert_eq!(
            directory.pattern_of("/x/textures/1001/diffuse.png").as_deref(),
            Some("/x/textures/<UDIM>/diffuse.png")
        );
    }

    #[test]
    fn udim_tiles_resolve() {
        let fixture = UdimFixture::new();
        let tile = |number, path| UdimTile {
            number,
            path: fixture.at(path),
        };
        assert_eq!(
            fixture.tiles("./style_a.<UDIM>.exr"),
            [tile(1001, "./style_a.1001.exr"), tile(1011, "./style_a.1011.exr")]
        );
        assert_eq!(
            fixture.tiles("./style_b_<UDIM>.exr"),
            [tile(1002, "./style_b_1002.exr"), tile(1021, "./style_b_1021.exr")]
        );
        assert_eq!(
            fixture.tiles("udims.usdz[udim_tex_<UDIM>_.foo.bar.baz]"),
            [
                tile(1001, "udims.usdz[udim_tex_1001_.foo.bar.baz]"),
                tile(1002, "udims.usdz[udim_tex_1002_.foo.bar.baz]"),
                tile(1003, "udims.usdz[udim_tex_1003_.foo.bar.baz]"),
            ]
        );
        assert!(fixture.tiles("./missing.<UDIM>.exr").is_empty());
    }

    /// Each tile is probed as the anchoring closure spells it, so a closure
    /// that places tiles inside a package finds the package's tiles.
    #[test]
    fn udim_tiles_in_package() {
        let fixture = UdimFixture::new();
        let package = fixture.at("udims.usdz").as_str().to_owned();
        let anchored = |tile: &str| join_package_relative_path(&package, tile);
        let tiles = UdimPath::parse("udim_tex_<UDIM>_.foo.bar.baz")
            .expect("a UDIM path")
            .resolve_tiles(&fixture.resolver, Some(&anchored));
        let tile = |number| UdimTile {
            number,
            path: fixture.at(&format!("udims.usdz[udim_tex_{number}_.foo.bar.baz]")),
        };
        assert_eq!(tiles, [tile(1001), tile(1002), tile(1003)]);
    }

    #[test]
    fn udim_path_resolves() {
        let fixture = UdimFixture::new();
        assert_eq!(
            fixture.resolved("./style_a.<UDIM>.exr"),
            Some(fixture.pattern_at("./style_a.1001.exr", "1001"))
        );
        assert_eq!(
            fixture.resolved("./style_b_<UDIM>.exr"),
            Some(fixture.pattern_at("./style_b_1002.exr", "1002"))
        );
        assert_eq!(
            fixture.resolved("udims.usdz[udim_tex_<UDIM>_.foo.bar.baz]"),
            Some(fixture.pattern_at("udims.usdz[udim_tex_1001_.foo.bar.baz]", "1001"))
        );
        assert_eq!(fixture.resolved("./missing.<UDIM>.exr"), None);
    }

    /// A resolver whose identifiers carry a revision query that the
    /// locations they resolve to do not, and under which tile 1001 alone
    /// exists.
    struct Revised;

    impl Resolver for Revised {
        fn create_identifier(&self, asset_path: &str, _anchor: Option<&ResolvedPath>) -> String {
            format!("{asset_path}?rev=7")
        }

        fn resolve(&self, asset_path: &str) -> Option<ResolvedPath> {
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

    /// A UDIM path resolves where its resolved tile ends with the suffix as
    /// authored, though the identifier spells it with a query.
    #[test]
    fn udim_query_identifier() {
        let udim = UdimPath::parse("tex/a.<UDIM>.png").unwrap();
        let anchored: &dyn Fn(&str) -> String = &|path| Revised.create_identifier(path, None);
        assert_eq!(
            udim.resolve(&Revised, Some(anchored)).as_deref(),
            Some("tex/a.<UDIM>.png")
        );
    }

    /// A set authored as a path into a package, resolved inside another,
    /// takes the pattern back at the depth it was authored at.
    #[test]
    fn udim_pattern_nested() {
        let udim = UdimPath::parse("p.usdz[t.<UDIM>.png]").expect("a UDIM path");
        assert_eq!(
            udim.with_pattern("o.usdz[p.usdz[t.1001.png]]").as_deref(),
            Some("o.usdz[p.usdz[t.<UDIM>.png]]")
        );
        assert_eq!(
            udim.with_pattern("p.usdz[t.1001.png]").as_deref(),
            Some("p.usdz[t.<UDIM>.png]")
        );
        assert_eq!(udim.with_pattern("o.usdz[p.usdz[t.png]]"), None);
    }

    /// A plain path whose tiles resolve into a nested package keeps the
    /// pattern inside the innermost one.
    #[test]
    fn udim_nested_package() {
        struct Nested;

        impl Resolver for Nested {
            fn create_identifier(&self, asset_path: &str, _anchor: Option<&ResolvedPath>) -> String {
                asset_path.to_string()
            }

            fn resolve(&self, asset_path: &str) -> Option<ResolvedPath> {
                asset_path
                    .starts_with("t.100")
                    .then(|| ResolvedPath::new(format!("outer.usdz[inner.usdz[{asset_path}]]")))
            }

            fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
                self.resolve(asset_path)
            }

            fn open_asset(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn Asset>> {
                Err(io::Error::other("nothing to open"))
            }

            fn open_asset_for_write(&self, _resolved_path: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
                Err(io::ErrorKind::Unsupported.into())
            }
        }

        let udim = UdimPath::parse("t.<UDIM>.exr").expect("a UDIM path");
        assert_eq!(
            udim.resolve(&Nested, None).as_deref(),
            Some("outer.usdz[inner.usdz[t.<UDIM>.exr]]")
        );
    }

    /// A file written through a [`DefaultResolver`] holds what was written
    /// only once committed, in directories the write creates. One dropped
    /// uncommitted is left as it was.
    #[test]
    fn write_commits() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("sub/a.usda");
        let resolver = DefaultResolver::new();
        let mut asset = resolver.open_asset_for_write(&location(&path)).unwrap();
        asset.write_all(b"first").unwrap();
        assert!(!path.exists(), "nothing replaces the file before the commit");
        asset.commit().unwrap();
        assert_eq!(fs::read(&path).unwrap(), b"first");

        let mut abandoned = resolver.open_asset_for_write(&location(&path)).unwrap();
        abandoned.write_all(b"second").unwrap();
        drop(abandoned);
        assert_eq!(fs::read(&path).unwrap(), b"first");
        assert_eq!(
            fs::read_dir(path.parent().unwrap()).unwrap().count(),
            1,
            "no temporary file is left"
        );
    }

    /// A dispatcher writes a `file` URI through the resolver of its scheme
    /// and refuses a location inside a package; a resolver that writes no
    /// assets refuses too.
    #[test]
    fn write_routes() {
        let dir = tempfile::tempdir().unwrap();
        let files = FileResolver::new(DefaultResolver::new());
        let uri = format!("{}/b.usda", uri_of(dir.path()));
        let mut asset = files.open_asset_for_write(&ResolvedPath::new(uri)).unwrap();
        asset.write_all(b"uri").unwrap();
        asset.commit().unwrap();
        assert_eq!(fs::read(dir.path().join("b.usda")).unwrap(), b"uri");

        let packaged = location(dir.path().join("p.usdz[a.usda]"));
        let refused = dispatcher().open_asset_for_write(&packaged).err().unwrap();
        assert_eq!(refused.kind(), io::ErrorKind::Unsupported);
        let refused = Revised
            .open_asset_for_write(&location(dir.path().join("c.usda")))
            .err()
            .unwrap();
        assert_eq!(refused.kind(), io::ErrorKind::Unsupported);
    }

    /// The location of the file at the UTF-8 `path`.
    pub(crate) fn location(path: impl AsRef<Path>) -> ResolvedPath {
        ResolvedPath::new(path.as_ref().to_str().expect("a UTF-8 path"))
    }

    /// The `file` URI of the existing `path`.
    fn uri_of(path: &Path) -> String {
        file_uri(&path.canonicalize().unwrap()).expect("the path has a URI")
    }

    /// A `file` URI names the file it spells, in each of its forms: it
    /// resolves there, is identified as the file's path whatever the anchor,
    /// and is a URI, not a search path.
    #[test]
    fn file_uri_forms() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("a b.usda");
        fs::write(&path, "#usda 1.0\n").unwrap();
        let resolver = DefaultResolver::new();
        let plain = resolver.resolve(&path.to_string_lossy()).expect("the file resolves");
        let uri = uri_of(&path);
        let rooted = uri.strip_prefix("file://").unwrap();
        let forms = [
            uri.clone(),
            format!("FILE://{rooted}"),
            format!("file:{rooted}"),
            format!("file://localhost{rooted}"),
            format!("{uri}?query#fragment"),
            uri.replace("%20", " "),
        ];
        let anchor = location(dir.path().join("elsewhere/layer.usda"));
        for form in &forms {
            assert_eq!(resolver.resolve(form).as_ref(), Some(&plain), "{form}");
            assert_eq!(
                resolver.create_identifier(form, Some(&anchor)),
                resolver.create_identifier(&path.to_string_lossy(), None),
                "{form}"
            );
            assert!(resolver.is_uri(form), "{form}");
            assert!(!resolver.is_context_dependent_path(form), "{form}");
        }
        for form in [&uri, &forms[4]] {
            assert_eq!(resolver.extension(form), "usda", "{form}");
        }
    }

    /// A `file` URI with no drive is identified as its rooted path, whether
    /// or not the file exists: on Windows, on the anchor's drive.
    #[test]
    fn file_uri_rooted() {
        let resolver = DefaultResolver::new();
        let dir = tempfile::tempdir().unwrap();
        let anchor = location(dir.path().join("layer.usda"));
        assert_eq!(
            resolver.create_identifier("file:///scene/missing.usda", Some(&anchor)),
            resolver.create_identifier("/scene/missing.usda", Some(&anchor))
        );
        assert!(!resolver.is_context_dependent_path("file:///scene/missing.usda"));
        assert_eq!(
            resolver.in_memory_identifier("file:///scene/a%20b.usda"),
            "/scene/a b.usda"
        );
    }

    /// Each segment of a `file` URI is decoded on its own, the authority too:
    /// an escaped separator names no file, and an escaped letter is the
    /// letter. The extension is read from the decoded name.
    #[test]
    fn file_uri_escapes() {
        assert_eq!(file_uri_path("file:///assets/a%2Fb.usda"), None);
        assert_eq!(file_uri_path("file:///assets/a%00b.usda"), None);
        assert_eq!(file_uri_path("file:///assets/a%5Cb.usda").is_none(), cfg!(windows));
        assert_eq!(
            file_uri_path("file://%6Cocalhost/assets/a.usda"),
            file_uri_path("file:///assets/a.usda")
        );
        assert_eq!(file_uri_path("file://./share/a.usda"), None, "a device, not a share");
        assert_eq!(
            file_uri_path("file:////./share/a.usda").is_none(),
            cfg!(windows),
            "a device"
        );
        assert!(
            file_uri_path("file:////server/share/a.usda").is_some(),
            "a share, as RFC 8089 Appendix E.3.2 spells one"
        );
        assert_eq!(
            file_uri_path("file://%3F/C:/a.usda"),
            None,
            "a verbatim path, not a share"
        );
        assert_eq!(
            file_uri_path("file://C:/scene/a.usda"),
            cfg!(windows).then(|| PathBuf::from("C:/scene/a.usda"))
        );
        assert_eq!(file_name_of("file:///tex/a%20b.png", "a%20b.png"), "a b.png");
        assert_eq!(file_name_of("file:///p.usdz[a%20b.png]", "a%20b.png"), "a%20b.png");
        assert_eq!(file_name_of("/tex/a%20b.png", "a%20b.png"), "a%20b.png");
        assert_eq!(
            FileResolver::new(DefaultResolver::new()).extension("look%2Eusda"),
            "",
            "an entry name is no URI"
        );
        let resolver = DefaultResolver::new();
        for uri in ["file:///assets/look%2Eusda", "file:///assets/look.us%64a?v=1"] {
            assert_eq!(resolver.extension(uri), "usda", "{uri}");
            assert_eq!(
                FileResolver::new(DefaultResolver::new()).extension(uri),
                "usda",
                "{uri}"
            );
        }
    }

    /// A [`FileResolver`] keeps the scheme on what it identifies and
    /// resolves, spelled as RFC 3986 normalizes it, anchors a path authored
    /// in a layer at a `file` URI beside it, and opens the file the URI
    /// names.
    #[test]
    fn file_resolver_keeps_scheme() {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("sub dir")).unwrap();
        let path = dir.path().join("sub dir/a b.usda");
        fs::write(&path, "#usda 1.0\n").unwrap();
        fs::write(dir.path().join("sub dir/c.usda"), "#usda 1.0\n").unwrap();
        let files = FileResolver::new(DefaultResolver::new());
        let uri = uri_of(&path);
        assert!(
            uri.starts_with("file:///") && uri.ends_with("/sub%20dir/a%20b.usda"),
            "{uri}"
        );
        let spelled = uri.replace("%20b", " %62");
        assert_eq!(files.create_identifier(&spelled, None), uri);
        let resolved = files.resolve(&uri).expect("the URI resolves");
        assert_eq!(resolved.as_str(), uri);
        assert_eq!(files.open_asset(&resolved).unwrap().read_all().unwrap(), b"#usda 1.0\n");
        assert!(files.modification_timestamp(&uri, &resolved).is_some());
        assert_eq!(
            files.create_identifier("./c.usda", Some(&resolved)),
            uri_of(&dir.path().join("sub dir/c.usda"))
        );
        let missing = files.create_identifier("../missing.usda", Some(&resolved));
        let parent = file_uri(&dir.path().canonicalize().unwrap().join("missing.usda")).unwrap();
        assert_eq!(missing, parent, "a `..` path to no file keeps the scheme");
        let new = files
            .resolve_for_new_asset(&uri.replace("a%20b", "new"))
            .expect("a new asset has a location");
        assert!(new.as_str().starts_with("file:///"), "{new:?}");
        assert_eq!(files.in_memory_identifier(&spelled), uri);
        assert!(files.is_uri(&uri) && !files.is_context_dependent_path(&uri));
        let other = uri.replacen("file", "catalog", 1);
        assert!(files.resolve(&other).is_none(), "another scheme names no file");
        assert_eq!(files.create_identifier(&other, None), other);
    }

    /// A `file` URI naming a file whose name would read as a package-relative
    /// path keeps its URI through the default resolver, which resolves and
    /// opens the file it names.
    #[test]
    fn file_uri_bracket_name() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("a[1]");
        fs::write(&path, b"tile").unwrap();
        let resolver = dispatcher();
        let uri = uri_of(&path);
        assert!(uri.ends_with("/a%5B1%5D"), "{uri}");
        assert_eq!(resolver.create_identifier(&uri, None), uri);
        assert_eq!(resolver.in_memory_identifier(&uri), uri);
        let resolved = resolver.resolve(&uri).expect("the file resolves");
        assert_eq!(resolved.as_str(), uri);
        assert_eq!(resolver.open_asset(&resolved).unwrap().read_all().unwrap(), b"tile");
        assert!(resolver.modification_timestamp(&uri, &resolved).is_some());
        let packaged = dir.path().join("pkg.usdz[a.usda]");
        let plain = DefaultResolver::new();
        assert_eq!(
            plain.create_identifier(&packaged.to_string_lossy(), None),
            packaged.to_string_lossy()
        );
        assert_eq!(
            plain.resolve_for_new_asset(&packaged.to_string_lossy()).unwrap(),
            location(&packaged)
        );
    }

    /// A `file` URI escapes `<` and `>` but in a UDIM pattern, and keeps a
    /// `..` segment, which the filesystem reads past a link.
    #[test]
    fn file_uri_spelling() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().canonicalize().unwrap();
        let uri = file_uri(&base.join("look<final>.<UDIM>.usda")).unwrap();
        assert!(uri.ends_with("/look%3Cfinal%3E.<UDIM>.usda"), "{uri}");
        let uri = file_uri(&dir.path().join("x").join("..").join("y.usda")).unwrap();
        assert!(uri.ends_with("/x/../y.usda"), "{uri}");
        assert_ne!(
            FileResolver::new(DefaultResolver::new()).identity(),
            DefaultResolver::new().identity()
        );
    }

    /// A new asset at a `file` URI whose `..` follows a link is placed where
    /// the filesystem climbs to, from the link's target.
    #[cfg(unix)]
    #[test]
    fn file_uri_new_link() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().canonicalize().unwrap();
        fs::create_dir_all(base.join("library/sub")).unwrap();
        fs::create_dir(base.join("work")).unwrap();
        symlink(base.join("library/sub"), base.join("work/link")).unwrap();
        let files = FileResolver::new(DefaultResolver::new());
        let uri = format!("{}/../new.usda", file_uri(&base.join("work/link")).unwrap());
        let new = files.resolve_for_new_asset(&uri).expect("a new asset has a location");
        assert_eq!(new.as_str(), file_uri(&base.join("library/new.usda")).unwrap());
    }

    /// A [`FileResolver`] identifies a search path authored in a layer at a
    /// `file` URI as the file beside the layer, else the one its search
    /// directories hold, and a file-relative path beside the layer alone.
    #[test]
    fn file_uri_search_paths() {
        let dir = tempfile::tempdir().unwrap();
        for sub in ["shot", "lib"] {
            fs::create_dir(dir.path().join(sub)).unwrap();
        }
        fs::write(
            dir.path().join("shot/root.usda"),
            "#usda 1.0
",
        )
        .unwrap();
        fs::write(
            dir.path().join("lib/look.usda"),
            "#usda 1.0
",
        )
        .unwrap();
        let files = FileResolver::new(DefaultResolver::with_search_paths([dir.path().join("lib")]));
        let root = files.resolve(&uri_of(&dir.path().join("shot/root.usda"))).unwrap();
        assert_eq!(
            files.create_identifier("look.usda", Some(&root)),
            uri_of(&dir.path().join("lib/look.usda"))
        );
        let shot = dir.path().join("shot").canonicalize().unwrap();
        assert_eq!(
            files.create_identifier("./look.usda", Some(&root)),
            file_uri(&shot.join("look.usda")).unwrap()
        );
        fs::write(
            shot.join("look.usda"),
            "#usda 1.0
",
        )
        .unwrap();
        assert_eq!(
            files.create_identifier("look.usda", Some(&root)),
            uri_of(&shot.join("look.usda"))
        );
    }

    /// A `file` URI rooted on no drive is on the drive of the layer that
    /// authors it, whatever the current drive.
    #[test]
    fn file_uri_anchor_drive() {
        let current = env::current_dir().unwrap();
        let other = if current.to_string_lossy().starts_with(['Z', 'z']) {
            "Y:"
        } else {
            "Z:"
        };
        let root = if cfg!(windows) {
            format!("/{other}")
        } else {
            String::new()
        };
        let anchor = ResolvedPath::new(format!("file://{root}/shots/root.usda"));
        let files = FileResolver::new(DefaultResolver::new());
        assert_eq!(
            files.create_identifier("file:///scene/a.usda", Some(&anchor)),
            format!("file://{root}/scene/a.usda")
        );
        let native = ResolvedPath::new(format!("{}/shots/root.usda", &root[root.len().min(1)..]));
        assert_eq!(
            files.create_identifier("file:///scene/a.usda", Some(&native)),
            format!("file://{root}/scene/a.usda"),
            "a native anchor gives its drive too"
        );
    }

    /// A [`FileResolver`] identifies a search path found through its search
    /// directories as the file found, where that file's path would read as a
    /// package-relative one too.
    #[test]
    fn file_uri_search_bracket() {
        let search = tempfile::tempdir().unwrap();
        let shot = tempfile::tempdir().unwrap();
        fs::write(search.path().join("a[1]"), b"tile").unwrap();
        let files = FileResolver::new(DefaultResolver::with_search_paths([search.path()]));
        let anchor = ResolvedPath::new(format!("{}/root.usda", uri_of(shot.path())));
        let identifier = files.create_identifier("a[1]", Some(&anchor));
        assert_eq!(identifier, uri_of(&search.path().join("a[1]")));
        assert!(files.resolve(&identifier).is_some());
        assert!(files.is_context_dependent_path("a[1]"));
    }

    /// A file a link names keeps its `file` URI where the link's target
    /// would read as a package-relative path, so its identifier resolves.
    #[cfg(unix)]
    #[test]
    fn file_uri_link_bracket() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().canonicalize().unwrap();
        fs::write(base.join("texture[1]"), b"tile").unwrap();
        symlink(base.join("texture[1]"), base.join("friendly")).unwrap();
        let resolver = dispatcher();
        for path in [
            uri_of(&base.join("friendly")),
            base.join("friendly").to_string_lossy().into_owned(),
        ] {
            let identifier = resolver.create_identifier(&path, None);
            assert_eq!(identifier, uri_of(&base.join("texture[1]")), "{path}");
            let resolved = resolver.resolve(&identifier).expect("the identifier resolves");
            assert_eq!(resolver.open_asset(&resolved).unwrap().read_all().unwrap(), b"tile");
        }
    }

    /// A [`DefaultResolver`] beside another primary resolver serves `file`
    /// URIs as a [`FileResolver`], so the dispatcher hands what it resolves
    /// back to it.
    #[test]
    fn file_uri_beside_primary() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("a.usda");
        fs::write(&path, "#usda 1.0\n").unwrap();
        let dispatcher = Dispatcher::new(
            Box::new(DefaultResolver::with_search_paths([dir.path()])),
            vec![Box::new(DefaultResolver::new())],
            &[],
        );
        assert!(dispatcher.is_err(), "the primary serves `file` already");
        let files = DefaultResolver::new();
        let scheme = files.scheme_resolver().expect("the files serve `file` URIs");
        assert_ne!(scheme.cache_id("a.usda"), files.cache_id("a.usda"));
        let dispatcher = Dispatcher::new(Box::new(Uncached), vec![Box::new(DefaultResolver::new())], &[]).unwrap();
        let uri = uri_of(&path);
        let resolved = dispatcher.resolve(&uri).expect("the URI resolves");
        assert_eq!(resolved.as_str(), uri);
        assert_eq!(
            dispatcher.open_asset(&resolved).unwrap().read_all().unwrap(),
            b"#usda 1.0\n"
        );
    }

    /// A `file` URI that names no file here resolves to nothing: one with a
    /// relative path, a malformed escape, or, off Windows, a remote host or
    /// a drive letter.
    #[test]
    fn file_uri_elsewhere() {
        let resolver = DefaultResolver::new();
        for uri in [
            "file:a.usda",
            "file:///a%2.usda",
            "file:///a%zz.usda",
            "file:///%FF.usda",
        ] {
            assert!(resolver.resolve(uri).is_none(), "{uri}");
            assert!(file_uri_path(uri).is_none(), "{uri}");
        }
        let remote = file_uri_path("file://server/share/a%20b.usda");
        let drive = file_uri_path("file:///C:/scene/a.usda");
        if cfg!(windows) {
            assert_eq!(remote, Some(PathBuf::from(r"\\server\share\a b.usda")));
            assert_eq!(drive, Some(PathBuf::from("C:/scene/a.usda")));
            assert_eq!(file_uri_path("file:C|/a.usda"), Some(PathBuf::from("C:/a.usda")));
        } else {
            assert_eq!(remote, None);
            assert_eq!(drive, None);
            assert_eq!(
                file_uri_path("file:///scene/a.usda"),
                Some(PathBuf::from("/scene/a.usda"))
            );
        }
    }
}
