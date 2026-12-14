//! The filesystem resolver (C++ `ArDefaultResolver`) and the host-path rules
//! it identifies and resolves asset paths by.

use super::*;

/// Default filesystem-based asset resolver.
///
/// Resolves asset paths by searching the filesystem using a configurable
/// list of search directories. Resolution proceeds in order:
///
/// 1. If the path is absolute and the file exists, return it directly.
/// 2. Search the search directories of the [`DefaultResolverContext`] the
///    path is resolved under.
/// 3. Search the resolver's configured search directories.
/// 4. Search relative to the current working directory.
///
/// # Correspondence
///
/// This corresponds to `ArDefaultResolver` in the C++ USD API:
/// <https://openusd.org/dev/api/class_ar_default_resolver.html>
///
/// A file asset is read into memory unless the resolver was told to map
/// files (`map_files`, with the `mmap` feature), in which case it is served
/// from a read-only memory mapping and a layer holds no copy of its file.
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
    /// A mapped file must not be modified, by this process or any other, while
    /// anything read from it is alive: a layer, a package index, an
    /// [`AssetBuffer`] view, or a [`vt::Array`](crate::vt::Array) read in place
    /// from it. Such an array can outlive its layer and its stage. The caller
    /// guarantees that for every file this resolver serves. The library upholds
    /// its half by never writing into a file it holds a view of:
    /// [`Layer::save`](crate::sdf::Layer::save) writes beside the file and
    /// renames over it, which unlinks the mapped file and leaves its bytes as
    /// they are. On Windows the mapped file is opened with write sharing
    /// denied, which keeps other handles from opening it for writing meanwhile
    /// and refuses to open a file a handle already has open for writing, and
    /// with delete sharing allowed, which lets a rename over it go through.
    /// Neither establishes the guarantee. If it is broken, a read faults the
    /// process when the file has shrunk and is undefined behaviour otherwise.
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

/// The object of a [`ResolverContext`] a [`DefaultResolver`] reads: the
/// directories it searches for a relative path before its own (C++
/// `ArDefaultResolverContext`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct DefaultResolverContext {
    search_paths: Vec<PathBuf>,
}

impl DefaultResolverContext {
    /// A context searching `paths`, in order. A relative path is anchored to
    /// the current working directory, and lexical noise is collapsed. An
    /// empty path, or a relative one when the current working directory is
    /// unknown, is left out, as C++ `ArDefaultResolverContext` leaves it
    /// out.
    pub fn new(paths: impl IntoIterator<Item = impl Into<PathBuf>>) -> Self {
        Self {
            search_paths: paths
                .into_iter()
                .map(Into::into)
                .filter(|path| !path.as_os_str().is_empty())
                .filter_map(abs_path)
                .collect(),
        }
    }

    /// The directories searched, in order.
    pub fn search_paths(&self) -> &[PathBuf] {
        &self.search_paths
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
    fn create_identifier(&self, asset_path: &str, anchor: Option<&ResolvedPath>, _context: &ResolverContext) -> String {
        identify(asset_path, anchor.and_then(file_location).as_deref(), Lookup::Search)
    }

    /// The path anchored as [`create_identifier`](Self::create_identifier)
    /// anchors it, except that a search path is in the anchor's directory,
    /// else the current working directory, whatever the search directories
    /// hold (C++ `ArDefaultResolver::_CreateIdentifierForNewAsset`).
    fn create_identifier_for_new_asset(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> String {
        identify(asset_path, anchor.and_then(file_location).as_deref(), Lookup::New)
    }

    /// Tries the path against the search directories of the
    /// [`DefaultResolverContext`] in `context`, then the resolver's own, as
    /// C++ searches the bound context's before its default search path, then
    /// the current working directory. The location is the path the file is
    /// found at, normalized without following links (C++ `TfAbsPath`), and
    /// a file found under a search directory that is not UTF-8 has none.
    fn resolve(&self, asset_path: &str, context: &ResolverContext) -> Option<ResolvedPath> {
        if asset_path.is_empty() {
            return None;
        }
        let rel_path = &*host_path(asset_path)?;

        // If the path is absolute, just check existence.
        if rel_path.is_absolute() {
            let path = lexically_normalize(rel_path);
            return path.exists().then(|| file_location_of(path))?;
        }

        // The first of the context's search directories, the resolver's,
        // then the current working directory, that holds the file.
        let context_paths = context
            .get::<DefaultResolverContext>()
            .map(DefaultResolverContext::search_paths);
        // A path with a `..` is looked for at its normalized location.
        // Without one, normalizing does not change the file a candidate names,
        // and only the one found is normalized.
        let climbs = rel_path.components().any(|c| c == Component::ParentDir);
        let candidate = context_paths
            .unwrap_or_default()
            .iter()
            .chain(&self.search_paths)
            .map(|dir| dir.join(rel_path))
            .chain(iter::once_with(|| env::current_dir().ok().map(|cwd| cwd.join(rel_path))).flatten())
            .map(|candidate| {
                if climbs {
                    lexically_normalize(&candidate)
                } else {
                    candidate
                }
            })
            .find(|candidate| candidate.exists())?;
        file_location_of(if climbs {
            candidate
        } else {
            lexically_normalize(&candidate)
        })
    }

    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
        if asset_path.is_empty() {
            return None;
        }

        let path = host_path(asset_path)?;

        let path = abs_path(path.into_owned())?;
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

    /// A context searching the directory of the asset at `asset_path`, an
    /// absolute path, a `file` URI, or a path relative to the current
    /// working directory (C++
    /// `ArDefaultResolver::_CreateDefaultContextForAsset`). For an empty
    /// path, or one that names no location on this host, the context
    /// searches no directory.
    fn create_default_context_for_asset(&self, asset_path: &str) -> ResolverContext {
        let dir = host_path(asset_path)
            .filter(|path| !path.as_os_str().is_empty())
            .and_then(|path| path::absolute(&path).ok())
            .and_then(|path| path.parent().map(Path::to_path_buf));
        ResolverContext::new().with(DefaultResolverContext::new(dir))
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

/// The file at the location `resolved_path`: the path it spells, or the path
/// a `file` URI names.
pub(super) fn file_location(resolved_path: &ResolvedPath) -> Option<Cow<'_, Path>> {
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

/// The `file` URI identifying the file at `path`, [`lexically_normalize`]d:
/// in `dir` where the path is relative or rooted on no drive (so on that
/// directory's drive), else on the current drive.
pub(super) fn uri_identifier(path: PathBuf, dir: Option<&Path>) -> Option<String> {
    let path = match dir {
        Some(dir) => dir.join(path),
        None => path::absolute(path).ok()?,
    };
    file_uri(&lexically_normalize(&path))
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

/// Lexically normalizes `path`, with no filesystem access (C++
/// `TfNormPath`): drops `.` components (including a leading one), collapses
/// redundant separators, and removes each `..` with the name before it. A
/// `..` with no name before it stays, as does one after a drive with no
/// root (`C:..`). A `..` at the root is dropped.
pub(super) fn lexically_normalize(path: &Path) -> PathBuf {
    let mut normal = PathBuf::with_capacity(path.as_os_str().len());
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => match normal.components().next_back() {
                Some(Component::Normal(_)) => {
                    normal.pop();
                }
                Some(Component::RootDir) => {}
                _ => normal.push(component),
            },
            _ => normal.push(component),
        }
    }
    normal
}

/// The characters that separate the segments of an authored asset path, on
/// every host.
pub(super) const SEPARATORS: [char; 2] = ['/', '\\'];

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
pub(super) fn is_search_path(asset_path: &str) -> bool {
    is_relative_path(asset_path) && !is_file_relative_path(asset_path)
}

/// The relative `asset_path` with `/` between its segments, its `.` segments
/// dropped and its repeated or trailing separators collapsed: `tex\a.png`,
/// `./tex/a.png` and `tex//a.png` all become `tex/a.png`, as C++ `_NormPath`
/// collapses them. `..` segments stay. A path already in this spelling is
/// borrowed.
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
/// ([`normalize_asset_path`]), one the host roots keeps its spelling, a
/// Windows drive-relative path (`C:a.png`) is absolute in the current
/// directory of its drive (C++ `TfAbsPath`), and a `file` URI is the path it
/// names ([`file_uri_path`]).
pub(super) fn host_path(asset_path: &str) -> Option<Cow<'_, Path>> {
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
    match path.components().next()? {
        Component::Prefix(_) if !path.has_root() => path::absolute(path).ok().map(Cow::Owned),
        Component::Prefix(_) | Component::RootDir => Some(Cow::Borrowed(path)),
        _ => None,
    }
}

/// How [`identify`] anchors a search path: under the look-here-first rule of
/// an asset that may exist, or beside its anchor for a new one.
#[derive(Clone, Copy)]
enum Lookup {
    /// A search path keeps its bare spelling unless the asset is in the
    /// anchor directory.
    Search,
    /// A search path is in the anchor directory.
    New,
}

impl Lookup {
    /// The identifier of the file at the absolute, [`lexically_normalize`]d
    /// `path` (C++ `TfNormPath`): its spelling, or a `file` URI
    /// ([`kept_uri`]) where that spelling would read as a package-relative
    /// path. A search spells it as a URI only where the file exists. `None`
    /// where the spelling is not UTF-8.
    fn identifier(self, path: PathBuf) -> Option<String> {
        match self {
            Lookup::Search => match kept_uri(&path) {
                Some(uri) if path.exists() => Some(uri),
                _ => utf8(path),
            },
            Lookup::New => file_identifier(&path),
        }
    }
}

/// The identifier of `asset_path` authored in the file at `anchor`
/// ([`Resolver::create_identifier`]), with search paths
/// anchored as `lookup` says.
fn identify(asset_path: &str, anchor: Option<&Path>, lookup: Lookup) -> String {
    if asset_path.is_empty() {
        return String::new();
    }
    if is_file_uri(asset_path) {
        // A URI naming no file, or one whose path is not UTF-8, has no
        // other spelling.
        let path = file_uri_path(asset_path);
        return match path.as_deref().and_then(Path::to_str) {
            Some(path) => {
                let identifier = identify(path, anchor, lookup);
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
        return lookup
            .identifier(lexically_normalize(&path))
            .unwrap_or_else(|| asset_path.to_string());
    }

    // Anchor relative paths.
    if let Some(dir) = anchor.and_then(Path::parent) {
        return anchor_in(dir, &path, asset_path, lookup);
    }

    // Without an anchor, the current working directory is the anchor
    // directory. C++ `ArDefaultResolver::_Resolve` looks there first for
    // a relative path.
    if let Ok(cwd) = env::current_dir() {
        return anchor_in(&cwd, &path, asset_path, lookup);
    }

    asset_path.to_string()
}

/// The identifier of the relative `path` (the host spelling of `asset_path`)
/// anchored in `dir`, under the look-here-first rule: a search path keeps its
/// bare spelling unless the asset exists in `dir`. Resolving the bare
/// spelling goes through the search directories. A [`Lookup::New`] path is
/// in `dir` either way. The anchored path is normalized before it is looked
/// for, and the file found is the one its identifier names (C++
/// `TfStringCatPaths`).
fn anchor_in(dir: &Path, path: &Path, asset_path: &str, lookup: Lookup) -> String {
    let anchored = lexically_normalize(&dir.join(path));
    if matches!(lookup, Lookup::Search) && is_search_path(asset_path) && !anchored.exists() {
        return path.to_string_lossy().into_owned();
    }
    lookup.identifier(anchored).unwrap_or_else(|| asset_path.to_owned())
}

/// `path` as text, or `None` where it is not UTF-8 and so has no spelling
/// an identifier or location could hold.
fn utf8(path: PathBuf) -> Option<String> {
    path.into_os_string().into_string().ok()
}

/// Canonicalizes a search-path spelling for [`DefaultResolver`].
///
/// Relative paths are anchored to the current working directory, then lexical
/// noise is collapsed (see [`lexically_normalize`]), giving equivalent
/// spellings of a directory one canonical rendering (C++ `TfAbsPath`).
fn normalize_search_path(path: PathBuf) -> PathBuf {
    let path = if path.is_relative() {
        env::current_dir().unwrap_or_default().join(path)
    } else {
        path
    };
    lexically_normalize(&path)
}

/// `path` made absolute without following links (C++ `TfAbsPath`): a
/// relative path at the current working directory, and a drive-relative
/// Windows path (`C:assets`) at the current directory of its drive, with
/// lexical noise collapsed. `None` where the directory it is relative to is
/// unknown.
fn abs_path(path: PathBuf) -> Option<PathBuf> {
    let path = if !path.is_relative() {
        path
    } else if matches!(path.components().next(), Some(Component::Prefix(_))) {
        path::absolute(&path).ok()?
    } else {
        env::current_dir().ok()?.join(path)
    };
    Some(lexically_normalize(&path))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::sdf::layer_registry::tests::dispatcher;
    use crate::sdf::usdz;
    #[cfg(all(unix, not(target_os = "macos")))]
    use std::ffi::OsStr;
    #[cfg(all(unix, not(target_os = "macos")))]
    use std::os::unix::ffi::OsStrExt;
    #[cfg(unix)]
    use std::os::unix::fs::symlink;

    use crate::ar::tests::*;

    #[test]
    fn resolver_empty_path() {
        let resolver = DefaultResolver::new();
        assert_eq!(resolver.resolve("", ResolverContext::empty()), None);
        assert_eq!(resolver.create_identifier("", None, ResolverContext::empty()), "");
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

        let resolved = resolver.resolve("Cargo.toml", ResolverContext::empty());
        assert!(resolved.is_some());
        let resolved = resolved.unwrap();
        assert!(!resolved.is_empty());
        assert!(Path::new(resolved.as_str()).exists());
    }

    #[test]
    fn resolver_resolve_nonexistent() {
        let resolver = DefaultResolver::new();
        assert_eq!(
            resolver.resolve("nonexistent_file_12345.usda", ResolverContext::empty()),
            None
        );
    }

    #[test]
    fn resolver_resolve_absolute_path() {
        let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        let abs_path = Path::new(&manifest).join("Cargo.toml");

        let resolver = DefaultResolver::new();
        let resolved = resolver.resolve(abs_path.to_str().unwrap(), ResolverContext::empty());
        assert!(resolved.is_some());
    }

    #[test]
    fn resolver_create_identifier_absolute() {
        let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        let abs_path = Path::new(&manifest).join("Cargo.toml");
        let abs_str = abs_path.to_str().unwrap();

        let resolver = DefaultResolver::new();
        let id = resolver.create_identifier(abs_str, None, ResolverContext::empty());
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
        let id = resolver.create_identifier("only_in_search.usda", None, ResolverContext::empty());
        assert_eq!(id, "only_in_search.usda");
        assert!(resolver.resolve(&id, ResolverContext::empty()).is_some());

        let cwd = env::current_dir().unwrap();
        assert_eq!(
            resolver.create_identifier("./missing.usda", None, ResolverContext::empty()),
            cwd.join("missing.usda").to_str().unwrap()
        );
    }

    #[test]
    fn resolver_create_identifier_anchored() {
        let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        let anchor = location(PathBuf::from(&manifest).join("src/lib.rs"));

        let resolver = DefaultResolver::new();
        let id = resolver.create_identifier("ar.rs", Some(&anchor), ResolverContext::empty());
        // The identifier should resolve relative to the anchor's directory.
        assert!(id.contains("ar.rs"));
    }

    /// A `.`-relative asset path whose target does not exist on disk, as for
    /// an in-memory layer, has its `.` components dropped, as C++
    /// `ArResolver::CreateIdentifier` drops them through `TfNormPath`. So
    /// `./sub.usda` and `sub.usda` yield the same identifier and the
    /// registry's exact-identifier lookup resolves an in-memory sublayer.
    #[test]
    fn resolver_create_identifier_dot_relative() {
        let resolver = DefaultResolver::new();
        let anchor = location(PathBuf::from("root.usda"));
        assert_eq!(
            resolver.create_identifier("./sub.usda", Some(&anchor), ResolverContext::empty()),
            resolver.create_identifier("sub.usda", Some(&anchor), ResolverContext::empty()),
            "a leading `./` normalizes away"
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

        let id = resolver.create_identifier("lib/sub.usda", Some(&anchor), ResolverContext::empty());
        assert_eq!(id, "lib/sub.usda", "a search path keeps its `/`-spelled bare form");
        assert_eq!(
            resolver.create_identifier("lib/./sub.usda", Some(&anchor), ResolverContext::empty()),
            "lib/sub.usda",
            "interior `.` segments normalize away"
        );
        let resolved = resolver
            .resolve(&id, ResolverContext::empty())
            .expect("found through the search directory");
        assert_eq!(
            Path::new(resolved.as_str()).canonicalize().unwrap(),
            library.join("lib/sub.usda").canonicalize().unwrap()
        );

        // A `./` path is file-relative: it anchors even though nothing is there.
        let dot = resolver.create_identifier("./lib/sub.usda", Some(&anchor), ResolverContext::empty());
        assert!(Path::new(&dot).is_absolute(), "file-relative path anchored: {dot}");
        assert!(resolver.resolve(&dot, ResolverContext::empty()).is_none());

        // Look-here-first: a file beside the anchor wins over the search path.
        fs::write(scene.join("lib").join("sub.usda"), "#usda 1.0\n").unwrap();
        let beside = resolver.create_identifier("lib/sub.usda", Some(&anchor), ResolverContext::empty());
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
            resolver.create_identifier(r"tex\stone.png", Some(&anchor), ResolverContext::empty()),
            "tex/stone.png",
            "a missing search path keeps its bare normalized spelling"
        );
        let colon = resolver.create_identifier("./ab:c.usda", Some(&anchor), ResolverContext::empty());
        assert!(Path::new(&colon).is_absolute(), "a longer prefix is no drive: {colon}");
        let dot = resolver.create_identifier(r".\tex\stone.png", Some(&anchor), ResolverContext::empty());
        assert!(Path::new(&dot).is_absolute(), "file-relative path anchored: {dot}");
        assert_eq!(
            dot,
            resolver.create_identifier("./tex/stone.png", Some(&anchor), ResolverContext::empty())
        );

        fs::create_dir(dir.path().join("tex")).unwrap();
        fs::write(dir.path().join("tex").join("stone.png"), b"png").unwrap();
        let expected = resolver.create_identifier("tex/stone.png", Some(&anchor), ResolverContext::empty());
        assert!(Path::new(&expected).is_absolute());
        assert_eq!(
            resolver.create_identifier(r"tex\stone.png", Some(&anchor), ResolverContext::empty()),
            expected
        );
        assert_eq!(
            resolver.create_identifier(r".\tex\stone.png", Some(&anchor), ResolverContext::empty()),
            expected
        );
    }

    #[test]
    fn backslash_search_dir() {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("tex")).unwrap();
        fs::write(dir.path().join("tex").join("stone.png"), b"png").unwrap();

        let resolver = DefaultResolver::with_search_paths([dir.path()]);
        let resolved = resolver
            .resolve(r"tex\stone.png", ResolverContext::empty())
            .expect("found in the search directory");
        assert_eq!(
            Path::new(resolved.as_str()).canonicalize().unwrap(),
            dir.path().join("tex/stone.png").canonicalize().unwrap()
        );
    }

    /// A file found under a search directory whose path is not UTF-8 has
    /// no location: a search that finds it first resolves to nothing. macOS
    /// refuses such a directory name.
    #[cfg(all(unix, not(target_os = "macos")))]
    #[test]
    fn non_utf8_unresolved() {
        let root = tempfile::tempdir().unwrap();
        let first = root.path().join(OsStr::from_bytes(b"odd\xff"));
        fs::create_dir(&first).unwrap();
        fs::write(first.join("model.usda"), b"odd").unwrap();
        let second = tempfile::tempdir().unwrap();
        fs::write(second.path().join("model.usda"), b"plain").unwrap();
        let resolver = DefaultResolver::with_search_paths([first.as_path(), second.path()]);
        assert_eq!(
            resolver.resolve("model.usda", ResolverContext::empty()),
            None,
            "the first directory holds it"
        );
    }

    /// A file named through a link keeps the link's spelling as its
    /// identifier and its location, and reads the link's target: the
    /// identifier is normalized without asking the filesystem, as C++
    /// `TfNormPath` normalizes it, and the location is where the file was
    /// found, as C++ `TfAbsPath` gives it.
    #[cfg(unix)]
    #[test]
    fn link_keeps_spelling() {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("real")).unwrap();
        fs::write(dir.path().join("real/model.usda"), b"model").unwrap();
        symlink(dir.path().join("real"), dir.path().join("link")).unwrap();
        let resolver = DefaultResolver::new();
        let anchor = location(dir.path().join("link/root.usda"));
        let identifier = resolver.create_identifier("./model.usda", Some(&anchor), ResolverContext::empty());
        assert_eq!(identifier, dir.path().join("link/model.usda").to_str().unwrap());
        let resolved = resolver
            .resolve(&identifier, ResolverContext::empty())
            .expect("the link resolves");
        assert_eq!(resolved.as_str(), identifier);
        assert_eq!(resolver.open_asset(&resolved).unwrap().read_all().unwrap(), b"model");
        assert_eq!(
            resolver.create_identifier("../real/model.usda", Some(&anchor), ResolverContext::empty()),
            dir.path().join("real/model.usda").to_str().unwrap(),
            "`..` removes the link's name"
        );
    }

    /// A search path whose `..` follows a link is looked for at its
    /// normalized location. The file the filesystem reaches from the link's
    /// target is skipped, and the search goes on to the next directory (C++
    /// `TfStringCatPaths` normalizes each candidate before probing it).
    #[cfg(unix)]
    #[test]
    fn search_link_parent() {
        let dir = tempfile::tempdir().unwrap();
        for sub in ["search", "library/sub", "second"] {
            fs::create_dir_all(dir.path().join(sub)).unwrap();
        }
        fs::write(dir.path().join("library/asset.usda"), b"library").unwrap();
        fs::write(dir.path().join("second/asset.usda"), b"second").unwrap();
        symlink(dir.path().join("library/sub"), dir.path().join("search/link")).unwrap();
        let resolver = DefaultResolver::with_search_paths([dir.path().join("search"), dir.path().join("second")]);
        assert_eq!(
            resolver.resolve("link/../asset.usda", ResolverContext::empty()),
            Some(location(dir.path().join("second/asset.usda")))
        );
    }

    /// A path anchored beside a layer is looked for normalized: a `..` after
    /// a directory that does not exist still finds the file beside the layer.
    #[test]
    fn anchored_missing_parent() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("tex.png"), b"tex").unwrap();
        let anchor = location(dir.path().join("root.usda"));
        let identifier =
            DefaultResolver::new().create_identifier("missing/../tex.png", Some(&anchor), ResolverContext::empty());
        assert_eq!(identifier, dir.path().join("tex.png").to_str().unwrap());
    }

    /// A drive-relative Windows path is absolute in the current directory of
    /// its drive, and a `..` after a drive with no root is kept, as C++
    /// `ArchNormPath` keeps it.
    #[cfg(windows)]
    #[test]
    fn drive_relative() {
        assert_eq!(
            lexically_normalize(Path::new(r"C:..\a.usda")),
            Path::new(r"C:..\a.usda")
        );
        assert_eq!(lexically_normalize(Path::new(r"C:\..\a.usda")), Path::new(r"C:\a.usda"));
        let cwd = env::current_dir().unwrap();
        // A working directory on a share has no drive to be relative to.
        let Some(drive) = cwd.to_str().unwrap().get(..2).filter(|drive| drive.ends_with(':')) else {
            return;
        };
        let relative = format!("{drive}a.usda");
        let path = host_path(&relative).unwrap();
        assert!(path.is_absolute(), "{path:?}");
        assert_eq!(path, cwd.join("a.usda"));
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
            assert_eq!(
                resolver.create_identifier(foreign, Some(&anchor), ResolverContext::empty()),
                foreign
            );
            assert_eq!(
                resolver.create_identifier(foreign, None, ResolverContext::empty()),
                foreign
            );
            assert!(
                resolver.resolve(foreign, ResolverContext::empty()).is_none(),
                "{foreign}"
            );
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

        let id = resolver.create_identifier(r"tex\stone.png", Some(&anchor), ResolverContext::empty());
        let resolved = resolver.resolve(&id, ResolverContext::empty()).expect("resolves");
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
        let package = resolver.create_identifier("packages/model.usdz", Some(&anchor), ResolverContext::empty());
        assert!(Path::new(&package).is_absolute());

        let id = resolver.create_identifier(
            r"packages\model.usdz[tex\stone.png]",
            Some(&anchor),
            ResolverContext::empty(),
        );
        assert_eq!(id, format!("{package}[tex/stone.png]"));
        let resolved = resolver
            .resolve(&id, ResolverContext::empty())
            .expect("the entry is in the archive");
        assert_eq!(resolver.open_asset(&resolved).unwrap().read_all().unwrap(), b"png");
        assert!(
            resolver
                .resolve(&format!(r"{package}[tex\stone.png]"), ResolverContext::empty())
                .is_some(),
            "the packaged path is normalized when resolving too"
        );

        assert_eq!(
            resolver.create_identifier(
                r"outer.usdz[inner.usdz[tex\stone.png]]",
                Some(&anchor),
                ResolverContext::empty()
            ),
            "outer.usdz[inner.usdz[tex/stone.png]]",
            "a missing package keeps its bare spelling around the normalized entry"
        );
        assert!(
            resolver
                .resolve(&format!("{package}[../root.usda]"), ResolverContext::empty())
                .is_none(),
            "a packaged path leading out of the package names no entry"
        );
        assert_eq!(
            resolver.create_identifier(
                r".\outer.usdz[inner.usdz[tex\stone.png]]",
                Some(&anchor),
                ResolverContext::empty()
            ),
            format!(
                "{}[inner.usdz[tex/stone.png]]",
                resolver.create_identifier("./outer.usdz", Some(&anchor), ResolverContext::empty())
            )
        );
    }

    #[test]
    fn resolver_open_asset() {
        let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        let resolver = DefaultResolver::with_search_paths([&manifest]);

        let resolved = resolver.resolve("Cargo.toml", ResolverContext::empty()).unwrap();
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

        let resolved = resolver.resolve("Cargo.toml", ResolverContext::empty()).unwrap();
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

    /// A new asset's search path is beside its anchor, else in the current
    /// working directory, where an existing asset's keeps the spelling the
    /// search directories resolve.
    #[test]
    fn new_asset_identifier() {
        let library = tempfile::tempdir().unwrap();
        fs::write(library.path().join("shared.usda"), "#usda 1.0\n").unwrap();
        let layers = tempfile::tempdir().unwrap();
        let anchor = ResolvedPath::new(layers.path().join("root.usda").to_str().unwrap());
        let resolver = DefaultResolver::with_search_paths([library.path()]);

        let existing = resolver.create_identifier("shared.usda", Some(&anchor), ResolverContext::empty());
        assert_eq!(existing, "shared.usda");
        let new = resolver.create_identifier_for_new_asset("shared.usda", Some(&anchor));
        let beside = layers.path().join("shared.usda");
        assert_eq!(Path::new(&new), beside);
        let unanchored = resolver.create_identifier_for_new_asset("shared.usda", None);
        let cwd = env::current_dir().unwrap();
        assert_eq!(Path::new(&unanchored), cwd.join("shared.usda"));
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

    /// A relative path is searched for in the search directories of the
    /// context it is resolved under, then in the resolver's own, then in the
    /// current working directory.
    #[test]
    fn context_search_order() {
        let own = tempfile::tempdir().unwrap();
        let extra = tempfile::tempdir().unwrap();
        for dir in [&own, &extra] {
            fs::write(dir.path().join("both.usda"), "#usda 1.0\n").unwrap();
        }
        fs::write(own.path().join("own.usda"), "#usda 1.0\n").unwrap();
        fs::write(extra.path().join("extra.usda"), "#usda 1.0\n").unwrap();
        fs::write(extra.path().join("Cargo.toml"), "").unwrap();
        let resolver = DefaultResolver::with_search_paths([own.path()]);
        let context = ResolverContext::new().with(DefaultResolverContext::new([extra.path()]));
        let at = file_location_of;

        assert_eq!(resolver.resolve("extra.usda", ResolverContext::empty()), None);
        assert_eq!(
            resolver.resolve("extra.usda", &context),
            at(extra.path().join("extra.usda"))
        );
        assert_eq!(
            resolver.resolve("both.usda", &context),
            at(extra.path().join("both.usda"))
        );
        assert_eq!(
            resolver.resolve("both.usda", ResolverContext::empty()),
            at(own.path().join("both.usda"))
        );
        assert_eq!(resolver.resolve("own.usda", &context), at(own.path().join("own.usda")));
        // The context's directories come before the current working
        // directory, which holds the crate's own `Cargo.toml`.
        assert_eq!(
            resolver.resolve("Cargo.toml", &context),
            at(extra.path().join("Cargo.toml"))
        );
    }

    /// The default context for an asset searches the asset's directory, and
    /// the one for an empty path searches no directory.
    #[test]
    fn default_context_for_asset() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().join("shot/root.usda");
        let context = DefaultResolver::new().create_default_context_for_asset(root.to_str().unwrap());
        assert_eq!(
            context.get::<DefaultResolverContext>(),
            Some(&DefaultResolverContext::new([dir.path().join("shot")]))
        );
        let uri = DefaultResolver::new().create_default_context_for_asset(&file_uri(&root).unwrap());
        assert_eq!(uri, context);
        assert_eq!(
            DefaultResolver::new()
                .create_default_context_for_asset("")
                .get::<DefaultResolverContext>(),
            Some(&DefaultResolverContext::default())
        );
    }
}
