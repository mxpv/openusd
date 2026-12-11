//! The `file` URI scheme ([RFC 8089](https://datatracker.ietf.org/doc/html/rfc8089)):
//! the resolver that keeps it ([`FileResolver`]) and the parsing and spelling
//! of a URI.

use super::*;

/// The resolver of `file` URIs over a [`DefaultResolver`]'s files, as a
/// scheme resolver beside a primary resolver of other paths
/// ([`Resolver::scheme_resolver`]). Its identifiers and the locations it
/// resolves keep the scheme, spelled as RFC 3986 normalizes them, so the
/// dispatcher hands each back to it: a `file` URI never reaches the primary
/// resolver, whatever that one makes of the path. A path authored in a layer
/// at a `file` URI is anchored in that layer's directory.
pub struct FileResolver(pub(super) DefaultResolver);

impl FileResolver {
    /// The resolver of `file` URIs naming the files `files` reads.
    pub fn new(files: DefaultResolver) -> Self {
        Self(files)
    }

    /// The identifier of `asset_path` authored at `anchor`. A search path
    /// not beside the layer is the file the resolver under this one finds
    /// under `search`, where it is given.
    fn identify(&self, asset_path: &str, anchor: Option<&ResolvedPath>, search: Option<&ResolverContext>) -> String {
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
                let found = search
                    .filter(|_| is_search_path(asset_path) && !beside.exists())
                    .and_then(|context| self.0.resolve(asset_path, context));
                match found.as_ref().and_then(file_location) {
                    Some(found) => file_uri(&found),
                    None => uri_identifier(beside, None),
                }
            })
        };
        identifier.unwrap_or_else(|| asset_path.to_owned())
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
    /// directories and those of `context`, as that resolver's
    /// look-here-first rule has it.
    fn create_identifier(&self, asset_path: &str, anchor: Option<&ResolvedPath>, context: &ResolverContext) -> String {
        self.identify(asset_path, anchor, Some(context))
    }

    /// The identifier [`create_identifier`](Self::create_identifier) makes,
    /// with a search path beside the layer whatever the search directories
    /// hold.
    fn create_identifier_for_new_asset(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> String {
        self.identify(asset_path, anchor, None)
    }

    /// A search path, whose identifier follows what the filesystem holds
    /// beside the layer and in the search directories.
    fn is_context_dependent_path(&self, asset_path: &str) -> bool {
        self.0.is_context_dependent_path(asset_path)
    }

    fn resolve(&self, asset_path: &str, _context: &ResolverContext) -> Option<ResolvedPath> {
        let path = file_uri_host_path(asset_path)?;
        path.exists()
            .then(|| file_uri(&lexically_normalize(&path)).map(ResolvedPath::new))?
    }

    /// The URI of the file, normalized without asking the filesystem (C++
    /// `TfNormPath`).
    fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
        file_uri(&lexically_normalize(&file_uri_host_path(asset_path)?)).map(ResolvedPath::new)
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

    fn create_default_context(&self) -> ResolverContext {
        self.0.create_default_context()
    }

    fn create_default_context_for_asset(&self, asset_path: &str) -> ResolverContext {
        self.0.create_default_context_for_asset(asset_path)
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

/// The URI scheme of files
/// ([RFC 8089](https://datatracker.ietf.org/doc/html/rfc8089)).
pub(super) const FILE_SCHEME: &str = "file";

/// Whether `asset_path` is a `file` URI.
pub(super) fn is_file_uri(asset_path: &str) -> bool {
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
pub(super) fn file_uri_path(uri: &str) -> Option<PathBuf> {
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
pub(super) fn rooted(path: PathBuf) -> Option<PathBuf> {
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
pub(super) fn file_uri_host_path(uri: &str) -> Option<PathBuf> {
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
pub(super) fn file_uri_extension(uri: &str) -> Cow<'_, str> {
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

#[cfg(test)]
mod tests {
    use super::*;

    use crate::sdf::layer_registry::tests::dispatcher;
    use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};

    #[cfg(unix)]
    use std::os::unix::fs::symlink;

    use crate::ar::tests::*;

    /// A `file` URI names the file it spells, in each of its forms: it
    /// resolves there, is identified as the file's path whatever the anchor,
    /// and is a URI, not a search path.
    #[test]
    fn file_uri_forms() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("a b.usda");
        fs::write(&path, "#usda 1.0\n").unwrap();
        let resolver = DefaultResolver::new();
        let plain = resolver
            .resolve(&path.to_string_lossy(), ResolverContext::empty())
            .expect("the file resolves");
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
            assert_eq!(
                resolver.resolve(form, ResolverContext::empty()).as_ref(),
                Some(&plain),
                "{form}"
            );
            assert_eq!(
                resolver.create_identifier(form, Some(&anchor), ResolverContext::empty()),
                resolver.create_identifier(&path.to_string_lossy(), None, ResolverContext::empty()),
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
            resolver.create_identifier("file:///scene/missing.usda", Some(&anchor), ResolverContext::empty()),
            resolver.create_identifier("/scene/missing.usda", Some(&anchor), ResolverContext::empty())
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
        assert_eq!(files.create_identifier(&spelled, None, ResolverContext::empty()), uri);
        let resolved = files.resolve(&uri, ResolverContext::empty()).expect("the URI resolves");
        assert_eq!(resolved.as_str(), uri);
        assert_eq!(files.open_asset(&resolved).unwrap().read_all().unwrap(), b"#usda 1.0\n");
        assert!(files.modification_timestamp(&uri, &resolved).is_some());
        assert_eq!(
            files.create_identifier("./c.usda", Some(&resolved), ResolverContext::empty()),
            uri_of(&dir.path().join("sub dir/c.usda"))
        );
        let missing = files.create_identifier("../missing.usda", Some(&resolved), ResolverContext::empty());
        let parent = file_uri(&dir.path().join("missing.usda")).unwrap();
        assert_eq!(missing, parent, "a `..` path to no file keeps the scheme");
        let new = files
            .resolve_for_new_asset(&uri.replace("a%20b", "new"))
            .expect("a new asset has a location");
        assert!(new.as_str().starts_with("file:///"), "{new:?}");
        assert_eq!(files.in_memory_identifier(&spelled), uri);
        assert!(files.is_uri(&uri) && !files.is_context_dependent_path(&uri));
        let other = uri.replacen("file", "catalog", 1);
        assert!(
            files.resolve(&other, ResolverContext::empty()).is_none(),
            "another scheme names no file"
        );
        assert_eq!(files.create_identifier(&other, None, ResolverContext::empty()), other);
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
        assert_eq!(resolver.create_identifier(&uri, None, ResolverContext::empty()), uri);
        assert_eq!(resolver.in_memory_identifier(&uri), uri);
        let resolved = resolver
            .resolve(&uri, ResolverContext::empty())
            .expect("the file resolves");
        assert_eq!(resolved.as_str(), uri);
        assert_eq!(resolver.open_asset(&resolved).unwrap().read_all().unwrap(), b"tile");
        assert!(resolver.modification_timestamp(&uri, &resolved).is_some());
        let packaged = dir.path().join("pkg.usdz[a.usda]");
        let plain = DefaultResolver::new();
        assert_eq!(
            plain.create_identifier(&packaged.to_string_lossy(), None, ResolverContext::empty()),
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

    /// A new asset at a `file` URI whose `..` follows a link is placed beside
    /// the link: the `..` removes the link's name, as C++ `TfNormPath`
    /// removes it.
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
        assert_eq!(new.as_str(), file_uri(&base.join("work/new.usda")).unwrap());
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
        let root = files
            .resolve(&uri_of(&dir.path().join("shot/root.usda")), ResolverContext::empty())
            .unwrap();
        assert_eq!(
            files.create_identifier("look.usda", Some(&root), ResolverContext::empty()),
            uri_of(&dir.path().join("lib/look.usda"))
        );
        let shot = dir.path().join("shot");
        assert_eq!(
            files.create_identifier("./look.usda", Some(&root), ResolverContext::empty()),
            file_uri(&shot.join("look.usda")).unwrap()
        );
        fs::write(
            shot.join("look.usda"),
            "#usda 1.0
",
        )
        .unwrap();
        assert_eq!(
            files.create_identifier("look.usda", Some(&root), ResolverContext::empty()),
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
            files.create_identifier("file:///scene/a.usda", Some(&anchor), ResolverContext::empty()),
            format!("file://{root}/scene/a.usda")
        );
        let native = ResolvedPath::new(format!("{}/shots/root.usda", &root[root.len().min(1)..]));
        assert_eq!(
            files.create_identifier("file:///scene/a.usda", Some(&native), ResolverContext::empty()),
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
        let identifier = files.create_identifier("a[1]", Some(&anchor), ResolverContext::empty());
        assert_eq!(identifier, uri_of(&search.path().join("a[1]")));
        assert!(files.resolve(&identifier, ResolverContext::empty()).is_some());
        assert!(files.is_context_dependent_path("a[1]"));
    }

    /// A file a link names is identified by the link's path, as C++ does,
    /// though the link's target would read as a package-relative path, and
    /// the identifier reads the target.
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
            let identifier = resolver.create_identifier(&path, None, ResolverContext::empty());
            assert_eq!(identifier, base.join("friendly").to_str().unwrap(), "{path}");
            let resolved = resolver
                .resolve(&identifier, ResolverContext::empty())
                .expect("the identifier resolves");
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
        let resolved = dispatcher
            .resolve(&uri, ResolverContext::empty())
            .expect("the URI resolves");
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
            assert!(resolver.resolve(uri, ResolverContext::empty()).is_none(), "{uri}");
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

    /// A search path authored in a layer at a `file` URI, beside a primary
    /// resolver that would take the path for its own, is identified by the
    /// [`FileResolver`] as the file a search directory of the context holds,
    /// and resolves and opens there. The primary resolver is never asked,
    /// and under the empty context the path names the missing file beside
    /// the layer.
    #[test]
    fn file_uri_context_search() {
        /// A primary resolver that resolves every path, counting what it is
        /// asked.
        struct Primary(Arc<AtomicUsize>);

        impl Resolver for Primary {
            fn create_identifier(&self, asset_path: &str, _: Option<&ResolvedPath>, _: &ResolverContext) -> String {
                self.0.fetch_add(1, AtomicOrdering::Relaxed);
                asset_path.to_owned()
            }

            fn resolve(&self, asset_path: &str, _: &ResolverContext) -> Option<ResolvedPath> {
                self.0.fetch_add(1, AtomicOrdering::Relaxed);
                Some(ResolvedPath::new(asset_path))
            }

            fn resolve_for_new_asset(&self, asset_path: &str) -> Option<ResolvedPath> {
                Some(ResolvedPath::new(asset_path))
            }

            fn open_asset(&self, _: &ResolvedPath) -> io::Result<Box<dyn Asset>> {
                Err(io::ErrorKind::NotFound.into())
            }

            fn open_asset_for_write(&self, _: &ResolvedPath) -> io::Result<Box<dyn AssetWrite>> {
                Err(io::ErrorKind::Unsupported.into())
            }
        }

        let dir = tempfile::tempdir().unwrap();
        for sub in ["shot", "lib"] {
            fs::create_dir(dir.path().join(sub)).unwrap();
        }
        fs::write(dir.path().join("shot/root.usda"), "#usda 1.0\n").unwrap();
        fs::write(dir.path().join("lib/look.usda"), "#usda 1.0\n").unwrap();
        let asked = Arc::new(AtomicUsize::new(0));
        let resolver = Dispatcher::new(
            Box::new(Primary(Arc::clone(&asked))),
            vec![Box::new(DefaultResolver::new())],
            &[],
        )
        .unwrap();
        let context = ResolverContext::new().with(DefaultResolverContext::new([dir.path().join("lib")]));
        let root = ResolvedPath::new(uri_of(&dir.path().join("shot/root.usda")));

        let identifier = resolver.create_identifier("look.usda", Some(&root), &context);
        assert_eq!(identifier, uri_of(&dir.path().join("lib/look.usda")));
        let resolved = resolver
            .resolve(&identifier, &context)
            .expect("the file is in the search directory");
        assert_eq!(resolved.as_str(), identifier);
        let bytes = resolver.open_asset(&resolved).unwrap().read_all().unwrap();
        assert_eq!(&*bytes, b"#usda 1.0\n");

        let empty = ResolverContext::new();
        let beside = resolver.create_identifier("look.usda", Some(&root), &empty);
        let shot = dir.path().join("shot");
        assert_eq!(beside, file_uri(&shot.join("look.usda")).unwrap());
        assert_eq!(resolver.resolve(&beside, &empty), None);
        assert_eq!(asked.load(AtomicOrdering::Relaxed), 0);
    }
}
