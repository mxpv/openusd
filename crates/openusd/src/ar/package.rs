//! Package resolvers and package-relative paths (`Model.usdz[Geom.usd]`, C++
//! `ArPackageResolver` and `ArPackageUtils`).

use super::*;

/// A reader of one kind of package, the assets inside a package file
/// (C++ `ArPackageResolver`). A [`Dispatcher`] hands it each level of a
/// package-relative path whose package has an extension it serves.
///
/// Each call is given the resolver that opens the package itself, which for
/// a package nested in another is an entry of the package around it. A call
/// reads inside a package the dispatcher has resolved under the consumer's
/// [`ResolverContext`].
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

/// Joins a package path and an inner path into a package-relative path (C++
/// `ArJoinPackageRelativePath`). A package path that is package-relative
/// itself, a package inside another, holds the inner path in its innermost
/// bracket.
///
/// An empty path is kept between its brackets, where C++ joins it as
/// nothing: `pkg.usdz[]` names no entry, where `pkg.usdz` would name the
/// package. Brackets inside either path are not escaped, as the splits do not
/// unescape them.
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
/// assert_eq!(
///     join_package_relative_path("Outer.usdz[Inner.usdz]", "Geom.usd"),
///     "Outer.usdz[Inner.usdz[Geom.usd]]"
/// );
/// ```
pub fn join_package_relative_path(package_path: &str, packaged_path: &str) -> String {
    let at = package_path.trim_end_matches(']').len();
    format!("{}[{packaged_path}]{}", &package_path[..at], &package_path[at..])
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
pub(super) fn file_extension(path: &str) -> &str {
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
/// semantics, so this collapses `.` and `..` and always emits forward
/// slashes, the spelling [`zip::ZipArchive::by_name`] matches against (C++
/// `TfNormPath` over `TfStringCatPaths`). `dir` is the directory of the
/// anchoring inner layer (empty for a layer at the package root); `rel` is the
/// relative path it references. A `..` that climbs above the package root is
/// kept, as C++ `TfNormPath` keeps it, and the path names no entry.
///
/// ```
/// use openusd::ar::join_packaged_path;
///
/// assert_eq!(join_packaged_path("geom", "../tex/a.png"), "tex/a.png");
/// ```
pub fn join_packaged_path(dir: &str, rel: &str) -> String {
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

/// The directory part of the packaged path `path`, empty at the package's
/// root (C++ `TfGetPathName` over a packaged path).
pub fn packaged_parent(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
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

#[cfg(test)]
mod tests {
    use super::*;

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
        assert_eq!(
            join_package_relative_path("a.usdz[b.usdz[c.usdz]]", "d.usd"),
            "a.usdz[b.usdz[c.usdz[d.usd]]]",
        );
        assert_eq!(join_package_relative_path("", "Geom.usd"), "[Geom.usd]");
        assert_eq!(join_package_relative_path("Model.usdz", ""), "Model.usdz[]");
    }
}
