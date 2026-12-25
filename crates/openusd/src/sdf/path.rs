use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hash, Hasher};
use std::ops::Deref;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, LazyLock};
use std::{cmp, convert::Infallible, fmt, iter, str::FromStr};

use rustc_hash::FxBuildHasher;

/// Parses `str` into a validated [`Path`] — the terse form of [`Path::new`].
#[inline]
pub fn path(str: impl AsRef<str>) -> Result<Path, PathParseError> {
    let path = str.as_ref();
    Path::new(path)
}

/// Bound alias for path parameters: any argument convertible into a [`Path`]
/// via [`TryInto`] whose failure converts into a [`PathParseError`].
/// Blanket-implemented, so [`Path`], `&Path`, `&str`, and `String` all
/// satisfy it; a third-party type opts in by implementing `TryFrom<T> for
/// Path`.
pub trait IntoPath: TryInto<Path, Error: Into<PathParseError>> {}

impl<T: TryInto<Path, Error: Into<PathParseError>>> IntoPath for T {}

/// Converts a path argument into an owned [`Path`], surfacing the parse
/// error. The single conversion point the crate's generic
/// [`IntoPath`] parameters funnel through.
pub fn try_into_path(path: impl IntoPath) -> Result<Path, PathParseError> {
    path.try_into().map_err(Into::into)
}

/// `SdfPath` implementation.
///
/// # Syntax
/// - Two separators are used between parts of a path. A slash ("/")
///   following an identifier is used to introduce a namespace child.
/// - A period (".") following an identifier is used to introduce a property.
/// - A property may also have several non-sequential colons (':') in its name
///   to provide a rudimentary namespace within properties but may not end or
///   begin with a colon.
/// - Brackets ("[" and "]") are used to indicate relationship target paths for
///   relational attributes.
///
/// Parsing via [`Path::new`] (or [`FromStr`]) validates this grammar and
/// rejects malformed text with a [`PathParseError`]. The empty path is not
/// parseable; construct it with [`Path::default`].
///
/// Clones share the path's text, as C++ `SdfPath` copies share one pooled
/// path node, and the empty and absolute root paths share one text each
/// however they are reached.
///
/// A path hashes as a single `u64`, which [`FxBuildHasher`] computes from its
/// text when the path is made. That hasher has no key, and texts can be
/// chosen whose hashes collide. Such paths collide in every hash map or set
/// keyed by paths, whatever hasher it uses.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Path {
    path: Arc<Text>,
}

// TODO(perf): the word is already a finished hash; a pass-through hasher
// would skip mixing it again on every lookup.
/// The hasher for maps keyed by [`Path`] or `&Path`. A path writes the hash
/// it already holds, and a lookup mixes that one word.
pub type PathHasher = FxBuildHasher;

/// A map keyed by [`Path`], hashed with [`PathHasher`].
pub type PathMap<V> = HashMap<Path, V, PathHasher>;

/// A set of [`Path`]s, hashed as a [`PathMap`] is.
pub type PathSet = HashSet<Path, PathHasher>;

/// The text of the empty path, shared by every [`Path::default`].
static EMPTY: LazyLock<Arc<Text>> = LazyLock::new(|| Arc::new(Text::new(String::new())));

/// The text of the absolute root path, shared by every [`Path::abs_root`].
static ABS_ROOT: LazyLock<Arc<Text>> = LazyLock::new(|| Arc::new(Text::new(String::from("/"))));

/// A path's shared text, its hash and its prim element count.
///
/// Clones of a [`Path`] share one `Text`, whose hash is computed once, when
/// the path is made. A path keying several maps, or one map many times, does
/// not read its text again to hash it. Equality and ordering compare the text.
/// The count is shared by every clone too.
struct Text {
    text: Box<str>,
    /// The text's hash under the unkeyed [`FxBuildHasher`]. Equal texts in
    /// separate allocations hash alike.
    hash: u64,
    /// The path's [`prim_element_count`](Path::prim_element_count), counted
    /// on first use or carried over from the parent by
    /// [`append_child`](Path::append_child), or [`UNCOUNTED`] before.
    prim_elements: AtomicU32,
}

// A `Text` fits in 32 bytes, so on a 64-bit target a path's `Arc` allocation
// is 48 bytes.
const _: () = assert!(size_of::<Text>() <= 32);

/// The [`Text::prim_elements`] of a path not yet counted.
const UNCOUNTED: u32 = u32::MAX;

impl Default for Path {
    /// The empty path.
    fn default() -> Self {
        Path { path: EMPTY.clone() }
    }
}

impl fmt::Display for Path {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.path)
    }
}

#[cfg(feature = "serde")]
impl serde::Serialize for Path {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.as_str().serialize(serializer)
    }
}

#[cfg(feature = "serde")]
impl<'de> serde::Deserialize<'de> for Path {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        // The empty path is a valid `Path` value (e.g. a `Reference` with no
        // prim path serializes to `""`), so round-tripping accepts it.
        if text.is_empty() {
            return Ok(Path::default());
        }
        Path::try_from(text).map_err(serde::de::Error::custom)
    }
}

/// Error produced when a string fails to parse as a [`Path`].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("invalid path {input:?}: {reason} (at byte {offset})")]
pub struct PathParseError {
    /// The offending path string.
    pub input: String,
    /// Byte offset in [`input`](Self::input) where the problem sits.
    pub offset: usize,
    /// What the string violates.
    pub reason: &'static str,
}

impl From<Infallible> for PathParseError {
    fn from(error: Infallible) -> Self {
        match error {}
    }
}

impl FromStr for Path {
    type Err = PathParseError;

    fn from_str(s: &str) -> Result<Path, Self::Err> {
        Path::validate(s)?;
        Ok(Path::from_text(s.to_owned()))
    }
}

/// Why a relative path has no absolute form at an anchor.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Unanchored {
    /// The path climbs above the pseudo-root.
    AboveRoot,
    /// The path names a property of the pseudo-root, which [`Path`] does not
    /// represent.
    Unrepresentable,
}

impl Path {
    /// Parses `path`, validating it against the path grammar described on
    /// the type. The empty path is not parseable; construct it with
    /// [`Path::default`].
    pub fn new(path: &str) -> Result<Self, PathParseError> {
        Path::from_str(path)
    }

    /// The absolute root path `/` (pseudo-root).
    #[inline]
    pub fn abs_root() -> Path {
        Path { path: ABS_ROOT.clone() }
    }

    /// Wraps already-validated `text`.
    fn from_text(text: String) -> Path {
        Path {
            path: Arc::new(Text::new(text)),
        }
    }

    /// Takes `path` without validating it, like
    /// [`from_str_unchecked`](Self::from_str_unchecked), for text a caller
    /// already assembled in an owned `String`.
    pub(crate) fn from_string_unchecked(path: String) -> Path {
        match path.as_str() {
            "" | "/" => Path::from_str_unchecked(&path),
            _ => {
                debug_assert!(
                    Path::validate(&path).is_ok(),
                    "from_string_unchecked on invalid path {path:?}"
                );
                Path::from_text(path)
            }
        }
    }

    /// Wraps `path` without validating it — the fast path for strings a
    /// derivation method recombined from already-validated paths. External
    /// input must go through [`Path::new`].
    pub(crate) fn from_str_unchecked(path: &str) -> Path {
        // Derivations of the empty path (e.g. `prim_path()` of `.bar`)
        // legitimately produce `""`, which `validate` rejects.
        debug_assert!(
            path.is_empty() || Path::validate(path).is_ok(),
            "from_str_unchecked on invalid path {path:?}"
        );
        match path {
            "" => Path::default(),
            "/" => Path::abs_root(),
            _ => Path::from_text(path.to_owned()),
        }
    }

    #[inline]
    pub fn is_abs(&self) -> bool {
        self.path.starts_with('/')
    }

    /// Returns `true` if this is the absolute root path `/` (pseudo-root).
    #[inline]
    pub fn is_abs_root(&self) -> bool {
        self.as_str() == "/"
    }

    /// Whether this path's prim is a root prim — a direct child of the
    /// pseudo-root (`/Foo`, or a property of one like `/Foo.attr`): it has exactly
    /// one prim component, so its only namespace ancestor is the absolute root.
    #[inline]
    pub fn is_root_prim(&self) -> bool {
        self.prim_element_count() == 1
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.path.is_empty()
    }

    /// Appends the property `property` to this prim, variant-selection or
    /// target path (C++ `SdfPath::AppendProperty`, and
    /// `SdfPath::AppendRelationalAttribute` on a target). `property` is a
    /// namespaced name, which may hold dots (`foo.bar`) unless its last
    /// segment is `expression`, which would name the expression of the
    /// property before it. A property of the reflexive `.` is `.name`, and
    /// one of a `..` anchor is `../.name`, as C++ builds them.
    pub fn append_property(&self, property: impl AsRef<str>) -> Result<Path, PathParseError> {
        let property = property.as_ref();
        let text = match self.as_str() {
            "." => [".", property].concat(),
            anchor if anchor.ends_with("..") => [anchor, "/.", property].concat(),
            owner => separated(owner, '.', property),
        };
        let name = text.len() - property.len();
        let fail = |offset, reason| {
            Err(PathParseError {
                input: text.clone(),
                offset,
                reason,
            })
        };
        if self.is_property() {
            return fail(0, "cannot append a property to a property path");
        }
        // The pseudo-root and the empty path cannot own properties;
        // appending to them would build an unparseable path like `/.foo`.
        if self.is_empty() || self.is_abs_root() {
            return fail(0, "path cannot own properties");
        }
        if !Path::is_valid_namespace_identifier(property) {
            return fail(name, "property name is not a valid namespaced identifier");
        }
        if let Some((_, "expression")) = property.rsplit_once('.') {
            return fail(
                text.len() - "expression".len(),
                "a dotted property name ending in `expression` names an expression",
            );
        }
        Ok(Path::from_text(text))
    }

    /// Appends the prim `name` under this path (C++ `SdfPath::AppendChild`):
    /// after a `/`, or directly after a variant selection (`/A{v=s}B`). `name`
    /// must be an identifier, and this path the pseudo-root, a prim, a
    /// variant selection or the reflexive `.`, which gives `name` itself.
    pub fn append_child(&self, name: impl AsRef<str>) -> Result<Path, PathParseError> {
        let name = name.as_ref();
        if self.is_empty() || self.has_property_part() {
            return Err(PathParseError {
                input: self.as_str().to_owned(),
                offset: 0,
                reason: "path cannot own children",
            });
        }
        let text = self.join(name);
        if let Err((offset, reason)) = validate_identifier(&text, &text[text.len() - name.len()..]) {
            return Err(PathParseError {
                offset,
                input: text,
                reason,
            });
        }
        let child = Path::from_string_unchecked(text);
        // Under an absolute path the child holds one prim element more.
        let counted = self.path.prim_elements.load(Ordering::Relaxed);
        if self.is_abs() && counted != UNCOUNTED {
            child.path.prim_elements.store(counted + 1, Ordering::Relaxed);
        }
        Ok(child)
    }

    /// Appends `path` (parsed if given as a string) under this path (C++
    /// `SdfPath::AppendPath`), joined as [`append_child`](Self::append_child)
    /// joins a name. Appending an absolute path, the empty path on either
    /// side, or anything to a property or target path, is an error.
    pub fn append_path(&self, path: impl TryInto<Path, Error: Into<PathParseError>>) -> Result<Path, PathParseError> {
        let append: Path = try_into_path(path)?;

        if self.is_empty() {
            return Err(PathParseError {
                input: String::new(),
                offset: 0,
                reason: "cannot append to the empty path",
            });
        }
        if append.is_empty() {
            return Err(PathParseError {
                input: self.as_str().to_owned(),
                offset: self.as_str().len(),
                reason: "cannot append the empty path",
            });
        }

        if append.is_abs() {
            return Err(PathParseError {
                input: append.path.to_string(),
                offset: 0,
                reason: "cannot append an absolute path",
            });
        }

        if self.has_property_part() {
            return Err(PathParseError {
                input: self.path.to_string(),
                offset: self.path.rfind('.').unwrap_or(0),
                reason: "cannot append a path to a property or target path",
            });
        }

        if append.as_str() == "." {
            return Ok(self.clone());
        }

        // The reflexive base is the identity anchor: appending to `.` yields
        // the argument itself (C++ `SdfPath::AppendPath` on the reflexive
        // relative path).
        if self.as_str() == "." {
            return Ok(append);
        }

        // A `.`-anchored argument (a `..` step or a property-relative `.attr`)
        // cannot attach under a prim namespace; the concatenation would not be
        // a valid path.
        if append.as_str().starts_with('.') {
            return Err(PathParseError {
                input: append.path.to_string(),
                offset: 0,
                reason: "cannot append a `.`-anchored path under a prim path",
            });
        }

        Ok(Path::from_text(self.join(append.as_str())))
    }

    /// The text of the prim namespace `tail` under this path: `tail` itself
    /// under `.`, after the `/` of the pseudo-root, directly after a variant
    /// selection (`/A{v=s}B`, as C++ `SdfPath::AppendChild` builds it), and
    /// after a `/` anywhere else.
    pub(crate) fn join(&self, tail: &str) -> String {
        match self.as_str() {
            "." => tail.to_owned(),
            parent if parent == "/" || self.is_variant_selection() => [parent, tail].concat(),
            parent => separated(parent, '/', tail),
        }
    }

    /// Whether this path carries a property tail (C++ `SdfPath`'s property
    /// part): a property, or a target, relational attribute or mapper path
    /// built on one. Such a path owns no prims or variant selections.
    pub(crate) fn has_property_part(&self) -> bool {
        self.is_property() || self.path.ends_with(']')
    }

    pub fn is_property(&self) -> bool {
        let pos = match self.path.rfind('.') {
            Some(index) => index,
            // No dot, not a property path
            None => return false,
        };

        // The final dot must be followed by a valid property name: identifier
        // characters plus `:` for namespaced properties like
        // `primvars:displayColor` — the same alphabet the path validator
        // accepts. A tail carrying structural characters (`}`, `]`) belongs to
        // a variant selection or target path, not a property.
        is_property_name(&self.path[pos + 1..])
    }

    /// Returns `true` if this path's final component is a variant selection,
    /// e.g. `/Prim{set=sel}` — as opposed to a prim, property, or the root.
    ///
    /// Mirrors C++ `SdfPath::IsPrimVariantSelectionPath`. A variant selection
    /// path identifies a variant spec, not a prim, so it is not a valid target
    /// for prim authoring.
    pub fn is_variant_selection(&self) -> bool {
        self.path.ends_with('}')
    }

    /// Returns the set and selection of the `{set=sel}` that ends this path,
    /// the selection empty for a variant-set path (`/Prim{set=}`), or `None`
    /// when the path ends in anything else. Mirrors C++
    /// `SdfPath::GetVariantSelection`. Reads only the end of the text.
    ///
    /// ```text
    /// "/A{v=x}"   -> Some(("v", "x"))
    /// "/A{v=}"    -> Some(("v", ""))
    /// "/A{v=x}B"  -> None
    /// ```
    pub fn variant_selection(&self) -> Option<(&str, &str)> {
        let body = self.path.strip_suffix('}')?;
        body[body.rfind('{')? + 1..].split_once('=')
    }

    /// Whether this prim or variant-selection path holds a selection for
    /// variant set `set` at any level.
    pub(crate) fn selects(&self, set: &str) -> bool {
        let mut selections = self.path.split('{').skip(1);
        selections.any(|text| text.split_once('=').is_some_and(|(name, _)| name == set))
    }

    /// Returns `true` if this path names a prim.
    ///
    /// Mirrors C++ `SdfPath::IsPrimPath`: true for an absolute or relative prim
    /// path and for the relative anchors `.` and `..`, which C++ builds as prim
    /// nodes; false for the pseudo-root, a variant selection, and every path
    /// carrying a property tail — a property, a relationship target, a
    /// relational attribute, a mapper.
    ///
    /// Decided by the final [`PathComponent`], so a tail the simpler predicates
    /// do not model still classifies correctly: `/A.rel[/Target]` leaves a
    /// remainder the prim-chain grammar cannot consume, and so is not a prim
    /// path.
    pub fn is_prim(&self) -> bool {
        // The relative anchors: `.`, and a `..(/..)*` run with nothing after it.
        if self.as_str() == "." || (!self.path.is_empty() && self.path.split('/').all(|seg| seg == "..")) {
            return true;
        }
        // Strip the anchor the grammar allows ahead of the prim chain, then ask
        // the prim-chain iterator what the last component was. A non-empty
        // remainder means a property tail the chain could not consume.
        let mut rest = self.as_str();
        if let Some(after) = rest.strip_prefix('/') {
            rest = after;
        } else {
            while let Some(after) = rest.strip_prefix("../") {
                rest = after;
            }
        }
        let mut components = PathComponents::over(rest);
        let last = components.by_ref().last();
        components.remainder().is_empty() && matches!(last, Some(PathComponent::Prim(_)))
    }

    /// Returns `true` if this path names a property directly on a prim (C++
    /// `SdfPath::IsPrimPropertyPath`): `/A.attr`, `/A{v=s}.attr`, or the
    /// relative `.attr` and `../.attr`. A target path (`/A.rel[/T]`) and a
    /// relational attribute (`/A.rel[/T].attr`) are not.
    pub fn is_prim_property(&self) -> bool {
        matches!(self.last_element(), Some(PathElement::Property(_)))
    }

    /// Whether this path names a relationship target or an attribute
    /// connection (`/A.rel[/T]`, C++ `SdfPath::IsTargetPath`).
    pub fn is_target(&self) -> bool {
        matches!(self.last_element(), Some(PathElement::Target(_)))
    }

    /// Whether this path names an attribute on a relationship target
    /// (`/A.rel[/T].w`, C++ `SdfPath::IsRelationalAttributePath`).
    pub fn is_relational_attribute(&self) -> bool {
        matches!(self.last_element(), Some(PathElement::RelationalAttribute(_)))
    }

    /// Whether this path names a connection mapper (`/A.attr.mapper[/T]`,
    /// C++ `SdfPath::IsMapperPath`). `/A.mapper[/T]` is a target of the
    /// property `mapper`.
    pub fn is_mapper(&self) -> bool {
        matches!(self.last_element(), Some(PathElement::Mapper(_)))
    }

    /// Whether this path names a mapper argument (`/A.attr.mapper[/T].k`,
    /// C++ `SdfPath::IsMapperArgPath`).
    pub fn is_mapper_arg(&self) -> bool {
        matches!(self.last_element(), Some(PathElement::MapperArg(_)))
    }

    /// Whether this path names a property's expression (`/A.attr.expression`,
    /// C++ `SdfPath::IsExpressionPath`).
    pub fn is_expression(&self) -> bool {
        matches!(self.last_element(), Some(PathElement::Expression))
    }

    /// Appends `[target]` to this property path, naming the relationship
    /// target or attribute connection for `target` (C++
    /// `SdfPath::AppendTarget`). This path must be a prim property or a
    /// relational attribute, and `target` must not be empty.
    pub fn append_target(&self, target: &Path) -> Result<Path, PathParseError> {
        if target.is_empty() {
            return Err(self.refused("a target cannot be the empty path"));
        }
        self.append_to_property(&["[", target.as_str(), "]"])
    }

    /// Appends `.mapper[target]` to this property path, naming the connection
    /// mapper for `target` (C++ `SdfPath::AppendMapper`). This path must be a
    /// prim property or a relational attribute, and `target` must not be
    /// empty.
    pub fn append_mapper(&self, target: &Path) -> Result<Path, PathParseError> {
        if target.is_empty() {
            return Err(self.refused("a mapper target cannot be the empty path"));
        }
        self.append_to_property(&[".mapper[", target.as_str(), "]"])
    }

    /// Appends `.expression` to this property path, naming its expression
    /// (C++ `SdfPath::AppendExpression`). This path must be a prim property
    /// or a relational attribute.
    pub fn append_expression(&self) -> Result<Path, PathParseError> {
        self.append_to_property(&[".expression"])
    }

    /// Appends the attribute `name` to this target path, naming a relational
    /// attribute (C++ `SdfPath::AppendRelationalAttribute`): `/A.rel[/T]`
    /// becomes `/A.rel[/T].name`. `name` is a property name, `:`-namespaced
    /// identifiers with no `.`.
    pub fn append_relational_attribute(&self, name: impl AsRef<str>) -> Result<Path, PathParseError> {
        let name = name.as_ref();
        if !self.is_target() {
            return Err(self.refused("only a target path takes a relational attribute"));
        }
        self.append_name(name, validate_property_name)
    }

    /// Appends the argument `name` to this mapper path (C++
    /// `SdfPath::AppendMapperArg`): `/A.attr.mapper[/T]` becomes
    /// `/A.attr.mapper[/T].name`. `name` is an identifier.
    pub fn append_mapper_arg(&self, name: impl AsRef<str>) -> Result<Path, PathParseError> {
        let name = name.as_ref();
        if !self.is_mapper() {
            return Err(self.refused("only a mapper path takes an argument"));
        }
        self.append_name(name, validate_identifier)
    }

    /// Appends the element text `element` [`element_text`](Self::element_text)
    /// gives (`Name`, `.name`, `{set=sel}`, `[target]`, `.mapper[target]`,
    /// `.expression`) to this path, as C++ `SdfPath::AppendElementToken`
    /// does. A property tail element is appended as written and the result
    /// validated, so it reads as [`last_element`](Self::last_element) reads
    /// it: a `.name` is a mapper argument on a mapper, a relational attribute
    /// on a target and a property anywhere else, dots and all. The result
    /// must have this path as its parent.
    pub(crate) fn append_element(&self, element: &str) -> Result<Path, PathParseError> {
        if element.starts_with('{') {
            return self.append_variant_segment(element);
        }
        if !element.starts_with(['.', '[']) {
            return self.append_child(element);
        }
        let path = Path::try_from([self.as_str(), element].concat())?;
        if path.split().and_then(|split| split.parent) != Some(self.path.len()) {
            return Err(PathParseError {
                input: path.as_str().to_owned(),
                offset: self.path.len(),
                reason: "the appended element reads as another element of the path",
            });
        }
        Ok(path)
    }

    /// This path with the target in each of its brackets replaced by what
    /// `map` gives for it, or the first error `map` gives. `Ok(None)` when
    /// the result is no path. A nested target is the bracketed target's own,
    /// which `map` handles.
    pub(crate) fn map_targets<E>(&self, map: &dyn Fn(&Path) -> Result<Path, E>) -> Result<Option<Path>, E> {
        let text = self.as_str();
        if !text.contains('[') {
            return Ok(Some(self.clone()));
        }
        let mut out = String::with_capacity(text.len());
        let (mut copied, mut at) = (0, 0);
        while let Some(open) = text[at..].find('[').map(|open| at + open) {
            let Some(close) = closing_bracket(text, open) else {
                return Ok(None);
            };
            let target = map(&Path::from_str_unchecked(&text[open + 1..close]))?;
            out.push_str(&text[copied..=open]);
            out.push_str(target.as_str());
            (copied, at) = (close, close + 1);
        }
        out.push_str(&text[copied..]);
        Ok(Path::try_from(out).ok())
    }

    /// This path mapped by `map`, the target in each of its brackets mapped
    /// the same way, a nested one included, and stripped of variant
    /// selections, which a target path never carries; `None` when `map`
    /// gives none for one of them.
    pub(crate) fn map_with_targets(&self, map: &dyn Fn(&Path) -> Option<Path>) -> Option<Path> {
        map(self)?
            .map_targets(&|target| {
                let mapped = target.map_with_targets(map).ok_or(())?;
                Ok::<_, ()>(mapped.strip_variant_selections())
            })
            .ok()?
    }

    /// This path with `old_prefix` replaced by `new_prefix`, in it and in
    /// the target in each of its brackets, a path outside `old_prefix` kept
    /// as it is: C++ `SdfPath::ReplacePrefix` with `fixTargetPaths`.
    pub(crate) fn reroot(&self, old_prefix: &Path, new_prefix: &Path) -> Path {
        let outer = self
            .replace_prefix(old_prefix, new_prefix)
            .unwrap_or_else(|| self.clone());
        match outer.map_targets(&|target| Ok::<_, Infallible>(target.reroot(old_prefix, new_prefix))) {
            Ok(Some(rerooted)) => rerooted,
            _ => outer,
        }
    }

    /// Appends the pieces of `suffix` to this path, which must be a prim
    /// property or a relational attribute, and validates the result: the
    /// shared tail of the builders of what a property holds.
    fn append_to_property(&self, suffix: &[&str]) -> Result<Path, PathParseError> {
        if !self.ends_in_property() {
            return Err(self.refused("only a property path holds targets, mappers and expressions"));
        }
        let path = Path::try_from(
            iter::once(self.as_str())
                .chain(suffix.iter().copied())
                .collect::<String>(),
        )?;
        // A dotted property name can make the appended text read as another
        // element: `/A.foo.mapper` with a target appended is a mapper of
        // `/A.foo`.
        if path.split().and_then(|split| split.parent) != Some(self.path.len()) {
            return Err(PathParseError {
                input: path.as_str().to_owned(),
                offset: self.path.len(),
                reason: "the appended element reads as another element of the path",
            });
        }
        Ok(path)
    }

    /// Whether this path ends in a prim property or a relational attribute
    /// (C++ `SdfPath::IsPropertyPath`), what targets, mappers and expressions
    /// belong to.
    fn ends_in_property(&self) -> bool {
        matches!(
            self.last_element(),
            Some(PathElement::Property(_) | PathElement::RelationalAttribute(_))
        )
    }

    /// Appends `.name` to this path once `validate` accepts `name`, reporting
    /// a refused name in the path the append would have built.
    fn append_name(&self, name: &str, validate: fn(&str, &str) -> Result<(), Invalid>) -> Result<Path, PathParseError> {
        let text = separated(self.as_str(), '.', name);
        if let Err((offset, reason)) = validate(&text, &text[text.len() - name.len()..]) {
            return Err(PathParseError {
                input: text,
                offset,
                reason,
            });
        }
        Ok(Path::from_text(text))
    }

    /// The error refusing to append to this path, reported alone.
    fn refused(&self, reason: &'static str) -> PathParseError {
        PathParseError {
            input: self.as_str().to_owned(),
            offset: 0,
            reason,
        }
    }

    /// Returns the variant set name of the deepest `{set=sel}` (or `{set=}`)
    /// selection in this path — `"set"` for both `/Prim{set=sel}` and the bare
    /// variant-set path `/Prim{set=}`. `None` when the path carries no variant
    /// selection.
    pub fn variant_set_name(&self) -> Option<&str> {
        self.components()
            .filter_map(|component| match component {
                PathComponent::Variant { set, .. } => Some(set),
                PathComponent::Prim(_) => None,
            })
            .last()
    }

    /// Returns `true` if any component of this path's own prim chain is a
    /// variant selection, e.g. both `/Prim{set=sel}` and `/Prim{set=sel}/Child`
    /// — including on a relative path (`../A{v=x}`).
    ///
    /// Mirrors C++ `SdfPath::ContainsPrimVariantSelection`. Unlike
    /// [`is_variant_selection`](Self::is_variant_selection),
    /// which only inspects the final component, this finds a selection embedded
    /// anywhere in the prim chain. A `{` inside a bracketed target component
    /// (`/A.rel[/T{v=x}]`) belongs to the embedded target path and does not
    /// count, matching
    /// [`strip_variant_selections`](Self::strip_variant_selections).
    pub fn has_variant_selection(&self) -> bool {
        // In a well-formed path a `{` outside a target bracket can only open a
        // `{set=sel}` segment, so a depth-0 scan decides without parsing
        // components (which relative `..` prefixes would stop short).
        let mut depth = 0usize;
        for byte in self.path.bytes() {
            match byte {
                b'[' => depth += 1,
                b']' => depth = depth.saturating_sub(1),
                b'{' if depth == 0 => return true,
                _ => {}
            }
        }
        false
    }

    pub fn prim_path(&self) -> Path {
        self.prefix(self.prim_len())
    }

    /// The nearest prim at or above this path, past every variant selection
    /// its prim part ends in (C++ `SdfPath::GetPrimPath`): `/A{v=s}.attr`
    /// gives `/A`, and `/A{v=s}B.attr` gives `/A{v=s}B`. Where a property
    /// follows the selection, [`prim_path`](Self::prim_path) keeps it, giving
    /// `/A{v=s}` for `/A{v=s}.attr`.
    pub fn nearest_prim_path(&self) -> Path {
        let mut len = self.prim_len();
        while self.path[..len].ends_with('}')
            && let Some(open) = self.path[..len].rfind('{')
        {
            len = open;
        }
        self.prefix(len)
    }

    /// The first `len` bytes of this path as a path of their own, sharing
    /// this one's text when `len` covers all of it.
    fn prefix(&self, len: usize) -> Path {
        if len == self.path.len() {
            return self.clone();
        }
        Path::from_str_unchecked(&self.path[..len])
    }

    /// Whether this path and `other` name the same [`prim_path`](Self::prim_path),
    /// compared without building either.
    pub(crate) fn same_prim(&self, other: &Path) -> bool {
        self.path[..self.prim_len()] == other.path[..other.prim_len()]
    }

    /// The byte length of this path's [`prim_path`](Self::prim_path) prefix,
    /// found without building it.
    fn prim_len(&self) -> usize {
        // Split at the last slash outside a `[..]` target, which may itself be
        // an absolute path: "/A/B/C.foo[/T].bar:baz" becomes "/A/B" and
        // "C.foo[/T].bar:baz".
        let Some((before, after)) = rsplit_outside_targets(&self.path) else {
            // Relative single segment (no slash): strip a trailing property or
            // variant selection. `is_property` separates `Foo.bar` from a
            // relative `..`, which has no property tail and is its own prim.
            if self.is_property()
                && let Some(dot) = find_component_dot(&self.path)
            {
                return dot;
            }
            if self.path.ends_with('}')
                && let Some(open) = self.path.rfind('{')
            {
                return open;
            }
            return self.path.len();
        };

        // For cases like ../.foo[target].bar, just return ..
        if after.starts_with('.') {
            return before.len();
        }

        // Strip the trailing variant selection, keeping any earlier variants on
        // the same component: "/A/B/C{set=sel}" => "/A/B/C" and a nested
        // "/A{x=y}B{p=q}" => "/A{x=y}B" (the last `{` opens the trailing variant).
        if after.ends_with('}')
            && let Some(pos) = after.rfind('{')
        {
            return before.len() + pos + 1;
        }

        match find_component_dot(after) {
            // Everything up to the first dot.
            Some(first_dot) => before.len() + first_dot + 1,
            // No dots found, so we have a prim path
            None => self.path.len(),
        }
    }

    /// Returns the property portion of this path — the trailing segment after
    /// the owning prim, beginning with `.` (e.g. `.radius` in `/Light.radius`,
    /// `.foo[/T].bar` for a target/namespaced property). Empty for a prim
    /// (non-property) path.
    pub fn property_suffix(&self) -> &str {
        &self.path[self.prim_len()..]
    }

    /// Splits this path into its [`prim_path`](Self::prim_path) and the
    /// [`property_suffix`](Self::property_suffix) that follows it.
    ///
    /// ```text
    /// "/World/Mesh.points" -> ("/World/Mesh", ".points")
    /// "/World/Mesh"        -> ("/World/Mesh", "")
    /// ```
    pub fn split_prim(&self) -> (Path, &str) {
        let len = self.prim_len();
        (self.prefix(len), &self.path[len..])
    }

    /// Splits a property path into its owning prim and the property name (the
    /// portion after the `.`), or `None` if this is not a property path. The
    /// inverse of [`append_property`](Self::append_property).
    ///
    /// The property name is returned verbatim and may carry namespaces (`:`)
    /// or further target/connection syntax (`[..]`, `.`); callers that require
    /// a plain property name should validate it.
    ///
    /// ```text
    /// "/World/Mesh.points"   -> Some(("/World/Mesh", "points"))
    /// "/Mat.inputs:diffuse"  -> Some(("/Mat", "inputs:diffuse"))
    /// "/World/Mesh"          -> None
    /// ```
    pub fn split_property(&self) -> Option<(Path, &str)> {
        if !self.is_property() {
            return None;
        }
        let (prim, suffix) = self.split_prim();
        Some((prim, suffix.strip_prefix('.')?))
    }

    /// Returns the final namespace element of this path and its kind, or `None`
    /// for the pseudo-root `/`, the empty path and a bare relative anchor
    /// (`.`, `..`). The inverse of the `append_*` family: an element appended
    /// to [`parent`](Self::parent) reconstructs the path.
    ///
    /// ```text
    /// "/A/B"              -> Some(Prim("B"))
    /// "/A.points"         -> Some(Property("points"))
    /// "/A{set=sel}"       -> Some(Variant { set: "set", selection: "sel" })
    /// "/A.rel[/T]"        -> Some(Target("/T"))
    /// "/A.rel[/T].w"      -> Some(RelationalAttribute("w"))
    /// "/A.x.mapper[/T]"   -> Some(Mapper("/T"))
    /// "/A.x.mapper[/T].k" -> Some(MapperArg("k"))
    /// "/A.x.expression"   -> Some(Expression)
    /// ```
    ///
    /// A property tail reads as C++ reads it: after a property, `.mapper[…]`
    /// is its mapper and a closing `.expression` its expression; a name after
    /// a target is a relational attribute, and one after a mapper is an
    /// argument. Some tails C++ rejects parse here, and read as follows. A
    /// further dotted name after a property, a relational attribute or a
    /// mapper argument continues that name: `/A.foo.bar` is the property
    /// `foo.bar`, the inverse of `append_property("foo.bar")`. A bracket after
    /// anything but a property is a further target: `/A.r[/T].w[/U].x` ends
    /// in the relational attribute `x` of the target `/U`.
    pub fn last_element(&self) -> Option<PathElement<'_>> {
        self.split().map(|split| split.element)
    }

    /// The text of this path's last element (C++ `SdfPath::GetElementString`):
    /// a prim's name, `.name` for a property, a relational attribute or a
    /// mapper argument, `{set=sel}`, `[target]`, `.mapper[target]` or
    /// `.expression`. Empty where [`last_element`](Self::last_element) is
    /// `None`. [`parent`](Self::parent) with this text appended, as C++
    /// `SdfPath::AppendElementString` appends it, is this path.
    pub fn element_text(&self) -> &str {
        self.split().map_or("", |split| &self.path[split.start..])
    }

    /// Returns the parent path, or `None` for the pseudo-root `/`, the empty
    /// path, a bare relative anchor (`.`, `..`) and the first element of a
    /// relative path (`Foo`). Mirrors C++ `SdfPath::GetParentPath`: a
    /// property's parent is its owning prim, a target's or a mapper's is its
    /// property, a relational attribute's is its target, a mapper argument's
    /// is its mapper, a variant selection's is the prim (or enclosing variant)
    /// it qualifies, and a prim's is its namespace parent.
    ///
    /// ```text
    /// "/A/B/C"        -> Some("/A/B")
    /// "/A"            -> Some("/")
    /// "/A.attr"       -> Some("/A")
    /// "/A{x=y}"       -> Some("/A")
    /// "/A{x=y}{p=q}"  -> Some("/A{x=y}")
    /// "/A.rel[/T].w"  -> Some("/A.rel[/T]")
    /// "/"             -> None
    /// ""              -> None
    /// ```
    pub fn parent(&self) -> Option<Path> {
        let parent = self.split()?.parent?;
        Some(self.prefix(parent))
    }

    /// The path `n` [`parent`](Self::parent) steps up, this path for 0, or
    /// `None` past the root. No path between the two is built.
    pub(crate) fn nth_parent(&self, n: usize) -> Option<Path> {
        let mut len = self.path.len();
        for _ in 0..n {
            let text = &self.path[..len];
            len = split_prim_name(text).or_else(|| split_text(text))?.parent?;
        }
        Some(self.prefix(len))
    }

    /// The number of [`parent`](Self::parent) steps from this path to the
    /// absolute root, or to a relative path's first element: 0 for the
    /// pseudo-root, 1 for `/A`, 2 for `/A{v=s}` and `/A.x`, 3 for
    /// `/A.r[/T]`. Counted over the text, with no path built.
    pub(crate) fn depth(&self) -> usize {
        let mut text = self.as_str();
        let mut depth = 0;
        while let Some(len) = split_prim_name(text)
            .or_else(|| split_text(text))
            .and_then(|split| split.parent)
        {
            depth += 1;
            text = &text[..len];
        }
        depth
    }

    /// [`parent`](Self::parent) and [`last_element`](Self::last_element)
    /// together, from one scan of the text.
    pub(crate) fn parent_and_element(&self) -> Option<(Option<Path>, PathElement<'_>)> {
        let split = self.split()?;
        Some((split.parent.map(|len| self.prefix(len)), split.element))
    }

    /// Decomposes this path's text: [`split_prim_name`] reads a common path
    /// from its end, and [`split_text`] any other.
    fn split(&self) -> Option<Split<'_>> {
        let text = self.as_str();
        split_prim_name(text).or_else(|| split_text(text))
    }

    /// Iterates `self` followed by each strict ancestor, ending with the
    /// absolute root (C++ `SdfPath::GetAncestorsRange`).
    ///
    /// Each step is one [`parent`](Self::parent) hop, so the walk crosses
    /// property, variant-selection, and prim boundaries exactly as `parent`
    /// does. The pseudo-root and the empty path yield only themselves.
    ///
    /// ```text
    /// "/A/B/C"  -> "/A/B/C", "/A/B", "/A", "/"
    /// "/A.attr" -> "/A.attr", "/A", "/"
    /// "/"       -> "/"
    /// ```
    pub fn ancestors(&self) -> impl Iterator<Item = Path> + use<> {
        std::iter::successors(Some(self.clone()), Path::parent)
    }

    /// Iterates the strict ancestors of `self` — [`ancestors`](Self::ancestors)
    /// without `self` itself — ending with the absolute root.
    pub fn strict_ancestors(&self) -> impl Iterator<Item = Path> + use<> {
        self.ancestors().skip(1)
    }

    /// Iterates `self` and its ancestors from leaf upward, stopping before the
    /// absolute root — [`ancestors`](Self::ancestors) with the pseudo-root
    /// trimmed. Empty when `self` is the absolute root.
    pub fn ancestors_below_root(&self) -> impl Iterator<Item = Path> + use<> {
        self.ancestors().take_while(|p| !p.is_abs_root())
    }

    /// Iterates the strict ancestors of `self` from leaf upward, stopping
    /// before the absolute root — [`ancestors_below_root`](Self::ancestors_below_root)
    /// without `self` itself. Empty for a root prim and for the absolute root.
    pub fn strict_ancestors_below_root(&self) -> impl Iterator<Item = Path> + use<> {
        self.strict_ancestors().take_while(|p| !p.is_abs_root())
    }

    /// Returns the name of this path's root prim — the first prim component,
    /// whatever the depth — or `None` for the pseudo-root, the empty path, and
    /// a relative path that opens with an anchor rather than a name.
    ///
    /// ```text
    /// "/A/B/C" -> Some("A")
    /// "/A{x=y}B" -> Some("A")
    /// "/"      -> None
    /// ```
    pub fn root_prim_name(&self) -> Option<&str> {
        match self.components().next() {
            Some(PathComponent::Prim(name)) => Some(name),
            _ => None,
        }
    }

    /// Returns the path of this path's root prim, or `None` for the
    /// pseudo-root, the empty path, and a relative path (C++
    /// `SdfPath::GetPrefixes()[0]` of an absolute path).
    ///
    /// ```text
    /// "/A/B.attr" -> Some("/A")
    /// "/A{x=y}B"  -> Some("/A")
    /// "/"         -> None
    /// ```
    pub fn root_prim(&self) -> Option<Path> {
        let name = self.root_prim_name().filter(|_| self.is_abs())?;
        Some(self.prefix(1 + name.len()))
    }

    /// Returns the final component name, or `None` for the pseudo-root and empty paths.
    ///
    /// ```text
    /// "/A/B/C" -> Some("C")
    /// "/A"     -> Some("A")
    /// "/"      -> None
    /// ""       -> None
    /// ```
    pub fn name(&self) -> Option<&str> {
        if self.path.is_empty() || self.as_str() == "/" {
            return None;
        }
        // The final prim name begins after the rightmost `/` or `}` (a child of
        // a variant selection attaches directly, `/A{v=s}B`). A path that *ends*
        // in a variant selection (`/A{v=s}`) has no prim after the `}`, so its
        // final component is the prim-plus-selection segment after the last `/`.
        let start = self.path.rfind(['/', '}']).map_or(0, |i| i + 1);
        if start < self.path.len() {
            Some(&self.path[start..])
        } else {
            Some(self.path.rsplit_once('/').map_or(self.as_str(), |(_, name)| name))
        }
    }

    /// Iterates the prim-namespace components of this path — prim names and
    /// `{set=sel}` variant selections — in root → leaf order.
    ///
    /// The iterator is lenient and does no validation: it yields the raw
    /// slices between delimiters and stops at the first thing it cannot parse
    /// as a prim/variant component (a property suffix, a malformed variant, or
    /// a stray separator), leaving that tail in
    /// [`remainder`](PathComponents::remainder). It is the single definition of
    /// the prim-path grammar; validating consumers layer their checks on top.
    ///
    /// Unlike [`strip_variant_selections`](Self::strip_variant_selections),
    /// which is a blunt string strip that also removes variant segments
    /// embedded inside relationship-target brackets, this models only the
    /// structured prim namespace.
    ///
    /// ```text
    /// "/A{x=y}B" -> [Prim("A"), Variant{x, y}, Prim("B")]
    /// "/A.attr"  -> [Prim("A")]  (remainder ".attr")
    /// ```
    pub fn components(&self) -> PathComponents<'_> {
        PathComponents::over(self.path.strip_prefix('/').unwrap_or(&self.path))
    }

    /// Counts the prim-name components of this path, skipping variant
    /// selections (C++ `PcpNode_GetNonVariantPathElementCount`).
    ///
    /// This is the namespace depth used to compare composition-node strength:
    /// a `{set=sel}` segment is part of the same prim, so it does not deepen
    /// the count.
    ///
    /// ```text
    /// "/A{x=y}B" -> 2
    /// "/A/B"     -> 2
    /// "/"        -> 0
    /// ```
    pub fn prim_element_count(&self) -> usize {
        // Every clone shares the count, and racing threads store the same one.
        let cached = self.path.prim_elements.load(Ordering::Relaxed);
        if cached != UNCOUNTED {
            return cached as usize;
        }
        let count = self
            .components()
            .filter(|c| matches!(c, PathComponent::Prim(_)))
            .count();
        if let Ok(stored) = u32::try_from(count) {
            self.path.prim_elements.store(stored, Ordering::Relaxed);
        }
        count
    }

    /// Counts every prim-namespace component of this path, including `{set=sel}`
    /// variant selections (C++ `SdfPath::GetPathElementCount`).
    ///
    /// Unlike [`prim_element_count`](Self::prim_element_count), which counts only
    /// prim names, a variant selection counts as its own element here, so
    /// `/A{x=y}B` is 3.
    pub fn element_count(&self) -> usize {
        self.components().count()
    }

    /// Returns this path with every `{set=sel}` variant segment removed from
    /// its own prim chain.
    ///
    /// Equivalent to C++ `SdfPath::StripAllVariantSelections`. Both trailing
    /// and interior variant segments are stripped, so
    /// `/A{x=y}B{p=q}C` becomes `/A/B/C`. A selection inside a bracketed
    /// target component (`/A.rel[/T{v=x}]`) belongs to the embedded target
    /// path and is left in place, as in C++, where target components are data
    /// on a path node rather than part of the outer prim chain.
    pub fn strip_variant_selections(&self) -> Path {
        if !self.has_variant_selection() {
            return self.clone();
        }
        let mut out = String::with_capacity(self.path.len());
        let mut rest = self.as_str();
        let mut depth = 0usize;
        let mut chars = rest.char_indices();
        // Splice out each depth-0 `{…}` span; bracketed spans pass through.
        loop {
            let Some((at, c)) = chars.next() else {
                out.push_str(rest);
                break;
            };
            match c {
                '[' => depth += 1,
                ']' => depth = depth.saturating_sub(1),
                '{' if depth == 0 => {
                    out.push_str(&rest[..at]);
                    let Some(close) = rest[at..].find('}') else {
                        out.push_str(&rest[at..]);
                        break;
                    };
                    rest = &rest[at + close + 1..];
                    // In canonical form a prim child attaches directly to the
                    // variant (`/A{v=s}B`); reintroduce the `/` separator when
                    // the stripped variant is followed by a prim name. A `{`
                    // (next variant), `.` (property), or end needs no separator.
                    if rest.starts_with(is_identifier_cont) {
                        out.push('/');
                    }
                    chars = rest.char_indices();
                }
                _ => {}
            }
        }
        Path::from_str_unchecked(&out)
    }

    /// Returns `true` if this path starts with `prefix` at a path boundary.
    ///
    /// A match requires either equality with `prefix` or that the suffix
    /// following `prefix` begins with a path separator (`/`), property
    /// separator (`.`), variant segment opener (`{`) or target opener (`[`),
    /// as C++ `SdfPath::HasPrefix` places a target path beneath its property.
    /// This avoids false positives like `/Foobar` starting with `/Foo`. The
    /// empty path neither has a prefix nor is one.
    ///
    /// ```text
    /// "/A/B".has_prefix("/A")       -> true
    /// "/A".has_prefix("/A")         -> true
    /// "/A{set=sel}".has_prefix("/A")-> true
    /// "/A.attr".has_prefix("/A")    -> true
    /// "/A.rel[/B]".has_prefix("/A.rel") -> true
    /// "/Ab".has_prefix("/A")        -> false
    /// "/X".has_prefix("/")          -> true
    /// ```
    pub fn has_prefix(&self, prefix: &Path) -> bool {
        let old = prefix.as_str();
        if old.is_empty() {
            return false;
        }
        let me = self.as_str();
        if me == old {
            return true;
        }
        let Some(suffix) = me.strip_prefix(old) else {
            return false;
        };
        old == "/"
            || suffix.starts_with('/')
            || suffix.starts_with('.')
            || suffix.starts_with('{')
            || suffix.starts_with('[')
            // A prim child attaches directly after a variant selection
            // (`/A{v=s}B`), so a `}`-terminated prefix is a boundary too.
            || prefix.is_variant_selection()
    }

    /// Whether this path and `other` are nested — one is a prefix of the other,
    /// or they are equal. The symmetric form of [`has_prefix`](Self::has_prefix);
    /// used to detect relocates and composition arcs whose endpoints would
    /// contain, or be contained by, one another.
    pub fn is_nested_with(&self, other: &Path) -> bool {
        // A path is never a prefix of a shorter one.
        match self.as_str().len() < other.as_str().len() {
            true => other.has_prefix(self),
            false => self.has_prefix(other),
        }
    }

    /// Replaces a prefix path with a new prefix, used for namespace remapping
    /// during composition (e.g. references and inherits).
    ///
    /// Returns `None` if `self` does not start with `old_prefix`, or if any of
    /// the three paths is empty (C++ `SdfPath::ReplacePrefix` returns the
    /// empty path).
    ///
    /// ```text
    /// "/Ref/Child".replace_prefix("/Ref", "/MyPrim") -> Some("/MyPrim/Child")
    /// "/Ref".replace_prefix("/Ref", "/MyPrim")       -> Some("/MyPrim")
    /// "/Other".replace_prefix("/Ref", "/MyPrim")     -> None
    /// ```
    // TODO: a target path embedded in brackets (`/Ref.rel[/Ref/T].attr`) keeps
    // the old prefix. C++ `SdfPath::ReplacePrefix` rewrites those too by
    // default (`fixTargetPaths`), as `reroot` does, and flattening's prototype
    // remap would take that form. `sdf::move_spec` and composition's mappings
    // need this one, as C++ turns `fixTargetPaths` off in both.
    pub fn replace_prefix(&self, old_prefix: &Path, new_prefix: &Path) -> Option<Path> {
        let old = old_prefix.as_str();
        let me = self.as_str();

        if me == old {
            return (!me.is_empty() && !new_prefix.is_empty()).then(|| new_prefix.clone());
        }
        // A prefix ends where `has_prefix` places a boundary, and the empty
        // path is none. Property targets in connection/relationship list ops
        // rely on prim-prefix mappings crossing the property separator, e.g.
        // `/Asset.outputs:out` -> `/Instance.outputs:out`.
        if !self.has_prefix(old_prefix) || new_prefix.is_empty() {
            return None;
        }
        if old_prefix == new_prefix {
            return Some(self.clone());
        }
        // Separate the child body from its old-namespace separator. A prim child
        // follows the root's `/` (`Foo/Bar` under `/`), carries a leading `/`
        // (child of a non-variant prim) or attaches directly to a variant
        // selection (a bare name, `/A{v=s}B`); a property `.` or nested variant
        // `{` attaches directly in any namespace.
        let suffix = &me[old.len()..];
        let prim_child = if old == "/" {
            Some(suffix)
        } else if let Some(rest) = suffix.strip_prefix('/') {
            Some(rest)
        } else if old_prefix.is_variant_selection() && suffix.starts_with(is_identifier_cont) {
            Some(suffix)
        } else {
            None
        };
        // A prim child re-attaches with the separator the new namespace needs.
        let text = match prim_child {
            Some(body) => new_prefix.join(body),
            None => [new_prefix.as_str(), suffix].concat(),
        };
        Some(Path::from_string_unchecked(text))
    }

    /// Appends a variant selection to a prim path, producing a path like
    /// `/MyPrim{variantSet=selection}`.
    ///
    /// The set name must be non-empty and both names must use the variant
    /// alphabet ([`is_valid_variant_identifier`](Self::is_valid_variant_identifier),
    /// where an empty selection names the bare variant set); the base must be
    /// a prim or variant-selection path.
    pub fn append_variant_selection(
        &self,
        set: impl AsRef<str>,
        selection: impl AsRef<str>,
    ) -> Result<Path, PathParseError> {
        let set = set.as_ref();
        let selection = selection.as_ref();
        let fail = |input: &str, reason| PathParseError {
            input: input.to_string(),
            offset: 0,
            reason,
        };
        if set.is_empty() || !Path::is_valid_variant_identifier(set) {
            return Err(fail(set, "invalid variant set name"));
        }
        if !Path::is_valid_variant_identifier(selection) {
            return Err(fail(selection, "invalid variant selection name"));
        }
        // Only a prim or variant-selection path can carry a `{set=sel}`
        // segment; the pseudo-root, properties, targets, and the `.`/`..`
        // relative anchors cannot.
        if self.is_empty()
            || self.is_abs_root()
            || self.has_property_part()
            || self.as_str() == "."
            || self.path.ends_with("..")
        {
            return Err(fail(&self.path, "path cannot carry a variant selection"));
        }
        Ok(Path::from_str_unchecked(&format!("{}{{{set}={selection}}}", self.path)))
    }

    /// Appends a raw variant segment (e.g. `{set=sel}`) directly to this path.
    ///
    /// Unlike [`Self::append_path`], no `/` separator is inserted — variant
    /// segments attach directly to the prim path to produce canonical forms
    /// like `/Prim{set=sel}`. The segment text is external input (a usdc
    /// path-table element token), so it is validated.
    pub(crate) fn append_variant_segment(&self, segment: &str) -> Result<Path, PathParseError> {
        let fail = |(offset, reason)| PathParseError {
            input: segment.to_string(),
            offset,
            reason,
        };
        let inner = segment
            .strip_prefix('{')
            .and_then(|rest| rest.strip_suffix('}'))
            .ok_or_else(|| fail((0, "variant segment must be `{set=selection}`")))?;
        let (set, selection) = inner
            .split_once('=')
            .ok_or_else(|| fail((offset_in(segment, inner), "expected `=` in variant segment")))?;
        if set.is_empty() {
            return Err(fail((offset_in(segment, set), "empty variant set name")));
        }
        validate_variant_name(segment, set).map_err(fail)?;
        validate_variant_name(segment, selection).map_err(fail)?;
        Ok(Path::from_str_unchecked(&format!("{}{segment}", self.path)))
    }

    /// This path relative to the prim `anchor` (C++
    /// `SdfPath::MakeRelativePath`): a `..` for each of `anchor`'s elements
    /// below the prefix the two share, then the rest of this path, or `.` for
    /// `anchor` itself. A relative path, or one against a relative anchor,
    /// comes back unchanged.
    ///
    /// ```text
    /// "/A/B".make_relative("/A")     -> "B"
    /// "/A/C".make_relative("/A/B")   -> "../C"
    /// "/A.x".make_relative("/A")     -> ".x"
    /// "/A".make_relative("/A")       -> "."
    /// ```
    pub fn make_relative(&self, anchor: &Path) -> Path {
        if !self.is_abs() || !anchor.is_abs() {
            return self.clone();
        }
        // The shared prefix ends where this path goes on with `/` or `.`,
        // never inside a variant selection (`/A{v=y}` shares `/A{v=x}`'s `/A`
        // only up to the selection).
        let shared = anchor
            .ancestors()
            .find(|ancestor| self.has_prefix(ancestor) && !self.as_str()[ancestor.as_str().len()..].starts_with('{'))
            .unwrap_or_else(Path::abs_root);
        let ups = anchor.element_count() - shared.element_count();
        let rest = &self.as_str()[shared.as_str().len()..];
        let rest = rest.strip_prefix('/').unwrap_or(rest);
        let mut pieces: Vec<&str> = iter::repeat_n("..", ups).collect();
        if !rest.is_empty() {
            pieces.push(rest);
        }
        if pieces.is_empty() {
            return Path::from_str_unchecked(".");
        }
        Path::from_str_unchecked(&pieces.join("/"))
    }

    /// Resolve a relative path against this path as anchor.
    ///
    /// The empty path stays empty. Relative segments (`..`) walk up from the
    /// anchor's prim path. The target of the last target or mapper element is
    /// then made absolute at the result's nearest prim, an absolute path's
    /// included.
    ///
    /// Equivalent to C++ `SdfPath::MakeAbsolutePath`. When the path climbs
    /// above the pseudo-root, or the combination is not a representable path
    /// (e.g. a property-relative step anchored at the pseudo-root, `"/"` +
    /// `".y"`), the empty path is returned — C++'s empty-path failure mode.
    ///
    /// ```text
    /// "/A/B".make_absolute("../C")        -> "/A/C"
    /// "/A/B".make_absolute("C/D")         -> "/A/B/C/D"
    /// "/A".make_absolute("/X")            -> "/X"
    /// "/X".make_absolute("/A.r[../B]")    -> "/A.r[/B]"
    /// ```
    pub fn make_absolute(&self, target: &Path) -> Path {
        self.try_make_absolute(target).unwrap_or_default()
    }

    /// [`make_absolute`](Self::make_absolute), with the reason a path has no
    /// absolute form.
    pub(crate) fn try_make_absolute(&self, target: &Path) -> Result<Path, Unanchored> {
        let s = target.as_str();
        if s.is_empty() {
            return Ok(target.clone());
        }
        if s.starts_with('/') {
            return target.anchor_target();
        }

        // Walk up from the anchor prim for each leading `..`, using `parent` so
        // the variant-selection boundary is respected (`/A{v=s}B` → `/A{v=s}`),
        // unlike a plain `/` split.
        let mut anchor = self.prim_path();
        // `.` names the anchor itself, and `./` leads into it.
        let mut rest = match s.strip_prefix("./") {
            Some(tail) => tail,
            None if s == "." => "",
            None => s,
        };
        while let Some(tail) = rest.strip_prefix("..") {
            anchor = anchor.parent().ok_or(Unanchored::AboveRoot)?;
            rest = tail.strip_prefix('/').unwrap_or(tail);
        }

        if rest.is_empty() {
            return Ok(anchor);
        }
        // A property/relational tail (`.attr`, `.outputs:surface`) attaches to
        // the prim directly via its own `.`; a prim tail joins as a child.
        let combined = if rest.starts_with('.') {
            [anchor.as_str(), rest].concat()
        } else {
            anchor.join(rest)
        };
        Path::try_from(combined)
            .map_err(|_| Unanchored::Unrepresentable)?
            .anchor_target()
    }

    /// This absolute path with the target of its last target or mapper
    /// element made absolute at its nearest prim, as C++
    /// `SdfPath::MakeAbsolutePath` anchors it: `/A.r[../B].w[C]` becomes
    /// `/A.r[../B].w[/A/C]`. A target is a path of its own, anchored the same
    /// way, and one that has no absolute form leaves the whole path without
    /// one. The call recurses once per nested target, at most as deep as the
    /// path grammar nests them.
    fn anchor_target(&self) -> Result<Path, Unanchored> {
        if !self.path.contains('[') {
            return Ok(self.clone());
        }
        let Some((open, close)) = self.split().and_then(|split| split.target) else {
            return Ok(self.clone());
        };
        let target = Path::from_str_unchecked(&self.path[open + 1..close]);
        let anchored = self.nearest_prim_path().try_make_absolute(&target)?;
        if anchored == target {
            return Ok(self.clone());
        }
        let text = [&self.path[..=open], anchored.as_str(), &self.path[close..]].concat();
        Ok(Path::from_string_unchecked(text))
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        &self.path
    }

    /// Whether `name` is a valid prim or property identifier: non-empty,
    /// opening with a letter or `_` and continuing with letters, digits, and
    /// `_`. ASCII rules are strict; non-ASCII characters are accepted
    /// whenever they are neither whitespace nor control characters, a
    /// superset of the UTF-8 identifiers C++ OpenUSD allows.
    pub fn is_valid_identifier(name: &str) -> bool {
        let mut chars = name.chars();
        chars.next().is_some_and(is_identifier_start) && chars.all(is_identifier_cont)
    }

    /// Whether every `:`- or `.`-separated segment of `name` is a valid
    /// identifier — the shape of a namespaced property name.
    pub fn is_valid_namespace_identifier(name: &str) -> bool {
        name.split([':', '.']).all(Self::is_valid_identifier)
    }

    /// Whether `name` may serve as a variant set or selection name:
    /// identifier characters plus `|`, `-`, and `.`, in any position. The
    /// empty string is allowed — a variant *selection* may be empty
    /// (`{set=}`); a variant set name must additionally be non-empty.
    pub fn is_valid_variant_identifier(name: &str) -> bool {
        name.chars().all(is_variant_char)
    }

    /// Checks `s` against the path grammar; `Ok` iff [`Path::new`] would
    /// accept it. The grammar covers absolute and relative prim paths,
    /// `{set=selection}` variant segments, leading `..` steps, property
    /// tails with `:` namespaces and dotted chains, and bracketed `[…]`
    /// target paths (validated recursively).
    fn validate(s: &str) -> Result<(), PathParseError> {
        validate_path(s, s, 0).map_err(|(offset, reason)| PathParseError {
            input: s.to_string(),
            offset,
            reason,
        })
    }
}

/// A prim-namespace component of a [`Path`], yielded by [`Path::components`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PathComponent<'a> {
    /// A prim name (registered under its parent's `primChildren`).
    Prim(&'a str),
    /// A `{set=sel}` variant selection on the current prim.
    Variant {
        /// The variant set name (between `{` and `=`).
        set: &'a str,
        /// The selected variant (between `=` and `}`); may be empty for a
        /// variant-set path like `/Prim{set=}`.
        selection: &'a str,
    },
}

/// The final namespace element of a [`Path`], returned by
/// [`Path::last_element`]: the kind of the C++ `Sdf_PathNode` that ends the
/// path, with the text it holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PathElement<'a> {
    /// A prim name.
    Prim(&'a str),
    /// The name of a property on a prim (`points` in `/A.points`), dots and
    /// all for a name holding them (`foo.bar` in `/A.foo.bar`).
    Property(&'a str),
    /// A `{set=sel}` variant selection.
    Variant {
        /// The variant set name.
        set: &'a str,
        /// The selected variant.
        selection: &'a str,
    },
    /// The bracketed target of a relationship target or an attribute
    /// connection (`/T` in `/A.rel[/T]`), as written.
    Target(&'a str),
    /// The name of an attribute on a relationship target (`w` in
    /// `/A.rel[/T].w`).
    RelationalAttribute(&'a str),
    /// The target of a connection mapper (`/T` in `/A.attr.mapper[/T]`), as
    /// written.
    Mapper(&'a str),
    /// The name of a mapper argument (`k` in `/A.attr.mapper[/T].k`).
    MapperArg(&'a str),
    /// The `.expression` of a property.
    Expression,
}

/// What [`Path::split`] finds at the end of a path's text: the last element,
/// where the parent's text ends, and the brackets of the target or mapper
/// element nearest the end.
#[derive(Debug, PartialEq, Eq)]
struct Split<'a> {
    /// The last element.
    element: PathElement<'a>,
    /// The byte position where the last element's text starts: its name for
    /// a prim, its `{` for a variant selection, and its `.` or `[` for an
    /// element of the property tail.
    start: usize,
    /// The byte length of the parent's text, or `None` for a relative path's
    /// first element.
    parent: Option<usize>,
    /// The byte positions of the `[` and `]` of the last target or mapper
    /// element (C++ `SdfPath::GetTargetPath`), if the path holds one.
    target: Option<(usize, usize)>,
}

/// The kind of the last element of a property tail [`Path::split`] has
/// scanned so far, and where it starts.
#[derive(Clone, Copy)]
enum Tail {
    /// The prim part, before any property element.
    Prim,
    /// A prim property or a relational attribute: a property, which a target,
    /// a mapper or an expression may follow.
    Property,
    /// A target, which a relational attribute may follow.
    Target,
    /// A mapper, which an argument may follow.
    Mapper,
    /// A mapper argument.
    MapperArg,
    /// An expression.
    Expression,
}

/// Iterator over the prim-namespace components of a [`Path`]. See
/// [`Path::components`].
pub struct PathComponents<'a> {
    /// Unparsed remainder of the path string.
    rest: &'a str,
    /// `true` once a prim name has been yielded, so the *next* prim child is
    /// introduced by a `/` separator. Reset to `false` after a variant
    /// selection, whose following prim child attaches directly (`/A{v=s}B`).
    expect_slash: bool,
    /// `true` once any component has been yielded. A variant selection must
    /// attach to a prim, so a leading `{` (e.g. `/{x=y}`) is malformed.
    emitted: bool,
}

impl<'a> PathComponents<'a> {
    /// Iterates the prim chain of `rest`, the path text with its leading `/`
    /// already stripped. A relative path's `..` run is not part of the chain
    /// grammar, so a caller that must parse past one strips it too.
    fn over(rest: &'a str) -> Self {
        Self {
            rest,
            expect_slash: false,
            emitted: false,
        }
    }

    /// The unparsed tail left after iteration: empty for a well-formed prim
    /// path, otherwise the property suffix or the malformed segment at which
    /// parsing stopped.
    pub fn remainder(&self) -> &'a str {
        self.rest
    }
}

impl<'a> Iterator for PathComponents<'a> {
    type Item = PathComponent<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.rest.is_empty() {
            return None;
        }

        // A variant selection attaches directly to the preceding prim or
        // variant, with no separator. Its following prim child also attaches
        // directly, so clear `expect_slash`. A leading variant (no prim to
        // attach to, e.g. `/{x=y}`) is malformed and left in the remainder.
        if let Some(after_open) = self.rest.strip_prefix('{') {
            if !self.emitted {
                return None;
            }
            let Some(close) = after_open.find('}') else {
                return None; // unterminated; left in `rest`
            };
            let Some((set, selection)) = after_open[..close].split_once('=') else {
                return None; // missing `=`; left in `rest`
            };
            self.rest = &after_open[close + 1..];
            self.expect_slash = false;
            return Some(PathComponent::Variant { set, selection });
        }

        // A prim child of another prim is introduced by a single `/`. A prim
        // child of a variant attaches directly (no separator, `expect_slash`
        // already cleared). Anything else (a property `.`, trailing or doubled
        // `/`, junk) ends the prim namespace.
        if self.expect_slash {
            match self.rest.strip_prefix('/') {
                Some(next) if !next.is_empty() && !next.starts_with('/') && !next.starts_with('.') => {
                    self.rest = next;
                }
                _ => return None,
            }
        }

        let end = self.rest.find(['/', '{', '.']).unwrap_or(self.rest.len());
        let name = &self.rest[..end];
        if name.is_empty() {
            return None;
        }
        self.rest = &self.rest[end..];
        self.expect_slash = true;
        self.emitted = true;
        Some(PathComponent::Prim(name))
    }
}

/// What a grammar check refuses: the byte offset of the problem in the full
/// text, and the rule it breaks.
type Invalid = (usize, &'static str);

/// Maximum `[…]` target-path nesting depth [`Path::validate`] accepts,
/// guarding its recursion against pathological input.
const MAX_TARGET_NESTING: u8 = 64;

/// `head` and `tail` with the ASCII `separator` between them, in a string
/// allocated at its exact length.
///
/// The separator is written as a byte. A runtime `memcpy` may copy a one-byte
/// literal with a 64-byte masked load, which can be slow on every call where
/// the load's address range crosses into the next page. Where the literal lies
/// can vary between builds.
fn separated(head: &str, separator: char, tail: &str) -> String {
    let mut text = String::with_capacity(head.len() + separator.len_utf8() + tail.len());
    text.push_str(head);
    text.push(separator);
    text.push_str(tail);
    text
}

/// Whether `c` may open an identifier: `_`, an ASCII letter, or any
/// non-ASCII character that is neither whitespace nor control. ASCII is
/// strict; the non-ASCII rule is a superset of the UTF-8 identifiers C++
/// OpenUSD allows, so no asset it reads is rejected here.
fn is_identifier_start(c: char) -> bool {
    c == '_' || c.is_ascii_alphabetic() || (!c.is_ascii() && !c.is_whitespace() && !c.is_control())
}

/// Whether `c` may continue an identifier: an identifier-start character or
/// an ASCII digit.
fn is_identifier_cont(c: char) -> bool {
    c.is_ascii_digit() || is_identifier_start(c)
}

/// Whether `name` is a non-empty run of identifier characters and the `:`
/// namespace delimiter, the alphabet of one property name.
fn is_property_name(name: &str) -> bool {
    !name.is_empty() && name.chars().all(|c| c == ':' || is_identifier_cont(c))
}

/// Whether `c` may appear in a variant set or selection name: identifier
/// characters plus `|`, `-`, and `.` (C++ `SdfSchemaBase`'s variant
/// identifier alphabet).
fn is_variant_char(c: char) -> bool {
    matches!(c, '|' | '-' | '.') || is_identifier_cont(c)
}

/// Splits `text` around the last `/` that sits outside every `[..]` target
/// bracket, or `None` when there is none.
fn rsplit_outside_targets(text: &str) -> Option<(&str, &str)> {
    if !text.contains('[') {
        return text.rsplit_once('/');
    }
    let mut depth = 0usize;
    let mut last = None;
    for (i, byte) in text.bytes().enumerate() {
        match byte {
            b'[' => depth += 1,
            b']' => depth = depth.saturating_sub(1),
            b'/' if depth == 0 => last = Some(i),
            _ => {}
        }
    }
    last.map(|i| (&text[..i], &text[i + 1..]))
}

/// Decomposes the path text `text` in one scan from the front: the prim chain
/// through [`PathComponents`], then the property tail element by element
/// at bracket depth 0, reading each element's kind from the one before it
/// as [`Path::last_element`] describes. `None` where `last_element` has
/// none, and for text the path grammar does not take.
fn split_text(text: &str) -> Option<Split<'_>> {
    // The anchor: `/`, or a run of `..` steps.
    let mut start = 0;
    if text.starts_with('/') {
        start = 1;
    } else {
        while let Some(rest) = text[start..].strip_prefix("..") {
            if !rest.starts_with('/') {
                start += 2;
                break;
            }
            start += 3;
        }
    }
    let mut components = PathComponents::over(&text[start..]);
    let last = components.by_ref().last();
    let tail = components.remainder();
    let prim = match last {
        Some(PathComponent::Prim(name)) => {
            let at = offset_in(text, name);
            // A prim follows a `/`, the pseudo-root's for a root prim, or
            // directly a variant selection; a relative path's first prim
            // follows nothing.
            let parent = match text[..at].bytes().last() {
                Some(b'/') if at == 1 => Some(1),
                Some(b'/') => Some(at - 1),
                Some(_) => Some(at),
                None => None,
            };
            Some(Split {
                element: PathElement::Prim(name),
                start: at,
                parent,
                target: None,
            })
        }
        Some(PathComponent::Variant { set, selection }) => {
            // The `{` opening the selection.
            let open = offset_in(text, set) - 1;
            Some(Split {
                element: PathElement::Variant { set, selection },
                start: open,
                parent: Some(open),
                target: None,
            })
        }
        None => None,
    };
    if tail.is_empty() {
        return prim;
    }
    let bytes = text.as_bytes();
    let mut at = offset_in(text, tail);
    let mut kind = Tail::Prim;
    let mut element = None;
    // Where the last element starts, and where its name starts.
    let (mut element_start, mut name_start) = (at, at);
    let mut target = None;
    while at < text.len() {
        match bytes[at] {
            b'[' => {
                let close = closing_bracket(text, at)?;
                element = Some(PathElement::Target(&text[at + 1..close]));
                target = Some((at, close));
                (element_start, kind) = (at, Tail::Target);
                at = close + 1;
            }
            b'.' => {
                let end = text[at + 1..].find(['.', '[']).map_or(text.len(), |end| at + 1 + end);
                let name = &text[at + 1..end];
                if name.is_empty() {
                    return None;
                }
                match kind {
                    Tail::Property if name == "mapper" && bytes.get(end) == Some(&b'[') => {
                        let close = closing_bracket(text, end)?;
                        element = Some(PathElement::Mapper(&text[end + 1..close]));
                        target = Some((end, close));
                        (element_start, kind) = (at, Tail::Mapper);
                        at = close + 1;
                        continue;
                    }
                    Tail::Property if name == "expression" && end == text.len() => {
                        element = Some(PathElement::Expression);
                        (element_start, kind) = (at, Tail::Expression);
                    }
                    // A dotted name goes on with the one before it.
                    Tail::Property | Tail::MapperArg => {
                        let name = &text[name_start..end];
                        element = Some(match element {
                            Some(PathElement::RelationalAttribute(_)) => PathElement::RelationalAttribute(name),
                            Some(PathElement::MapperArg(_)) => PathElement::MapperArg(name),
                            _ => PathElement::Property(name),
                        });
                    }
                    Tail::Prim | Tail::Target | Tail::Mapper => {
                        let (next, next_kind) = match kind {
                            Tail::Prim => (PathElement::Property(name), Tail::Property),
                            Tail::Target => (PathElement::RelationalAttribute(name), Tail::Property),
                            _ => (PathElement::MapperArg(name), Tail::MapperArg),
                        };
                        (element, kind) = (Some(next), next_kind);
                        (element_start, name_start) = (at, at + 1);
                    }
                    Tail::Expression => return None,
                }
                at = end;
            }
            _ => return None,
        }
    }
    // The parent of a property on a `../` anchor is the anchor, without
    // its `/`.
    let parent = match text[..element_start].strip_suffix('/') {
        Some(anchor) if !anchor.is_empty() => anchor.len(),
        _ => element_start,
    };
    Some(Split {
        element: element?,
        start: element_start,
        parent: Some(parent),
        target,
    })
}

/// The [`Split`] of `text` when it is an absolute path with no target,
/// ending in a prim name, a variant selection or a property with no dot in
/// its name: the common paths, read from the last `/` or `}` on. `None` for
/// any other text, which [`Path::split`] reads whole.
fn split_prim_name(text: &str) -> Option<Split<'_>> {
    if !text.starts_with('/') || text.contains('[') {
        return None;
    }
    if let Some(body) = text.strip_suffix('}') {
        let open = body.rfind('{')?;
        let (set, selection) = body[open + 1..].split_once('=')?;
        if open < 2 || text.as_bytes()[open - 1] == b'/' || set.is_empty() {
            return None;
        }
        return Some(Split {
            element: PathElement::Variant { set, selection },
            start: open,
            parent: Some(open),
            target: None,
        });
    }
    let at = text.rfind(['/', '}'])?;
    // A prim after a `/` or directly after a variant selection, and a
    // property on either.
    let tail = at + 1;
    let prim_parent = if text.as_bytes()[at] == b'/' { at.max(1) } else { tail };
    let (element, start, parent) = match text[tail..].find('.') {
        Some(dot) => {
            let dot = tail + dot;
            let name = &text[dot + 1..];
            if name.is_empty() || name.contains('.') || (dot == tail && text.as_bytes()[at] == b'/') {
                return None;
            }
            (PathElement::Property(name), dot, dot)
        }
        None if tail < text.len() && !text[tail..].contains('{') => {
            (PathElement::Prim(&text[tail..]), tail, prim_parent)
        }
        None => return None,
    };
    Some(Split {
        element,
        start,
        parent: Some(parent),
        target: None,
    })
}

/// The byte position of the `]` that closes the `[` at `open` in `text`,
/// with any brackets nested between, or `None` when nothing closes it.
fn closing_bracket(text: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, byte) in text.bytes().enumerate().skip(open) {
        match byte {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// Byte position of the first `.` in `segment` outside `{…}` variant
/// selections and `[…]` target brackets — the dot introducing a property, as
/// opposed to one embedded in a dotted variant name or a bracketed target
/// path.
fn find_component_dot(segment: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (i, byte) in segment.bytes().enumerate() {
        match byte {
            b'{' | b'[' => depth += 1,
            b'}' | b']' => depth = depth.saturating_sub(1),
            b'.' if depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

/// Byte offset of `part` within `full`, of which it must be a subslice.
fn offset_in(full: &str, part: &str) -> usize {
    part.as_ptr() as usize - full.as_ptr() as usize
}

/// Validates one path — the whole string or a bracketed `[…]` target span
/// of it. Error offsets are relative to `full`.
fn validate_path(full: &str, s: &str, depth: u8) -> Result<(), (usize, &'static str)> {
    let base = offset_in(full, s);
    if depth > MAX_TARGET_NESTING {
        return Err((base, "target paths nested too deeply"));
    }
    if s.is_empty() {
        return Err((base, "empty path"));
    }
    if s == "/" || s == "." {
        return Ok(());
    }

    // Anchor: `/` for an absolute path, a `..(/..)*` run for a relative one.
    // What remains opens with a prim chain or a property tail.
    let abs = s.starts_with('/');
    let mut rest = s;
    if abs {
        rest = &s[1..];
    } else {
        while let Some(after) = rest.strip_prefix("..") {
            if after.is_empty() {
                return Ok(());
            }
            let Some(after_slash) = after.strip_prefix('/') else {
                return Err((offset_in(full, after), "expected `/` after `..`"));
            };
            if after_slash.is_empty() {
                return Err((offset_in(full, after_slash), "trailing `/`"));
            }
            rest = after_slash;
        }
    }

    // The prim chain, through the same iterator `Path::components` exposes;
    // per-character identifier checks layer on its structural grammar.
    let mut components = PathComponents::over(rest);
    for component in components.by_ref() {
        match component {
            PathComponent::Prim(name) => validate_identifier(full, name)?,
            PathComponent::Variant { set, selection } => {
                if set.is_empty() {
                    return Err((offset_in(full, set), "empty variant set name"));
                }
                validate_variant_name(full, set)?;
                validate_variant_name(full, selection)?;
            }
        }
    }

    let tail = components.remainder();
    if abs && !components.emitted {
        return Err((base + 1, "expected a prim name"));
    }
    if tail.is_empty() {
        return Ok(());
    }
    match tail.as_bytes()[0] {
        b'.' => validate_tail(full, tail, depth),
        b'/' => Err((offset_in(full, tail), "stray `/`")),
        b'{' => Err((offset_in(full, tail), "malformed or misplaced variant selection")),
        _ => Err((offset_in(full, tail), "expected `.`")),
    }
}

/// Validates a property tail — the `.name` / `[target]` items following the
/// prim chain. `tail` starts with `.`; a `[` recurses into
/// [`validate_path`] for the bracketed target.
fn validate_tail(full: &str, tail: &str, depth: u8) -> Result<(), (usize, &'static str)> {
    let mut rest = tail;
    while !rest.is_empty() {
        if let Some(after) = rest.strip_prefix('.') {
            let end = after.find(['.', '[']).unwrap_or(after.len());
            let name = &after[..end];
            if name.is_empty() {
                return Err((offset_in(full, after), "empty property name"));
            }
            validate_property_name(full, name)?;
            rest = &after[end..];
        } else if let Some(after) = rest.strip_prefix('[') {
            let mut nesting = 1u32;
            let mut close = None;
            for (i, byte) in after.bytes().enumerate() {
                match byte {
                    b'[' => nesting += 1,
                    b']' => {
                        nesting -= 1;
                        if nesting == 0 {
                            close = Some(i);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let Some(close) = close else {
                return Err((offset_in(full, rest), "unterminated `[`"));
            };
            validate_path(full, &after[..close], depth + 1)?;
            rest = &after[close + 1..];
        } else {
            return Err((offset_in(full, rest), "expected `.` or `[`"));
        }
    }
    Ok(())
}

/// Validates one prim or property-namespace identifier segment.
fn validate_identifier(full: &str, name: &str) -> Result<(), (usize, &'static str)> {
    let mut chars = name.char_indices();
    match chars.next() {
        None => return Err((offset_in(full, name), "empty identifier")),
        Some((_, c)) if !is_identifier_start(c) => {
            return Err((offset_in(full, name), "invalid identifier start"));
        }
        _ => {}
    }
    for (i, c) in chars {
        if !is_identifier_cont(c) {
            return Err((offset_in(full, name) + i, "invalid character in identifier"));
        }
    }
    Ok(())
}

/// Validates a property name: `:`-separated identifier segments, none
/// empty.
fn validate_property_name(full: &str, name: &str) -> Result<(), (usize, &'static str)> {
    for segment in name.split(':') {
        if segment.is_empty() {
            return Err((offset_in(full, segment), "empty namespace segment in property name"));
        }
        validate_identifier(full, segment)?;
    }
    Ok(())
}

/// Validates a variant set or selection name (which may be empty).
fn validate_variant_name(full: &str, name: &str) -> Result<(), (usize, &'static str)> {
    for (i, c) in name.char_indices() {
        if !is_variant_char(c) {
            return Err((offset_in(full, name) + i, "invalid character in variant name"));
        }
    }
    Ok(())
}

impl From<&Path> for Path {
    fn from(p: &Path) -> Self {
        p.clone()
    }
}

impl TryFrom<&str> for Path {
    type Error = PathParseError;

    fn try_from(s: &str) -> Result<Path, PathParseError> {
        Path::new(s)
    }
}

impl TryFrom<String> for Path {
    type Error = PathParseError;

    /// Validates `value` and shares its existing text allocation.
    fn try_from(value: String) -> Result<Path, PathParseError> {
        Path::validate(&value)?;
        Ok(Path::from_text(value))
    }
}

impl TryFrom<&String> for Path {
    type Error = PathParseError;

    fn try_from(value: &String) -> Result<Path, PathParseError> {
        Path::new(value)
    }
}

impl Text {
    fn new(text: String) -> Self {
        Self {
            hash: FxBuildHasher.hash_one(text.as_str()),
            text: text.into_boxed_str(),
            prim_elements: AtomicU32::new(UNCOUNTED),
        }
    }
}

impl Deref for Text {
    type Target = str;

    fn deref(&self) -> &str {
        &self.text
    }
}

impl Hash for Text {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Self) -> bool {
        self.hash == other.hash && self.text == other.text
    }
}

impl Eq for Text {}

impl PartialOrd for Text {
    fn partial_cmp(&self, other: &Self) -> Option<cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Text {
    fn cmp(&self, other: &Self) -> cmp::Ordering {
        self.text.cmp(&other.text)
    }
}

impl fmt::Debug for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.text, f)
    }
}

impl fmt::Display for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.text, f)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use std::collections::HashSet;

    use crate::Result;

    use super::*;

    /// `paths` spelled out, for an assertion over a list of them.
    pub(crate) fn strings(paths: &[Path]) -> Vec<String> {
        paths.iter().map(ToString::to_string).collect()
    }

    /// The root prim of a prim, property, or variant path, and none for the
    /// pseudo-root or a relative path.
    #[test]
    fn root_prim_path() -> Result<()> {
        assert_eq!(Path::new("/A/B.attr")?.root_prim(), Some(Path::new("/A")?));
        assert_eq!(Path::new("/A{x=y}B")?.root_prim(), Some(Path::new("/A")?));
        assert_eq!(Path::new("/A")?.root_prim(), Some(Path::new("/A")?));
        assert_eq!(Path::abs_root().root_prim(), None);
        assert_eq!(Path::new("A/B")?.root_prim(), None);
        Ok(())
    }

    /// The empty and absolute root paths share one text each, from every
    /// constructor and derivation that reaches them.
    /// A path map finds an entry by an equal path built separately.
    #[test]
    fn path_map_finds_equal_path() {
        let mut map = PathMap::default();
        map.insert(Path::new("/World/Geo").unwrap(), 1);
        map.insert(Path::new("/World/Geo.points").unwrap(), 2);
        assert_eq!(map.get(&Path::new("/World/Geo").unwrap()), Some(&1));
        assert_eq!(
            map.get(&Path::new("/World").unwrap().append_path("Geo").unwrap()),
            Some(&1)
        );
        assert_eq!(map.get(&Path::new("/World/Geo.points").unwrap()), Some(&2));
        assert_eq!(map.get(&Path::new("/World").unwrap()), None);
    }

    #[test]
    fn sentinels_shared() {
        assert!(Arc::ptr_eq(&Path::default().path, &Path::default().path));
        assert!(Arc::ptr_eq(&Path::abs_root().path, &Path::abs_root().path));
        let root = Path::new("/Root").unwrap();
        assert!(Arc::ptr_eq(&root.parent().unwrap().path, &Path::abs_root().path));
        assert!(Arc::ptr_eq(
            &Path::new(".bar").unwrap().prim_path().path,
            &Path::default().path
        ));
    }

    #[test]
    fn clone_shares_text() {
        let path = Path::new("/Root/Branch").unwrap();
        let clone = path.clone();
        assert!(Arc::ptr_eq(&path.path, &clone.path));
        assert_eq!(clone.append_property("size").unwrap().as_str(), "/Root/Branch.size");
        assert_eq!(clone.append_path("Leaf").unwrap().as_str(), "/Root/Branch/Leaf");
        assert_eq!(path.as_str(), "/Root/Branch");
        let text = String::from("/Root/Branch");
        let allocation = text.as_ptr();
        let independent = Path::try_from(text).unwrap();
        assert_eq!(independent.as_str().as_ptr(), allocation);
        assert_eq!(path, independent);
        let mut paths = HashSet::new();
        paths.insert(path);
        assert!(paths.contains(&independent));
    }

    #[cfg(feature = "serde")]
    #[test]
    fn serde_as_string() {
        for path in [
            Path::default(),
            Path::abs_root(),
            Path::new("/Root.rel[/Target]").unwrap(),
        ] {
            let encoded = serde_json::to_string(&path).unwrap();
            assert_eq!(encoded, serde_json::to_string(path.as_str()).unwrap());
            assert_eq!(serde_json::from_str::<Path>(&encoded).unwrap(), path);
        }
        assert!(serde_json::from_str::<Path>("\"/invalid path\"").is_err());
    }

    /// `is_prim` classifies by the path's final element, so every tail
    /// shape lands where C++ `SdfPath::IsPrimPath` puts it — including `.` and
    /// `..`, which C++ builds as prim nodes, and `/A.rel[/T]`, which the
    /// simpler `is_property` predicate cannot recognize as non-prim.
    #[test]
    fn is_prim_path_forms() {
        for text in ["/A", "/A/B", "/A{x=y}B", "../foo", "..", "../..", "."] {
            assert!(raw(text).is_prim(), "{text} names a prim");
        }
        for text in [
            "",
            "/",
            "/A{x=y}",
            "/A{x=}",
            "/A.attr",
            "/A.primvars:displayColor",
            "/A.rel[/T]",
            "/A.rel[/T].attr",
            "/A.attr.mapper[/T]",
            "/A.attr.expression",
        ] {
            assert!(!raw(text).is_prim(), "{text} does not name a prim");
        }
    }

    /// Builds a `Path` directly from `path`, skipping validation — for
    /// exercising lenient read-side behavior on malformed input.
    fn raw(path: &str) -> Path {
        Path::from_text(path.to_owned())
    }

    #[test]
    fn prim_element_count() {
        assert_eq!(Path::new("/A/B").unwrap().prim_element_count(), 2);
        assert_eq!(Path::new("/A{x=y}B").unwrap().prim_element_count(), 2);
        assert_eq!(Path::new("/A{x=y}").unwrap().prim_element_count(), 1);
        assert_eq!(Path::abs_root().prim_element_count(), 0);
    }

    #[test]
    fn test_append_property() {
        let base = Path::new("/foo").unwrap();

        assert_eq!(base.append_property("prop").unwrap().as_str(), "/foo.prop");
        assert_eq!(
            base.append_property("prop:foo:bar").unwrap().as_str(),
            "/foo.prop:foo:bar"
        );

        let base = Path::new("/foo.prop").unwrap();
        assert!(base.append_property("prop2").is_err());
        assert!(base.append_property("prop2:foo:bar").is_err());
    }

    #[test]
    fn test_append_path() -> Result<()> {
        assert_eq!(Path::new("/prim")?.append_path(".")?.as_str(), "/prim");

        assert_eq!(Path::new("/")?.append_path("foo/bar.attr")?.as_str(), "/foo/bar.attr");
        assert_eq!(
            Path::new("/")?.append_path("foo/bar.attr:argle:bargle")?.as_str(),
            "/foo/bar.attr:argle:bargle"
        );

        assert_eq!(Path::new("/foo")?.append_path("bar.attr")?.as_str(), "/foo/bar.attr");
        assert_eq!(
            Path::new("/foo")?.append_path("bar.attr:argle:bargle")?.as_str(),
            "/foo/bar.attr:argle:bargle"
        );
        assert_eq!(
            Path::new("/foo")?.append_path("bar.rel[/target].attr")?.as_str(),
            "/foo/bar.rel[/target].attr"
        );

        assert_eq!(
            Path::new("/foo")?
                .append_path("bar.rel[/target].attr:argle:bargle")?
                .as_str(),
            "/foo/bar.rel[/target].attr:argle:bargle"
        );

        assert_eq!(
            Path::new("/foo")?.append_path("bar.attr[/target.attr]")?.as_str(),
            "/foo/bar.attr[/target.attr]"
        );

        assert_eq!(
            Path::new("/foo")?
                .append_path("bar.attr[/target.attr:argle:bargle]")?
                .as_str(),
            "/foo/bar.attr[/target.attr:argle:bargle]"
        );

        assert_eq!(
            Path::new("/foo")?.append_path("bar.attr.mapper[/target].arg")?.as_str(),
            "/foo/bar.attr.mapper[/target].arg"
        );

        Ok(())
    }

    /// A child attaches after a `/`, directly after a variant selection, and
    /// alone under `.`; a property, a target, or a non-identifier name refuses.
    #[test]
    fn append_child_name() -> Result<()> {
        assert_eq!(Path::abs_root().append_child("A")?.as_str(), "/A");
        assert_eq!(Path::new("/A")?.append_child("B")?.as_str(), "/A/B");
        assert_eq!(Path::new("/A{v=s}")?.append_child("B")?.as_str(), "/A{v=s}B");
        assert_eq!(Path::new(".")?.append_child("B")?.as_str(), "B");
        assert_eq!(Path::new("../A")?.append_child("B")?.as_str(), "../A/B");
        assert!(Path::new("/A.x")?.append_child("B").is_err());
        assert!(Path::new("/A.rel[/T]")?.append_child("B").is_err());
        assert!(Path::default().append_child("B").is_err());
        for name in ["", "B/C", "B.x", "..", "1B", "B{v=s}"] {
            assert!(Path::new("/A")?.append_child(name).is_err(), "{name:?}");
        }
        Ok(())
    }

    /// A refused name is reported in the path the append would have built,
    /// at its first invalid character; a refused parent is reported alone.
    #[test]
    fn append_child_error() -> Result<()> {
        let err = Path::default().append_child("B").unwrap_err();
        assert_eq!((err.input.as_str(), err.offset), ("", 0));
        for (parent, input) in [("/", "/1B"), ("/A{v=s}", "/A{v=s}1B"), (".", "1B"), ("/A", "/A/1B")] {
            let err = Path::new(parent)?.append_child("1B").unwrap_err();
            assert_eq!(err.input, input);
            assert_eq!(&err.input[err.offset..], "1B");
        }
        let err = Path::new("/A")?.append_child("Part-1").unwrap_err();
        assert_eq!(&err.input[err.offset..], "-1");
        Ok(())
    }

    /// A child appended to a counted parent carries the count a fresh path of
    /// its text would compute.
    #[test]
    fn append_child_count() -> Result<()> {
        for parent in ["/", "/A", "/A{v=s}", "/A{v=s}B", ".", "..", "../A", "A"] {
            let parent = Path::new(parent)?;
            parent.prim_element_count();
            let child = parent.append_child("C")?;
            let fresh = Path::new(child.as_str())?;
            assert_eq!(child.prim_element_count(), fresh.prim_element_count(), "{child}");
        }
        Ok(())
    }

    #[test]
    fn test_append_invalid_path() -> Result<()> {
        assert!(Path::new("/prim")?.append_path("/abs").is_err());
        assert!(Path::new("/prim.attr")?.append_path("abs").is_err());
        // C++ `SdfPath::AppendPath` refuses the empty path on either side.
        assert!(Path::new("/prim")?.append_path(Path::default()).is_err());
        assert!(Path::default().append_path("prim").is_err());
        assert!(Path::new("/A.rel[/T]")?.append_path("B").is_err());
        assert!(Path::new("A")?.append_path("/B").is_err());
        assert!(Path::new(".")?.append_path("/B").is_err());

        Ok(())
    }

    #[test]
    fn test_prim_path() {
        #[rustfmt::skip]
        let cases = [
            ("/A/B/C", "/A/B/C"),

            ("/A/B{set=sel}C", "/A/B{set=sel}C"),
            ("/A/B/C{set=sel}", "/A/B/C"),

            // A variant set on a variant-direct child: strip only the trailing
            // variant, keeping the earlier one on the same component.
            ("/A{x=y}B{p=q}", "/A{x=y}B"),

            // A property authored on a variant-direct child or on the variant.
            ("/A{x=y}B.attr", "/A{x=y}B"),
            ("/A{x=y}.attr", "/A{x=y}"),

            ("/A/B/C.foo", "/A/B/C"),
            ("/A/B/C.foo:bar:baz", "/A/B/C"),

            ("/A/B/C.foo[target].bar", "/A/B/C"),
            ("/A/B/C.foo[target].bar:baz", "/A/B/C"),

            ("A/B/C.foo[target].bar", "A/B/C"),
            ("A/B/C.foo[target].bar:baz", "A/B/C"),

            ("../C.foo", "../C"),
            ("../C.foo:bar:baz", "../C"),

            ("../.foo[target].bar", ".."),
            ("../.foo[target].bar:baz", ".."),

            // Relative single segment (no slash): strip the property/variant.
            ("Foo.bar", "Foo"),
            ("Foo{x=y}", "Foo"),
            ("Foo", "Foo"),
            (".bar", ""),
            ("..", ".."),
        ];

        for (path, expected) in cases {
            assert_eq!(
                Path::new(path).unwrap().prim_path().as_str(),
                expected,
                "Unable to parse: {path}",
            );
        }
    }

    #[test]
    fn test_is_property() {
        #[rustfmt::skip]
        let cases = [
            ("/Foo/Bar.baz", true),
            ("Foo", false),
            ("Foo/Bar", false),
            ("Foo.bar", true),
            ("Foo/Bar.bar", true),
            (".bar", true),
            ("/Some/Kinda/Long/Path/Just/To/Make/Sure", false),
            ("Some/Kinda/Long/Path/Just/To/Make/Sure.property", true),
            ("../Some/Kinda/Long/Path/Just/To/Make/Sure", false),
            ("../../Some/Kinda/Long/Path/Just/To/Make/Sure.property", true),
            ("/Foo/Bar.baz[targ].boom", true),
            ("Foo.bar[targ].boom", true),
            (".bar[targ].boom", true),
            ("Foo.bar[targ.attr].boom", true),
            ("/A/B/C.rel3[/Blah].attr3", true),
            ("A/B.rel2[/A/B/C.rel3[/Blah].attr3].attr2", true),
            ("/A.rel1[/A/B.rel2[/A/B/C.rel3[/Blah].attr3].attr2].attr1", true),
        ];

        for (path, expected) in cases {
            assert_eq!(Path::new(path).unwrap().is_property(), expected);
        }
    }

    #[test]
    fn is_prim_property() {
        for path in [
            "/A.attr",
            "/A.inputs:x",
            "/A{v=s}B.attr",
            "/A{v=s}.attr",
            "../B.attr",
            ".attr",
        ] {
            assert!(raw(path).is_prim_property(), "{path}");
        }
        for path in [
            "/",
            "/A",
            "/A{v=s}",
            "/A.rel[/T]",
            "/A.rel[/T].attr",
            "/A.attr[/T.x]",
            "/A.attr.mapper[/T]",
            "/A.attr.mapper[/T].arg",
        ] {
            assert!(!raw(path).is_prim_property(), "{path}");
        }
        // A relational attribute is a property, though not one on a prim.
        assert!(raw("/A.rel[/T].attr").is_property());
    }

    #[test]
    fn make_relative() {
        for (path, anchor, expected) in [
            ("/A/B", "/A", "B"),
            ("/A/B/C", "/A", "B/C"),
            ("/A/C", "/A/B", "../C"),
            ("/X", "/A/B", "../../X"),
            ("/A", "/A/B", ".."),
            ("/A", "/A", "."),
            ("/A.x", "/A", ".x"),
            ("B", "/A", "B"),
            ("/A{v=y}C", "/A{v=x}B", "../../../A{v=y}C"),
        ] {
            let relative = raw(path).make_relative(&raw(anchor));
            if raw(path).is_abs() {
                assert_eq!(
                    raw(anchor).make_absolute(&relative),
                    raw(path),
                    "{expected} against {anchor}"
                );
            }
            assert_eq!(relative.as_str(), expected, "{path} from {anchor}");
        }
    }

    #[test]
    fn nearest_prim_path() {
        for (path, expected) in [
            ("/A.attr", "/A"),
            ("/A{v=s}", "/A"),
            ("/A{v=s}.attr", "/A"),
            ("/A{v=s}B.attr", "/A{v=s}B"),
            ("/A.rel[/T].attr", "/A"),
            ("/", "/"),
        ] {
            assert_eq!(raw(path).nearest_prim_path().as_str(), expected, "{path}");
        }
    }

    #[test]
    fn test_strip_all_variant_selections() {
        let cases: &[(&str, &str)] = &[
            ("/A/B/C", "/A/B/C"),
            ("/A{set=sel}", "/A"),
            ("/A{set=sel}B", "/A/B"),
            ("/A{x=y}B{p=q}C", "/A/B/C"),
            ("/A/B{p=q}C.attr", "/A/B/C.attr"),
            ("/", "/"),
        ];
        for (input, expected) in cases {
            let p = Path::new(input).unwrap();
            assert_eq!(p.strip_variant_selections().as_str(), *expected, "input {input}");
        }
    }

    /// A selection inside a bracketed target component belongs to the embedded
    /// target path, so the strip removes only the outer prim chain's segments —
    /// on relative paths too.
    #[test]
    fn strip_skips_bracket_targets() {
        let cases: &[(&str, &str)] = &[
            ("/A.rel[/T{v=x}B]", "/A.rel[/T{v=x}B]"),
            ("/A{v=x}B.rel[/T{w=y}]", "/A/B.rel[/T{w=y}]"),
            ("/A{v=x}.rel[/T{w=y}].attr", "/A.rel[/T{w=y}].attr"),
            ("../A{v=x}", "../A"),
        ];
        for (input, expected) in cases {
            let p = raw(input);
            assert_eq!(p.strip_variant_selections().as_str(), *expected, "input {input}");
        }
    }

    #[test]
    fn has_variant_selection() {
        // A selection anywhere in the prim chain counts — on relative paths
        // too; a `{` that is not a prim-namespace variant (a
        // relationship-target bracket) does not.
        let cases: &[(&str, bool)] = &[
            ("/A/B", false),
            ("/A{set=sel}", true),
            ("/A{set=sel}/Child", true),
            ("/A{x=y}B{p=q}C", true),
            ("/A.rel[/B{x=y}]", false),
            ("../A{v=x}", true),
            ("..", false),
        ];
        for (input, expected) in cases {
            assert_eq!(raw(input).has_variant_selection(), *expected, "input {input}");
        }
    }

    #[test]
    fn test_last_element() {
        // Render the element as an owned string so it doesn't borrow the
        // temporary `Path`: `name`, `.name` for a property, `{set=sel}`.
        let last = |s: &str| -> Option<String> {
            raw(s).last_element().map(|e| match e {
                PathElement::Prim(name) => name.to_owned(),
                PathElement::Property(name) => format!(".{name}"),
                PathElement::Variant { set, selection } => format!("{{{set}={selection}}}"),
                PathElement::Target(target) => format!("[{target}]"),
                PathElement::RelationalAttribute(name) => format!("rel .{name}"),
                PathElement::Mapper(target) => format!(".mapper[{target}]"),
                PathElement::MapperArg(name) => format!("arg .{name}"),
                PathElement::Expression => ".expression".to_owned(),
            })
        };

        assert_eq!(last("/A/B").as_deref(), Some("B"));
        assert_eq!(last("/A").as_deref(), Some("A"));
        assert_eq!(last("/A.points").as_deref(), Some(".points"));
        assert_eq!(last("/A.inputs:diffuse").as_deref(), Some(".inputs:diffuse"));
        // The whole property name, even one containing dots (so parent() plus
        // this element reconstruct the path) — `append_property("foo.bar")`.
        assert_eq!(last("/A.foo.bar").as_deref(), Some(".foo.bar"));
        assert_eq!(last("/A{set=sel}").as_deref(), Some("{set=sel}"));
        assert_eq!(last("/A{x=y}{p=q}").as_deref(), Some("{p=q}"));
        assert_eq!(last("/"), None);
        assert_eq!(last(""), None);
        assert_eq!(last("/A.rel[/Target]").as_deref(), Some("[/Target]"));
        // A malformed tail has no clean final element — None, not the last
        // parsed prim.
        assert_eq!(last("/A{bad"), None);
        assert_eq!(last("/A.rel[/T"), None);
        assert_eq!(last("/{x=y}"), None);
    }

    /// `depth` counts the parent steps to the absolute root, and `nth_parent`
    /// takes any number of them.
    #[test]
    fn depth_counts_parents() -> Result<()> {
        for (path, depth) in [
            ("/", 0),
            ("/A", 1),
            ("/A{v=}", 2),
            ("/A{v=s}", 2),
            ("/A{v=s}B", 3),
            ("/A.x", 2),
            ("/A.r[/T]", 3),
            ("/A.r[/T].w", 4),
        ] {
            let parents = Path::new(path)?.ancestors().count() - 1;
            assert_eq!(Path::new(path)?.depth(), depth, "{path}");
            assert_eq!(parents, depth, "{path}");
            let path = Path::new(path)?;
            for (n, ancestor) in path.ancestors().enumerate() {
                assert_eq!(path.nth_parent(n), Some(ancestor), "{path} {n}");
            }
            assert_eq!(path.nth_parent(depth + 1), None, "{path}");
        }
        Ok(())
    }

    /// Each kind of last element, with its parent and its text, as C++
    /// `SdfPath` classifies the path (probed against OpenUSD 26.08): which
    /// element a `.mapper[…]` or `.expression` is depends on the one before
    /// it, and `../` anchors a property.
    #[test]
    fn element_kinds() -> Result<()> {
        use PathElement::*;
        #[rustfmt::skip]
        let cases: &[(&str, PathElement<'_>, Option<&str>, &str)] = &[
            ("/A/B", Prim("B"), Some("/A"), "B"),
            ("/A{v=s}B", Prim("B"), Some("/A{v=s}"), "B"),
            ("../A", Prim("A"), Some(".."), "A"),
            ("/A{v=s}", Variant { set: "v", selection: "s" }, Some("/A"), "{v=s}"),
            ("/A.x", Property("x"), Some("/A"), ".x"),
            ("/A{v=s}.x", Property("x"), Some("/A{v=s}"), ".x"),
            (".x", Property("x"), Some(""), ".x"),
            ("../.attr", Property("attr"), Some(".."), ".attr"),
            ("/A.mapper", Property("mapper"), Some("/A"), ".mapper"),
            ("/A.expression", Property("expression"), Some("/A"), ".expression"),
            ("/A.foo.bar", Property("foo.bar"), Some("/A"), ".foo.bar"),
            ("/A.r[/T]", Target("/T"), Some("/A.r"), "[/T]"),
            ("/A.mapper[/T]", Target("/T"), Some("/A.mapper"), "[/T]"),
            ("../.mapper[/T]", Target("/T"), Some("../.mapper"), "[/T]"),
            ("/A.x[../B.y]", Target("../B.y"), Some("/A.x"), "[../B.y]"),
            ("/A.r[/B.s[/C]]", Target("/B.s[/C]"), Some("/A.r"), "[/B.s[/C]]"),
            ("/A.r[/T].w", RelationalAttribute("w"), Some("/A.r[/T]"), ".w"),
            ("/A.r[/T].w:ns", RelationalAttribute("w:ns"), Some("/A.r[/T]"), ".w:ns"),
            ("/A.r[/T].expression", RelationalAttribute("expression"), Some("/A.r[/T]"), ".expression"),
            ("/A.r[/T].w[/U]", Target("/U"), Some("/A.r[/T].w"), "[/U]"),
            ("/A.x[/T].mapper[/U]", Target("/U"), Some("/A.x[/T].mapper"), "[/U]"),
            ("/A.x.mapper[/T]", Mapper("/T"), Some("/A.x"), ".mapper[/T]"),
            ("/A.r[/T].w.mapper[/U]", Mapper("/U"), Some("/A.r[/T].w"), ".mapper[/U]"),
            ("/A.x.mapper[/T].k", MapperArg("k"), Some("/A.x.mapper[/T]"), ".k"),
            ("/A.x.mapper[.y].k", MapperArg("k"), Some("/A.x.mapper[.y]"), ".k"),
            ("/A.x.mapper[/T].expression", MapperArg("expression"), Some("/A.x.mapper[/T]"), ".expression"),
            ("/A.x.expression", Expression, Some("/A.x"), ".expression"),
            ("/A.r[/T].w.expression", Expression, Some("/A.r[/T].w"), ".expression"),
            // Tails C++ rejects: a further dotted name continues the one
            // before it, and a bracket is one more target.
            ("/A.x.mapper[/T].k.z", MapperArg("k.z"), Some("/A.x.mapper[/T]"), ".k.z"),
            ("/A.x[/T][/U]", Target("/U"), Some("/A.x[/T]"), "[/U]"),
            ("/A.r[/T].w[/U].x", RelationalAttribute("x"), Some("/A.r[/T].w[/U]"), ".x"),
            ("/A.foo.expression.bar", Property("foo.expression.bar"), Some("/A"), ".foo.expression.bar"),
        ];
        for &(text, element, parent, element_text) in cases {
            let path = Path::new(text)?;
            assert_eq!(path.last_element(), Some(element), "element of {text}");
            assert_eq!(path.parent().as_ref().map(Path::as_str), parent, "parent of {text}");
            assert_eq!(path.element_text(), element_text, "element text of {text}");
            // The element appended to the parent is the path again, except
            // for a dotted mapper argument and a target on a target, which no
            // builder makes.
            let built = !matches!(text, "/A.x.mapper[/T].k.z" | "/A.x[/T][/U]");
            if let Some(parent) = path.parent().filter(|parent| built && !parent.is_empty()) {
                let appended = match element {
                    Property(name) => parent.append_property(name)?,
                    _ => parent.append_element(element_text)?,
                };
                assert_eq!(appended, path, "{element_text} appended to the parent of {text}");
            }
        }
        // The predicates name one kind each.
        let rel = Path::new("/A.r[/T].w")?;
        assert!(rel.is_relational_attribute() && !rel.is_prim_property() && !rel.is_target());
        assert!(Path::new("/A.mapper[/T]")?.is_target() && !Path::new("/A.mapper[/T]")?.is_mapper());
        assert!(Path::new("../.mapper[/T]")?.is_target());
        assert!(Path::new("/A.x.mapper[/T]")?.is_mapper());
        assert!(Path::new("/A.x.mapper[/T].k")?.is_mapper_arg());
        assert!(Path::new("/A.x.expression")?.is_expression());
        assert!(Path::new("../.attr")?.is_prim_property());
        Ok(())
    }

    /// A common path read from its end splits as the whole text does.
    #[test]
    fn split_from_end() {
        for text in [
            "/A",
            "/A/B",
            "/A.x",
            "/A/B.ns:x",
            "/A{v=s}",
            "/A{v=1.5}",
            "/A{x=y}{p=q}",
            "/A{v=s}B",
            "/A{v=1.5}B/C",
            "/A{v=s}.x",
            "/A{v=}",
        ] {
            assert_eq!(split_prim_name(text), split_text(text), "{text}");
            assert!(split_prim_name(text).is_some(), "{text}");
        }
        for text in ["/", "/A.x.y", "/A.r[/T]", "../A", "A/B", "/{x=y}", "/A{bad", ".x"] {
            assert!(split_prim_name(text).is_none(), "{text}");
        }
    }

    /// A chain of successive targets and relational attributes far longer
    /// than any recursion could follow classifies in one scan.
    #[test]
    fn element_long_chain() -> Result<()> {
        let path = Path::new(&["/A.r", &"[/T].w".repeat(50_000)].concat())?;
        assert!(path.is_relational_attribute());
        assert!(path.parent().is_some_and(|parent| parent.is_target()));
        Ok(())
    }

    /// A property takes a target, a mapper and an expression, a target a
    /// relational attribute, and a mapper an argument; anything else is
    /// refused, as is a name of the wrong shape.
    #[test]
    fn append_property_specs() -> Result<()> {
        let (attr, target) = (Path::new("/A.x")?, Path::new("/T.y")?);
        assert_eq!(attr.append_target(&target)?.as_str(), "/A.x[/T.y]");
        let mapper = attr.append_mapper(&target)?;
        assert_eq!(mapper.as_str(), "/A.x.mapper[/T.y]");
        assert_eq!(mapper.append_mapper_arg("k")?.as_str(), "/A.x.mapper[/T.y].k");
        assert_eq!(attr.append_expression()?.as_str(), "/A.x.expression");
        let relational = Path::new("/A.r")?
            .append_target(&target)?
            .append_relational_attribute("w")?;
        assert_eq!(relational.as_str(), "/A.r[/T.y].w");
        assert!(relational.append_mapper(&target)?.is_mapper());
        assert!(relational.append_expression()?.is_expression());
        assert!(Path::new("../.attr")?.append_target(&target)?.is_target());
        let prim = Path::new("/A")?;
        assert!(prim.append_target(&target).is_err());
        assert!(prim.append_mapper(&target).is_err());
        assert!(prim.append_expression().is_err());
        assert!(attr.append_target(&Path::default()).is_err());
        assert!(attr.append_mapper_arg("k").is_err());
        assert!(attr.append_relational_attribute("w").is_err());
        assert!(mapper.append_mapper_arg("1k").is_err());
        assert!(mapper.append_relational_attribute("w").is_err());
        assert!(attr.append_expression()?.append_target(&target).is_err());
        // A property named `mapper` takes targets, not arguments.
        let named = Path::new("/A.mapper")?.append_target(&target)?;
        assert!(named.append_mapper_arg("k").is_err());
        // A target on the dotted property `foo.mapper` would read as a
        // mapper of `/A.foo`.
        assert!(Path::new("/A.foo.mapper")?.append_target(&target).is_err());
        // A dotted relational attribute name would read as something else.
        let target_path = attr.append_target(&target)?;
        let err = target_path.append_relational_attribute("w.expression").unwrap_err();
        assert_eq!(err.input, "/A.x[/T.y].w.expression");
        assert_eq!(&err.input[err.offset..], ".expression");
        // So would a dotted property name ending in `expression`.
        assert!(prim.append_property("x.expression").is_err());
        Ok(())
    }

    /// `make_absolute` anchors the target of the last target or mapper
    /// element at the result's nearest prim, an absolute path's included, as
    /// C++ `SdfPath::MakeAbsolutePath` does (probed against OpenUSD 26.08).
    #[test]
    fn make_absolute_targets() -> Result<()> {
        let abs = |anchor: &str, path: &str| -> Result<String> {
            Ok(Path::new(anchor)?.make_absolute(&Path::new(path)?).as_str().to_owned())
        };
        assert_eq!(abs("/X", "/A.r[../B].w[C]")?, "/A.r[../B].w[/A/C]");
        assert_eq!(abs("/X", "/A.r[../B]")?, "/A.r[/B]");
        assert_eq!(abs("/X/Y", ".r[../B].w[C]")?, "/X/Y.r[../B].w[/X/Y/C]");
        assert_eq!(abs("/", "/A{v=s}.r[B]")?, "/A{v=s}.r[/A/B]");
        assert_eq!(abs("/X", "/T.r[Child].w")?, "/T.r[/T/Child].w");
        assert_eq!(abs("/X", "/A.x.mapper[.y].k")?, "/A.x.mapper[/A.y].k");
        // A nested target is a path of its own, anchored at its own prim.
        assert_eq!(abs("/X", "/A.r[/B.s[C]]")?, "/A.r[/B.s[/B/C]]");
        assert_eq!(abs("/X", "/A.r[/B]")?, "/A.r[/B]");
        Ok(())
    }

    #[test]
    fn test_split_property() {
        let split = |s: &str| {
            raw(s)
                .split_property()
                .map(|(p, n)| (p.as_str().to_owned(), n.to_owned()))
        };
        let owned = |p: &str, n: &str| Some((p.to_owned(), n.to_owned()));

        assert_eq!(split("/World/Mesh.points"), owned("/World/Mesh", "points"));
        assert_eq!(split("/Mat.inputs:diffuse"), owned("/Mat", "inputs:diffuse"));
        // Relative property (no slash) decomposes too — the inverse of
        // append_property.
        assert_eq!(split("Foo.bar"), owned("Foo", "bar"));
        // Not a property path.
        assert_eq!(split("/World/Mesh"), None);
        assert_eq!(split("/"), None);
    }

    #[test]
    fn test_property_suffix() {
        let suffix = |s: &str| raw(s).property_suffix().to_owned();

        assert_eq!(suffix("/A.points"), ".points");
        assert_eq!(suffix("/A/B.inputs:diffuse"), ".inputs:diffuse");
        // Relative property (no slash).
        assert_eq!(suffix("Foo.bar"), ".bar");
        // A prim path has no property suffix.
        assert_eq!(suffix("/A"), "");
    }

    #[test]
    fn test_split_prim() {
        let split = |s: &str| {
            let path = raw(s);
            let (prim, suffix) = path.split_prim();
            (prim.as_str().to_owned(), suffix.to_owned())
        };
        let owned = |p: &str, s: &str| (p.to_owned(), s.to_owned());

        assert_eq!(split("/World/Mesh.points"), owned("/World/Mesh", ".points"));
        assert_eq!(split("/A.rel[/T].attr"), owned("/A", ".rel[/T].attr"));
        assert_eq!(split("/A{v=x}B.attr"), owned("/A{v=x}B", ".attr"));
        assert_eq!(split("Foo.bar"), owned("Foo", ".bar"));
        // A prim path is its own prim, with no suffix.
        assert_eq!(split("/World/Mesh"), owned("/World/Mesh", ""));
        // A trailing variant selection is not part of the prim path.
        assert_eq!(split("/A{v=x}"), owned("/A", "{v=x}"));
    }

    #[test]
    fn test_components() {
        // Render each component as an owned string so the result doesn't borrow
        // the temporary `Path`: a prim is its name, a variant is `{set=sel}`.
        let parse = |s: &str| -> (Vec<String>, String) {
            let p = raw(s);
            let mut it = p.components();
            let items = it
                .by_ref()
                .map(|c| match c {
                    PathComponent::Prim(name) => name.to_owned(),
                    PathComponent::Variant { set, selection } => format!("{{{set}={selection}}}"),
                })
                .collect();
            (items, it.remainder().to_owned())
        };
        let case = |items: &[&str]| items.iter().map(|s| (*s).to_string()).collect::<Vec<_>>();

        // Prim names and variant selections, in order, fully consumed. A prim
        // child attaches directly to a variant selection (canonical form).
        assert_eq!(parse("/A/B/C"), (case(&["A", "B", "C"]), String::new()));
        assert_eq!(parse("/A{x=y}B"), (case(&["A", "{x=y}", "B"]), String::new()));
        assert_eq!(parse("/A{x=y}B/C"), (case(&["A", "{x=y}", "B", "C"]), String::new()));
        assert_eq!(
            parse("/A{x=y}{p=q}C"),
            (case(&["A", "{x=y}", "{p=q}", "C"]), String::new())
        );
        assert_eq!(parse("/A{x=y}{p=q}"), (case(&["A", "{x=y}", "{p=q}"]), String::new()));
        // An empty selection (variant-set path) is yielded verbatim.
        assert_eq!(parse("/A{x=}"), (case(&["A", "{x=}"]), String::new()));

        // A property suffix ends the prim namespace and stays in the remainder.
        assert_eq!(parse("/A.attr"), (case(&["A"]), ".attr".to_owned()));
        assert_eq!(parse("/A{x=y}B.attr"), (case(&["A", "{x=y}", "B"]), ".attr".to_owned()));
        // The non-canonical slash-after-variant form is not consumed past the
        // variant: the stray `/B` is left in the remainder.
        assert_eq!(parse("/A{x=y}/B"), (case(&["A", "{x=y}"]), "/B".to_owned()));

        // Malformed input stops parsing, leaving the bad tail in the remainder.
        assert_eq!(parse("/A{x=y"), (case(&["A"]), "{x=y".to_owned()));
        assert_eq!(parse("/A{x}"), (case(&["A"]), "{x}".to_owned()));
        assert_eq!(parse("/A/"), (case(&["A"]), "/".to_owned()));
        assert_eq!(parse("/A//B"), (case(&["A"]), "//B".to_owned()));

        // The root and empty paths have no components.
        assert_eq!(parse("/"), (Vec::<String>::new(), String::new()));
    }

    #[test]
    fn test_has_prefix() {
        let cases: &[(&str, &str, bool)] = &[
            ("/A/B/C", "/A", true),
            ("/A/B/C", "/A/B", true),
            ("/A/B/C", "/A/B/C", true),
            ("/A/B/C", "/A/B/D", false),
            ("/Foobar", "/Foo", false),
            ("/A{set=sel}", "/A", true),
            // A child attaches directly to a variant selection (canonical form).
            ("/A{set=sel}B", "/A{set=sel}", true),
            ("/A{set=sel}B", "/A", true),
            ("/A.attr", "/A", true),
            ("/A.rel[/B]", "/A.rel", true),
            ("/A.rel[/B].w", "/A.rel", true),
            ("/A.rel[/B].w", "/A.rel[/B]", true),
            ("/A.rel[/B]", "/A", true),
            ("/A.rel", "/A.rel[/B]", false),
            ("/A", "/", true),
            ("/", "/", true),
            ("/A/B", "/A/B/C", false),
        ];
        for (path, prefix, expected) in cases {
            let p = Path::new(path).unwrap();
            let pre = Path::new(prefix).unwrap();
            assert_eq!(p.has_prefix(&pre), *expected, "{path}.has_prefix({prefix})");
        }
        // The empty path neither has a prefix nor is one.
        let empty = Path::default();
        assert!(!Path::abs_root().has_prefix(&empty));
        assert!(!Path::new("../A").unwrap().has_prefix(&empty));
        assert!(!empty.has_prefix(&empty));
        assert!(!empty.has_prefix(&Path::abs_root()));
        let listed = cases.iter().flat_map(|&(a, b, _)| [a, b]);
        let all: Vec<Path> = listed.map(|text| Path::new(text).unwrap()).chain([empty]).collect();
        for a in &all {
            for b in &all {
                assert_eq!(a.is_nested_with(b), a.has_prefix(b) || b.has_prefix(a), "{a} {b}");
            }
        }
    }

    #[test]
    fn test_path_cmp() {
        // Less then
        assert!(Path::from_str("aaa").unwrap() < Path::from_str("aab").unwrap());
        assert!(Path::from_str("/").unwrap() < Path::from_str("/a").unwrap());

        // Greater then
        assert!(Path::from_str("aab").unwrap() > Path::from_str("aaa").unwrap());

        // Less equal
        assert!(Path::from_str("aaa").unwrap() <= Path::from_str("aab").unwrap());
        assert!(Path::from_str("aaa").unwrap() <= Path::from_str("aaa").unwrap());

        // Greater equal
        assert!(Path::from_str("aab").unwrap() >= Path::from_str("aaa").unwrap());
        assert!(Path::from_str("aaa").unwrap() >= Path::from_str("aaa").unwrap());
    }

    #[test]
    fn test_parent() {
        #[rustfmt::skip]
        let cases: &[(&str, Option<&str>)] = &[
            ("/A/B/C",       Some("/A/B")),
            ("/A/B",         Some("/A")),
            ("/A",           Some("/")),
            ("/",            None),
            ("",             None),
            // A property's parent is its owning prim.
            ("/A.attr",      Some("/A")),
            ("/A/B.attr",    Some("/A/B")),
            ("/A.foo:bar",   Some("/A")),
            // A variant selection's parent is the prim (or enclosing variant).
            ("/A{x=y}",      Some("/A")),
            ("/A/B{x=y}",    Some("/A/B")),
            ("/A{x=y}{p=q}",  Some("/A{x=y}")),
            // A child attaches directly to a variant selection (canonical form).
            ("/A{x=y}B",     Some("/A{x=y}")),
            ("/A{x=y}B/C",   Some("/A{x=y}B")),
            ("/A{x=y}.attr", Some("/A{x=y}")),
            // Relative paths must not self-parent (would loop a parent walk).
            ("Foo.bar",      Some("Foo")),
            ("Foo",          None),
            ("..",           None),
        ];

        for &(path, expected) in cases {
            let parent = raw(path).parent();
            let parent = parent.as_ref().map(|p| p.as_str());
            assert_eq!(parent, expected, "parent of {path:?}");
            // A parent must make progress — never return the path itself.
            assert_ne!(parent, Some(path), "self-parent on {path:?}");
        }
    }

    #[test]
    fn ancestors_walk() {
        let p = Path::new("/A/B/C.attr").unwrap();
        let strs = |it: &mut dyn Iterator<Item = Path>| it.map(|a| a.as_str().to_string()).collect::<Vec<_>>();
        assert_eq!(strs(&mut p.ancestors()), ["/A/B/C.attr", "/A/B/C", "/A/B", "/A", "/"]);
        // `strict_ancestors` drops self; `ancestors_below_root` drops the root.
        assert_eq!(strs(&mut p.strict_ancestors()), ["/A/B/C", "/A/B", "/A", "/"]);
        assert_eq!(
            strs(&mut p.ancestors_below_root()),
            ["/A/B/C.attr", "/A/B/C", "/A/B", "/A"]
        );
        assert_eq!(strs(&mut p.strict_ancestors_below_root()), ["/A/B/C", "/A/B", "/A"]);
        // The pseudo-root yields only itself, no strict ancestors, nothing below.
        assert_eq!(Path::abs_root().ancestors().count(), 1);
        assert_eq!(Path::abs_root().strict_ancestors().count(), 0);
        assert_eq!(Path::abs_root().ancestors_below_root().count(), 0);
        assert_eq!(Path::abs_root().strict_ancestors_below_root().count(), 0);
        assert_eq!(Path::new("/A").unwrap().strict_ancestors_below_root().count(), 0);
    }

    #[test]
    fn test_name() {
        #[rustfmt::skip]
        let cases: &[(&str, Option<&str>)] = &[
            ("/A/B/C", Some("C")),
            ("/A/B",   Some("B")),
            ("/A",     Some("A")),
            // A child attaches directly to a variant selection (canonical form).
            ("/A{x=y}B", Some("B")),
            ("/",      None),
            ("",       None),
            ("Foo",    Some("Foo")),
        ];

        for &(path, expected) in cases {
            assert_eq!(raw(path).name(), expected, "name of {path:?}",);
        }
    }

    #[test]
    fn test_replace_prefix() {
        let p = |s| Path::new(s).unwrap();

        // An empty path replaces nothing and is no replacement.
        let empty = Path::default();
        assert_eq!(p("/A/B").replace_prefix(&p("/A"), &empty), None);
        assert_eq!(p("/A").replace_prefix(&p("/A"), &empty), None);
        assert_eq!(p("/A").replace_prefix(&empty, &p("/B")), None);
        assert_eq!(empty.replace_prefix(&empty, &p("/B")), None);

        // A root child attaches directly to a variant-selection prefix.
        assert_eq!(
            p("/Foo/Bar").replace_prefix(&p("/"), &p("/A{v=s}")).unwrap().as_str(),
            "/A{v=s}Foo/Bar"
        );

        // Exact match.
        assert_eq!(
            p("/Ref").replace_prefix(&p("/Ref"), &p("/MyPrim")).unwrap().as_str(),
            "/MyPrim"
        );

        // Child remapping.
        assert_eq!(
            p("/Ref/Child")
                .replace_prefix(&p("/Ref"), &p("/MyPrim"))
                .unwrap()
                .as_str(),
            "/MyPrim/Child"
        );

        // Deeper nesting.
        assert_eq!(
            p("/Ref/A/B").replace_prefix(&p("/Ref"), &p("/X")).unwrap().as_str(),
            "/X/A/B"
        );

        // Remap to root.
        assert_eq!(
            p("/Ref/Child").replace_prefix(&p("/Ref"), &p("/")).unwrap().as_str(),
            "/Child"
        );

        // Property paths still live under the owning prim namespace for
        // composition maps; the `.` separator must count as a prefix boundary.
        assert_eq!(
            p("/Ref.outputs:out")
                .replace_prefix(&p("/Ref"), &p("/MyPrim"))
                .unwrap()
                .as_str(),
            "/MyPrim.outputs:out"
        );

        // No match.
        assert!(p("/Other").replace_prefix(&p("/Ref"), &p("/MyPrim")).is_none());

        // Partial name overlap must not match (e.g. /RefExtra should not match /Ref).
        assert!(p("/RefExtra").replace_prefix(&p("/Ref"), &p("/X")).is_none());

        // A variant-direct child (`/A{v=s}B`) remapped off the variant regains a
        // `/` separator; remapped onto another variant it still attaches directly.
        assert_eq!(
            p("/A{v=s}B").replace_prefix(&p("/A{v=s}"), &p("/A")).unwrap().as_str(),
            "/A/B"
        );
        assert_eq!(
            p("/A{v=s}B")
                .replace_prefix(&p("/A{v=s}"), &p("/X{w=t}"))
                .unwrap()
                .as_str(),
            "/X{w=t}B"
        );
        // A deeper child under the variant-direct prim keeps its own `/`.
        assert_eq!(
            p("/A{v=s}B/C")
                .replace_prefix(&p("/A{v=s}"), &p("/A"))
                .unwrap()
                .as_str(),
            "/A/B/C"
        );
    }

    #[test]
    fn test_append_variant_selection() {
        let p = Path::new("/MyPrim").unwrap();
        assert_eq!(
            p.append_variant_selection("model", "high").unwrap().as_str(),
            "/MyPrim{model=high}"
        );
    }

    #[test]
    fn validate_identifier() {
        // Valid identifiers
        assert!(Path::is_valid_identifier("_"));
        assert!(Path::is_valid_identifier("x"));
        assert!(Path::is_valid_identifier("_1"));
        assert!(Path::is_valid_identifier("a1"));
        assert!(Path::is_valid_identifier("test"));
        assert!(Path::is_valid_identifier("_test"));
        assert!(Path::is_valid_identifier("test123"));
        assert!(Path::is_valid_identifier("Test"));
        assert!(Path::is_valid_identifier("teST"));
        assert!(Path::is_valid_identifier("TEST"));

        // Invalid ones
        assert!(!Path::is_valid_identifier(""));
        assert!(!Path::is_valid_identifier(" "));
        assert!(!Path::is_valid_identifier("?"));
        assert!(!Path::is_valid_identifier("1"));
        assert!(!Path::is_valid_identifier("x!"));
        assert!(!Path::is_valid_identifier("_abc?"));
        assert!(!Path::is_valid_identifier("_!"));
        assert!(!Path::is_valid_identifier("test "));
        assert!(!Path::is_valid_identifier(" test"));
        assert!(!Path::is_valid_identifier("te st"));
        assert!(!Path::is_valid_identifier("te.st"));
        assert!(!Path::is_valid_identifier("te:st"));
    }

    #[test]
    fn make_absolute() {
        let abs = |anchor, target| raw(anchor).make_absolute(&raw(target));

        assert_eq!(abs("/A/B", "/X/Y").as_str(), "/X/Y");
        assert!(abs("/A/B", "").is_empty());
        assert_eq!(abs("/A/B", "../C").as_str(), "/A/C");
        assert_eq!(abs("/A/B/C", "../../D").as_str(), "/A/D");

        // A path may climb to the pseudo-root and no further.
        assert_eq!(abs("/A", "..").as_str(), "/");
        assert_eq!(abs("/A/B", "../../C").as_str(), "/C");
        for (anchor, climbing) in [("/", ".."), ("/", "../C"), ("/A", "../../C"), ("/A/B", "../../../C")] {
            assert!(abs(anchor, climbing).is_empty(), "{anchor} {climbing}");
        }
        for target in ["/A.r[../../B]", "/A.r[../../B].w", "/A.r.mapper[../../B]"] {
            assert!(abs("/", target).is_empty(), "{target}");
        }
        assert_eq!(abs("/A", "../X").as_str(), "/X");
        assert_eq!(abs("/A/B", "..").as_str(), "/A");
        assert_eq!(abs("/A/B", "C/D").as_str(), "/A/B/C/D");

        // The `..` walk respects the variant-selection boundary: the parent of
        // `/A{v=s}B` is `/A{v=s}`, and a child reattaches directly after `}`.
        assert_eq!(abs("/A{v=s}B", "../C").as_str(), "/A{v=s}C");
        assert_eq!(abs("/A{v=s}B", "C").as_str(), "/A{v=s}B/C");
        assert_eq!(abs("/A{v=s}B", "..").as_str(), "/A{v=s}");

        // A property-relative tail attaches to the prim via `.`, not `/`.
        assert_eq!(abs("/Shader", ".outputs:surface").as_str(), "/Shader.outputs:surface");
        assert_eq!(abs("/A/B", "../.attr").as_str(), "/A.attr");
    }

    #[test]
    fn append_variant_segment() {
        let p = raw;

        // Variant set and selection attach directly without a slash separator.
        assert_eq!(p("/A").append_variant_segment("{v=sel}").unwrap().as_str(), "/A{v=sel}");
        assert_eq!(
            p("/A/B").append_variant_segment("{color=red}").unwrap().as_str(),
            "/A/B{color=red}"
        );
        // Empty selection (variant set path).
        assert_eq!(p("/A").append_variant_segment("{v=}").unwrap().as_str(), "/A{v=}");
        // Nested variant segments stack.
        assert_eq!(
            p("/A{v=x}").append_variant_segment("{w=y}").unwrap().as_str(),
            "/A{v=x}{w=y}"
        );
    }

    #[test]
    fn variant_segment_rejects() {
        let p = raw("/A");
        assert!(p.append_variant_segment("{v=sel").is_err());
        assert!(p.append_variant_segment("v=sel}").is_err());
        assert!(p.append_variant_segment("{vsel}").is_err());
        assert!(p.append_variant_segment("{=x}").is_err());
        assert!(p.append_variant_segment("{v=s l}").is_err());
    }

    #[test]
    fn parse_accepts() {
        #[rustfmt::skip]
        let cases = [
            "/", ".", "..", "../..", "../C.foo", "Foo", "A/B/C",
            "/A.foo:bar:baz", "/A{x=y}", "/A{x=}", "/A{x=y}{p=q}",
            "/A{x=y}B", "/A{x=y}.attr", ".bar", "../.foo[target].bar",
            "/A.rel[/T].attr", "/A.rel1[/A/B.rel2[/C].attr2].attr1",
            "/foo/bar.attr.mapper[/target].arg", "/A.attr[/target.attr]",
            "/A.foo.bar", "/_underscore/_1", "/Ünïcode/日本",
        ];
        for case in cases {
            assert!(Path::new(case).is_ok(), "should parse: {case}");
        }
    }

    #[test]
    fn parse_rejects() {
        #[rustfmt::skip]
        let cases = [
            "", "/foo bar", "//A", "/A/", "../", "/A{x=y", "/A{x}",
            "/{x=y}", "/.foo", "./A", "..foo", "/A.", "/A.foo::bar",
            "/A.foo:", "/A.rel[/T", "/A[3]", "/A{x=y}/B", "/A{=y}",
            "/A.rel[]", "/A..b", "/1digit", "/A.foo/bar", "/A{x=y}}",
        ];
        for case in cases {
            assert!(Path::new(case).is_err(), "should reject: {case}");
        }
    }

    #[test]
    fn parse_error_details() {
        let err = Path::new("/World/foo bar").unwrap_err();
        assert_eq!(err.offset, 10);
        assert_eq!(err.reason, "invalid character in identifier");

        let err = Path::new("").unwrap_err();
        assert_eq!(err.reason, "empty path");

        // The offset points into the embedded target of a bracketed path.
        let err = Path::new("/A.rel[/T x].attr").unwrap_err();
        assert_eq!(err.offset, 9);
    }

    #[test]
    fn parse_depth_cap() {
        // Reasonable nesting parses; pathological nesting is refused rather
        // than recursing without bound.
        let nested = |n: usize| {
            let mut path = String::from("/B");
            for _ in 0..n {
                path = format!("/A.r[{path}]");
            }
            path
        };
        assert!(Path::new(&nested(8)).is_ok());
        assert!(Path::new(&nested(70)).is_err());
    }

    #[test]
    fn dotted_variant_names() {
        // A dot inside a variant name is not a property separator.
        let p = Path::new("/A{v=1.5}.attr").unwrap();
        assert_eq!(p.prim_path().as_str(), "/A{v=1.5}");
        assert_eq!(p.parent().unwrap().as_str(), "/A{v=1.5}");
        assert_eq!(Path::new("Foo{v=1.5}.attr").unwrap().prim_path().as_str(), "Foo{v=1.5}");
    }

    #[test]
    fn append_property_rejects_base() {
        // Bases that cannot own properties error instead of minting an
        // unparseable path.
        assert!(Path::abs_root().append_property("y").is_err());
        assert!(raw("").append_property("y").is_err());
        // A relative anchor owns properties, as in C++.
        assert_eq!(Path::new("..").unwrap().append_property("y").unwrap().as_str(), "../.y");
        assert_eq!(
            Path::new("../..").unwrap().append_property("y").unwrap().as_str(),
            "../../.y"
        );
        assert_eq!(Path::new(".").unwrap().append_property("y").unwrap().as_str(), ".y");
        // A relational-attribute target still owns properties.
        assert!(Path::new("/A.rel[/T]").unwrap().append_property("x").is_ok());
    }

    #[test]
    fn append_path_rejects_anchored() {
        // `.`-anchored arguments cannot attach under a prim namespace.
        assert!(Path::new("/A/B").unwrap().append_path("../C").is_err());
        assert!(Path::new("/A").unwrap().append_path(".attr").is_err());
        // The reflexive base is the identity anchor.
        assert_eq!(Path::new(".").unwrap().append_path("C/D").unwrap().as_str(), "C/D");
    }

    #[test]
    fn variant_selection_rejects() {
        let p = Path::new("/A").unwrap();
        assert!(p.append_variant_selection("bad name", "x").is_err());
        assert!(p.append_variant_selection("v", "bad sel").is_err());
        assert!(p.append_variant_selection("", "x").is_err());
        assert!(Path::abs_root().append_variant_selection("v", "x").is_err());
        assert!(
            Path::new("/A.attr")
                .unwrap()
                .append_variant_selection("v", "x")
                .is_err()
        );
        // The variant alphabet allows `.`, `-`, and `|`.
        assert_eq!(
            p.append_variant_selection("v", "hi-res.2|b").unwrap().as_str(),
            "/A{v=hi-res.2|b}"
        );
    }

    #[test]
    fn make_absolute_unrepresentable() {
        // A property-relative step anchored at the pseudo-root has no
        // representable result: the empty path, as in C++.
        let anchor = Path::new("/X.r").unwrap();
        assert!(anchor.make_absolute(&Path::new("../.y").unwrap()).is_empty());
        assert_eq!(anchor.make_absolute(&Path::new("../Y.y").unwrap()).as_str(), "/Y.y");
    }

    #[test]
    fn unicode_alphabet_agreement() {
        // The lenient non-ASCII identifier rule holds across the read-side
        // classifiers, not just the validator.
        let p = Path::new("/A.p\u{2603}").unwrap();
        assert!(p.is_property());
        assert_eq!(p.parent().unwrap().as_str(), "/A");
        let stripped = Path::new("/A{v=x}\u{2206}B").unwrap().strip_variant_selections();
        assert_eq!(stripped.as_str(), "/A/\u{2206}B");
    }

    /// Every derivation of a parsed path must itself re-validate — the
    /// contract `from_str_unchecked` debug-asserts.
    #[test]
    fn derived_revalidate() {
        for case in ["/A/B/C.attr", "/A{x=y}B", "../C.foo", "/A.rel[/T].attr"] {
            let path = Path::new(case).unwrap();
            for derived in [path.prim_path(), path.strip_variant_selections()] {
                let text = derived.as_str();
                assert!(text.is_empty() || Path::new(text).is_ok(), "derived {text} of {case}");
            }
            for ancestor in path.ancestors() {
                assert!(Path::new(ancestor.as_str()).is_ok(), "ancestor {ancestor} of {case}");
            }
        }
    }
}
