//! Namespace mapping function (`PcpMapFunction` equivalent).
//!
//! A [`MapFunction`] translates paths from one namespace to another using a set
//! of (source, target) path pairs plus an optional whole-namespace root
//! identity. Mapping finds the longest matching prefix and applies
//! [`Path::replace_prefix`], then enforces the bidirectional-invertibility rule
//! (C++ `PcpMapFunction::_Map`) that drops a result shadowed by a closer
//! inverse match.
//!
//! This is the foundation for all namespace remapping in USD composition: each
//! arc (reference, inherit, variant, etc.) produces a map function that
//! translates between the arc target's namespace and the referencing prim's
//! namespace.

use crate::sdf::{self, Path};

/// Internal storage for the explicit path mapping pairs (the root identity is
/// kept as a separate flag, never as a pair).
///
/// The single-pair variant avoids a heap allocation for the common case
/// (one composition arc = one pair).
#[derive(Debug, Clone, PartialEq)]
enum PathMap {
    /// No explicit pairs.
    Empty,
    /// Exactly one pair, stored inline without heap allocation.
    Single((Path, Path)),
    /// Multiple pairs.
    Multi(Vec<(Path, Path)>),
}

impl PathMap {
    fn as_slice(&self) -> &[(Path, Path)] {
        match self {
            PathMap::Empty => &[],
            PathMap::Single(pair) => std::slice::from_ref(pair),
            PathMap::Multi(pairs) => pairs,
        }
    }

    fn from_vec(mut pairs: Vec<(Path, Path)>) -> Self {
        match pairs.len() {
            0 => PathMap::Empty,
            1 => PathMap::Single(pairs.remove(0)),
            _ => PathMap::Multi(pairs),
        }
    }
}

/// A namespace mapping function (C++
/// [`PcpMapFunction`](https://openusd.org/dev/api/class_pcp_map_function.html)).
/// Pair paths are owned, already-validated [`Path`] values; parse text with
/// [`Path::new`] before building a mapping.
///
/// Stores explicit (source, target) path pairs for longest-prefix matching plus
/// a `has_root_identity` flag (the `/ → /` catch-all that lets paths outside
/// the explicit domain map to themselves). Storing the root identity as a flag
/// — rather than a `(/, /)` pair — matches C++ and keeps the invertibility
/// check (`_HasBetterTargetMatch`) correct: a path that maps only via the
/// identity is dropped when a real pair's target shadows it.
#[derive(Debug, Clone, PartialEq)]
pub struct MapFunction {
    path_map: PathMap,
    /// Whether the whole-namespace identity `/ → /` is part of this mapping.
    has_root_identity: bool,
    /// Layer time offset associated with this mapping. Composes
    /// multiplicatively with other offsets when [`compose`](Self::compose) is
    /// called.
    time_offset: sdf::LayerOffset,
}

impl MapFunction {
    /// The identity mapping: maps every absolute path to itself.
    pub fn identity() -> Self {
        Self {
            path_map: PathMap::Empty,
            has_root_identity: true,
            time_offset: sdf::LayerOffset::IDENTITY,
        }
    }

    /// A null mapping that maps nothing.
    pub fn null() -> Self {
        Self {
            path_map: PathMap::Empty,
            has_root_identity: false,
            time_offset: sdf::LayerOffset::IDENTITY,
        }
    }

    /// Creates a mapping from the given (source, target) path pairs (C++
    /// `PcpMapFunction::Create`). A `(/, /)` pair is folded into the
    /// root-identity flag, and redundant pairs are canonicalized away.
    pub fn new(pairs: impl Into<Vec<(Path, Path)>>) -> Self {
        Self::from_parts(pairs.into(), false, sdf::LayerOffset::IDENTITY)
    }

    /// Builds a mapping from raw pairs, an initial root-identity flag, and a
    /// time offset: extracts any explicit `(/, /)` pair into the flag, then
    /// drops redundant pairs (C++ `_Canonicalize`).
    fn from_parts(mut pairs: Vec<(Path, Path)>, mut has_root_identity: bool, time_offset: sdf::LayerOffset) -> Self {
        pairs.retain(|(s, t)| {
            if s.is_abs_root() && t.is_abs_root() {
                has_root_identity = true;
                false
            } else {
                true
            }
        });
        // A lone pair is redundant only beside the root identity that maps it
        // to itself, or as a block of what maps nowhere.
        let lone = |(source, target): &(Path, Path)| match has_root_identity {
            true => source == target,
            false => target.is_empty(),
        };
        let pairs = match pairs.as_slice() {
            [pair] if lone(pair) => Vec::new(),
            [] | [_] => pairs,
            _ => Self::canonicalize(pairs, has_root_identity),
        };
        Self {
            path_map: PathMap::from_vec(pairs),
            has_root_identity,
            time_offset,
        }
    }

    /// Builds a mapping that keeps each of `pairs`. A block that
    /// [`translate_to_target`](Self::translate_to_target) can do without still
    /// stops [`map_source_to_target`](Self::map_source_to_target).
    fn from_exact(pairs: Vec<(Path, Path)>, has_root_identity: bool, time_offset: sdf::LayerOffset) -> Self {
        Self {
            path_map: PathMap::from_vec(pairs),
            has_root_identity,
            time_offset,
        }
    }

    /// Drops the pairs that change nothing beside the others and the root
    /// identity (C++ `_Canonicalize`). `(/A, /A)` is redundant beside the root
    /// identity, and so is `(/A/X/C, /B/X/C)` beside `(/A, /B)`, unless another
    /// pair has the target `/B/X`.
    ///
    /// Each pair is weighed against all that remain, shorter sources first and
    /// then in path order, so the pairs give one map in whichever order they
    /// come. C++ orders sources of one length by where they are in memory
    /// (`_PathPairOrder`), so where two pairs each make the other redundant it
    /// can keep either.
    fn canonicalize(mut pairs: Vec<(Path, Path)>, has_root_identity: bool) -> Vec<(Path, Path)> {
        let depth = |(source, _): &(Path, Path)| source.element_count();
        pairs.sort_by(|a, b| depth(a).cmp(&depth(b)).then_with(|| a.cmp(b)));
        pairs.dedup();
        if has_root_identity {
            pairs.insert(0, (Path::abs_root(), Path::abs_root()));
        }
        // TODO(perf): each pair is weighed by scans of all the others. A map
        // with relocations folded in has a pair for each one at or beneath its
        // site.
        let mut at = 0;
        while at < pairs.len() {
            if Self::is_redundant(&pairs, at) {
                pairs.remove(at);
            } else {
                at += 1;
            }
        }
        if has_root_identity {
            pairs.remove(0);
        }
        pairs
    }

    /// Whether the pair `at` adds nothing to the other `pairs`, the root
    /// identity among them (C++ `_IsRedundant`): the one above it maps its
    /// source to its target, or a path its source would map to belongs to
    /// another pair.
    fn is_redundant(pairs: &[(Path, Path)], at: usize) -> bool {
        let (source, target) = &pairs[at];
        // The pair above maps the source to a path of the same name.
        if !target.is_empty() && source.name() != target.name() {
            return false;
        }
        // The pair that maps the parent would map the source without this one.
        let above = source
            .parent()
            .and_then(|parent| Self::best_prefix(&parent, pairs, false, 0))
            .filter(|&above| !pairs[above].1.is_empty());
        let Some(above) = above else {
            return target.is_empty();
        };
        let (from, to) = &pairs[above];
        let Some(image) = source.replace_prefix(from, to) else {
            return false;
        };
        if target.is_empty() {
            return Self::has_better_target_match(pairs, &image, Some(above), false);
        }
        if image != *target {
            return false;
        }
        // The root identity maps a path to itself whichever pair owns it.
        from.is_abs_root() && to.is_abs_root()
            || !target
                .parent()
                .is_some_and(|parent| Self::has_better_target_match(pairs, &parent, Some(above), false))
    }

    /// Creates a single-pair mapping without the root identity.
    ///
    /// Paths outside the explicit domain return `None` from
    /// [`Self::map_source_to_target`]. Used for external references and
    /// payloads where the mapping crosses layer stack boundaries and the domain
    /// is restricted to the referenced prim's namespace (spec 10.3.2.1.1).
    pub fn from_pair(source: Path, target: Path) -> Self {
        Self {
            path_map: PathMap::Single((source, target)),
            has_root_identity: false,
            time_offset: sdf::LayerOffset::IDENTITY,
        }
    }

    /// Creates a mapping with one explicit pair plus the root identity, so
    /// paths outside the explicit domain map to themselves.
    ///
    /// The mapping of an edit target inside a local variant.
    pub fn from_pair_identity(source: Path, target: Path) -> Self {
        Self::from_parts(vec![(source, target)], true, sdf::LayerOffset::IDENTITY)
    }

    /// Returns `true` if this is an identity mapping (identity paths *and*
    /// identity time offset).
    pub fn is_identity(&self) -> bool {
        self.path_map.as_slice().is_empty() && self.has_root_identity && self.time_offset.is_identity()
    }

    /// Returns `true` if this mapping maps but changes nothing — every explicit
    /// pair is a no-op `(/X, /X)` and the time offset is identity. Returns
    /// `false` for null (empty, no root identity) mappings.
    pub fn is_noop(&self) -> bool {
        !self.is_null() && self.path_map.as_slice().iter().all(|(s, t)| s == t) && self.time_offset.is_identity()
    }

    /// Returns the layer time offset associated with this mapping.
    #[inline]
    pub fn time_offset(&self) -> sdf::LayerOffset {
        self.time_offset
    }

    /// Returns this mapping with its time offset replaced.
    #[inline]
    pub fn with_time_offset(mut self, offset: sdf::LayerOffset) -> Self {
        self.time_offset = offset;
        self
    }

    /// Returns `true` if this mapping maps nothing.
    pub fn is_null(&self) -> bool {
        self.path_map.as_slice().is_empty() && !self.has_root_identity
    }

    /// Returns the explicit (source, target) path pairs, excluding the root
    /// identity.
    pub fn path_pairs(&self) -> &[(Path, Path)] {
        self.path_map.as_slice()
    }

    /// Whether this mapping carries the `/ → /` catch-all that maps paths
    /// outside the explicit pairs to themselves (C++
    /// `PcpMapFunction::HasRootIdentity`).
    pub fn has_root_identity(&self) -> bool {
        self.has_root_identity
    }

    /// Maps a path from the source namespace to the target namespace (C++
    /// `PcpMapFunction::MapSourceToTarget`, without the invertibility check).
    ///
    /// This is the bare prefix mapping. The stricter, invertibility-checked
    /// translation, for the paths a composed value holds, is
    /// [`translate_to_target`](Self::translate_to_target).
    pub fn map_source_to_target(&self, path: &Path) -> Option<Path> {
        self.map_impl(path, false, false)
    }

    /// Maps a path from the target namespace back to the source namespace (C++
    /// `PcpMapFunction::MapTargetToSource`, without the invertibility check).
    pub fn map_target_to_source(&self, path: &Path) -> Option<Path> {
        self.map_impl(path, true, false)
    }

    /// Maps every pattern prefix and reference path of `expr` from the source
    /// namespace to the target (C++ `PcpMapFunction::MapSourceToTarget` for an
    /// `SdfPathExpression`). An atom whose path
    /// [`translate_to_target`](Self::translate_to_target) drops becomes
    /// [`nothing`](sdf::PathExpression::nothing). A pattern opening with `//`
    /// searches every namespace and stays as written, and the empty path of a
    /// reference by name stays empty.
    ///
    /// A path anchored inside a variant maps as its stripped form, as
    /// [`translate_to_target`](Self::translate_to_target) maps one (C++
    /// `PcpTranslatePathFromNodeToRoot`). C++ `MapSourceToTarget` keeps the
    /// selection, which leaves the result outside the stage's namespace.
    pub fn expression_to_target(&self, expr: sdf::PathExpression) -> sdf::PathExpression {
        self.map_expression(expr, false)
    }

    /// Maps `expr` from the target namespace back to the source, as
    /// [`expression_to_target`](Self::expression_to_target) maps it forward
    /// (C++ `PcpMapFunction::MapTargetToSource` for an `SdfPathExpression`),
    /// but through the bare
    /// [`map_target_to_source`](Self::map_target_to_source).
    pub fn expression_to_source(&self, expr: sdf::PathExpression) -> sdf::PathExpression {
        self.map_expression(expr, true)
    }

    /// The walk behind [`expression_to_target`](Self::expression_to_target)
    /// and [`expression_to_source`](Self::expression_to_source) (C++
    /// `PcpMapFunction::_MapPathExpressionImpl`).
    fn map_expression(&self, expr: sdf::PathExpression, invert: bool) -> sdf::PathExpression {
        // TODO: the inverse is to be checked as the forward direction is, with
        // the edit targets that author through it.
        let map = |path: &Path| match invert {
            true => self.map_target_to_source(&path.strip_variant_selections()),
            false => self.translate_to_target(path),
        };
        map_expression_paths(expr, map)
    }

    /// Translates a path a value holds, a relationship or connection target or
    /// a path of an expression, to the root namespace through this node's map
    /// (C++ `PcpTranslatePathFromNodeToRoot` → `MapSourceToTarget` with the
    /// full `_Map` invertibility check). Unlike
    /// [`map_source_to_target`](Self::map_source_to_target), the result is
    /// dropped when some other entry's target shadows it (C++
    /// `_HasBetterTargetMatch`) — the rule that makes a class target naming the
    /// class's own instance image fail to translate, and keeps a relocated
    /// class target at its pre-relocation path.
    ///
    /// Map functions never carry variant selections, so a selection-bearing
    /// path — a relative target anchored at a variant-qualified site —
    /// translates as its stripped form, matching the strip C++
    /// `PcpTranslatePathFromNodeToRoot` applies before mapping. A selection
    /// inside a bracketed target component belongs to the embedded target path
    /// and is preserved.
    pub fn translate_to_target(&self, path: &Path) -> Option<Path> {
        if path.has_variant_selection() {
            return self.map_impl(&path.strip_variant_selections(), false, true);
        }
        self.map_impl(path, false, true)
    }

    /// Translates `path` from the target namespace back to the source with the
    /// invertibility check (C++ `PcpMapFunction::MapTargetToSource`). A path
    /// whose image another pair owns, or a block stops, is dropped.
    pub(crate) fn translate_to_source(&self, path: &Path) -> Option<Path> {
        self.map_impl(path, true, true)
    }

    /// Longest-prefix map in the chosen direction (or the root identity). The
    /// empty path names nothing and maps to nothing. When `check_bijection` is
    /// set, drops the result if the bidirectional invertibility requirement is
    /// not met (C++ `_HasBetterTargetMatch`).
    fn map_impl(&self, path: &Path, invert: bool, check_bijection: bool) -> Option<Path> {
        if path.is_empty() {
            return None;
        }
        let pairs = self.path_map.as_slice();
        let best = Self::best_prefix(path, pairs, invert, 0);
        let result = match best {
            Some(i) => {
                let (source, target) = &pairs[i];
                // A block (empty target) makes its source subtree unmappable
                // (C++ `_Map` returns the empty path). Reached only forward;
                // `best_prefix` never matches a block on the target side.
                if target.is_empty() {
                    return None;
                }
                if invert {
                    path.replace_prefix(target, source)
                } else {
                    path.replace_prefix(source, target)
                }
            }
            None if self.has_root_identity => Some(path.clone()),
            None => None,
        }?;
        if check_bijection && Self::has_better_target_match(pairs, &result, best, invert) {
            return None;
        }
        Some(result)
    }

    /// Index of the entry whose source (or target, when `invert`) is the
    /// longest prefix of `path` with at least `min_elems` path elements (C++
    /// `_GetBestSourceMatch` / `_GetBestTargetMatch`). A block (empty target)
    /// is never matched on the target side.
    fn best_prefix(path: &Path, pairs: &[(Path, Path)], invert: bool, min_elems: usize) -> Option<usize> {
        let mut best: Option<usize> = None;
        let mut best_elems = 0usize;
        for (i, (source, target)) in pairs.iter().enumerate() {
            let key = if invert { target } else { source };
            // Gate on the cheap prefix test before the O(path-length)
            // `element_count` walk. A block (empty target) is never a match,
            // as the empty path is no prefix.
            if !path.has_prefix(key) {
                continue;
            }
            let elems = key.element_count();
            if elems >= min_elems && (best.is_none() || elems >= best_elems) {
                best = Some(i);
                best_elems = elems;
            }
        }
        best
    }

    /// Whether another entry of `pairs` maps `result` back more closely than
    /// `best` did, so the forward mapping is not one-to-one bidirectional (C++
    /// `_HasBetterTargetMatch`). A map's `pairs` leave its root identity out,
    /// so a path mapped only via the identity is dropped when any pair's target
    /// shadows it.
    fn has_better_target_match(pairs: &[(Path, Path)], result: &Path, best: Option<usize>, invert: bool) -> bool {
        // The pair that maps the path is the only one, so no other owns it.
        if best.is_some() && pairs.len() == 1 {
            return false;
        }
        let min_elems = match best {
            None => 0,
            Some(i) => {
                let (source, target) = &pairs[i];
                if invert { source } else { target }.element_count()
            }
        };
        match Self::best_prefix(result, pairs, !invert, min_elems) {
            Some(j) => Some(j) != best,
            None => false,
        }
    }

    /// Composes two mappings: applies `inner` first, then `self`, so the result
    /// maps `h(x) = self(inner(x))` (C++ `PcpMapFunction::Compose`).
    ///
    /// The composed pairs are built in two halves: each of `inner`'s pairs
    /// `(s, t)` becomes `(s, self(t))`, and each of `self`'s pairs `(s, t)`
    /// becomes `(inner⁻¹(s), t)`. A source produced by both keeps the first
    /// (half-1) mapping. The composed root identity is present only when *both*
    /// halves have it. Pairs whose mapping falls outside the other function's
    /// domain are dropped.
    ///
    /// Time offsets compose: the outer offset (`self`) is concatenated with the
    /// deeper offset (`inner`).
    pub fn compose(&self, inner: &MapFunction) -> MapFunction {
        let time_offset = if self.time_offset.is_identity() && inner.time_offset.is_identity() {
            sdf::LayerOffset::IDENTITY
        } else {
            self.time_offset.concatenate(&inner.time_offset)
        };

        // Identity path-shortcuts, still carrying the composed time offset.
        if self.path_is_identity() {
            return inner.clone().with_time_offset(time_offset);
        }
        if inner.path_is_identity() {
            return self.clone().with_time_offset(time_offset);
        }

        let mut pairs: Vec<(Path, Path)> = Vec::new();

        // Half 1: inner's output range carried through self (C++ `Compose`'s
        // `scratchPair.second = MapSourceToTarget(pair.second)`). An inner
        // target that does not map through `self`, one outside its domain or
        // whose image another pair of `self` owns, becomes a *block* (empty
        // target), so the inner source stays unmappable. An inner block stays a
        // block.
        for (inner_src, inner_tgt) in inner.path_map.as_slice() {
            let composed_tgt = self.map_impl(inner_tgt, false, true).unwrap_or_default();
            pairs.push((inner_src.clone(), composed_tgt));
        }

        // Half 2: self's input domain pulled back through inner, with the
        // invertibility check of C++ `MapTargetToSource`: a source an inner
        // block keeps from mapping forward is not pulled back.
        for (outer_src, outer_tgt) in self.path_map.as_slice() {
            if let Some(source) = inner.map_impl(outer_src, true, true)
                && !pairs.iter().any(|(s, _)| *s == source)
            {
                pairs.push((source, outer_tgt.clone()));
            }
        }

        let has_root_identity = self.has_root_identity && inner.has_root_identity;
        Self::from_parts(pairs, has_root_identity, time_offset)
    }

    /// True iff the path portion is the identity (root identity only, no
    /// explicit pairs), regardless of time offset.
    fn path_is_identity(&self) -> bool {
        self.path_map.as_slice().is_empty() && self.has_root_identity
    }

    /// Returns this mapping with the root identity added (C++
    /// `PcpMapFunction::AddRootIdentity`).
    ///
    /// A reference/payload arc maps only its restricted domain. When
    /// propagating implied classes, a class rooted outside that domain must
    /// still map across the arc, so the transfer function is given the root
    /// identity catch-all. It replaces the pair that maps the root elsewhere,
    /// the one an arc to a target's pseudo-root has.
    pub fn with_root_identity(&self) -> MapFunction {
        let pairs = self.path_map.as_slice();
        if pairs.iter().any(|(source, _)| source.is_abs_root()) {
            let kept = pairs.iter().filter(|(source, _)| !source.is_abs_root()).cloned();
            return Self::from_parts(kept.collect(), true, self.time_offset);
        }
        let mut m = self.clone();
        m.has_root_identity = true;
        m
    }

    /// Returns this mapping with every target at or beneath `from` moved to
    /// `to` (prefix replacement). A pair whose target is outside `from` and the
    /// root identity stay as they are.
    ///
    /// A map can also reach `from` through a pair targeting an ancestor of it,
    /// or through the root identity. The source that map sends to `from`, when
    /// it maps back there, gains the explicit pair `source → to` unless it has
    /// a pair of its own.
    pub(crate) fn rebase_target(&self, from: &Path, to: &Path) -> MapFunction {
        let covering = self.map_target_to_source(from).filter(|source| {
            self.path_map.as_slice().iter().all(|(own, _)| own != source)
                && self.map_source_to_target(source).as_ref() == Some(from)
        });
        let rebased: Vec<(Path, Path)> = self
            .path_map
            .as_slice()
            .iter()
            .map(|(s, t)| (s.clone(), t.replace_prefix(from, to).unwrap_or_else(|| t.clone())))
            .chain(covering.map(|source| (source, to.clone())))
            .collect();
        Self::from_exact(rebased, self.has_root_identity, self.time_offset)
    }

    /// Applies `inner`, then this map, to the paths beneath the sources `inner`
    /// lists. A path is blocked where this map gives its image no target, or,
    /// if `hides`, where another pair of this map owns that target. The root
    /// identity of `inner` is not carried.
    pub(crate) fn compose_exact(&self, inner: &MapFunction, hides: bool) -> MapFunction {
        let pairs = inner.path_map.as_slice();
        let mut composed: Vec<(Path, Path)> = Vec::new();
        for (at, (source, target)) in pairs.iter().enumerate() {
            let Some(over) = self.over_site(target, hides) else {
                composed.push((source.clone(), Path::default()));
                continue;
            };
            composed.extend(over.into_iter().filter_map(|(site, image)| {
                let source = site.replace_prefix(target, source)?;
                (Self::best_prefix(&source, pairs, false, 0) == Some(at)).then_some((source, image))
            }));
        }
        Self::from_exact(composed, false, self.time_offset.concatenate(&inner.time_offset))
    }

    /// The pairs of this map over `site` and what is beneath it alone, or
    /// `None` when it gives `site` no image. If `hides`, it is `None` too when
    /// a pair with a deeper target owns that image, and a block stands at each
    /// path beneath `site` whose image such a pair owns.
    fn over_site(&self, site: &Path, hides: bool) -> Option<Vec<(Path, Path)>> {
        let pairs = self.path_map.as_slice();
        let image = self.map_source_to_target(site)?;
        if hides {
            let best = Self::best_prefix(site, pairs, false, 0);
            let deeper = best.map_or(0, |i| pairs[i].1.element_count() + 1);
            if Self::best_prefix(&image, pairs, true, deeper).is_some() {
                return None;
            }
        }
        let beneath = |path: &Path, of: &Path| path != of && path.has_prefix(of);
        let mut over: Vec<(Path, Path)> = pairs
            .iter()
            .filter(|(source, _)| beneath(source, site))
            .cloned()
            .chain([(site.clone(), image)])
            .collect();
        if !hides {
            return Some(over);
        }
        // The paths beneath each kept pair that land on another pair's target.
        let blocks: Vec<(Path, Path)> = over
            .iter()
            .flat_map(|(source, target)| {
                let owned = pairs.iter().filter(move |(_, owned)| beneath(owned, target));
                owned.filter_map(move |(_, owned)| Some((owned.replace_prefix(target, source)?, owned)))
            })
            .filter(|(path, owned)| {
                self.map_source_to_target(path).as_ref() == Some(*owned) && !pairs.iter().any(|(own, _)| own == path)
            })
            .map(|(path, _)| (path, Path::default()))
            .collect();
        over.extend(blocks);
        Some(over)
    }

    /// The map of `class_arc` as this map, the transfer function of another
    /// arc, implies it on the arc's target side (C++
    /// `PcpMapFunction::ImpliedClass`). It keeps the time offset of `class_arc`
    /// and has the root identity, since a class can stand anywhere.
    ///
    /// Each pair of `class_arc` goes across the transfer at both ends. The
    /// transfer can map a path beneath the inheriting prim by a pair of its
    /// own. The path that stands for it beneath the class then gets the same
    /// target (C++ `_ComposeImpliedClassPathPairs`).
    pub fn implied_class(&self, class_arc: &MapFunction) -> MapFunction {
        if self.is_identity() || class_arc.is_identity() {
            return class_arc.clone();
        }
        let across = |path: &Path| self.map_impl(path, false, true);
        let arcs = class_arc.path_map.as_slice();
        let moved = arcs
            .iter()
            .filter_map(|(class, prim)| Some((across(class)?, across(prim).unwrap_or_default())));
        let beneath = self.path_map.as_slice().iter().flat_map(|(from, to)| {
            arcs.iter().filter_map(move |(class, prim)| {
                if from == prim || !from.has_prefix(prim) {
                    return None;
                }
                let source = from.replace_prefix(prim, class)?;
                if class_arc.map_impl(&source, false, true).as_ref() != Some(from) {
                    return None;
                }
                Some((across(&source)?, to.clone()))
            })
        });
        Self::from_parts(moved.chain(beneath).collect(), true, class_arc.time_offset)
    }
}

/// Maps the path of each atom of `expr` through `map`, an atom it drops
/// becoming [`nothing`](sdf::PathExpression::nothing). A pattern opening with
/// `//` and a reference by name alone hold no path to map.
pub(super) fn map_expression_paths(
    expr: sdf::PathExpression,
    map: impl Fn(&Path) -> Option<Path>,
) -> sdf::PathExpression {
    expr.map_atoms(
        |mut pattern| {
            if pattern.has_leading_stretch() {
                return sdf::PathExpression::make_atom_pattern(pattern);
            }
            match map(pattern.prefix()) {
                Some(mapped) => {
                    pattern.set_prefix(mapped);
                    sdf::PathExpression::make_atom_pattern(pattern)
                }
                None => sdf::PathExpression::nothing(),
            }
        },
        |mut reference| {
            if reference.path.is_empty() {
                return sdf::PathExpression::make_atom_reference(reference);
            }
            match map(&reference.path) {
                Some(mapped) => {
                    reference.path = mapped;
                    sdf::PathExpression::make_atom_reference(reference)
                }
                None => sdf::PathExpression::nothing(),
            }
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(s: &str) -> Path {
        Path::new(s).unwrap()
    }

    /// Taken over one site, a map keeps what is beneath it and blocks what a
    /// deeper pair owns.
    #[test]
    fn over_site_cases() {
        let over =
            |map: &MapFunction, site: &str, hides| map.compose_exact(&MapFunction::from_pair(p(site), p(site)), hides);
        let map = MapFunction::new([(p("/L"), p("/M")), (p("/L/C"), p("/M/D")), (p("/L/Other"), p("/M/D/G"))]);
        // `/L/C` owns `/M/D`, so `/L/D` has no image.
        assert_eq!(map.over_site(&p("/L/D"), true), None);
        let kept = over(&map, "/L/D", false);
        assert_eq!(kept.map_source_to_target(&p("/L/D/G.p")), Some(p("/M/D/G.p")));
        assert_eq!(map.over_site(&p("/X"), false), None);
        // `/L/Other` owns `/M/D/G`, beneath the image of `/L/C`.
        let at = over(&map, "/L/C", true);
        assert_eq!(at.map_source_to_target(&p("/L/C.p")), Some(p("/M/D.p")));
        assert_eq!(at.map_source_to_target(&p("/L/C/G")), None);
        assert_eq!(at.map_source_to_target(&p("/L/Other")), None);
        // `/L/C/X` owns `/M/D/Y`, and `/L/Other` a path beneath that.
        let map = MapFunction::new([
            (p("/L/C"), p("/M/D")),
            (p("/L/C/X"), p("/M/D/Y")),
            (p("/L/Other"), p("/M/D/Y/G")),
        ]);
        let at = over(&map, "/L/C", true);
        assert_eq!(at.map_source_to_target(&p("/L/C/X.p")), Some(p("/M/D/Y.p")));
        for hidden in ["/L/C/Y", "/L/C/X/G", "/L/C/Y/G"] {
            assert_eq!(at.map_source_to_target(&p(hidden)), None, "{hidden}");
        }

        // `/A/X` sends `/A/X/G` elsewhere, off the path `/A/Other` owns.
        let map = MapFunction::new([(p("/A"), p("/R")), (p("/A/X"), p("/R/Y")), (p("/A/Other"), p("/R/X/G"))]);
        let at = over(&map, "/A", true);
        assert_eq!(at.map_source_to_target(&p("/A/X/G.p")), Some(p("/R/Y/G.p")));

        // Two sources of one target each keep it.
        let map = MapFunction::new([(p("/B/Old/Orig"), p("/A/Child")), (p("/B/N/New/Orig"), p("/A/Child"))]);
        for site in ["/B/Old/Orig", "/B/N/New/Orig"] {
            let at = over(&map, site, true);
            assert_eq!(at.translate_to_target(&p(site)), Some(p("/A/Child")), "{site}");
        }
    }

    /// Rebasing `/World/I` onto `/P` re-anchors a pair targeting it or below
    /// it, and the part of a pair above it or of the root identity that
    /// covers it.
    #[test]
    fn rebase_target_cases() {
        let (from, to) = (p("/World/I"), p("/P"));
        let above = MapFunction::from_pair(p("/Asset"), p("/World")).rebase_target(&from, &to);
        assert_eq!(above.map_source_to_target(&p("/Asset/I/K")), Some(p("/P/K")));
        assert_eq!(above.map_source_to_target(&p("/Asset/J")), Some(p("/World/J")));

        let at = MapFunction::from_pair(p("/Base"), from.clone()).rebase_target(&from, &to);
        assert_eq!(at.path_pairs(), [(p("/Base"), p("/P"))]);

        let identity = MapFunction::identity().rebase_target(&from, &to);
        assert_eq!(identity, MapFunction::from_pair_identity(from.clone(), to.clone()));

        let unrelated = MapFunction::from_pair(p("/Base"), p("/Other"));
        assert_eq!(unrelated.rebase_target(&from, &to), unrelated);

        // `/Asset/I` maps to `/Else`: no source maps to `/World/I`.
        let elsewhere = MapFunction::new(vec![(p("/Asset"), p("/World")), (p("/Asset/I"), p("/Else"))]);
        assert_eq!(elsewhere.rebase_target(&from, &to), elsewhere);
    }

    #[test]
    fn identity() {
        let m = MapFunction::identity();
        assert!(m.is_identity());
        assert!(!m.is_null());
        assert_eq!(m.map_source_to_target(&p("/Foo/Bar")), Some(p("/Foo/Bar")));
        assert_eq!(m.map_target_to_source(&p("/Foo/Bar")), Some(p("/Foo/Bar")));
    }

    #[test]
    fn null() {
        let m = MapFunction::null();
        assert!(m.is_null());
        assert!(!m.is_identity());
        assert_eq!(m.map_source_to_target(&p("/Foo")), None);
        assert_eq!(m.map_target_to_source(&p("/Foo")), None);
    }

    #[test]
    fn single_pair_mapping() {
        let m = MapFunction::new(vec![(p("/RefPrim"), p("/MyPrim"))]);
        assert_eq!(m.map_source_to_target(&p("/RefPrim")), Some(p("/MyPrim")));
        assert_eq!(m.map_source_to_target(&p("/RefPrim/Child")), Some(p("/MyPrim/Child")));
        assert_eq!(m.map_source_to_target(&p("/Other")), None);

        assert_eq!(m.map_target_to_source(&p("/MyPrim")), Some(p("/RefPrim")));
        assert_eq!(m.map_target_to_source(&p("/MyPrim/Child")), Some(p("/RefPrim/Child")));
        assert_eq!(m.map_target_to_source(&p("/Other")), None);
    }

    #[test]
    fn longest_prefix_wins() {
        let m = MapFunction::new(vec![(p("/A"), p("/X")), (p("/A/B"), p("/Y"))]);
        assert_eq!(m.map_source_to_target(&p("/A/B/C")), Some(p("/Y/C")));
        assert_eq!(m.map_source_to_target(&p("/A/C")), Some(p("/X/C")));
    }

    #[test]
    fn compose_simple() {
        let inner = MapFunction::new(vec![(p("/Ref"), p("/Class"))]);
        let outer = MapFunction::new(vec![(p("/Class"), p("/Prim"))]);
        let composed = outer.compose(&inner);
        assert_eq!(composed.map_source_to_target(&p("/Ref")), Some(p("/Prim")));
        assert_eq!(composed.map_source_to_target(&p("/Ref/Child")), Some(p("/Prim/Child")));
    }

    #[test]
    fn compose_with_identity() {
        let m = MapFunction::new(vec![(p("/A"), p("/B"))]);
        let id = MapFunction::identity();
        assert_eq!(id.compose(&m).map_source_to_target(&p("/A")), Some(p("/B")));
        assert_eq!(m.compose(&id).map_source_to_target(&p("/A")), Some(p("/B")));
    }

    #[test]
    fn compose_chain() {
        let f1 = MapFunction::new(vec![(p("/A"), p("/B"))]);
        let f2 = MapFunction::new(vec![(p("/B"), p("/C"))]);
        let composed = f2.compose(&f1);
        assert_eq!(composed.map_source_to_target(&p("/A")), Some(p("/C")));
        assert_eq!(composed.map_source_to_target(&p("/A/D")), Some(p("/C/D")));
    }

    #[test]
    fn compose_includes_outer_domain_below_inner() {
        let inner = MapFunction::from_pair(p("/A"), p("/B"));
        let outer = MapFunction::from_pair(p("/B/X"), p("/Y"));
        let composed = outer.compose(&inner);
        assert_eq!(composed.map_source_to_target(&p("/A/X")), Some(p("/Y")));
        assert_eq!(composed.map_source_to_target(&p("/A/X/leaf")), Some(p("/Y/leaf")));
    }

    #[test]
    fn compose_drops_unmappable() {
        let inner = MapFunction::new(vec![(p("/A"), p("/B"))]);
        let outer = MapFunction::new(vec![(p("/C"), p("/D"))]);
        let composed = outer.compose(&inner);
        assert_eq!(composed.map_source_to_target(&p("/A")), None);
    }

    #[test]
    fn from_pair_is_single() {
        let m = MapFunction::from_pair(p("/A"), p("/B"));
        assert!(matches!(m.path_map, PathMap::Single(_)));
        assert_eq!(m.map_source_to_target(&p("/A")), Some(p("/B")));
        assert_eq!(m.map_source_to_target(&p("/A/C")), Some(p("/B/C")));
        assert_eq!(m.map_source_to_target(&p("/Other")), None);
        assert_eq!(m.map_target_to_source(&p("/B")), Some(p("/A")));
    }

    #[test]
    fn from_pair_identity_includes_catch_all() {
        let m = MapFunction::from_pair_identity(p("/A"), p("/B"));
        assert_eq!(m.map_source_to_target(&p("/A")), Some(p("/B")));
        assert_eq!(m.map_source_to_target(&p("/A/C")), Some(p("/B/C")));
        assert_eq!(m.map_source_to_target(&p("/Other")), Some(p("/Other")));
        assert_eq!(m.map_source_to_target(&p("/Other/D")), Some(p("/Other/D")));
        assert_eq!(m.map_target_to_source(&p("/B")), Some(p("/A")));
        assert_eq!(m.map_target_to_source(&p("/Other")), Some(p("/Other")));
    }

    #[test]
    fn from_pair_identity_is_not_identity() {
        let m = MapFunction::from_pair_identity(p("/A"), p("/B"));
        assert!(!m.is_identity());
        assert!(!m.is_noop());
        assert!(!m.is_null());
    }

    #[test]
    fn canonicalize_drops_redundant_block() {
        let m = MapFunction::new(vec![
            (p("/R"), p("/X")),
            (p("/R/B"), Path::default()),
            (p("/R/B"), Path::default()),
            (p("/R/B/C"), Path::default()),
        ]);
        assert_eq!(m.path_pairs(), [(p("/R"), p("/X")), (p("/R/B"), Path::default())]);
    }

    #[test]
    fn compose_keeps_block() {
        let inner = MapFunction::new(vec![(p("/R"), p("/X")), (p("/R/B"), Path::default())]);
        let outer = MapFunction::new(vec![(p("/X"), p("/Z")), (p("/X/B/C"), p("/Y"))]);
        let composed = outer.compose(&inner);
        assert_eq!(composed.map_source_to_target(&p("/R/B/C")), None);
        assert_eq!(composed.map_source_to_target(&p("/R/D")), Some(p("/Z/D")));
    }

    /// Pairs leave the same map in whichever order they come, also where the
    /// one weighed first decides whether another stays.
    #[test]
    fn canonicalize_any_order() {
        let pairs = [
            (Path::abs_root(), Path::abs_root()),
            (p("/A"), p("/B")),
            (p("/A/K"), Path::default()),
            (p("/B/K"), p("/B/K")),
        ];
        let map = MapFunction::new(pairs.to_vec());
        for turn in 0..pairs.len() {
            let mut turned = pairs.to_vec();
            turned.rotate_left(turn);
            assert_eq!(MapFunction::new(turned.clone()), map, "{turn}");
            turned.reverse();
            assert_eq!(MapFunction::new(turned), map, "{turn} reversed");
        }

        let inner = |swap: bool| {
            let mut pairs = vec![
                (Path::abs_root(), Path::abs_root()),
                (p("/A"), p("/X")),
                (p("/A/K"), p("/Q")),
                (p("/B/K"), p("/Y")),
            ];
            if swap {
                pairs.swap(2, 3);
            }
            MapFunction::new(pairs)
        };
        let outer = MapFunction::new([
            (Path::abs_root(), Path::abs_root()),
            (p("/X"), p("/B")),
            (p("/Q"), Path::default()),
            (p("/Y"), p("/B/K")),
        ]);
        assert_eq!(outer.compose(&inner(false)), outer.compose(&inner(true)));
    }

    #[test]
    fn canonicalize_drops_redundant_identity_pair() {
        // The spurious `/B → /B` pair is implied by the root identity and is
        // dropped, so `/B` maps back to `/A`, not to itself.
        let m = MapFunction::new(vec![
            (p("/A"), p("/B")),
            (p("/B"), p("/B")),
            (Path::abs_root(), Path::abs_root()),
        ]);
        assert_eq!(m.map_target_to_source(&p("/B")), Some(p("/A")));
        assert_eq!(m.path_pairs().len(), 1, "the redundant /B -> /B pair is removed");
    }

    #[test]
    fn from_pair_identity_collapses_when_same_source_target() {
        let m = MapFunction::from_pair_identity(p("/A"), p("/A"));
        assert!(m.is_identity());
        assert!(m.is_noop());
        assert_eq!(m.map_source_to_target(&p("/A")), Some(p("/A")));
        assert_eq!(m.map_source_to_target(&p("/Other")), Some(p("/Other")));
    }

    #[test]
    fn compose_with_identity_pairs() {
        let inner = MapFunction::from_pair_identity(p("/B"), p("/A"));
        let outer = MapFunction::from_pair_identity(p("/A"), p("/C"));
        let composed = outer.compose(&inner);
        assert_eq!(composed.map_source_to_target(&p("/B")), Some(p("/C")));
        assert_eq!(composed.map_source_to_target(&p("/B/X")), Some(p("/C/X")));
        assert_eq!(composed.map_source_to_target(&p("/Other")), Some(p("/Other")));
    }

    #[test]
    fn new_single_pair_uses_single_variant() {
        let m = MapFunction::new(vec![(p("/X"), p("/Y"))]);
        assert!(matches!(m.path_map, PathMap::Single(_)));
    }

    /// The bijection check (only on [`MapFunction::translate_to_target`]): a
    /// path that maps via the root identity is dropped when a real pair's
    /// target shadows it (C++ `_HasBetterTargetMatch`). The bare
    /// [`map_source_to_target`](MapFunction::map_source_to_target) does not
    /// apply it.
    #[test]
    fn translate_drops_noninvertible_via_root_identity() {
        let m = MapFunction::from_pair_identity(p("/_class_Model"), p("/Model"));
        // /Model maps to itself via root identity, but /_class_Model -> /Model
        // gives a closer inverse, so the forward translation is non-invertible.
        assert_eq!(m.translate_to_target(&p("/Model")), None);
        assert_eq!(m.translate_to_target(&p("/_class_Model")), Some(p("/Model")));
        // The bare prefix map keeps the root-identity result.
        assert_eq!(m.map_source_to_target(&p("/Model")), Some(p("/Model")));
    }

    /// Target translation strips variant selections from the input path before
    /// mapping (C++ `PcpTranslatePathFromNodeToRoot`): a variant-qualified
    /// anchor translates as its stripped form, since map functions never carry
    /// selections.
    #[test]
    fn translate_strips_variant_selections() {
        let m = MapFunction::from_pair(p("/C"), p("/Root/Inst"));
        assert_eq!(
            m.translate_to_target(&p("/C{v=x}geometry/Proto")),
            Some(p("/Root/Inst/geometry/Proto"))
        );
    }

    #[test]
    fn default_time_offset_is_identity() {
        assert!(MapFunction::identity().time_offset().is_identity());
        assert!(MapFunction::from_pair(p("/A"), p("/B")).time_offset().is_identity());
        assert!(
            MapFunction::from_pair_identity(p("/A"), p("/B"))
                .time_offset()
                .is_identity()
        );
    }

    #[test]
    fn with_time_offset_replaces() {
        let o = sdf::LayerOffset::new(10.0, 2.0);
        let m = MapFunction::from_pair(p("/A"), p("/B")).with_time_offset(o);
        assert_eq!(m.time_offset(), o);
        let o2 = sdf::LayerOffset::new(5.0, 3.0);
        let m2 = m.with_time_offset(o2);
        assert_eq!(m2.time_offset(), o2);
    }

    #[test]
    fn compose_concatenates_time_offsets() {
        let outer = MapFunction::identity().with_time_offset(sdf::LayerOffset::new(10.0, 2.0));
        let inner = MapFunction::identity().with_time_offset(sdf::LayerOffset::new(20.0, 1.0));
        let composed = outer.compose(&inner);
        assert_eq!(composed.time_offset(), sdf::LayerOffset::new(50.0, 2.0));
    }

    #[test]
    fn compose_carries_offset_through_path_identity_fast_path() {
        let outer = MapFunction::from_pair(p("/A"), p("/B")).with_time_offset(sdf::LayerOffset::new(10.0, 2.0));
        let inner = MapFunction::identity().with_time_offset(sdf::LayerOffset::new(20.0, 1.0));
        let composed = outer.compose(&inner);
        assert_eq!(composed.map_source_to_target(&p("/A")), Some(p("/B")));
        assert_eq!(composed.time_offset(), sdf::LayerOffset::new(50.0, 2.0));

        let outer = MapFunction::identity().with_time_offset(sdf::LayerOffset::new(10.0, 2.0));
        let inner = MapFunction::from_pair(p("/A"), p("/B")).with_time_offset(sdf::LayerOffset::new(20.0, 1.0));
        let composed = outer.compose(&inner);
        assert_eq!(composed.map_source_to_target(&p("/A")), Some(p("/B")));
        assert_eq!(composed.time_offset(), sdf::LayerOffset::new(50.0, 2.0));
    }

    #[test]
    fn implied_class_conjugates_through_transfer() {
        let transfer = MapFunction::from_pair_identity(p("/Sullivan"), p("/Sullivan_1"));
        let class_arc = MapFunction::from_pair_identity(p("/Sullivan/_class_Rig"), p("/Sullivan/Rig"));
        let implied = transfer.implied_class(&class_arc);
        assert_eq!(
            implied.map_source_to_target(&p("/Sullivan_1/_class_Rig")),
            Some(p("/Sullivan_1/Rig"))
        );
    }

    /// The root identity replaces the pair that maps the root elsewhere, and
    /// what it makes redundant goes too.
    #[test]
    fn root_identity_replaces_root_pair() {
        let path = |text: &str| Path::new(text).unwrap();
        let map = MapFunction::new(vec![(path("/"), path("/Prim")), (path("/X"), path("/X"))]);
        assert_eq!(map.with_root_identity(), MapFunction::identity());
        let offset = sdf::LayerOffset::new(10.0, 2.0);
        let map = MapFunction::from_pair(path("/"), path("/Prim")).with_time_offset(offset);
        assert_eq!(
            map.with_root_identity(),
            MapFunction::identity().with_time_offset(offset)
        );
    }

    #[test]
    fn implied_class_identity_transfer_returns_class() {
        let class_arc = MapFunction::from_pair_identity(p("/_class_Rig"), p("/Rig"));
        let implied = MapFunction::identity().implied_class(&class_arc);
        assert_eq!(implied, class_arc);
    }

    #[test]
    fn is_identity_requires_identity_time_offset() {
        let m = MapFunction::identity().with_time_offset(sdf::LayerOffset::new(10.0, 1.0));
        assert!(!m.is_identity());
        assert!(!m.is_noop());
    }

    #[test]
    fn expression_keeps_stretch() {
        let map = MapFunction::from_pair(p("/Asset"), p("/Shot"));
        // `..//` anchors to `//`, which every namespace shares, so its
        // complement stays nothing; `/Other` is outside the domain.
        let expr = sdf::PathExpression::parse("~..// //geo /Asset/a %/Asset:set + /Other").make_absolute(&p("/Asset"));
        let mapped = map.expression_to_target(expr);
        assert_eq!(mapped.to_string(), "//geo /Shot/a %/Shot:set");
        let back = map.expression_to_source(sdf::PathExpression::parse("/Shot/a + %:local"));
        assert_eq!(back.to_string(), "/Asset/a + %:local");
    }

    /// The empty path maps to nothing, through the root identity too.
    #[test]
    fn empty_path_unmapped() {
        let empty = Path::default();
        for map in [
            MapFunction::identity(),
            MapFunction::from_pair_identity(p("/A"), p("/B")),
        ] {
            assert_eq!(map.map_source_to_target(&empty), None);
            assert_eq!(map.map_target_to_source(&empty), None);
            assert_eq!(map.translate_to_target(&empty), None);
        }
    }

    #[test]
    fn redundant_pairs() {
        let map = |pairs: &[(&str, &str)]| {
            let path = |text: &str| match text {
                "" => Path::default(),
                text => p(text),
            };
            MapFunction::new(pairs.iter().map(|(s, t)| (path(s), path(t))).collect::<Vec<_>>())
        };
        // `/C/Z` owns what lies beneath `/V/B`, so `/C/B/K` keeps its pair.
        let owned = map(&[("/", "/"), ("/C", "/V"), ("/C/Z", "/V/B"), ("/C/B/K", "/V/B/K")]);
        assert_eq!(owned.path_pairs().len(), 3);
        assert_eq!(owned.translate_to_target(&p("/C/B/K")), Some(p("/V/B/K")));
        // Nothing else owns it here.
        assert_eq!(map(&[("/C", "/V"), ("/C/B/K", "/V/B/K")]).path_pairs().len(), 1);
        // A block of a path that maps nowhere is redundant, one of a path that
        // maps is not, and one of a path another pair owns is.
        assert!(map(&[("/L", "")]).is_null());
        assert_eq!(map(&[("/", "/"), ("/L", "")]).path_pairs().len(), 1);
        assert_eq!(map(&[("/A", "/B"), ("/L", "")]).path_pairs().len(), 1);
        assert_eq!(map(&[("/A", "/B"), ("/C", "/B/K"), ("/A/K", "")]).path_pairs().len(), 2);
    }
}
