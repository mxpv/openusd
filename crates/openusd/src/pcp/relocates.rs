//! Relocates: non-destructive namespace remapping.
//!
//! `layerRelocates` is extracted from layer metadata
//! ([`validate_layer_relocates`]), and each layer's authored pairs live on the
//! [`LayerGraph`](super::LayerGraph). [`StackRelocates`] holds those in force
//! in one layer stack, after the duplicate-source and conflict rules, with
//! nested relocates traced to where their content was authored.
//! [`apply_child_relocates`] folds relocated child names. The layer graph is
//! passed in through parameters, and nothing references
//! [`IndexCache`](super::index_cache::IndexCache) directly.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::mem;

use crate::sdf::{self, Path, RelocateList, element_cmp};
use crate::tf::Token;

use super::diagnostics::Diagnostics;
use super::layer_graph::LayerView;
use super::{CompositionDiagnostic, InvalidRelocateReason, LayerId, RelocateConflictReason};

/// Per-layer authored relocates, keyed by layer id.
pub(crate) type LayerRelocates = HashMap<LayerId, RelocateList>;

/// A structurally valid authored relocate with its layer provenance: `(source,
/// target, layer id, layer identifier)`. The identifier string is carried
/// alongside the id for conflict diagnostics.
type AuthoredRelocate = (Path, Path, LayerId, String);

/// Whether an authored relocate occurrence contributes to Pcp's composed
/// relocate map for one layer stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RelocateOccurrence {
    /// The occurrence survives extraction and contributes to composition.
    Active,
    /// The source/target pair is structurally invalid before conflict checks.
    DroppedStructural,
    /// A stronger occurrence with the same source already contributes.
    DroppedDuplicateSource,
    /// The occurrence conflicts with another structurally valid occurrence.
    DroppedConflict,
}

impl RelocateOccurrence {
    /// Whether this occurrence survives extraction.
    pub(crate) fn is_active(self) -> bool {
        self == RelocateOccurrence::Active
    }
}

/// The relocates in force in one layer stack, which it holds as C++
/// `PcpLayerStack` does.
#[derive(Debug, Default)]
pub(crate) struct StackRelocates {
    /// Those of the strongest layer first, without the ones a duplicate source
    /// or a conflict drops.
    entries: Vec<StackRelocate>,
    /// The entry that moves the prim at each path (C++
    /// `GetIncrementalRelocatesSourceToTarget`).
    by_source: sdf::PathMap<usize>,
    /// The entry that moves a prim to each path (C++
    /// `GetIncrementalRelocatesTargetToSource`).
    by_target: sdf::PathMap<usize>,
    /// The entries that move a child of the prim at each path, or move a prim
    /// to be its child.
    by_parent: sdf::PathTable<Vec<usize>>,
    /// Each entry's source and origin, in path order.
    sorted: Vec<(Path, usize)>,
}

/// One relocate in force in a layer stack.
#[derive(Debug)]
pub(crate) struct StackRelocate {
    /// The path the prim moves from, as authored.
    pub(crate) source: Path,
    /// The path it moves to, empty where the relocate deletes it.
    pub(crate) target: Path,
    /// The path the content moved has before any relocate moves it (C++
    /// `ProcessedRelocateInfo::computedSourceOrigin`).
    pub(crate) origin: Path,
    /// The layer that authors the relocate.
    pub(crate) layer: LayerId,
}

impl StackRelocates {
    /// The relocates in force among `authored`, the structurally valid ones of
    /// a stack's layers, strongest layer first, or `None` where there are none.
    pub(crate) fn new(authored: Vec<(Path, Path, LayerId)>) -> Option<Self> {
        let pairs: RelocateList = authored
            .iter()
            .map(|(source, target, _)| (source.clone(), target.clone()))
            .collect();
        let status = analyze_relocate_occurrences(&pairs);
        let mut entries: Vec<StackRelocate> = authored
            .into_iter()
            .zip(status)
            .filter(|(_, status)| status.is_active())
            .map(|((source, target, layer), _)| StackRelocate {
                origin: source.clone(),
                source,
                target,
                layer,
            })
            .collect();
        if entries.is_empty() {
            return None;
        }
        let mut held = Self::default();
        for (index, entry) in entries.iter().enumerate() {
            held.by_source.insert(entry.source.clone(), index);
            if !entry.target.is_empty() {
                held.by_target.insert(entry.target.clone(), index);
            }
            let (from, to) = (entry.source.parent(), entry.target.parent());
            let to = to.filter(|to| Some(to) != from.as_ref());
            for parent in from.into_iter().chain(to) {
                held.by_parent.get_or_insert_default(&parent).push(index);
            }
        }

        let mut traced = vec![false; entries.len()];
        for index in 0..entries.len() {
            trace_origin(index, &mut entries, &held.by_target, &mut traced);
        }
        for (index, entry) in entries.iter().enumerate() {
            let paths = [&entry.source, &entry.origin].into_iter();
            held.sorted.extend(paths.map(|path| (path.clone(), index)));
        }
        held.sorted.sort_unstable();
        held.entries = entries;
        Some(held)
    }

    /// The relocate that moves the prim at `source`, a deletion included.
    pub(crate) fn moving(&self, source: &Path) -> Option<&StackRelocate> {
        self.by_source.get(source).map(|&index| &self.entries[index])
    }

    /// The relocate that moves a prim to `target`.
    pub(crate) fn onto(&self, target: &Path) -> Option<&StackRelocate> {
        self.by_target.get(target).map(|&index| &self.entries[index])
    }

    /// The relocates that move a child of `parent`, or move a prim to be one.
    pub(crate) fn of_children(&self, parent: &Path) -> impl Iterator<Item = &StackRelocate> {
        self.by_parent
            .get(parent)
            .into_iter()
            .flatten()
            .map(|&index| &self.entries[index])
    }

    /// Whether a relocate moves a prim from or to a path beneath `path`.
    pub(crate) fn reaches_beneath(&self, path: &Path) -> bool {
        self.by_parent.contains_subtree(path)
    }

    /// The relocates whose source or origin lies at or beneath `path`, those of
    /// the strongest layer first.
    pub(crate) fn beneath(&self, path: &Path) -> impl Iterator<Item = &StackRelocate> {
        let from = &self.sorted[self.sorted.partition_point(|(at, _)| at < path)..];
        let end = from.partition_point(|(at, _)| at.has_prefix(path));
        let mut found: Vec<usize> = from[..end].iter().map(|&(_, index)| index).collect();
        found.sort_unstable();
        found.dedup();
        found.into_iter().map(|index| &self.entries[index])
    }
}

/// Fills in the origin of the relocate at `index` (C++
/// `_ComputeSourceOriginForTargetIfNeeded`), and of each it depends on. A
/// source beneath the target of another relocate names content that one moved
/// there, so it is moved back to the other's origin. The authored source stands
/// in until then, and ends a cycle of relocates that meets it.
fn trace_origin(
    mut index: usize,
    relocates: &mut [StackRelocate],
    by_target: &sdf::PathMap<usize>,
    traced: &mut [bool],
) {
    let mut chain = Vec::new();
    while !mem::replace(&mut traced[index], true) {
        let source = &relocates[index].source;
        let Some(outer) = source.ancestors().find_map(|path| by_target.get(&path).copied()) else {
            break;
        };
        chain.push((index, outer));
        index = outer;
    }
    for (index, outer) in chain.into_iter().rev() {
        let StackRelocate { target, origin, .. } = &relocates[outer];
        if let Some(origin) = relocates[index].source.replace_prefix(target, origin) {
            relocates[index].origin = origin;
        }
    }
}

/// Applies one node's layer-stack relocates to a running child-name order, in
/// place (C++ `_ComposePrimChildNamesAtNode`'s relocate classification). The
/// `pairs` are the node layer stack's as-authored relocates; `parent` is the
/// node's path. Renames keep the source name's position, removes drop it, and
/// cross-hierarchy targets are appended in the normative element order (spec
/// 11.3.1's `path_element_sorted`, [`sdf::element_cmp`]).
/// Every relocation source under `parent` is recorded in `prohibited`.
pub(crate) fn apply_child_relocates<'a>(
    parent: &Path,
    pairs: impl IntoIterator<Item = (&'a Path, &'a Path)>,
    name_order: &mut Vec<Token>,
    name_set: &mut HashSet<Token>,
    prohibited: &mut HashSet<Token>,
) {
    // A source child maps to `Some(new_name)` (renamed in place) or `None`
    // (removed — moved to a different parent or deleted).
    let mut relocations: HashMap<Token, Option<Token>> = HashMap::new();
    let mut adds: Vec<Token> = Vec::new();

    for (src, tgt) in pairs {
        let src_is_child = src.parent().as_ref() == Some(parent);
        let tgt_is_child = !tgt.is_empty() && tgt.parent().as_ref() == Some(parent);
        if src_is_child && let Some(name) = src.name() {
            prohibited.insert(name.into());
            // A target sharing the parent renames in place; anything else
            // (a move elsewhere or a deletion) removes the child.
            let rename = tgt_is_child.then(|| tgt.name()).flatten();
            relocations.insert(name.into(), rename.map(Token::from));
        }
        // A child relocated in from a different parent is an addition.
        if tgt_is_child
            && !src_is_child
            && let Some(tgt_name) = tgt.name()
        {
            adds.push(tgt_name.into());
        }
    }
    // Relocated-in children are appended in the normative element order (spec
    // 11.3.1's `path_element_sorted`), not authored order; the `name_set` guard
    // in the append loop below drops any duplicate target name.
    adds.sort_by(|a, b| element_cmp(a.as_str(), b.as_str()));

    if !relocations.is_empty() {
        let mut retained: Vec<Token> = Vec::with_capacity(name_order.len());
        for name in name_order.drain(..) {
            match relocations.get(&name) {
                Some(Some(new_name)) => {
                    name_set.remove(&name);
                    // A weaker node may already contribute the new name (a
                    // "shadow" child across a reference); the relocation
                    // silently drops it (C++ `_ComposePrimChildNamesAtNode`).
                    if name_set.insert(new_name.clone()) {
                        retained.push(new_name.clone());
                    }
                }
                Some(None) => {
                    name_set.remove(&name);
                }
                None => retained.push(name),
            }
        }
        *name_order = retained;
    }

    for name in adds {
        if name_set.insert(name.clone()) {
            name_order.push(name);
        }
    }
}

/// The pairs a layer authors as `relocates`, with each relative path made
/// absolute at the pseudo-root (C++ `_CollectRelocates`), and empty where it
/// climbs above it. A path with no absolute form for another reason, such as
/// `.foo`, stays as authored: an empty target would delete the source.
pub(crate) fn absolute_relocates(relocates: RelocateList) -> RelocateList {
    let root = Path::abs_root();
    let absolute = |path: Path| match root.try_make_absolute(&path) {
        Ok(absolute) => absolute,
        Err(sdf::Unanchored::AboveRoot) => Path::default(),
        Err(sdf::Unanchored::Unrepresentable) => path,
    };
    relocates
        .into_iter()
        .map(|(source, target)| (absolute(source), absolute(target)))
        .collect()
}

/// Validates each layer's authored `layerRelocates` against the
/// [`LayerGraph`](super::LayerGraph): structurally valid pairs
/// `(source, target)` are returned keyed by layer id (layers without valid
/// relocates are omitted), and each invalid pair becomes a
/// [`CompositionDiagnostic::InvalidRelocate`] reported in authored order (C++
/// `PcpErrorInvalidAuthoredRelocation`). Conflicts are scoped to a single layer
/// stack via
/// [`relocate_conflict_scopes`](super::layer_graph::LayerGraph::relocate_conflict_scopes).
pub(crate) fn validate_layer_relocates(graph: &LayerView<'_>) -> (LayerRelocates, Diagnostics) {
    let mut errors = Diagnostics::default();
    // Collect every structurally valid authored relocate, recording its layer.
    // Conflict diagnostics are computed over the layer-stack scopes below.
    let mut all: Vec<AuthoredRelocate> = Vec::new();
    for id in graph.listed_ids() {
        // A muted layer contributes nothing, including its authored relocates
        // and their diagnostics, and neither does a layer held only for value
        // clips.
        if graph.is_muted(id) || graph.is_clip_only(id) {
            continue;
        }
        let layer = graph.layer(id);
        for (source, target) in absolute_relocates(layer.relocates()) {
            match relocate_invalid_reason(&source, &target) {
                None => all.push((source, target, id, layer.identifier().to_string())),
                Some(reason) => errors.report(CompositionDiagnostic::InvalidRelocate {
                    source_path: source,
                    target_path: target,
                    layer: layer.identifier().to_string(),
                    reason,
                }),
            }
        }
    }

    // With no valid relocates there is nothing to scope or conflict-check, so
    // skip computing the per-layer-stack scopes (O(n²) for a deep sublayer
    // chain). Any invalid-relocate diagnostics gathered above are still
    // returned.
    if all.is_empty() {
        return (HashMap::new(), errors);
    }

    let mut by_layer: HashMap<LayerId, Vec<usize>> = HashMap::new();
    for (idx, (_, _, layer_id, _)) in all.iter().enumerate() {
        by_layer.entry(*layer_id).or_default().push(idx);
    }
    let scope_indices: Vec<Vec<usize>> = graph
        .relocate_conflict_scopes()
        .into_iter()
        .map(|scope| {
            let mut seen = HashSet::new();
            scope
                .into_iter()
                .flat_map(|layer| by_layer.get(&layer).into_iter().flatten().copied())
                .filter(|idx| seen.insert(*idx))
                .collect()
        })
        .collect();
    detect_relocate_conflicts(&all, &scope_indices, &mut errors);

    let mut out: LayerRelocates = HashMap::new();
    for (source, target, layer_id, _) in all {
        out.entry(layer_id).or_default().push((source, target));
    }
    (out, errors)
}

/// Detects cross-relocate conflicts over each layer stack's effective relocates
/// (C++ `Pcp_ComputeRelocationsForLayerStackWorkspace`'s conflict validation),
/// pushing an error for each conflict. Each scope lists indices in authored
/// strength order and is first reduced to its effective occurrences — only the
/// strongest occurrence of a given source contributes to composition, so weaker
/// duplicate-source occurrences are dropped before conflict reporting. Grouped
/// same-target errors come first (target-sorted), then the pairwise conflicts
/// sorted by `(source, reason, conflict source)`. Conflict and duplicate-source
/// dropping happen when composing a specific layer stack; the layer cache keeps
/// the structurally valid authored pairs.
fn detect_relocate_conflicts(all: &[AuthoredRelocate], scopes: &[Vec<usize>], errors: &mut Diagnostics) {
    // Conflicts are reported over each stack's effective relocates. Only the
    // strongest occurrence of a given source contributes to composition, so a
    // weaker duplicate-source occurrence must not appear as a conflict
    // participant against a survivor. Drop those with the shared
    // `duplicate_source_mask` rule — every `all` entry is structurally valid,
    // so each is eligible — leaving the survivors whose same-target and
    // pairwise conflicts are the errors reported below.
    let scopes: Vec<Vec<usize>> = scopes
        .iter()
        .map(|scope| {
            let duplicate = duplicate_source_mask(scope.iter().map(|&idx| (true, &all[idx].0)));
            scope
                .iter()
                .copied()
                .zip(duplicate)
                .filter_map(|(idx, is_duplicate)| (!is_duplicate).then_some(idx))
                .collect()
        })
        .collect();

    // Multiple sources moving to the same target: all of them are invalid.
    let mut same_target_errors: Vec<(Path, Vec<usize>)> = Vec::new();
    let mut seen_same_target: HashSet<(Path, Vec<usize>)> = HashSet::new();
    for scope in &scopes {
        let mut by_target: BTreeMap<Path, Vec<usize>> = BTreeMap::new();
        for &idx in scope {
            let target = &all[idx].1;
            if !target.is_empty() {
                by_target.entry(target.clone()).or_default().push(idx);
            }
        }
        for (target, mut group) in by_target {
            if group.len() <= 1 {
                continue;
            }
            group.sort_unstable();
            if seen_same_target.insert((target.clone(), group.clone())) {
                same_target_errors.push((target, group));
            }
        }
    }
    same_target_errors.sort_by(|a, b| a.0.cmp(&b.0));
    for (target, group) in same_target_errors {
        let mut sources: Vec<(Path, String)> = group.iter().map(|&i| (all[i].0.clone(), all[i].3.clone())).collect();
        sources.sort_by(|a, b| a.0.cmp(&b.0));
        errors.report(CompositionDiagnostic::SameTargetRelocations { target, sources });
    }

    // Pairwise conflicts, emitted sorted by (source, reason, conflict source) —
    // `RelocateConflictReason`'s declaration order is the tie-break order.
    // TODO(perf): O(n^2) over the layer stack's relocates; runs once at
    // extraction (not a query hot path) and n is small, but a
    // group-by-source/prefix index would make it near-linear if a stack ever
    // authors many relocates.
    let mut pairwise: Vec<(usize, usize, RelocateConflictReason)> = Vec::new();
    for scope in &scopes {
        for &i in scope {
            for &j in scope {
                if i == j {
                    continue;
                }
                for reason in relocate_pair_conflicts(&all[i].0, &all[i].1, &all[j].0, &all[j].1) {
                    push_pairwise_conflict(&mut pairwise, i, j, reason);
                }
            }
        }
    }
    pairwise.sort_by(|a, b| {
        all[a.0]
            .0
            .cmp(&all[b.0].0)
            .then(a.2.cmp(&b.2))
            .then(all[a.1].0.cmp(&all[b.1].0))
    });
    for (i, j, reason) in pairwise {
        errors.report(CompositionDiagnostic::ConflictingRelocation {
            source_path: all[i].0.clone(),
            target_path: all[i].1.clone(),
            layer: all[i].3.clone(),
            other_source_path: all[j].0.clone(),
            other_target_path: all[j].1.clone(),
            other_layer: all[j].3.clone(),
            reason,
        });
    }
}

fn push_pairwise_conflict(
    pairwise: &mut Vec<(usize, usize, RelocateConflictReason)>,
    i: usize,
    j: usize,
    reason: RelocateConflictReason,
) {
    if !pairwise.iter().any(|&(pi, pj, pr)| pi == i && pj == j && pr == reason) {
        pairwise.push((i, j, reason));
    }
}

/// A relocate pair presented to [`first_unrepresentable_relocate`] for
/// validation, carrying the edit-batch provenance that decides whether a pair
/// Pcp would drop may be blamed on the batch.
pub(crate) struct BatchRelocate {
    /// The relocate's `(source, target)`; an empty target is a deletion.
    pub pair: (Path, Path),
    /// Whether the batch created or changed this occurrence. Only a fresh pair
    /// can be the reported offender: a pair the batch left untouched was
    /// authored before it and Pcp already tolerates it as a recoverable error.
    /// Freshness is per occurrence, not per value — a pair the batch changed
    /// into the same value as another layer's pre-existing one is still fresh
    /// and still rejected when it conflicts.
    pub fresh: bool,
    /// Whether Pcp had already dropped this structurally valid pair before the
    /// batch. Its continued drop is not the batch's doing, so it is never the
    /// reported offender; the caller checks separately whether it has become
    /// newly active.
    pub dropped_seed: bool,
}

/// The source path of the first relocate Pcp would reject as authored, treating
/// `relocates` as one layer stack's pairs classified by `status`
/// (index-aligned), or `None` if Pcp would accept them all. A pair is rejected
/// when it is structurally invalid (see [`relocate_invalid_reason`]) or
/// conflicts with another pair: two non-empty targets coincide, a target is
/// another's source, a source is another's target, or a source/target is
/// strictly nested in another pair's source. Lets a writer reject a batch up
/// front rather than author relocates Pcp would silently drop.
///
/// Only a [`fresh`](BatchRelocate::fresh) pair that is not a
/// [`dropped_seed`](BatchRelocate::dropped_seed) is blamed — the batch answers
/// only for the occurrences it created or changed, and a fresh pair is rejected
/// when it conflicts with any surviving pair, including a pre-existing one. The
/// reasons mirror [`detect_relocate_conflicts`], which reports them for
/// diagnostics.
pub(crate) fn first_unrepresentable_relocate(
    relocates: &[BatchRelocate],
    status: &[RelocateOccurrence],
) -> Option<Path> {
    debug_assert_eq!(relocates.len(), status.len());
    relocates
        .iter()
        .zip(status)
        .find_map(|(r, status)| (r.fresh && !r.dropped_seed && !status.is_active()).then(|| r.pair.0.clone()))
}

/// The conflict reasons one structurally valid relocate pair `a = (sa, ta)`
/// raises against another `b = (sb, tb)` in the same layer stack: `a`'s target
/// is `b`'s source, `a`'s source is `b`'s target, or `a`'s target/source is a
/// strict descendant of `b`'s source. The single definition of the pairwise
/// rule, shared by [`analyze_relocate_occurrences`] and
/// [`detect_relocate_conflicts`]. Same-target collisions are handled
/// separately, since several sources sharing one target all drop together.
fn relocate_pair_conflicts(sa: &Path, ta: &Path, sb: &Path, tb: &Path) -> Vec<RelocateConflictReason> {
    let mut reasons = Vec::new();
    if !ta.is_empty() && ta == sb {
        reasons.push(RelocateConflictReason::TargetIsSource);
    }
    if !tb.is_empty() && sa == tb {
        reasons.push(RelocateConflictReason::SourceIsTarget);
    }
    if ta != sb && ta.has_prefix(sb) {
        reasons.push(RelocateConflictReason::TargetDescendant);
    }
    if sa != sb && sa.has_prefix(sb) {
        reasons.push(RelocateConflictReason::SourceDescendant);
    }
    reasons
}

/// Flags each source that duplicates an earlier eligible one, in iteration
/// (strength) order — the single definition of the rule that keeps only the
/// strongest occurrence of a given source in a layer stack's effective
/// relocates. Each item is `(eligible, source)`; an ineligible occurrence (a
/// structurally invalid pair) is never flagged and does not reserve its source
/// for the entries after it.
fn duplicate_source_mask<'a>(sources: impl Iterator<Item = (bool, &'a Path)>) -> Vec<bool> {
    let mut seen = HashSet::<&Path, sdf::PathHasher>::default();
    sources
        .map(|(eligible, source)| eligible && !seen.insert(source))
        .collect()
}

/// Analyze authored relocate occurrences in one layer stack, in strength order.
///
/// Mirrors Pcp extraction in stages: structurally invalid pairs drop first;
/// duplicate sources keep the strongest structurally valid occurrence and drop
/// weaker ones; several sources sharing one target all drop; then the surviving
/// pairs are checked for pairwise conflicts. Duplicate-source occurrences are
/// removed from conflict checks; conflict-dropped occurrences still participate
/// so a connected conflict set drops as one unit.
// TODO(perf): the pairwise pass is O(n^2) over a stack's relocates; n is small
// and this runs at extraction, but a source/target index would make it linear.
pub(crate) fn analyze_relocate_occurrences(pairs: &[(Path, Path)]) -> Vec<RelocateOccurrence> {
    let mut status: Vec<RelocateOccurrence> = pairs
        .iter()
        .map(|(source, target)| {
            if relocate_invalid_reason(source, target).is_some() {
                RelocateOccurrence::DroppedStructural
            } else {
                RelocateOccurrence::Active
            }
        })
        .collect();

    let duplicate = duplicate_source_mask(
        pairs
            .iter()
            .enumerate()
            .map(|(i, (source, _))| (status[i].is_active(), source)),
    );
    for (i, is_duplicate) in duplicate.into_iter().enumerate() {
        if is_duplicate {
            status[i] = RelocateOccurrence::DroppedDuplicateSource;
        }
    }

    let can_conflict: Vec<bool> = status.iter().map(|s| s.is_active()).collect();
    let mut by_target = HashMap::<&Path, Vec<usize>, sdf::PathHasher>::default();
    for (i, (_, target)) in pairs.iter().enumerate() {
        if can_conflict[i] && !target.is_empty() {
            by_target.entry(target).or_default().push(i);
        }
    }
    for group in by_target.values() {
        if group.len() > 1 {
            for &i in group {
                status[i] = RelocateOccurrence::DroppedConflict;
            }
        }
    }

    for i in 0..pairs.len() {
        if !can_conflict[i] {
            continue;
        }
        let (si, ti) = (&pairs[i].0, &pairs[i].1);
        for j in 0..pairs.len() {
            if i == j || !can_conflict[j] {
                continue;
            }
            let (sj, tj) = (&pairs[j].0, &pairs[j].1);
            if !relocate_pair_conflicts(si, ti, sj, tj).is_empty() {
                status[i] = RelocateOccurrence::DroppedConflict;
                break;
            }
        }
    }

    status
}

/// The rule an authored relocate `source -> target` violates, or `None` when it
/// is valid (C++ `_IsValidRelocatesEntryForComposing`, whose messages and order
/// this mirrors). An invalid relocate is ignored rather than composed;
/// composing one whose source and target are nested recurses without
/// terminating (the bug-92827 hang).
///
/// The source is a prim path without a variant selection, and not a root prim.
/// The target is empty, which deletes the source, or is a prim path without a
/// variant selection that neither contains nor lies at or beneath the source.
fn relocate_invalid_reason(source: &Path, target: &Path) -> Option<InvalidRelocateReason> {
    // A path ending in a variant selection is no prim path either, and is
    // reported for the selection.
    let path_reason = |path: &Path| {
        if !path.is_prim() && !path.is_variant_selection() {
            return Some(InvalidRelocateReason::NotAPrim);
        }
        path.has_variant_selection()
            .then_some(InvalidRelocateReason::VariantSelection)
    };
    if source.is_empty() {
        return Some(InvalidRelocateReason::EmptySource);
    }
    if let Some(reason) = path_reason(source) {
        return Some(reason);
    }
    if !target.is_empty() {
        if let Some(reason) = path_reason(target) {
            return Some(reason);
        }
        if source == target {
            return Some(InvalidRelocateReason::SourceEqualsTarget);
        }
        if target.has_prefix(source) {
            return Some(InvalidRelocateReason::TargetIsDescendant);
        }
        if source.has_prefix(target) {
            return Some(InvalidRelocateReason::TargetIsAncestor);
        }
    }
    source.is_root_prim().then_some(InvalidRelocateReason::RootPrimSource)
}

#[cfg(test)]
mod tests {
    use std::thread;

    use super::*;

    /// Freshness is per occurrence, not per value: an occurrence the batch
    /// changed into the same pair as an untouched pre-existing one is still
    /// blamed for the same-target conflict, while two untouched pre-existing
    /// pairs are Pcp's own recoverable error and are not reported.
    #[test]
    fn fresh_value_conflict() {
        let p = |s: &str| Path::new(s).unwrap();
        let pairs = vec![(p("/W/A"), p("/W/B")), (p("/W/A"), p("/W/B"))];
        let status = analyze_relocate_occurrences(&pairs);
        let batch = |fresh: [bool; 2]| -> Vec<BatchRelocate> {
            pairs
                .iter()
                .zip(fresh)
                .map(|(pair, fresh)| BatchRelocate {
                    pair: pair.clone(),
                    fresh,
                    dropped_seed: false,
                })
                .collect()
        };
        // Second occurrence changed by the batch into the first's value.
        assert_eq!(
            first_unrepresentable_relocate(&batch([false, true]), &status),
            Some(p("/W/A"))
        );
        // Neither changed by the batch: a pre-existing conflict, not reported.
        assert_eq!(first_unrepresentable_relocate(&batch([false, false]), &status), None);
    }

    #[test]
    fn invalid_seed_inactive() {
        let p = |s: &str| Path::new(s).unwrap();
        let pairs = vec![(p("/A"), p("/B")), (p("/World/A"), p("/World/B"))];
        assert_eq!(
            analyze_relocate_occurrences(&pairs),
            vec![RelocateOccurrence::DroppedStructural, RelocateOccurrence::Active]
        );
    }

    #[test]
    fn conflicting_seeds_inactive() {
        let p = |s: &str| Path::new(s).unwrap();
        let pairs = vec![
            (p("/World/A"), p("/World/C")),
            (p("/World/B"), p("/World/D")),
            (p("/World/D"), p("/World/C")),
        ];
        assert_eq!(
            analyze_relocate_occurrences(&pairs),
            vec![
                RelocateOccurrence::DroppedConflict,
                RelocateOccurrence::DroppedConflict,
                RelocateOccurrence::DroppedConflict
            ]
        );
    }

    #[test]
    fn duplicate_source_strength() {
        let p = |s: &str| Path::new(s).unwrap();
        let pairs = vec![(p("/World/A"), p("/World/C")), (p("/World/A"), p("/World/D"))];
        assert_eq!(
            analyze_relocate_occurrences(&pairs),
            vec![RelocateOccurrence::Active, RelocateOccurrence::DroppedDuplicateSource]
        );
    }

    #[test]
    fn duplicate_source_skips_conflict() {
        let p = |s: &str| Path::new(s).unwrap();
        let pairs = vec![
            (p("/World/A"), p("/World/C")),
            (p("/World/A"), p("/World/D")),
            (p("/World/B"), p("/World/D")),
        ];
        assert_eq!(
            analyze_relocate_occurrences(&pairs),
            vec![
                RelocateOccurrence::Active,
                RelocateOccurrence::DroppedDuplicateSource,
                RelocateOccurrence::Active,
            ]
        );
    }

    /// Builds a `detect_relocate_conflicts` input from `(source, target)` strs,
    /// all authored in a single layer, as one conflict scope in strength order.
    fn conflict_scope(pairs: &[(&str, &str)]) -> (Vec<AuthoredRelocate>, Vec<Vec<usize>>) {
        let layer = LayerId::from_raw(0);
        let all: Vec<AuthoredRelocate> = pairs
            .iter()
            .map(|(s, t)| {
                (
                    Path::new(s).unwrap(),
                    Path::new(t).unwrap(),
                    layer,
                    "root.usda".to_string(),
                )
            })
            .collect();
        let scope = (0..all.len()).collect();
        (all, vec![scope])
    }

    /// A weaker duplicate-source occurrence never contributes to the layer
    /// stack's effective relocates, so it cannot make a surviving relocate look
    /// conflicting: `/W/A -> /W/D` loses to the stronger `/W/A -> /W/C` and
    /// must not raise a target-is-source conflict against `/W/D -> /W/E`.
    #[test]
    fn duplicate_source_not_conflict() {
        let (all, scopes) = conflict_scope(&[("/W/A", "/W/C"), ("/W/A", "/W/D"), ("/W/D", "/W/E")]);
        let mut errors = Diagnostics::default();
        detect_relocate_conflicts(&all, &scopes, &mut errors);
        assert!(
            errors.is_empty(),
            "dropped duplicate source must not conflict: {errors:?}"
        );
    }

    /// The surviving (strongest) occurrence keeps the conflict its winner
    /// genuinely has: dropping the weaker `/W/A -> /W/C` leaves `/W/A -> /W/D`,
    /// whose target is the source of `/W/D -> /W/E`, so both directions report.
    #[test]
    fn survivor_conflict_reported() {
        let (all, scopes) = conflict_scope(&[("/W/A", "/W/D"), ("/W/A", "/W/C"), ("/W/D", "/W/E")]);
        let mut errors = Diagnostics::default();
        detect_relocate_conflicts(&all, &scopes, &mut errors);
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(
            errors
                .iter()
                .all(|e| matches!(e, CompositionDiagnostic::ConflictingRelocation { .. }))
        );
    }

    /// A relocate is invalid when its source and target are nested within one
    /// another (C++ "the target of a relocate cannot be an ancestor of its
    /// source"). Composing such a relocate recurses forever (bug 92827), so the
    /// pair is dropped at extraction. Deletion (empty target) and disjoint
    /// source/target pairs stay valid.
    #[test]
    fn relocate_validity() {
        // A relocate deletion carries the empty path as its target.
        let p = |s: &str| {
            if s.is_empty() {
                Path::default()
            } else {
                Path::new(s).unwrap()
            }
        };
        let reason = |s, t| relocate_invalid_reason(&p(s), &p(t));
        // Target is an ancestor of the source (the bug-92827 hang).
        assert_eq!(
            reason("/Rig/Other/A/Instance/A", "/Rig/Other/A"),
            Some(InvalidRelocateReason::TargetIsAncestor)
        );
        // Target is a descendant of the source.
        assert_eq!(
            reason("/Rig/A", "/Rig/A/B"),
            Some(InvalidRelocateReason::TargetIsDescendant)
        );
        // Identical source and target.
        assert_eq!(
            reason("/Rig/B", "/Rig/B"),
            Some(InvalidRelocateReason::SourceEqualsTarget)
        );
        // A root prim cannot be a relocate source.
        assert_eq!(reason("/A", "/B"), Some(InvalidRelocateReason::RootPrimSource));
        // Disjoint move — the ordinary valid case.
        assert_eq!(reason("/Rig/Model", "/Group/Model"), None);
        // Deletion relocate (empty target) keeps its source as a prohibited
        // name.
        assert_eq!(reason("/Rig/Model", ""), None);
        assert_eq!(reason("/Rig", ""), Some(InvalidRelocateReason::RootPrimSource));
        // Only a prim path outside any variant moves, or is moved to.
        assert_eq!(reason("", "/Rig/Model"), Some(InvalidRelocateReason::EmptySource));
        for path in ["/", "/Rig/Model.size", "/Rig{v=a}Model.size"] {
            assert_eq!(
                reason(path, "/Rig/Other"),
                Some(InvalidRelocateReason::NotAPrim),
                "{path}"
            );
            assert_eq!(
                reason("/Rig/Other", path),
                Some(InvalidRelocateReason::NotAPrim),
                "{path}"
            );
        }
        for path in ["/Rig{v=a}Model", "/Rig/Model{v=a}"] {
            let selection = Some(InvalidRelocateReason::VariantSelection);
            assert_eq!(reason(path, "/Rig/Other"), selection, "{path}");
            assert_eq!(reason("/Rig/Other", path), selection, "{path}");
        }
    }

    /// A stack holds the relocates in force alone, each found by its source and
    /// the source's parent, by its target and the target's parent unless it
    /// deletes the prim, and by each path above its source or origin. A path
    /// above a source or target is known as such.
    #[test]
    fn stack_relocates_lookup() {
        let p = |s: &str| match s {
            "" => Path::default(),
            s => Path::new(s).unwrap(),
        };
        let (strong, weak) = (LayerId::from_raw(0), LayerId::from_raw(1));
        let relocates = StackRelocates::new(vec![
            (p("/W/A"), p("/W/B"), strong),
            (p("/W/Gone"), p(""), strong),
            (p("/W/A"), p("/W/C"), weak),
            (p("/W/B/K"), p("/V/K"), weak),
        ])
        .unwrap();
        assert_eq!(relocates.beneath(&Path::abs_root()).count(), 3);
        let moved = relocates.moving(&p("/W/A")).unwrap();
        assert_eq!((&moved.target, moved.layer), (&p("/W/B"), strong));
        assert!(relocates.moving(&p("/W/Gone")).unwrap().target.is_empty());
        assert!(relocates.onto(&p("/W/C")).is_none());
        assert!(relocates.onto(&p("")).is_none());
        // `/W/B/K` names the child of the prim that came from `/W/A`.
        assert_eq!(relocates.onto(&p("/V/K")).unwrap().origin, p("/W/A/K"));

        let of = |parent: &str| -> Vec<Path> {
            let parent = p(parent);
            let relocates = relocates.of_children(&parent);
            relocates.map(|relocate| relocate.source.clone()).collect()
        };
        assert_eq!(of("/W"), [p("/W/A"), p("/W/Gone")]);
        assert_eq!(of("/W/B"), [p("/W/B/K")]);
        assert_eq!(of("/V"), [p("/W/B/K")]);
        assert!(of("/V/K").is_empty());

        let beneath = |path: &str| -> Vec<Path> {
            let path = p(path);
            let relocates = relocates.beneath(&path);
            relocates.map(|relocate| relocate.source.clone()).collect()
        };
        assert_eq!(beneath("/W/A"), [p("/W/A"), p("/W/B/K")]);
        assert!(beneath("/V").is_empty());
        assert!(beneath("/W/G").is_empty());

        for (path, reaches) in [
            ("/W", true),
            ("/W/B", true),
            ("/V", true),
            ("/W/A", false),
            ("/V/K", false),
        ] {
            assert_eq!(relocates.reaches_beneath(&p(path)), reaches, "{path}");
        }
    }

    /// Each relocate takes a child of the prim the next one moves, so the
    /// origin of the first depends on every other. A chain of any length
    /// resolves on a small thread stack.
    #[test]
    fn deep_origin_chain() {
        let resolve = || {
            let p = |s: &str| Path::new(s).unwrap();
            let chain = (0..2000).map(|i| {
                let target = match i {
                    0 => "/W/End".to_string(),
                    i => format!("/W/P{}", i - 1),
                };
                (p(&format!("/W/P{i}/K")), p(&target), LayerId::from_raw(0))
            });
            let relocates = StackRelocates::new(chain.collect()).unwrap();
            let origin = &relocates.onto(&p("/W/End")).unwrap().origin;
            assert_eq!(origin.as_str(), format!("/W/P1999{}", "/K".repeat(2000)));
        };
        let thread = thread::Builder::new().stack_size(256 * 1024).spawn(resolve);
        thread.unwrap().join().unwrap();
    }

    /// Children relocated in from a different parent are appended in the
    /// normative element order (spec 11.3.1's `path_element_sorted`), not the
    /// authored or byte-lexicographic order: `B9` precedes `B10` because the
    /// digit runs compare numerically, even though `"B10" < "B9"` byte-wise.
    #[test]
    fn relocated_in_children_element_ordered() {
        let pairs = [
            (Path::new("/Src/B10").unwrap(), Path::new("/Dst/B10").unwrap()),
            (Path::new("/Src/B9").unwrap(), Path::new("/Dst/B9").unwrap()),
        ];
        let mut name_order = Vec::new();
        let mut name_set = HashSet::new();
        let mut prohibited = HashSet::new();
        apply_child_relocates(
            &Path::new("/Dst").unwrap(),
            pairs.iter().map(|(source, target)| (source, target)),
            &mut name_order,
            &mut name_set,
            &mut prohibited,
        );
        assert_eq!(name_order.iter().map(|t| t.as_str()).collect::<Vec<_>>(), ["B9", "B10"]);
    }
}
