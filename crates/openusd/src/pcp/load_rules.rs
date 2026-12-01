//! Per-path payload-inclusion policy for runtime `Load`/`Unload` control.
//!
//! [`LoadRules`] decides, for any stage path, whether a payload arc authored
//! there is expanded during composition — independent of whether the arc's
//! target layer happens to be loaded yet (see [`crate::pcp`]'s lazy-loading
//! machinery for that separate question). It is the Rust port of C++
//! `UsdStageLoadRules`. [`IndexCache`] owns the live table directly and
//! queries it in place: unlike C++, where `Usd` and `Pcp` are separate
//! libraries and so need a predicate/callback boundary, this composition
//! engine can just hold the table as a plain field.

use std::borrow::Cow;
use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::mem;
use std::ops::Bound;

use crate::sdf::{self, Path};

#[cfg(test)]
use super::VariantFallbackMap;
use super::index_cache::IndexCache;
use super::instancing::{Prototype, is_prototype_namespace};

/// A payload-inclusion policy authored at one path (C++
/// `UsdStageLoadRules::Rule`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Rule {
    /// Include this path's payload and, transitively, every descendant
    /// payload.
    All,
    /// Include this path's payload only. A descendant with no rule of its
    /// own is excluded — only a deeper explicit `All`/`Only` entry reopens
    /// it (see [`LoadRules::effective_rule`]'s lookahead step).
    Only,
    /// Exclude this path's payload and everything beneath it.
    None,
}

/// Per-path payload-inclusion table (C++ `UsdStageLoadRules`).
///
/// No entry anywhere means every path resolves to [`Rule::All`] — the
/// load-everything state a stage starts in unless
/// [`InitialLoadSet::LoadNone`](crate::usd::InitialLoadSet) seeds a root
/// [`Rule::None`] instead. Assumes prim-only paths throughout (no property or
/// variant-selection segments); the `usd`-facing boundary normalizes a
/// caller's path before it ever reaches this type. Rule paths are owned,
/// already-validated [`Path`] values — parse text with [`Path::new`] at
/// that boundary.
///
/// Every rule is authored in real-namespace terms, and a path inside a
/// `/__Prototype_N` prototype namespace is not translated here: every query
/// below answers from this table, never from the relative rules a prototype
/// was registered with.
///
/// Backed by a `BTreeMap`, which derives `Hash`/`Eq` directly — needed since
/// this type becomes part of an instancing key (see `pcp::instancing`).
/// `Path`'s derived `Ord` sorts a prim-only path's descendants contiguously
/// between it and its next sibling (`/` sorts below every valid prim-name
/// character), so `BTreeMap::range` gives correct, cheap prefix-bounded scans
/// for the subtree operations below.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct LoadRules {
    rules: BTreeMap<Path, Rule>,
}

impl LoadRules {
    /// A table with no authored rules, so every path resolves to
    /// [`Rule::All`] (load everything). Named for symmetry with
    /// [`none`](Self::none); equivalent to [`Default::default`].
    pub fn all() -> Self {
        Self::default()
    }

    /// A table with a single root rule excluding every payload.
    pub fn none() -> Self {
        let mut rules = BTreeMap::new();
        rules.insert(Path::abs_root(), Rule::None);
        Self { rules }
    }

    /// `true` if no rules are authored (every path resolves to
    /// [`Rule::All`]).
    pub fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }

    /// The authored `(path, rule)` pairs, in path order.
    pub fn rules(&self) -> Vec<(Path, Rule)> {
        self.rules.iter().map(|(p, r)| (p.clone(), *r)).collect()
    }

    /// Replaces every authored rule with `rules`.
    pub fn set_rules(&mut self, rules: impl IntoIterator<Item = (Path, Rule)>) {
        self.rules = rules.into_iter().collect();
    }

    /// Sets `path`'s rule directly, replacing any existing entry at exactly
    /// that path without touching its subtree. A no-op when the table
    /// already has exactly `(path, rule)`.
    pub fn add_rule(&mut self, path: Path, rule: Rule) {
        if self.rules.get(&path) == Some(&rule) {
            return;
        }
        self.rules.insert(path, rule);
    }

    /// Includes `path`'s payload and, transitively, every descendant payload
    /// (C++ `UsdLoadWithDescendants`). A no-op when `path` already resolves
    /// to [`Rule::All`] with no existing entries in its own subtree to clear.
    pub fn load_with_descendants(&mut self, path: Path) {
        self.set_subtree_rule(path, Rule::All);
    }

    /// Includes `path`'s payload only, excluding every descendant that has
    /// no rule of its own (C++ `UsdLoadWithoutDescendants`). A no-op when
    /// `path` already resolves to [`Rule::Only`] with no existing entries in
    /// its own subtree to clear.
    pub fn load_without_descendants(&mut self, path: Path) {
        self.set_subtree_rule(path, Rule::Only);
    }

    /// Excludes `path`'s payload and everything beneath it (C++
    /// `UsdStageLoadRules::Unload`). A no-op when `path` already resolves to
    /// [`Rule::None`] with no existing entries in its own subtree to clear.
    pub fn unload(&mut self, path: Path) {
        self.set_subtree_rule(path, Rule::None);
    }

    /// The shared body of
    /// [`load_with_descendants`](Self::load_with_descendants)/
    /// [`load_without_descendants`](Self::load_without_descendants)/
    /// [`unload`](Self::unload): skip entirely when `path` already resolves to
    /// `rule` and has no entries in its own subtree to clear, so a redundant
    /// call leaves the table untouched — this is what lets
    /// `IndexCache::set_load_rules` detect a no-op edit for free by diffing the
    /// raw table before and after. Otherwise clears `path`'s subtree range and
    /// inserts one entry; descendant rules are always fully overwritten, never
    /// merged, matching C++.
    fn set_subtree_rule(&mut self, path: Path, rule: Rule) {
        if self.effective_rule(&path) == rule && !self.has_subtree_entries(&path) {
            return;
        }
        self.clear_subtree(&path);
        self.rules.insert(path, rule);
    }

    /// The entries at or under `path`, in path order — the contiguous
    /// `BTreeMap` range every subtree query below shares. Borrows `path`
    /// directly as the range's start bound.
    fn subtree<'a>(&'a self, path: &'a Path) -> impl Iterator<Item = (&'a Path, &'a Rule)> {
        self.rules
            .range((Bound::Included(path), Bound::Unbounded))
            .take_while(move |(p, _)| p.has_prefix(path))
    }

    /// The entries lying strictly beneath `path`, in path order —
    /// [`subtree`](Self::subtree) without `path`'s own entry.
    fn strict_subtree<'a>(&'a self, path: &'a Path) -> impl Iterator<Item = (&'a Path, &'a Rule)> {
        self.subtree(path).filter(move |(p, _)| *p != path)
    }

    /// `true` if any entry lies strictly beneath `path`.
    fn has_subtree_entries(&self, path: &Path) -> bool {
        self.strict_subtree(path).next().is_some()
    }

    /// Removes every entry in `path`'s subtree, including `path` itself.
    fn clear_subtree(&mut self, path: &Path) {
        let doomed: Vec<Path> = self.subtree(path).map(|(p, _)| p.clone()).collect();
        for p in doomed {
            self.rules.remove(&p);
        }
    }

    /// The effective payload-inclusion rule at `path` (C++
    /// `UsdStageLoadRules::GetEffectiveRuleForPath`):
    ///
    /// 1. No ancestor-or-self entry ⇒ [`Rule::All`].
    /// 2. The nearest ancestor-or-self entry is [`Rule::All`] ⇒ [`Rule::All`].
    /// 3. That entry is `path` itself and is [`Rule::Only`] ⇒ [`Rule::Only`].
    /// 4. Otherwise the nearest entry is a strict ancestor with
    ///    [`Rule::Only`]/[`Rule::None`]: `path` is [`Rule::Only`] if a
    ///    descendant of `path` resolves [`Rule::All`]/[`Rule::Only`] before any
    ///    other explicit descendant entry shadows it (`path` is "on the way"
    ///    to a loaded descendant), else [`Rule::None`].
    ///
    /// This is what lets `Load`-ing a deep descendant implicitly reopen every
    /// ancestor between it and the nearest governing rule, even one with its
    /// own explicit `None`.
    pub fn effective_rule(&self, path: &Path) -> Rule {
        // An empty table loads everything, which C++ answers before it
        // searches for a prefix.
        if self.rules.is_empty() {
            return Rule::All;
        }
        let Some((prefix_path, prefix_rule)) = self.nearest_prefix_entry(path) else {
            return Rule::All;
        };
        if prefix_rule == Rule::All {
            return Rule::All;
        }
        if prefix_path == *path && prefix_rule == Rule::Only {
            return Rule::Only;
        }
        if self.has_loaded_descendant(path) {
            Rule::Only
        } else {
            Rule::None
        }
    }

    /// `true` when `path`'s own payload is included —
    /// `effective_rule(path) != Rule::None`.
    pub fn is_loaded(&self, path: &Path) -> bool {
        self.effective_rule(path) != Rule::None
    }

    /// `true` when `path` and every descendant are included (C++
    /// `UsdStageLoadRules::IsLoadedWithAllDescendants`).
    ///
    /// Holds when no ancestor-or-self entry excludes `path` and every entry in
    /// its subtree is [`Rule::All`]. The ancestor half is exactly
    /// [`effective_rule`](Self::effective_rule)'s [`Rule::All`] answer, decided
    /// without its descendant lookahead, which can only reach [`Rule::Only`]
    /// or [`Rule::None`].
    pub fn is_loaded_with_all_descendants(&self, path: &Path) -> bool {
        self.nearest_prefix_entry(path)
            .is_none_or(|(_, rule)| rule == Rule::All)
            && self.subtree(path).all(|(_, rule)| *rule == Rule::All)
    }

    /// `true` when `path` is included but none of its descendants are (C++
    /// `UsdStageLoadRules::IsLoadedWithNoDescendants`).
    ///
    /// Requires a [`Rule::Only`] entry authored at exactly `path`, with every
    /// entry beneath it [`Rule::None`]. Reducing a table with
    /// [`minimize`](Self::minimize) never changes this answer.
    pub fn is_loaded_with_no_descendants(&self, path: &Path) -> bool {
        self.own_rule(path) == Some(Rule::Only) && self.strict_subtree(path).all(|(_, rule)| *rule == Rule::None)
    }

    /// The nearest authored entry that is `path` itself or a strict ancestor
    /// of it — a self entry always outranks an ancestor's — or `None` when no
    /// such entry exists. Walks `path`'s own ancestor chain outward (self
    /// first), doing a point lookup at each step, since only that chain can
    /// ever match.
    fn nearest_prefix_entry(&self, path: &Path) -> Option<(Path, Rule)> {
        path.ancestors().find_map(|p| self.rules.get(&p).map(|&r| (p, r)))
    }

    /// The raw entry authored exactly at `path`, if any — distinct from
    /// [`effective_rule`](Self::effective_rule), which also considers
    /// ancestors and descendants.
    fn own_rule(&self, path: &Path) -> Option<Rule> {
        self.rules.get(path).copied()
    }

    /// `true` if a strict descendant of `path` resolves [`Rule::All`]/
    /// [`Rule::Only`] before any other explicit descendant entry shadows it —
    /// step 4 of [`effective_rule`](Self::effective_rule). Walks `path`'s
    /// descendant entries in path order, skipping past an entry's own
    /// descendants once it has been inspected, so an intervening explicit
    /// rule shadows whatever is beneath it.
    fn has_loaded_descendant(&self, path: &Path) -> bool {
        let mut descendants = self.strict_subtree(path).peekable();
        while let Some((cur_path, cur_rule)) = descendants.next() {
            if matches!(cur_rule, Rule::All | Rule::Only) {
                return true;
            }
            while descendants.next_if(|(p, _)| p.has_prefix(cur_path)).is_some() {}
        }
        false
    }

    /// Removes every rule whose removal would not change
    /// [`effective_rule`](Self::effective_rule) at any currently authored
    /// path — including a root [`Rule::All`], which is always redundant (the
    /// implicit default). Processes candidates deepest-first, so a removal
    /// already accounts for whatever a shallower entry's own lookahead
    /// (step 4) sees through it.
    ///
    /// Verifies safety empirically, recomputing after each tentative removal
    /// the effective rule of every authored path the removal can reach,
    /// because an authored entry's raw rule can differ from its own effective
    /// rule (an authored [`Rule::None`] shadowing a loaded descendant still
    /// resolves to [`Rule::Only`]), and a removal can change a shallower
    /// ancestor's decision through that same lookahead, not just the removed
    /// entry's own path. Those are the removed path and its nearest authored
    /// ancestor.
    ///
    /// C++ `UsdStageLoadRules::Minimize` drops an entry whose nearest
    /// ancestor entry has the same rule. That changes the ancestor's
    /// effective rule when the dropped entry shadowed a loaded descendant,
    /// so this table keeps such an entry.
    pub fn minimize(&mut self) {
        let mut candidates: Vec<Path> = self.rules.keys().cloned().collect();
        candidates.sort_by_key(|p| Reverse(p.prim_element_count()));
        let expected: sdf::PathMap<Rule> = candidates.iter().map(|p| (p.clone(), self.effective_rule(p))).collect();
        for candidate in candidates {
            let rule = self.rules.remove(&candidate).expect("a candidate is an authored entry");
            if !self.removal_keeps(&candidate, &expected) {
                self.rules.insert(candidate, rule);
            }
        }
    }

    /// Whether every authored path still resolves to its `expected` rule
    /// after [`minimize`](Self::minimize) dropped the entry at `removed`.
    ///
    /// A path's effective rule reads its nearest entry at or above it and,
    /// through the lookahead, the entries beneath it that no other entry
    /// shadows. Candidates go deepest first, so every authored ancestor of
    /// `removed` still has its entry, and two authored paths read the removed
    /// entry: `removed` itself and, through its lookahead, its nearest
    /// authored ancestor.
    ///
    /// An entry dropped earlier beneath `removed` may have resolved through
    /// it too. Such a path resolves to [`Rule::All`] when its nearest entry
    /// is [`Rule::All`] and through its own lookahead otherwise, so it changes
    /// only when the removed entry and the next one up disagree on
    /// [`Rule::All`]. The effective rule at `removed` then changes as well.
    fn removal_keeps(&self, removed: &Path, expected: &sdf::PathMap<Rule>) -> bool {
        let holds = |path: &Path| self.effective_rule(path) == expected[path];
        holds(removed)
            && removed
                .ancestors()
                .skip(1)
                .find(|p| self.rules.contains_key(p))
                .is_none_or(|ancestor| holds(&ancestor))
    }

    /// Re-roots this table at `path`: `path`'s own effective rule becomes the
    /// new table's root rule, and every rule authored under `path` is
    /// translated relative to it. Ports C++ `Usd_InstanceKey`'s
    /// `_MakeLoadRulesRelativeTo`, used to fold an instance's load state into
    /// its prototype-sharing key (`pcp::instancing`) so two otherwise-identical
    /// instances with different load rules mint separate prototypes.
    pub(crate) fn make_relative_to(&self, path: &Path) -> LoadRules {
        let mut rules = BTreeMap::new();
        rules.insert(Path::abs_root(), self.effective_rule(path));
        for (p, r) in self.strict_subtree(path) {
            if let Some(relative) = p.replace_prefix(path, &Path::abs_root()) {
                rules.insert(relative, *r);
            }
        }
        let mut result = LoadRules { rules };
        result.minimize();
        result
    }
}

/// `rules` as [`IndexCache::set_load_rules`] stores it: no entry inside a
/// `/__Prototype_N` namespace, minimized.
fn canonical(mut rules: LoadRules) -> LoadRules {
    let real: Vec<(Path, Rule)> = rules
        .rules()
        .into_iter()
        .filter(|(p, _)| !is_prototype_namespace(p))
        .collect();
    rules.set_rules(real);
    rules.minimize();
    rules
}

/// The strict ancestors of `touched` a change from `before` to `after`
/// derives again, leaving out the ones touched themselves;
/// [`IndexCache::set_load_rules`]'s doc has the upward reasoning. Each comes
/// with whether its effective rule's inclusion (loaded or not) differs
/// between the two.
fn rule_ancestors(before: &LoadRules, after: &LoadRules, touched: &[Path]) -> Vec<(Path, bool)> {
    let mut victims: Vec<Path> = Vec::new();
    for p in touched {
        for ancestor in p.strict_ancestors_below_root() {
            let rule = after.effective_rule(&ancestor);
            if rule == Rule::All {
                break;
            }
            // A self-authored `Only` is an equally terminal case: step 3
            // of `effective_rule` returns it directly, without ever
            // consulting descendants, exactly like step 1/2's `All`. An
            // `Only` reached instead through a deeper entry's lookahead
            // (step 4/5) is not terminal — it depends on what's below —
            // so this checks the raw entry, not just the resolved rule.
            if rule == Rule::Only && after.own_rule(&ancestor) == Some(Rule::Only) {
                break;
            }
            victims.push(ancestor);
        }
    }
    victims.sort();
    victims.dedup();
    victims.retain(|ancestor| touched.binary_search(ancestor).is_err());
    victims
        .into_iter()
        .map(|ancestor| {
            let flipped = before.is_loaded(&ancestor) != after.is_loaded(&ancestor);
            (ancestor, flipped)
        })
        .collect()
}

/// Every path whose raw entry differs between `before` and `after` — added,
/// removed, or changed value. The touched set
/// [`IndexCache::set_load_rules`] uses to bound invalidation.
fn diff_entries(before: &LoadRules, after: &LoadRules) -> Vec<Path> {
    let mut touched: Vec<Path> = Vec::new();
    for (p, r) in &before.rules {
        if after.rules.get(p) != Some(r) {
            touched.push(p.clone());
        }
    }
    for (p, r) in &after.rules {
        if before.rules.get(p) != Some(r) {
            touched.push(p.clone());
        }
    }
    touched.sort();
    touched.dedup();
    touched
}

impl IndexCache {
    /// The stage's current load rules.
    pub(crate) fn load_rules(&self) -> &LoadRules {
        &self.load_rules
    }

    /// `true` if `path`'s own payload is included — resolved through
    /// [`scoped_load_rules`](Self::scoped_load_rules), so a path inside a
    /// `/__Prototype_N` namespace is decided against that prototype's stored
    /// relative rules (translated onto the synthetic path), not the global
    /// table, which never carries prototype-rooted entries. Used both by
    /// composition (`IndexCache::build_index`, deciding whether to expand
    /// the site currently being composed) and by external queries
    /// (`Prim::is_loaded`, which may address a prototype's own namespace
    /// directly, e.g. through `Prim::prototype`).
    pub(crate) fn is_loaded(&self, path: &Path) -> bool {
        let (rules, relative) = self.scoped_load_rules(path);
        rules.is_loaded(&relative)
    }

    /// Installs `rules` wholesale, drops exactly the cached indices whose
    /// composition could have changed, and returns what that means to an
    /// observer ([`RuleVictims`]) — empty when the edit is a genuine no-op
    /// (`rules` resolves identically to the table it replaced).
    ///
    /// Any entry rooted inside a `/__Prototype_N` namespace is dropped first:
    /// load rules are always authored in real-namespace terms (a prototype's
    /// own relative rules live separately, on its `Prototype` entry — see
    /// [`is_loaded`](Self::is_loaded)), and this is the
    /// single choke point every mutation passes through — `usd::Stage`'s
    /// `load`/`unload`/`load_and_unload` already normalize their target
    /// before reaching here, but a caller-supplied `set_load_rules` table
    /// has no other gate.
    ///
    /// `rules` is minimized before it is stored or compared, so the stored
    /// table is always canonical: a caller-supplied table that is textually
    /// different but semantically identical (e.g. an explicit
    /// `(abs_root, Rule::All)` entry replacing the equivalent empty default)
    /// diffs as no change. This also means [`load_rules`](Self::load_rules)
    /// always reads back a canonical table regardless of how the caller
    /// built its input.
    ///
    /// Diffing the two (now both canonical) tables' raw entries — added,
    /// removed, or changed value — is what makes a redundant edit free:
    /// [`LoadRules`]'s own mutators already skip a no-op edit before it ever
    /// reaches here, so a repeated `load`/`unload` call costs nothing, and
    /// installing a caller-supplied table that resolves identically to the
    /// current one now costs nothing either. For each touched path,
    /// [`drop_index_subtrees`](Self::drop_index_subtrees) covers every
    /// descendant whose effective rule could change because an entry inside
    /// that subtree moved; walking its strict ancestors while their current
    /// effective rule is not [`Rule::All`] finds every ancestor whose
    /// inclusion [`LoadRules::effective_rule`]'s descendant lookahead could
    /// flip — an ancestor already at [`Rule::All`] is provably unaffected by
    /// anything below it, since that conclusion never consults descendants.
    /// Of the ones whose inclusion flipped, one that composes a payload
    /// ([`PrimIndex::reads_load_rule`](super::PrimIndex::reads_load_rule)),
    /// or has no index cached to tell, is dropped as a subtree; the rest
    /// are reported as [`ruled`](RuleVictims::ruled). One whose inclusion
    /// holds composes as it did.
    ///
    /// The paths `requested` names join the touched ones, each resynced as a
    /// subtree whether or not its own entry changed, unless the change is a
    /// no-op its [`unconditional`](Requested::unconditional) flag does not
    /// override.
    pub(crate) fn set_load_rules(&mut self, rules: LoadRules, requested: Requested) -> RuleVictims {
        let before = mem::replace(&mut self.load_rules, canonical(rules));
        let mut touched = diff_entries(&before, &self.load_rules);
        if touched.is_empty() && !requested.unconditional {
            return RuleVictims::default();
        }
        touched.extend(requested.paths);
        touched.sort();
        touched.dedup();
        if touched.is_empty() {
            return RuleVictims::default();
        }
        self.bump_edit_epoch();
        self.retire_query_errors();
        // A rule change can expose or hide a payload's whole subtree.
        self.invalidate_population();
        // An ancestor composes as it did unless its inclusion flipped and a
        // payload it composes reads it (C++ recomposes only the prims whose
        // payload inclusion changes). The population memo was cleared above.
        // An instance among the ancestors keys its prototype on the rules
        // below it, and joins the resynced subtrees below.
        let (dropped, ruled): (Vec<Path>, Vec<Path>) = rule_ancestors(&before, &self.load_rules, &touched)
            .into_iter()
            .filter_map(|(ancestor, flipped)| flipped.then_some(ancestor))
            .partition(|ancestor| self.reads_rule(ancestor));
        let mut subtrees = touched;
        subtrees.extend(dropped);
        // A load rule is part of the key of each instance at or above it, so
        // the instance composes under another prototype (C++
        // `UsdStage::LoadAndUnload` resyncs the most ancestral instance above
        // each path it names).
        let instances = self.instances_at_or_above(&subtrees);
        subtrees.extend(instances);
        // An instance whose prototype retired composes under another, so it
        // is a subtree resync even beneath an ancestor whose load rule alone
        // changed. A swap of temporary rules marks what it retires quiet,
        // so the work restoring the population takes it back unreported.
        let retired = self.drop_retiring(&subtrees, self.private.is_some());
        subtrees.extend(retired);
        RuleVictims { subtrees, ruled }
    }

    /// Whether `path`'s composition may read its own load rule: its cached
    /// index does
    /// ([`PrimIndex::reads_load_rule`](super::PrimIndex::reads_load_rule)),
    /// or it has none cached to tell.
    fn reads_rule(&self, path: &Path) -> bool {
        self.store()
            .entries()
            .get(path)
            .is_none_or(|entry| entry.index.reads_load_rule())
    }

    /// The ancestors whose inclusion installing `rules` would flip
    /// ([`set_load_rules`](Self::set_load_rules)). Changes nothing.
    pub(crate) fn flipped_ancestors(&self, rules: &LoadRules) -> Vec<Path> {
        let after = canonical(rules.clone());
        let touched = diff_entries(&self.load_rules, &after);
        rule_ancestors(&self.load_rules, &after, &touched)
            .into_iter()
            .filter_map(|(ancestor, flipped)| flipped.then_some(ancestor))
            .collect()
    }

    /// The load rules governing `path`, in `path`'s scope — see
    /// [`IndexCache::scoped`](Self::scoped).
    pub(super) fn scoped_load_rules<'a>(&'a self, path: &'a Path) -> (&'a LoadRules, Cow<'a, Path>) {
        self.scoped(path, &self.load_rules, Prototype::relative_load_rules)
    }
}

/// What a load-rules change dropped from the cache
/// ([`IndexCache::set_load_rules`]), apart by what it means to an observer.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(crate) struct RuleVictims {
    /// The entries the change touched, the ancestors whose flipped inclusion
    /// a payload they compose reads, the prototype roots retired with the
    /// prims it dropped, and those prototypes' instances: each a subtree
    /// whose composition changed.
    pub(crate) subtrees: Vec<Path>,
    /// The ancestors whose inclusion flipped with no payload to read it:
    /// they compose as they did, and only the rules' answer for them
    /// changed.
    pub(crate) ruled: Vec<Path>,
}

/// The paths a load or unload request names (C++ `UsdStage::LoadAndUnload`'s
/// load and unload sets), which [`IndexCache::set_load_rules`] resyncs beside
/// the entries its table diff touches. C++ resyncs each requested path, an
/// already loaded one among them, once the request is not a no-op.
#[derive(Debug, Default)]
pub(crate) struct Requested {
    /// The paths asked to load or unload, in real namespace.
    pub(crate) paths: Vec<Path>,
    /// Whether the paths resync even when the table resolves as it did: C++
    /// checks for a no-op only when the load or the unload set is empty.
    pub(crate) unconditional: bool,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcp::Diagnostics;
    use crate::pcp::PopulationMask;

    fn p(s: &str) -> Path {
        Path::new(s).expect("valid test path")
    }

    #[test]
    fn empty_table_is_all() {
        let rules = LoadRules::all();
        assert_eq!(rules.effective_rule(&p("/A/B")), Rule::All);
        assert!(rules.is_loaded(&p("/A/B")));
    }

    #[test]
    fn none_excludes_everything() {
        let rules = LoadRules::none();
        assert_eq!(rules.effective_rule(&p("/A")), Rule::None);
        assert!(!rules.is_loaded(&p("/A")));
    }

    #[test]
    fn self_only_excludes_plain_descendants() {
        let mut rules = LoadRules::all();
        rules.load_without_descendants(p("/A"));
        assert_eq!(rules.effective_rule(&p("/A")), Rule::Only);
        assert_eq!(
            rules.effective_rule(&p("/A/B")),
            Rule::None,
            "without-descendants excludes a plain descendant with no override of its own"
        );
    }

    #[test]
    fn ancestor_all_cascades() {
        let mut rules = LoadRules::all();
        rules.load_with_descendants(p("/A"));
        assert_eq!(rules.effective_rule(&p("/A/B/C")), Rule::All);
    }

    #[test]
    fn unload_excludes_descendants() {
        let mut rules = LoadRules::all();
        rules.unload(p("/A"));
        assert_eq!(rules.effective_rule(&p("/A/B")), Rule::None);
    }

    #[test]
    fn loaded_descendant_reopens_ancestor() {
        let mut rules = LoadRules::all();
        rules.unload(p("/A"));
        rules.load_with_descendants(p("/A/B"));
        assert_eq!(
            rules.effective_rule(&p("/A")),
            Rule::Only,
            "on the way to a loaded descendant"
        );
        assert_eq!(rules.effective_rule(&p("/A/B")), Rule::All);
        assert_eq!(
            rules.effective_rule(&p("/A/C")),
            Rule::None,
            "an unrelated sibling stays excluded"
        );
    }

    #[test]
    fn explicit_entry_shadows_deeper_one() {
        // /A/B/C is All, but /A/B's own explicit None entry shadows it from
        // /A's lookahead scan (which stops at the first entry it finds,
        // /A/B, without looking past it) -- /A stays fully excluded even
        // though a loaded prim exists two levels down. /A/B's own query
        // still resolves via its own (unshadowed) lookahead to C.
        let mut rules = LoadRules::all();
        rules.add_rule(p("/A"), Rule::None);
        rules.add_rule(p("/A/B"), Rule::None);
        rules.add_rule(p("/A/B/C"), Rule::All);
        assert_eq!(rules.effective_rule(&p("/A")), Rule::None);
        assert_eq!(rules.effective_rule(&p("/A/B")), Rule::Only);
        assert_eq!(rules.effective_rule(&p("/A/B/C")), Rule::All);
    }

    #[test]
    fn empty_table_queries() {
        let rules = LoadRules::all();
        assert!(rules.is_loaded_with_all_descendants(&p("/A/B")));
        assert!(
            !rules.is_loaded_with_no_descendants(&p("/A/B")),
            "load-everything loads descendants too"
        );
    }

    #[test]
    fn all_rejects_nested_rule() {
        let mut rules = LoadRules::all();
        rules.add_rule(p("/A"), Rule::All);
        rules.add_rule(p("/A/B"), Rule::None);
        assert!(!rules.is_loaded_with_all_descendants(&p("/A")));
        assert!(
            rules.is_loaded_with_all_descendants(&p("/A/C")),
            "a sibling the nested rule does not cover is still fully loaded"
        );
    }

    /// An `Only` that `effective_rule` merely infers -- `/A` is on the way to
    /// a loaded `/A/B` -- is not the literal `Only` entry this query demands.
    #[test]
    fn none_requires_self_only() {
        let mut rules = LoadRules::all();
        rules.unload(p("/A"));
        rules.load_with_descendants(p("/A/B"));
        assert_eq!(rules.effective_rule(&p("/A")), Rule::Only);
        assert!(!rules.is_loaded_with_no_descendants(&p("/A")));
    }

    #[test]
    fn none_tolerates_children() {
        let mut rules = LoadRules::all();
        rules.load_without_descendants(p("/A"));
        rules.add_rule(p("/A/B"), Rule::None);
        assert!(rules.is_loaded_with_no_descendants(&p("/A")));
        assert!(!rules.is_loaded_with_all_descendants(&p("/A")));
    }

    /// The case OpenUSD's own `testUsdStageLoadUnload.py` pins: the two
    /// queries are neither symmetric nor complementary, and both answer
    /// `false` for a path under the `Only` entry.
    #[test]
    fn descendant_queries_parity() {
        let mut rules = LoadRules::none();
        rules.add_rule(p("/any"), Rule::Only);
        assert!(rules.is_loaded_with_no_descendants(&p("/any")));
        assert!(!rules.is_loaded_with_no_descendants(&p("/any/path")));
        assert!(!rules.is_loaded_with_all_descendants(&p("/any")));
        assert!(!rules.is_loaded_with_all_descendants(&p("/any/path")));
    }

    /// `IndexCache` stores a minimized table, so neither query may change
    /// across the reduction. The rules here lose two entries to `minimize`.
    #[test]
    fn descendant_queries_survive_minimize() {
        let mut rules = LoadRules::none();
        rules.add_rule(p("/A"), Rule::Only);
        rules.add_rule(p("/A/B"), Rule::None);
        rules.add_rule(p("/C"), Rule::All);
        rules.add_rule(p("/C/D"), Rule::All);
        let before = rules.clone();
        rules.minimize();
        assert!(rules.rules().len() < before.rules().len(), "minimize dropped nothing");
        for path in [p("/"), p("/A"), p("/A/B"), p("/C"), p("/C/D"), p("/C/E")] {
            assert_eq!(
                rules.is_loaded_with_all_descendants(&path),
                before.is_loaded_with_all_descendants(&path),
                "all-descendants answer changed at {path}"
            );
            assert_eq!(
                rules.is_loaded_with_no_descendants(&path),
                before.is_loaded_with_no_descendants(&path),
                "no-descendants answer changed at {path}"
            );
        }
    }

    #[test]
    fn add_rule_overrides_ancestor_either_direction() {
        let mut rules = LoadRules::all();
        rules.load_with_descendants(p("/World"));
        rules.add_rule(p("/World/Heavy"), Rule::Only);
        assert_eq!(
            rules.effective_rule(&p("/World/Light")),
            Rule::All,
            "unaffected sibling inherits All"
        );
        assert_eq!(
            rules.effective_rule(&p("/World/Heavy")),
            Rule::Only,
            "explicit override wins over All"
        );
        assert_eq!(
            rules.effective_rule(&p("/World/Heavy/Child")),
            Rule::None,
            "Heavy's own Only excludes its plain descendants, regardless of World's All"
        );
    }

    #[test]
    fn load_with_descendants_noop_on_default() {
        let mut rules = LoadRules::all();
        rules.load_with_descendants(p("/A"));
        assert!(
            rules.is_empty(),
            "already All by default, nothing authored beneath -- no entry needed"
        );
    }

    #[test]
    fn unload_noop_when_already_excluded() {
        let mut rules = LoadRules::none();
        let before = rules.clone();
        rules.unload(p("/A"));
        assert_eq!(rules, before, "the whole stage is already excluded");
    }

    #[test]
    fn load_with_descendants_clears_conflicting_subtree() {
        let mut rules = LoadRules::all();
        rules.unload(p("/A/B"));
        rules.load_with_descendants(p("/A"));
        assert_eq!(
            rules.rules(),
            vec![(p("/A"), Rule::All)],
            "the nested override is cleared, not merged"
        );
    }

    #[test]
    fn minimize_drops_redundant_root() {
        let mut rules = LoadRules::all();
        rules.add_rule(p("/"), Rule::All);
        rules.minimize();
        assert!(rules.is_empty());
    }

    #[test]
    fn minimize_drops_redundant_nested() {
        let mut rules = LoadRules::all();
        rules.add_rule(p("/A"), Rule::None);
        rules.add_rule(p("/A/B"), Rule::None);
        rules.minimize();
        assert_eq!(
            rules.rules(),
            vec![(p("/A"), Rule::None)],
            "the nested duplicate is dropped"
        );
    }

    /// A naive "drop an entry if it textually matches its nearest kept
    /// ancestor's rule" reduction is unsound here: `/A/B`'s own `None` looks
    /// redundant against `/A`'s `None`, but removing it would expose
    /// `/A/B/C`'s `All` to `/A`'s own lookahead, changing
    /// `effective_rule(/A)` from `None` to `Only`. `minimize` must keep every
    /// entry whose removal would change any authored path's effective rule.
    #[test]
    fn minimize_keeps_shadowing_entries() {
        let mut rules = LoadRules::all();
        rules.add_rule(p("/A"), Rule::None);
        rules.add_rule(p("/A/B"), Rule::None);
        rules.add_rule(p("/A/B/C"), Rule::All);
        let before = rules.clone();
        rules.minimize();
        for path in [p("/A"), p("/A/B"), p("/A/B/C"), p("/A/B/D")] {
            assert_eq!(
                rules.effective_rule(&path),
                before.effective_rule(&path),
                "minimize must not change the effective rule at {path}"
            );
        }
    }

    /// The reduction `minimize` makes when every tentative removal
    /// re-verifies every authored path.
    fn minimize_by_full_check(rules: &LoadRules) -> LoadRules {
        let mut rules = rules.clone();
        let mut candidates: Vec<Path> = rules.rules.keys().cloned().collect();
        candidates.sort_by_key(|p| Reverse(p.prim_element_count()));
        let expected: Vec<(Path, Rule)> = candidates
            .iter()
            .map(|p| (p.clone(), rules.effective_rule(p)))
            .collect();
        for candidate in candidates {
            let rule = rules.rules.remove(&candidate).expect("authored");
            if !expected.iter().all(|(p, r)| rules.effective_rule(p) == *r) {
                rules.rules.insert(candidate, rule);
            }
        }
        rules
    }

    /// Every table over a small namespace, drawn from a fixed-seed
    /// generator, reduces as a full re-verification reduces it.
    #[test]
    fn minimize_matches_full_check() {
        let paths = ["/", "/A", "/A/B", "/A/B/C", "/A/B/D", "/A/E", "/A/E/F", "/G", "/G/H"].map(p);
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for _ in 0..5000 {
            let mut rules = LoadRules::all();
            for path in &paths {
                match next() % 5 {
                    0 => rules.add_rule(path.clone(), Rule::All),
                    1 => rules.add_rule(path.clone(), Rule::Only),
                    2 => rules.add_rule(path.clone(), Rule::None),
                    _ => {}
                }
            }
            let mut minimized = rules.clone();
            minimized.minimize();
            assert_eq!(
                minimized,
                minimize_by_full_check(&rules),
                "reducing {:?}",
                rules.rules()
            );
        }
    }

    #[test]
    fn make_relative_to_preserves_effective_rules() {
        let mut rules = LoadRules::all();
        rules.unload(p("/World"));
        rules.load_with_descendants(p("/World/Inst/Heavy"));
        let relative = rules.make_relative_to(&p("/World/Inst"));
        assert_eq!(
            relative.effective_rule(&p("/")),
            Rule::Only,
            "the instance root is on the way to Heavy"
        );
        assert_eq!(relative.effective_rule(&p("/Heavy")), Rule::All);
        assert_eq!(relative.effective_rule(&p("/Sibling")), Rule::None);
    }

    #[test]
    fn set_load_rules_reports_bounded_victims() {
        let mut cache = IndexCache::new(
            VariantFallbackMap::new(),
            LoadRules::all(),
            PopulationMask::all(),
            Diagnostics::default(),
        );
        let mut rules = cache.load_rules().clone();
        rules.unload(p("/A"));
        let victims = RuleVictims {
            subtrees: vec![p("/A")],
            ruled: Vec::new(),
        };
        assert_eq!(cache.set_load_rules(rules, Requested::default()), victims);
    }

    #[test]
    fn set_load_rules_noop_reports_nothing() {
        let mut cache = IndexCache::new(
            VariantFallbackMap::new(),
            LoadRules::all(),
            PopulationMask::all(),
            Diagnostics::default(),
        );
        let rules = cache.load_rules().clone();
        assert_eq!(
            cache.set_load_rules(rules, Requested::default()),
            RuleVictims::default()
        );
    }

    /// A caller-supplied table that is textually different but semantically
    /// identical to the current one -- an explicit `(abs_root, Rule::All)`
    /// entry standing in for the equivalent empty default -- must not read as
    /// a change: `set_load_rules` minimizes the incoming table before
    /// diffing, so this reports no victims.
    #[test]
    fn set_load_rules_noop_on_equivalent_table() {
        let mut cache = IndexCache::new(
            VariantFallbackMap::new(),
            LoadRules::all(),
            PopulationMask::all(),
            Diagnostics::default(),
        );
        let mut explicit_all = LoadRules::all();
        explicit_all.add_rule(p("/"), Rule::All);
        assert_eq!(
            cache.set_load_rules(explicit_all, Requested::default()),
            RuleVictims::default()
        );
        assert!(cache.load_rules().is_empty(), "the stored table stays canonical");
    }

    #[test]
    fn set_load_rules_stops_ancestor_walk_at_all() {
        let mut cache = IndexCache::new(
            VariantFallbackMap::new(),
            LoadRules::all(),
            PopulationMask::all(),
            Diagnostics::default(),
        );
        let mut rules = cache.load_rules().clone();
        rules.load_with_descendants(p("/World"));
        cache.set_load_rules(rules.clone(), Requested::default());
        rules.unload(p("/World/Deep/Nested"));
        let victims = cache.set_load_rules(rules, Requested::default());
        assert_eq!(
            victims.subtrees,
            vec![p("/World/Deep/Nested")],
            "an ancestor already at All is unaffected by a change below it"
        );
        assert!(victims.ruled.is_empty());
    }

    /// A self-authored `Only` ancestor (reached via `effective_rule`'s step 3,
    /// which never consults descendants) is just as invariant to a change
    /// below it as an `All` ancestor is, so the walk must stop there too: it
    /// must not appear as a victim (or, via `invalidate_prototypes`, evict
    /// an unrelated prototype sharing its subtree) for an edit elsewhere.
    #[test]
    fn set_load_rules_stops_ancestor_walk_at_self_only() {
        let mut cache = IndexCache::new(
            VariantFallbackMap::new(),
            LoadRules::all(),
            PopulationMask::all(),
            Diagnostics::default(),
        );
        let mut rules = cache.load_rules().clone();
        rules.load_without_descendants(p("/World"));
        cache.set_load_rules(rules.clone(), Requested::default());
        rules.load_with_descendants(p("/World/A/Deep"));
        let victims = cache.set_load_rules(rules, Requested::default());
        assert_eq!(
            victims.subtrees,
            vec![p("/World/A/Deep"), p("/World/A")],
            "/World's own self-authored Only is unaffected by a change under an unrelated child, and /World/A, \
             with no index cached to tell whether a payload reads it, comes to be loaded"
        );
        assert!(victims.ruled.is_empty());
    }

    /// Loading a second child under an ancestor already loaded through the
    /// first derives the ancestor's rule again without flipping its
    /// inclusion.
    #[test]
    fn set_load_rules_ancestor_kept_loaded() {
        let mut cache = IndexCache::new(
            VariantFallbackMap::new(),
            LoadRules::none(),
            PopulationMask::all(),
            Diagnostics::default(),
        );
        let mut rules = cache.load_rules().clone();
        rules.load_with_descendants(p("/World/A"));
        let first = cache.set_load_rules(rules.clone(), Requested::default());
        assert_eq!(
            first.subtrees,
            vec![p("/World/A"), p("/World")],
            "loading a child loads its parent"
        );

        rules.load_with_descendants(p("/World/B"));
        let second = cache.set_load_rules(rules, Requested::default());
        assert_eq!(second.subtrees, vec![p("/World/B")]);
        assert!(second.ruled.is_empty(), "already loaded");
    }
}
