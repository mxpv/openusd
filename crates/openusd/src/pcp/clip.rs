//! Value clips (spec 12.3.4): the explicit clip-set metadata model, the
//! stage-to-clip time mapping, and the value resolution that reads them during
//! attribute composition (the [`ClipCache`] entity, C++ `Usd_Clips`).
//!
//! A clip set is a named group of value clips that partition an attribute's
//! time samples across external clip layers. The set is described by a
//! dictionary-valued `clips` metadata field; the `clipSets` field orders the
//! sets by strength. Only the explicit form is modelled here — template clips
//! (spec 12.3.4.1.3) are resolved to explicit metadata elsewhere and are not
//! parsed by [`ClipSet::parse`].
//!
//! Which attributes a set sources is decided by its manifest (spec
//! 12.3.4.1.1.2). A set that authors no `manifestAssetPath` gets one
//! synthesized from its clips by [`clip_manifest`], so
//! resolution has a single rule for every set.
//!
//! A `` `${VAR}` `` in `assetPaths`, `templateAssetPath` or `manifestAssetPath`
//! is evaluated before a set is parsed, so those fields arrive carrying an
//! evaluated path ([`sdf::AssetPath::asset_path`]). C++ does not do this —
//! `clipSetDefinition.cpp` reads the three raw, and
//! `UsdStage::_MakeResolvedAssetPaths` never descends into a `VtDictionary` —
//! but the Sdf variable-expression documentation promises support in
//! asset-valued metadata, which these are. `PrimIndex::resolve_clip_sets` runs
//! the evaluation and carries the same note.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::mem;
use std::rc::Rc;
use std::sync::Arc;

use crate::gf;
use crate::sdf::schema::FieldKey;
use crate::sdf::{self, AssetPath, LayerOffset, Path};
use crate::tf;
use crate::vt::Value;

use super::asset_resolve::{self, AssetMode, AssetSite};
use super::clip_manifest::{self, ClipSetKey};
use super::diagnostics::Diagnostics;
use super::layer_graph::{GraphState, LayerView, LoadFailure};
use super::prim_graph::Node;
use super::prim_resolve::Supplied;
use super::value_resolve::{self, Interp, ValueState};
use super::{ClipLoad, CompositionDiagnostic, LayerId, LayerStackId, QueryError};

/// Dictionary keys inside a single clip set's metadata (spec 12.3.4.1).
pub(crate) mod keys {
    /// Ordered asset paths to the clips holding time-varying data (explicit).
    pub const ASSET_PATHS: &str = "assetPaths";
    /// Asset path of the layer indexing the attributes carried by the clips.
    pub const MANIFEST_ASSET_PATH: &str = "manifestAssetPath";
    /// Prim path substituted for the stage prim's path when querying clips.
    pub const PRIM_PATH: &str = "primPath";
    /// `(stageTime, assetIndex)` pairs selecting the active clip over time.
    pub const ACTIVE: &str = "active";
    /// `(stageTime, clipTime)` pairs forming the stage-to-clip timing curve.
    pub const TIMES: &str = "times";
    /// `bool` — interpolate across surrounding clips for an attribute whose
    /// active clip has a gap, instead of falling to the manifest default
    /// (spec 12.3.4.6-7).
    pub const INTERPOLATE_MISSING: &str = "interpolateMissingClipValues";

    // ── Template clip keys (spec 12.3.4.1.3) ──────────────────────────────
    /// `#`-pattern asset path expanded into explicit `assetPaths`.
    pub const TEMPLATE_ASSET_PATH: &str = "templateAssetPath";
    /// Inclusive start of the time range searched for template clips.
    pub const TEMPLATE_START_TIME: &str = "templateStartTime";
    /// Inclusive end of the time range searched for template clips.
    pub const TEMPLATE_END_TIME: &str = "templateEndTime";
    /// Step between successive template clip times.
    pub const TEMPLATE_STRIDE: &str = "templateStride";
    /// Offset applied to each clip's active stage time.
    pub const TEMPLATE_ACTIVE_OFFSET: &str = "templateActiveOffset";
}

/// The fields whose presence makes a prim author value-clip metadata.
///
/// Read both by the cached answer
/// ([`PrimIndex::authors_clips`](super::PrimIndex::authors_clips)) and by the
/// change classifier that invalidates it, so the two cannot name different
/// fields.
pub(crate) const CLIP_FIELDS: [FieldKey; 2] = [FieldKey::Clips, FieldKey::ClipSets];

/// Whether `field` is one of [`CLIP_FIELDS`].
///
/// Authoring or removing one forces a prim-index rebuild, where changing its
/// value in place does not: the cached answer records only that the metadata
/// exists, and what it holds is composed live on each clip query. C++
/// `Pcp_EntryRequiresPrimIndexChange` draws the same line for `clips` by
/// testing whether either side of the edit is empty; `clipSets` joins it here
/// because the cached answer reads both, so that field appearing on a prim with
/// no `clips` still flips it.
pub(crate) fn is_clip_field(field: &str) -> bool {
    CLIP_FIELDS.iter().any(|key| key.as_str() == field)
}

/// A single explicit clip set: a named group of value clips with sequencing
/// and timing metadata (spec 12.3.4.1).
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct ClipSet {
    /// Clip set name — the key in the `clips` dictionary.
    pub name: String,
    /// Prim path substituted for the stage prim's path when querying clip
    /// layers (spec 12.3.4.1.1.1).
    pub prim_path: Path,
    /// Asset path of the manifest layer (spec 12.3.4.1.1.2), if authored.
    pub manifest_asset: Option<String>,
    /// Ordered clip asset paths holding time-varying data (an `asset[]`,
    /// C++ `VtArray<SdfAssetPath>`).
    pub asset_paths: Vec<AssetPath>,
    /// `(stageTime, assetIndex)` pairs, sorted by stage time. Each entry marks
    /// the clip active from its stage time up to the next entry (spec
    /// 12.3.4.3).
    pub active: Vec<(f64, usize)>,
    /// `(stageTime, clipTime)` knots (`gf::Vec2d`), sorted by stage time,
    /// forming the timing curve (spec 12.3.4.4). Duplicate stage times encode
    /// jump discontinuities (spec 12.3.4.8).
    pub times: Vec<gf::Vec2d>,
    /// When `true`, a gap in the active clip is filled by interpolating across
    /// the nearest surrounding clips rather than by the manifest default
    /// (spec 12.3.4.6-7).
    pub interpolate_missing: bool,
}

/// What a clip set authors for one attribute: each of its clips' own sample
/// times and what each supplies, with what fills a gap where a clip authors
/// none.
struct ClipSamples {
    /// The attribute's path inside the clip layers.
    clip_path: Path,
    /// The manifest layer that declares the attribute.
    manifest: String,
    /// By clip asset index. A clip the schedule never activates is not read,
    /// and its entry stays empty.
    per_clip: Vec<Vec<(f64, Supplied)>>,
    /// What the set supplies where a clip authors no sample for the attribute,
    /// which the manifest's default fills.
    gap: Supplied,
}

/// A parsed clip set plus the site that introduced it.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct ResolvedClipSet {
    pub set: ClipSet,
    pub source: ClipAnchor,
    pub manifest_layer: Option<LayerId>,
    /// Offset of the node that authored `active`, already applied to the set's
    /// schedule. A manifest is read straight off its layer, so this maps its
    /// authored times into the same stage frame the schedule now uses.
    pub active_offset: LayerOffset,
}

impl ResolvedClipSet {
    /// This set's identity as composed on `anchor`.
    pub(super) fn key(&self, anchor: &Path) -> ClipSetKey {
        ClipSetKey {
            prim: anchor.clone(),
            clip_set: self.set.name.clone(),
        }
    }

    /// The layer the set's authored manifest path is anchored at.
    fn manifest_anchor(&self) -> LayerId {
        self.manifest_layer.unwrap_or(self.source.layer)
    }

    /// Whether `other` resolves to the same clips this set does, so anything
    /// derived from it stays good.
    ///
    /// Authored identity is not enough on its own: `AssetPath` equality
    /// compares the authored path alone, so two sets whose expressions evaluate
    /// to different clips compare equal. The paths the clips are actually
    /// opened through settle it. Deliberately cheap — no asset path is resolved
    /// to an identifier — because value resolution asks this on every clipped
    /// attribute read.
    pub(super) fn same_resolution(&self, other: &Self) -> bool {
        self == other && self.set.resolution_paths().eq(other.set.resolution_paths())
    }
}

/// The site a clip set was introduced at: the strongest opinion on its clip
/// asset paths, which is what C++ anchors a set to (`Usd_ClipSetDefinition`'s
/// `sourceLayerStack` / `sourcePrimPath` /
/// `indexOfLayerWhereAssetPathsFound`). A set whose remaining fields come from
/// weaker layers is still introduced here.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct ClipAnchor {
    /// The layer that authored the asset paths (C++ `sourceLayer`): both the
    /// anchor a relative clip path resolves against and the layer value
    /// resolution consults the set at.
    pub layer: LayerId,
    /// The prim path, in [`stack`](Self::stack)'s namespace, the set was
    /// authored on.
    pub prim_path: Path,
    /// Layer stack of the node that introduced the set, whose composed
    /// `expressionVariables` every value the set sources evaluates against —
    /// the clips' and the manifest's alike, since one set has one introducing
    /// node. Neither layer belongs to a stack of its own.
    pub stack: LayerStackId,
}

impl ClipAnchor {
    /// Whether a set introduced here is consulted at the `(node, layer)` site
    /// value resolution has reached: C++ `_ClipsApplyToNode` — the node's own
    /// stack and a prim path at or under the anchor's — together with the
    /// `sourceLayer` test its caller applies per layer.
    pub(super) fn applies_at(&self, node: Node<'_>, layer: LayerId) -> bool {
        self.layer == layer && node.layer_stack_id() == self.stack && node.path().has_prefix(&self.prim_path)
    }
}

impl ClipSet {
    /// The path each clip is opened through: the evaluated form where a
    /// `` `${VAR}` `` was substituted, else the authored one. Distinct from the
    /// set's `PartialEq`, which is authored identity.
    pub(super) fn resolution_paths(&self) -> impl Iterator<Item = &str> {
        self.asset_paths.iter().map(AssetPath::asset_path)
    }

    /// Parses every explicit clip set from a composed `clips` dictionary value.
    ///
    /// `clip_sets_order` is the resolved `clipSets` field, when authored: it
    /// orders the returned sets strongest-first. Without it, sets are returned
    /// sorted by name for determinism. A set that describes no usable clips is
    /// skipped.
    pub(crate) fn parse(clips: &Value, clip_sets_order: Option<&[String]>) -> Vec<ClipSet> {
        let Value::Dictionary(sets) = clips else {
            return Vec::new();
        };

        effective_set_names(sets, clip_sets_order)
            .into_iter()
            .filter_map(|name| match sets.get(name) {
                Some(Value::Dictionary(set)) => Self::parse_set(name, set),
                _ => None,
            })
            .collect()
    }

    /// Parses a single clip set from its metadata dictionary. Returns `None`
    /// when the set declares neither explicit `assetPaths` nor a usable
    /// `templateAssetPath`, or its `primPath` is missing or is not the absolute
    /// path of a prim (C++ `Usd_ClipSet::New`).
    ///
    /// Template sets (spec 12.3.4.1.3) authoring `templateAssetPath` +
    /// `templateStartTime` / `templateEndTime` / `templateStride` (and
    /// optionally `templateActiveOffset`) are expanded here into the explicit
    /// `assetPaths` / `active` / `times` form before resolution, so the rest
    /// of the pipeline only ever sees explicit clip sets. Explicit
    /// `assetPaths`, when authored, take precedence over the template form.
    fn parse_set(name: &str, set: &HashMap<String, Value>) -> Option<ClipSet> {
        let prim_path = match set.get(keys::PRIM_PATH)? {
            Value::String(path) => Path::new(path).ok().filter(|path| path.is_abs() && path.is_prim())?,
            _ => return None,
        };
        let manifest_asset = asset_input(set, keys::MANIFEST_ASSET_PATH).map(str::to_owned);

        // Explicit form wins; otherwise expand a template set — see
        // [`explicit_asset_paths`]. `active` / `times` are a strict
        // `double2[]`, so each extracts through `get` (exact `TryFrom`) rather
        // than `cast`.
        let (asset_paths, active, times) = match explicit_asset_paths(set) {
            Some(asset_paths) => {
                // A malformed activation makes the whole schedule
                // untrustworthy, so the set is rejected rather than partly
                // resolved (C++ `Usd_ClipSetDefinition` validation).
                let mut active: Vec<(f64, usize)> = get::<Vec<gf::Vec2d>>(set, keys::ACTIVE)
                    .unwrap_or_default()
                    .into_iter()
                    .map(|p| Some((p.x.is_finite().then_some(p.x)?, clip_index(p.y)?)))
                    .collect::<Option<_>>()?;
                active.sort_by(|a, b| a.0.total_cmp(&b.0));

                let mut times = get::<Vec<gf::Vec2d>>(set, keys::TIMES).unwrap_or_default();
                // A non-finite knot has no place on the timing curve, and would
                // also defeat every later equality test on the set.
                if times.iter().any(|k| !k.x.is_finite() || !k.y.is_finite()) {
                    return None;
                }
                times.sort_by(|a, b| a.x.total_cmp(&b.x));
                (asset_paths, active, times)
            }
            None => expand_template(set)?,
        };

        let interpolate_missing = get::<bool>(set, keys::INTERPOLATE_MISSING).unwrap_or(false);

        // An activation naming an index no `assetPaths` entry has cannot select
        // a clip. Dropping just that entry would silently widen the preceding
        // clip's window over a span the author scheduled something else for, so
        // the set is rejected whole, as C++ does.
        if active.iter().any(|&(_, index)| index >= asset_paths.len()) {
            return None;
        }
        // Two clips active from one start time leave the schedule without an
        // answer there, and more than two `times` entries at one stage time
        // are more than a jump discontinuity. C++ `_ValidateClipFields` rejects
        // the set for either; both lists are sorted, so equal times are
        // adjacent.
        if active.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
        if times
            .windows(3)
            .any(|knots| knots[0].x == knots[1].x && knots[1].x == knots[2].x)
        {
            return None;
        }

        Some(ClipSet {
            name: name.to_string(),
            prim_path,
            manifest_asset,
            asset_paths,
            active,
            times,
            interpolate_missing,
        })
    }

    /// Returns the `active` entry — its activation stage time and index into
    /// [`Self::asset_paths`] — selecting the clip active at `stage_time` (spec
    /// 12.3.4.3). The first entry is active for all earlier times and the last
    /// entry for all later times. Returns `None` when no `active` entries are
    /// authored.
    pub(crate) fn active_entry(&self, stage_time: f64) -> Option<(f64, usize)> {
        self.active_position(stage_time).map(|position| self.active[position])
    }

    /// The clip active at `stage_time`: the stage time it became active at
    /// and its asset. `None` when no `active` entries are authored, or for an
    /// entry naming an asset the set does not have.
    pub(crate) fn active_asset(&self, stage_time: f64) -> Option<(f64, &AssetPath)> {
        let (activation, index) = self.active_entry(stage_time)?;
        Some((activation, self.asset_paths.get(index)?))
    }

    /// The position in [`Self::active`] of the entry [`Self::active_entry`]
    /// selects at `stage_time`, or `None` when no `active` entries are
    /// authored.
    fn active_position(&self, stage_time: f64) -> Option<usize> {
        (!self.active.is_empty()).then(|| {
            self.active
                .partition_point(|&(start, _)| start <= stage_time)
                .saturating_sub(1)
        })
    }

    /// Maps `stage_time` to clip time through the `times` timing curve
    /// (spec 12.3.4.4). With no `times` authored, the stage time is returned
    /// unchanged.
    pub(crate) fn map_stage_to_clip(&self, stage_time: f64) -> f64 {
        map_stage_to_clip(&self.times, stage_time)
    }

    /// Retimes the schedule through `offset`, shifting the stage component of
    /// every `active` and `times` entry while leaving the clip-time targets and
    /// asset paths untouched. A template-derived schedule is produced in clip
    /// time and brought into stage time here; explicit `active`/`times` are
    /// retimed as they compose.
    pub(crate) fn retime_stage_times(&mut self, offset: LayerOffset) {
        if offset.is_identity() {
            return;
        }
        for (stage, _) in &mut self.active {
            *stage = offset.apply(*stage);
        }
        for knot in &mut self.times {
            knot.x = offset.apply(knot.x);
        }
        // A positive scale preserves the existing stage ordering; only a
        // negative scale (time reversal) needs a re-sort.
        if offset.scale < 0.0 {
            self.active.sort_by(|a, b| a.0.total_cmp(&b.0));
            self.times.sort_by(|a, b| a.x.total_cmp(&b.x));
        }
    }

    /// The stage times at which a clipped attribute's value changes under this
    /// set (the clip half of `UsdAttribute::GetTimeSamples`). `per_clip[i]` is
    /// the in-clip sample times the clip at `asset_paths[i]` authors for the
    /// attribute; an active entry referencing an index past `per_clip` is
    /// treated as authoring none.
    ///
    /// For each clip active over a stage interval, the result gathers the
    /// timing-curve knots in the interval and the clip's in-clip sample times
    /// mapped to stage time through [`Self::stage_times_for_clip_time`] and
    /// clamped to the interval, plus the stage time the clip activates at. The
    /// first active entry is active from negative infinity (spec 12.3.4.3,
    /// matching [`Self::active_entry`]), so its interval has no lower bound;
    /// each later entry's stage time bounds its interval. Returns the union
    /// sorted ascending; empty when no clip is active.
    ///
    /// Every clip contributes the stage time it activates at, whether or not it
    /// authors a sample there, mirroring C++
    /// `Usd_Clip::ListTimeSamplesForPath`. The activation time isolates a clip
    /// from its neighbours, so a sample-time query is answered from the active
    /// clip alone. Whether the set sources the attribute at all is decided by
    /// the caller's participation check before this routine runs.
    pub(crate) fn stage_samples(&self, per_clip: &[Vec<(f64, Supplied)>], gap: &Supplied) -> Vec<(f64, Supplied)> {
        self.stage_sample_times(
            &per_clip
                .iter()
                .map(|clip| clip.iter().map(|(time, _)| *time).collect::<Vec<_>>())
                .collect::<Vec<_>>(),
        )
        .into_iter()
        .map(|time| {
            let supplied = self.supplied_at(per_clip, gap, time);
            (time, supplied)
        })
        .collect()
    }

    /// What the set supplies at `time`: the value the active clip holds at the
    /// clip time this maps to, or `gap` where that clip authors none — which is
    /// what the manifest's default fills (spec 12.3.4.6).
    ///
    /// A clip sample holds backwards from where it begins, as a layer's does.
    fn supplied_at(&self, per_clip: &[Vec<(f64, Supplied)>], gap: &Supplied, time: f64) -> Supplied {
        let Some((_, clip_index)) = self.active_entry(time) else {
            return gap.clone();
        };
        let samples = per_clip.get(clip_index).map_or(&[][..], Vec::as_slice);
        if samples.is_empty() {
            return gap.clone();
        }
        let clip_time = self.map_stage_to_clip(time);
        let index = samples.partition_point(|(at, _)| *at <= clip_time);
        samples[index.saturating_sub(1)].1.clone()
    }

    /// The stage times the set contributes, which [`Self::stage_samples`] pairs
    /// with what is supplied at each.
    fn stage_sample_times(&self, per_clip: &[Vec<f64>]) -> Vec<f64> {
        let mut out: Vec<f64> = Vec::new();
        for (k, &(_, clip_index)) in self.active.iter().enumerate() {
            let samples = per_clip.get(clip_index).map_or(&[][..], Vec::as_slice);
            out.extend(self.window_sample_times(k, samples.iter().copied()));
        }
        out.sort_by(f64::total_cmp);
        out.dedup();
        out
    }

    /// Collects stage sample times within one scheduled activation window.
    /// The next activation bounds the window and belongs to the next clip.
    fn window_sample_times(&self, position: usize, samples: impl Iterator<Item = f64>) -> Vec<f64> {
        let start = self.active[position].0;
        // An entry is active from its start up to the next entry's; the
        // first is active from negative infinity, the last onwards.
        let active = gf::Interval::new(
            if position > 0 { start } else { f64::NEG_INFINITY },
            self.active.get(position + 1).map_or(f64::INFINITY, |next| next.0),
            true,
            false,
        );
        let mut out = vec![start];
        out.extend(self.knot_times().filter(|&x| active.contains(x)));
        for clip_time in samples {
            out.extend(
                self.stage_times_for_clip_time(clip_time)
                    .into_iter()
                    .filter(|&t| active.contains(t)),
            );
        }
        // Drop non-finite times before dedup: a clip may author a NaN time-
        // sample key, and `dedup` (PartialEq) would not collapse repeated NaNs.
        out.retain(|t| t.is_finite());
        out
    }

    /// Whether this set's active-clip schedule alone can make the value vary
    /// over time, the clip-schedule half of
    /// [`UsdAttribute::ValueMightBeTimeVarying`]. True when more than one clip
    /// window is active, since switching the active clip can change the value.
    /// A conservative over-approximation: it does not check whether the windows
    /// resolve to distinct values (matching the "might" in the C++ name), and
    /// time variation within a single window is reported through the
    /// sample-time count instead.
    ///
    /// [`UsdAttribute::ValueMightBeTimeVarying`]: crate::usd::Attribute::might_be_time_varying
    pub(crate) fn may_be_time_varying(&self) -> bool {
        self.active.len() > 1
    }

    /// The stage time of each `times` knot, as a sample time. The earlier knot
    /// of a jump discontinuity lists the time [`JUMP_STEP`] before the jump,
    /// the last time the earlier clip time holds, since the jump itself lists
    /// the later knot (C++ `Usd_ClipSet` moves the knot there).
    fn knot_times(&self) -> impl Iterator<Item = f64> + '_ {
        self.times
            .iter()
            .enumerate()
            .map(|(i, knot)| match self.times.get(i + 1) {
                Some(next) if next.x == knot.x => knot.x - JUMP_STEP,
                _ => knot.x,
            })
    }

    /// The stage times mapping to clip time `clip_time` — the inverse of
    /// [`Self::map_stage_to_clip`] over the timing curve. With no `times`
    /// authored the mapping is identity (the clip time is its own stage time).
    /// Each linear segment that crosses `clip_time` contributes one stage time;
    /// a constant segment (no clip-time change) contributes none, since the
    /// value is held there and only the activation boundary marks a change.
    /// Neither does a jump discontinuity, which spans no stage time (C++
    /// `Usd_Clip::_ListTimeSamplesForPathFromClipLayer` skips it).
    fn stage_times_for_clip_time(&self, clip_time: f64) -> Vec<f64> {
        if self.times.is_empty() {
            return vec![clip_time];
        }
        self.times
            .windows(2)
            .filter_map(|seg| {
                let (sa, ca) = (seg[0].x, seg[0].y);
                let (sb, cb) = (seg[1].x, seg[1].y);
                let (lo, hi) = if ca <= cb { (ca, cb) } else { (cb, ca) };
                if sa == sb || ca == cb || clip_time < lo || clip_time > hi {
                    return None;
                }
                Some(sa + (clip_time - ca) / (cb - ca) * (sb - sa))
            })
            .collect()
    }
}

/// How far before a jump discontinuity the earlier knot's sample time lists:
/// C++ `UsdTimeCode::SafeStep()` with its default arguments, the distance
/// `Usd_ClipSet` moves that knot back by.
const JUMP_STEP: f64 = f64::EPSILON * 1e6 * 10.0 * 2.0;

/// The `assetPaths` index an `active` entry's second component names, or `None`
/// when it is not a whole non-negative number. `active` is a `double2[]`, so
/// the index arrives as a double: a negative, fractional or NaN value is a
/// malformed schedule, and a bare `as usize` would saturate it onto a real
/// clip.
fn clip_index(value: f64) -> Option<usize> {
    (value.is_finite() && value >= 0.0 && value.fract() == 0.0).then_some(value as usize)
}

/// Maps `stage_time` to clip time through a sorted `(stageTime, clipTime)`
/// timing curve made of linear segments (spec 12.3.4.4). Duplicate stage times
/// encode a jump discontinuity (spec 12.3.4.8): the earlier entry's clip time
/// applies up to that stage time, the later entry's at and after it. Out-of-
/// range stage times clamp to the first or last clip time.
fn map_stage_to_clip(times: &[gf::Vec2d], stage_time: f64) -> f64 {
    let (Some(first), Some(last)) = (times.first(), times.last()) else {
        return stage_time;
    };
    if stage_time < first.x {
        return first.y;
    }
    if stage_time >= last.x {
        return last.y;
    }

    // Index of the last entry whose stage time does not exceed `stage_time`.
    // For a duplicated stage time this lands on the right-hand entry, so a
    // query exactly at the jump uses the "at and after" clip time.
    let lo = times.iter().rposition(|knot| knot.x <= stage_time).unwrap_or(0);
    let (lo_knot, hi_knot) = (times[lo], times[lo + 1]);
    let (stage0, clip0) = (lo_knot.x, lo_knot.y);
    let (stage1, clip1) = (hi_knot.x, hi_knot.y);

    if stage0 == stage1 {
        return clip1;
    }
    if stage_time == stage0 {
        return clip0;
    }
    let ratio = (stage_time - stage0) / (stage1 - stage0);
    clip0 + (clip1 - clip0) * ratio
}

/// Derived `(assetPaths, active, times)` from a template clip set.
type TemplateExpansion = (Vec<AssetPath>, Vec<(f64, usize)>, Vec<gf::Vec2d>);

/// Expand a template clip set (spec 12.3.4.1.3) into explicit
/// `(assetPaths, active, times)`.
///
/// Iterates clip times from `templateStartTime` to `templateEndTime`
/// (inclusive) by `templateStride`, substituting each time into the
/// `#`-pattern `templateAssetPath`. Each generated clip `i` contributes
/// `assetPaths[i]`, an `active` entry `(stageTime, i)`, and a `times`
/// entry `(clipTime, clipTime)`. `templateActiveOffset`, when authored,
/// shifts each clip's active stage time to `clipTime + offset` and adds
/// boundary knots to `times` at `start - |offset|` and `end + |offset|`.
///
/// Returns `None` when the required template fields are missing or
/// invalid (non-positive stride, `end < start`, `|activeOffset| > stride`,
/// or an unparseable pattern).
///
/// Times are scaled by a fixed promotion factor during iteration so a
/// fractional `stride` accumulates without binary-float drift, matching
/// C++ `Usd_ClipSetDefinition` template derivation.
fn expand_template(set: &HashMap<String, Value>) -> Option<TemplateExpansion> {
    let template = asset_input(set, keys::TEMPLATE_ASSET_PATH).map(str::to_owned)?;
    // Template timing is `double`, read strictly like C++ `IsHolding<double>`.
    let start = get::<f64>(set, keys::TEMPLATE_START_TIME)?;
    let end = get::<f64>(set, keys::TEMPLATE_END_TIME)?;
    let stride = get::<f64>(set, keys::TEMPLATE_STRIDE)?;
    let active_offset = get::<f64>(set, keys::TEMPLATE_ACTIVE_OFFSET);

    if stride.is_nan() || stride <= 0.0 || end < start {
        return None;
    }
    // Spec 12.3.4.1.3: the active offset magnitude may not exceed the stride.
    if active_offset.is_some_and(|off| off.abs() > stride) {
        return None;
    }

    let pattern = HashPattern::parse(&template)?;

    // Promote to integers so a fractional stride doesn't accumulate float
    // drift across the loop (C++ uses the same trick).
    const PROMOTION: f64 = 10000.0;
    let end_p = end * PROMOTION;
    let stride_p = stride * PROMOTION;

    let mut asset_paths = Vec::new();
    let mut active = Vec::new();
    let mut times = Vec::new();

    // An active offset lets a query reach `|offset|` before the first clip and
    // after the last. Author timing knots at those expanded boundaries so the
    // lead/trail range maps linearly to clip time instead of clamping to the
    // first or last clip time (spec 12.3.4.1.3, matching C++ derivation).
    if let Some(off) = active_offset {
        let front = start - off.abs();
        times.push(gf::vec2d(front, front));
    }

    let mut t = start * PROMOTION;
    let mut index = 0usize;
    // `+ 0.5` keeps the inclusive endpoint despite residual rounding.
    while t <= end_p + 0.5 {
        let clip_time = t / PROMOTION;
        asset_paths.push(pattern.format(clip_time).into());
        times.push(gf::vec2d(clip_time, clip_time));
        let stage_time = match active_offset {
            Some(off) => (t + off * PROMOTION) / PROMOTION,
            None => clip_time,
        };
        active.push((stage_time, index));
        index += 1;
        t += stride_p;
    }

    if let Some(off) = active_offset {
        let back = end + off.abs();
        times.push(gf::vec2d(back, back));
    }

    if asset_paths.is_empty() {
        return None;
    }
    active.sort_by(|a, b| a.0.total_cmp(&b.0));
    times.sort_by(|a, b| a.x.total_cmp(&b.x));
    Some((asset_paths, active, times))
}

/// A parsed `templateAssetPath` pattern: a prefix, one or two adjacent
/// `#`-groups (integer, optionally followed by a subinteger group), and
/// a suffix. Per spec the groups must be adjacent and number one or two.
struct HashPattern {
    prefix: String,
    int_width: usize,
    /// Width of the subinteger group, when the pattern has two groups.
    frac_width: Option<usize>,
    suffix: String,
}

impl HashPattern {
    /// Parse `path/basename.###.usd` or `path/basename.##.##.usd`.
    /// Returns `None` when there is no `#`-group, more than two groups,
    /// or stray `#` outside the (adjacent) groups.
    fn parse(template: &str) -> Option<HashPattern> {
        let first = template.find('#')?;
        let prefix = template[..first].to_string();
        let rest = &template[first..];

        // First (integer) group.
        let int_width = rest.chars().take_while(|&c| c == '#').count();
        let after_int = &rest[int_width..];

        // Optional `.<##...>` subinteger group immediately following.
        let (frac_width, suffix) = if let Some(dot_rest) = after_int.strip_prefix('.') {
            if dot_rest.starts_with('#') {
                let frac_width = dot_rest.chars().take_while(|&c| c == '#').count();
                (Some(frac_width), dot_rest[frac_width..].to_string())
            } else {
                (None, after_int.to_string())
            }
        } else {
            (None, after_int.to_string())
        };

        // Spec: hash groups must be adjacent and number one or two — any
        // further `#` in the suffix means a malformed (3+ group) pattern.
        if suffix.contains('#') {
            return None;
        }

        Some(HashPattern {
            prefix,
            int_width,
            frac_width,
            suffix,
        })
    }

    /// Substitute `time` into the pattern. Integer group zero-pads to the
    /// hash count (widening when the value needs more digits); the
    /// subinteger group is fixed-width fractional precision.
    fn format(&self, time: f64) -> String {
        let body = match self.frac_width {
            // Two groups: `<int>.<frac>` at the given widths (spec example
            // `foo.#.###.usd` @ 1.15 -> `foo.1.150.usd`).
            Some(frac_width) => {
                let rendered = format!("{:.*}", frac_width, time);
                let (int_part, frac_part) = rendered.split_once('.').unwrap_or((rendered.as_str(), ""));
                let neg = int_part.starts_with('-');
                let digits = int_part.trim_start_matches('-');
                let padded = format!("{:0>width$}", digits, width = self.int_width);
                let sign = if neg { "-" } else { "" };
                format!("{sign}{padded}.{frac_part}")
            }
            // One group: zero-padded integer, truncating the clip time toward
            // zero like the C++ `int(time)` cast (spec example `foo.###.usd`
            // @ 12 -> `foo.012.usd`).
            None => format!("{:0width$}", time as i64, width = self.int_width),
        };
        format!("{}{}{}", self.prefix, body, self.suffix)
    }
}

/// Reads `key` from a clip-set dictionary and extracts it strictly as `T` — the
/// exact-variant [`TryFrom`] tier — yielding `None` when the key is absent or
/// the authored type does not match. Mirrors C++ `Usd_ClipSetDefinition`'s
/// `IsHolding<T>` reads, which likewise treat a type mismatch as unauthored.
fn get<T: TryFrom<Value>>(set: &HashMap<String, Value>, key: &str) -> Option<T> {
    set.get(key).cloned().and_then(|v| T::try_from(v).ok())
}

/// Value-clip resolution state owned by
/// [`IndexCache`](super::index_cache::IndexCache): the synthesized manifest
/// layers and the clips still to open, plus the per-anchor clip-value and
/// participation queries the cache's clip orchestration delegates to (C++
/// `Usd_Clips`). A clip or manifest layer joins the
/// [`LayerGraph`](super::layer_graph::LayerGraph) as a layer no stack holds, so
/// it contributes no opinions (spec 12.3.4).
///
/// Every clip set resolves through a manifest: the one its `manifestAssetPath`
/// names, or — for a set that authors none — one synthesized from the clips its
/// `active` schedule names and memoized by [`ClipSetKey`]. A synthesized
/// manifest is an anonymous layer held in `manifests` under its own
/// identifier, so both kinds are read the same way.
#[derive(Default)]
pub(crate) struct ClipCache {
    /// The anchored form of each clip and manifest asset path, by the layer
    /// that authored it and then by the path, kept while it names a layer the
    /// graph holds ([`identifier`](Self::identifier)).
    ///
    /// A form is replaced only when a clip set naming the path registers
    /// again ([`anchor`](Self::anchor)). A change on disk behind a held clip,
    /// such as a file that appears earlier on a search path, is not seen
    /// until then.
    ///
    /// Shared with the caches [`fork`](Self::fork) makes.
    anchored: Rc<HashMap<LayerId, HashMap<String, String>>>,
    /// The clip and manifest layers reads named that the graph does not hold,
    /// for the stage's query loop to open before it reads again.
    pub(super) pending: Vec<String>,
    /// The manifests synthesized for clip sets that author none, shared with
    /// the caches [`fork`](Self::fork) makes.
    manifests: Rc<Manifests>,
    /// Whether [`fork`](Self::fork) made this cache. No change to a layer is
    /// reported to it, and it keeps no record of what its sets read.
    forked: bool,
    /// The clip and manifest identifiers each clip set names, recorded as the
    /// set is offered to value resolution — whether or not any of them opened,
    /// since an identifier that resolves to nothing today is exactly the one a
    /// later join must be noticed at.
    ///
    /// The forward half of the dependency: it exists so a set that re-resolves
    /// (an expression variable stepped to another clip) can retract precisely
    /// what it registered before.
    ///
    /// Nested so a lookup borrows `(anchor, set name)` rather than building an
    /// owned key: the probe below runs on every clipped attribute read, and
    /// only a set that actually re-resolved should allocate.
    set_sources: sdf::PathMap<HashMap<String, SetSources>>,
    /// Reverse of it: the clip sets each layer identifier feeds. A synthesized
    /// manifest needs no registration of its own — it is generated from the
    /// very clips its set already names, and only for a set that authors no
    /// manifest of its own, so its sources are exactly that set's.
    dependents: HashMap<String, HashSet<ClipSetKey>>,
    /// The anchors whose sets may resolve to other clips now: a restale
    /// reached them while their index stayed cached, or they were composed
    /// again. Settlement registers their sets again as they resolve
    /// ([`refresh`](Self::refresh)).
    stale: sdf::PathSet,
    /// Whether a layer some set read lost its last registration, for the
    /// stage to reclaim.
    released: bool,
}

/// Where a clip or manifest layer a read names stands
/// ([`ClipCache::ensure_clip_layer`]).
enum ClipLayer {
    /// The graph holds it, or it is a synthesized manifest, under this
    /// identifier.
    Held(String),
    /// The stage's query loop opens it before the read runs again, so the
    /// pass reads nothing from it.
    Pending,
    /// Its asset path does not resolve.
    Missing,
}

/// The identifiers one clip set names, with the resolved set they were derived
/// from so an unchanged set is recognized without resolving an asset path.
struct SetSources {
    /// The set as resolved when the identifiers were computed.
    from: ResolvedClipSet,
    /// The clip and manifest layer identifiers it named.
    identifiers: HashSet<String>,
}

/// The manifests synthesized for clip sets that author none: one per (prim,
/// clip set), superseded whenever the set it was generated from no longer
/// matches.
#[derive(Clone, Default)]
struct Manifests {
    by_set: HashMap<ClipSetKey, Rc<ManifestEntry>>,
    /// The same manifests, by the identifier of their layer.
    by_id: HashMap<String, Rc<ManifestEntry>>,
}

impl Manifests {
    /// Holds `entry` as the manifest of `key`, freeing the one it supersedes.
    fn insert(&mut self, key: ClipSetKey, entry: Rc<ManifestEntry>) {
        self.remove(&key);
        self.by_id
            .insert(entry.layer.identifier().to_owned(), Rc::clone(&entry));
        self.by_set.insert(key, entry);
    }

    fn remove(&mut self, key: &ClipSetKey) {
        if let Some(entry) = self.by_set.remove(key) {
            self.by_id.remove(entry.layer.identifier());
        }
    }
}

/// A synthesized manifest and the clip set it was generated from.
struct ManifestEntry {
    /// The set as resolved when the manifest was generated; a lookup reuses the
    /// manifest only while the set still compares equal.
    generated_from: ResolvedClipSet,
    /// The manifest.
    // TODO: hold a synthesized manifest in the registry, as C++ holds it as
    // an anonymous `SdfLayer`. No registry holds it now, so a spec site
    // cannot name it: the property stack and a resolve info leave it out. The
    // registry's store is held while composition reads, so it would join
    // through the query loop's demand path (`pending`). With every clip
    // layer then in the graph, `ClipLayer::Held` could carry a `LayerId`
    // and the clip reads could key on it.
    layer: sdf::Layer,
    /// Whether every clip the schedule names was read. An incomplete manifest
    /// is still recorded, so its layer is freed when the next generation
    /// supersedes it, but it is never reused: the next lookup regenerates and
    /// picks up a clip that has since become readable.
    complete: bool,
}

/// The attribute a clip query resolves, plus the `anchor` prim its clip sets
/// were composed on (an ancestor of `attr_prim`, or `attr_prim` itself).
/// Bundles the three path arguments threaded together through the per-anchor
/// [`ClipCache`] queries.
pub(crate) struct ClipQuery<'a> {
    /// The prim the queried clip sets were composed on.
    pub anchor: &'a Path,
    /// The prim owning the attribute being resolved.
    pub attr_prim: &'a Path,
    /// The attribute's property suffix (e.g. `.size`).
    pub suffix: &'a str,
    /// What the read makes of an `asset` path in a value the set returns.
    pub assets: AssetMode,
}

/// The clip a set reads an attribute from at one time, for a set that sources
/// the attribute.
struct ActiveClip<'a> {
    /// The stage time the clip became active at.
    activation: f64,
    /// The clip's asset.
    asset: &'a AssetPath,
    /// The attribute's path inside the clip layers.
    clip_path: Path,
    /// The set's manifest layer, which declares the attribute.
    manifest: String,
}

impl ClipCache {
    /// A cache for clip sets that are not the stage's own, which reads the
    /// manifests of this one and finds layers under the paths this one keeps.
    /// What it adds to either stays with it, and it registers no set.
    pub(super) fn fork(&self) -> Self {
        Self {
            anchored: Rc::clone(&self.anchored),
            manifests: Rc::clone(&self.manifests),
            forked: true,
            ..Self::default()
        }
    }

    /// Whether this [`fork`](Self::fork) of `stage` anchored a path or
    /// generated a manifest that `stage` does not hold.
    pub(super) fn outgrew(&self, stage: &Self) -> bool {
        !Rc::ptr_eq(&self.manifests, &stage.manifests) || !Rc::ptr_eq(&self.anchored, &stage.anchored)
    }

    /// Adds to `kept` every layer a clip set on a prim `cached` names is
    /// anchored at or reads its manifest from, which composition holds, and
    /// to `clips` every layer one reads as a clip or manifest, by the id
    /// `graph` holds it under. A set on a prim no cached index holds keeps
    /// nothing: the prim resolves its sets afresh when it next composes.
    pub(crate) fn mark_live_layers(
        &self,
        graph: &GraphState,
        kept: &mut HashSet<LayerId>,
        clips: &mut HashSet<LayerId>,
        cached: impl Fn(&Path) -> bool,
    ) {
        let mark = |kept: &mut HashSet<LayerId>, set: &ResolvedClipSet| {
            kept.insert(set.source.layer);
            kept.extend(set.manifest_layer);
        };
        let live = self.set_sources.iter().filter(|(prim, _)| cached(prim));
        for sources in live.flat_map(|(_, sets)| sets.values()) {
            clips.extend(
                sources
                    .identifiers
                    .iter()
                    .filter_map(|identifier| graph.id_of(identifier)),
            );
            mark(kept, &sources.from);
        }
        for (_, entry) in self.manifests.by_set.iter().filter(|(key, _)| cached(&key.prim)) {
            mark(kept, &entry.generated_from);
        }
    }

    /// Drops every clip set anchored at a layer in `dead`, or reading its
    /// manifest from one, layers leaving the stage's graph, with the manifest
    /// the cache generated for it, and the anchored asset paths the layers
    /// authored or that name one of them by a spelling in `departed`.
    pub(crate) fn forget_layers(&mut self, dead: &HashSet<LayerId>, departed: &HashSet<&str>) {
        Rc::make_mut(&mut self.anchored).retain(|layer, paths| {
            paths.retain(|_, anchored| !departed.contains(anchored.as_str()));
            !dead.contains(layer) && !paths.is_empty()
        });
        let stale = |set: &ResolvedClipSet| {
            dead.contains(&set.source.layer) || set.manifest_layer.is_some_and(|layer| dead.contains(&layer))
        };
        // Each dropped set retracts the reverse registrations it made, which
        // nothing could retract once its identifiers are gone.
        let dependents = &mut self.dependents;
        for (prim, sets) in &mut self.set_sources {
            sets.retain(|_, sources| {
                let keep = !stale(&sources.from);
                if !keep {
                    let key = sources.from.key(prim);
                    Self::rewire_dependents(dependents, &key, &sources.identifiers, &HashSet::new());
                }
                keep
            });
        }
        self.set_sources.retain(|_, sets| !sets.is_empty());
        let keys: Vec<ClipSetKey> = self
            .manifests
            .by_set
            .iter()
            .filter(|(_, entry)| stale(&entry.generated_from))
            .map(|(key, _)| key.clone())
            .collect();
        for key in &keys {
            self.drop_generated_manifest(key);
        }
    }

    /// The manifest layer of `resolved`, for a set whose manifest declares
    /// the attribute at `clip_path`, and `None` for a set with no manifest
    /// that does.
    ///
    /// The manifest declares which attributes the clips provide. A set that
    /// declares the attribute owns its time-varying value: a gap in a clip
    /// resolves to a manifest default or a value block, never to a weaker
    /// value source.
    fn declaring_manifest(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        prim: &Path,
        clip_path: &Path,
    ) -> Result<Option<String>, QueryError> {
        let manifest = self.manifest_id(graph, diagnostics, resolved, prim)?;
        Ok(match self.manifest_declares(graph, manifest.as_deref(), clip_path)? {
            true => manifest,
            false => None,
        })
    }

    /// The attribute's path inside the clip layers and the manifest layer
    /// that declares it, for a set that sources the attribute of `query`,
    /// and `None` for a set that does not. A set sources an attribute its
    /// manifest declares, where it has a schedule to select a clip by.
    fn sourced(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        query: &ClipQuery<'_>,
    ) -> Result<Option<(Path, String)>, QueryError> {
        let set = &resolved.set;
        // With no active schedule no clip is ever selected, so the set
        // sources nothing and needs no manifest.
        if set.active.is_empty() {
            return Ok(None);
        }
        let clip_path = clip_attr_path(query, &set.prim_path)?;
        let manifest = self.declaring_manifest(graph, diagnostics, resolved, query.anchor, &clip_path)?;
        Ok(manifest.map(|manifest| (clip_path, manifest)))
    }

    /// Whether `resolved` sources the attribute of `query`, and so answers a
    /// read of it at any numeric time with a value or a block.
    pub(super) fn sources_in_set(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        query: &ClipQuery<'_>,
    ) -> Result<bool, QueryError> {
        Ok(self.sourced(graph, diagnostics, resolved, query)?.is_some())
    }

    /// Whether `resolved`, a set on `prim` that a read has just consulted,
    /// answered without a manifest its assets may yet give: the one it authors
    /// does not resolve, or a clip the generated one reads failed to load.
    pub(super) fn lacks_manifest(
        &mut self,
        graph: &LayerView<'_>,
        resolved: &ResolvedClipSet,
        prim: &Path,
    ) -> Result<bool, QueryError> {
        if resolved.set.active.is_empty() {
            return Ok(false);
        }
        if let Some(manifest) = self.authored_manifest(graph, resolved)? {
            return Ok(!matches!(manifest, ClipLayer::Held(_)));
        }
        let generated = self.manifests.by_set.get(&resolved.key(prim));
        Ok(generated.is_some_and(|entry| !entry.complete))
    }

    /// The clip of `resolved` that is active at `time`, or `None` when the
    /// set does not source the attribute of `query`.
    fn active_clip<'a>(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &'a ResolvedClipSet,
        query: &ClipQuery<'_>,
        time: f64,
    ) -> Result<Option<ActiveClip<'a>>, QueryError> {
        let Some((clip_path, manifest)) = self.sourced(graph, diagnostics, resolved, query)? else {
            return Ok(None);
        };
        Ok(resolved.set.active_asset(time).map(|(activation, asset)| ActiveClip {
            activation,
            asset,
            clip_path,
            manifest,
        }))
    }

    /// Resolves a clip value using the active window's stage-time bracket.
    /// Only a bracket at the next activation needs a value from another clip;
    /// missing values use the manifest and neighboring contributing clips.
    pub(super) fn value_in_set(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        query: &ClipQuery<'_>,
        time: f64,
        interp: &dyn Interp,
    ) -> Result<Option<Value>, QueryError> {
        let Some(clip) = self.active_clip(graph, diagnostics, resolved, query, time)? else {
            return Ok(None);
        };
        let value = Some(self.value_in_clip(graph, diagnostics, resolved, &clip, time, interp, query.assets)?);
        let set = &resolved.set;
        if set.active.len() < 2 || value.as_ref().is_none_or(|value| query.assets.reaches(value)) {
            return Ok(value);
        }
        let Some(position) = set.active_position(time) else {
            return Ok(value);
        };
        let path = &clip.clip_path;
        let excluded = self.excluded_activations(graph, resolved, &clip.manifest, path);
        let samples = if !excludes(&excluded, clip.activation)
            && let Some((_, layer)) = self.held_clip(graph, clip.asset.asset_path(), resolved.source.layer)?
        {
            layer.data().sample_times(path)?
        } else {
            Vec::new()
        };
        let mut times = set.window_sample_times(position, samples.iter().copied());
        if let Some(&(next, _)) = set.active.get(position + 1) {
            times.push(next);
        }
        times.sort_by(f64::total_cmp);
        times.dedup();
        let next = times.partition_point(|sample| *sample <= time);
        if next == 0 || next == times.len() || times[next - 1] == time {
            return Ok(value);
        }
        let lower_time = times[next - 1];
        let upper_time = times[next];
        // A `times` jump discontinuity holds the earlier clip time up to the
        // jump, so the active clip answers on its own.
        let jump = set
            .times
            .windows(2)
            .any(|knots| knots[0].x == knots[1].x && knots[0].x > lower_time && knots[0].x <= upper_time);
        if jump {
            return Ok(value);
        }
        let lower = self.value_at_active_clip(graph, diagnostics, resolved, query, lower_time, interp)?;
        let upper = self.value_at_active_clip(graph, diagnostics, resolved, query, upper_time, interp)?;
        let (Some(lower), Some(upper)) = (lower, upper) else {
            return Ok(value);
        };
        if matches!(lower, Value::ValueBlock) || matches!(upper, Value::ValueBlock) {
            return Ok(Some(lower));
        }
        Ok(Some(
            interp
                .evaluate(
                    Cow::Owned(vec![(lower_time, lower), (upper_time, upper)]),
                    time,
                    sdf::LayerOffset::IDENTITY,
                )
                .unwrap_or(Value::ValueBlock),
        ))
    }

    /// Resolves a value-clip value for `query` at `time` from `resolved` — one
    /// of the clip sets composed on `query.anchor` — or `None` when that set
    /// does not source the attribute.
    fn value_at_active_clip(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        query: &ClipQuery<'_>,
        time: f64,
        interp: &dyn Interp,
    ) -> Result<Option<Value>, QueryError> {
        let Some(clip) = self.active_clip(graph, diagnostics, resolved, query, time)? else {
            return Ok(None);
        };
        Ok(Some(self.value_in_clip(
            graph,
            diagnostics,
            resolved,
            &clip,
            time,
            interp,
            query.assets,
        )?))
    }

    /// The value `resolved` supplies at `time` through `clip`, the clip of
    /// it active then. A set that sources an attribute always answers: an
    /// authored value block, or a gap nothing fills, is `Value::ValueBlock`,
    /// which stops fall-through to weaker sources.
    ///
    /// TODO: the stage-to-clip mapping is applied to the query time only, so
    /// every value returned here — a clip sample, a manifest default, an
    /// interpolated gap value — comes back in clip time. A `timecode` among
    /// them is a time coordinate in the clip's own frame and needs the inverse
    /// mapping applied on the way out, the way
    /// [`sdf::LayerOffset::apply_to_value`] maps a composed value out of its
    /// layer's frame (C++ `Usd_Clip::_TranslateTimeToExternal`, which is also
    /// why C++ skips the layer-offset transform for clip-sourced samples).
    #[allow(clippy::too_many_arguments)] // See the `ClipEval` TODO on `interpolate_missing_value`.
    fn value_in_clip(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        clip: &ActiveClip<'_>,
        time: f64,
        interp: &dyn Interp,
        assets: AssetMode,
    ) -> Result<Value, QueryError> {
        let set = &resolved.set;
        let ActiveClip {
            activation,
            asset,
            clip_path,
            manifest,
        } = clip;
        let clip_time = set.map_stage_to_clip(time);

        // A manifest block at the active clip's activation time, with no
        // manifest `default`, states the clip carries no samples for the
        // attribute, so the read goes straight to the gap below without
        // opening it. The gap search reads the same exclusions, so the two
        // agree about what a clip contributes (C++
        // `Usd_ClipSet::_ClipContributesValue`).
        // TODO(perf): the exclusions are read off the manifest and sorted on
        // every read; flatten reads each attribute once per listed time. They
        // depend only on the set and the attribute, so `ClipCache` could keep
        // them per (manifest, clip path).
        let excluded = self.excluded_activations(graph, resolved, manifest, clip_path);
        if !excludes(&excluded, *activation)
            && let Some((clip_id, value)) =
                self.clip_sample_at(graph, resolved, asset.asset_path(), clip_path, clip_time, interp)?
        {
            return Ok(self.resolve_asset_in(graph, diagnostics, &clip_id, resolved, clip_path, value, assets));
        }

        // The active clip has no sample at `clip_time`, and this set owns
        // the attribute, so it answers for the gap:
        //
        // (a) Manifest default: synthesize a sample at the clip's active
        //     time (spec 12.3.4.6), a block where the default is one. A
        //     synthesized manifest carries no defaults, so only an authored
        //     one reaches here.
        if let Some(value) = self.manifest_default(graph, manifest, clip_path)? {
            return Ok(self.resolve_asset_in(graph, diagnostics, manifest, resolved, clip_path, value, assets));
        }

        // (b) interpolateMissingClipValues: interpolate the gap across the
        //     nearest surrounding clips (spec 12.3.4.7).
        if set.interpolate_missing
            && let Some(value) = self.interpolate_missing_value(
                graph,
                diagnostics,
                resolved,
                &excluded,
                clip_path,
                time,
                interp,
                assets,
            )?
        {
            return Ok(value);
        }

        // (c) No default and nothing to interpolate: the manifest-declared
        //     attribute is authoritatively absent — a value block — which
        //     must not fall through to weaker sources (spec 12.3.4.6).
        Ok(Value::ValueBlock)
    }

    /// The layer a property-stack query lists for `resolved` at `time`: the
    /// active clip when it authors samples for the property, else the set's
    /// manifest — whichever the value would come from, a clip sample or the
    /// manifest default filling a gap (C++
    /// `_PropertyStackResolver::ProcessClips`). Paired with the property's path
    /// inside that layer.
    ///
    /// `None` when the set does not source the property at `time`, and when
    /// the manifest answers and the stage synthesized it.
    pub(super) fn clip_spec_site_in_set(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        query: &ClipQuery<'_>,
        time: f64,
    ) -> Result<Option<(LayerId, Path)>, QueryError> {
        let Some(ActiveClip {
            activation,
            asset,
            clip_path,
            manifest,
        }) = self.active_clip(graph, diagnostics, resolved, query, time)?
        else {
            return Ok(None);
        };
        // The clip contributes on exactly the terms the value read applies: a
        // manifest block at its activation time, with no manifest `default`,
        // states it carries no samples for the attribute, and the value then
        // comes from the clips surrounding the gap, so the clip is not the
        // spec to report.
        let excluded = self.excluded_activations(graph, resolved, &manifest, &clip_path);
        if !excludes(&excluded, activation)
            && let Some((clip_id, layer)) = self.held_clip(graph, asset.asset_path(), resolved.source.layer)?
            && layer.data().num_time_samples(&clip_path)? != 0
        {
            let id = graph.id_of(&clip_id);
            debug_assert!(id.is_some(), "a clip that supplied samples is in the graph");
            return Ok(id.map(|id| (id, clip_path)));
        }
        // A synthesized manifest is held by no registry, so it names no site.
        if self.manifests.by_id.contains_key(&manifest) {
            return Ok(None);
        }
        let id = graph.id_of(&manifest);
        debug_assert!(
            id.is_some(),
            "an authored manifest a clip set resolves through is in the graph"
        );
        Ok(id.map(|id| (id, clip_path)))
    }

    /// What `resolved` contributes to a query that names no time: whether it
    /// sources the property at all, and whether it can supply a value anywhere.
    ///
    /// The timeless counterpart of [`Self::value_in_set`], deciding on the same
    /// terms: the set supplies a value where a scheduled clip that contributes
    /// authors a sample other than a block, or where a clip leaves a gap the
    /// manifest's default fills (spec 12.3.4.6). A set whose clips author only
    /// blocks for the property, or nothing with no default to fill the gap,
    /// blocks it at every time.
    ///
    /// A clip's sample counts whether or not the set's `times` reach it, so a
    /// clip holding a value outside the range its schedule maps to still
    /// supplies one here.
    pub(super) fn untimed_answer_in_set(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        query: &ClipQuery<'_>,
    ) -> Result<ValueState, QueryError> {
        let Some(samples) = self.clip_set_participates(graph, diagnostics, resolved, query)? else {
            return Ok(ValueState::Absent);
        };
        // Whether each clip authors a sample other than a block, read once per
        // asset however often the schedule activates it.
        let supplies: Vec<bool> = samples
            .per_clip
            .iter()
            .map(|clip| clip.iter().any(|(_, supplied)| !matches!(supplied, Supplied::Blocked)))
            .collect();
        // Read at the first clip that would supply a value, which most sets
        // reach at their first activation.
        let mut excluded = None;
        let mut gap = false;
        for &(activation, index) in &resolved.set.active {
            if samples.per_clip.get(index).is_none_or(Vec::is_empty) {
                gap = true;
                continue;
            }
            if !supplies[index] {
                continue;
            }
            let excluded = excluded.get_or_insert_with(|| {
                self.excluded_activations(graph, resolved, &samples.manifest, &samples.clip_path)
            });
            // A clip the manifest excludes is read as a gap, as the timed read
            // reads it.
            if !excludes(excluded, activation) {
                return Ok(ValueState::Present);
            }
            gap = true;
        }
        // An excluded clip leaves a gap only where the manifest authors no
        // `default`, and `samples.gap` records that as a block.
        if gap && !matches!(samples.gap, Supplied::Blocked) {
            return Ok(ValueState::Present);
        }
        Ok(ValueState::Blocked)
    }

    /// The stage sample times (spec 12.3.4) `resolved` (composed on
    /// `query.anchor`) contributes when it participates in sourcing the
    /// attribute, each with what the set supplies there, read from the samples
    /// the time was read from, so a composition judges a clip exactly as it
    /// judges a layer's own samples. `None` when it does not participate.
    pub(super) fn stage_samples_in_set(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        query: &ClipQuery<'_>,
    ) -> Result<Option<Vec<(f64, Supplied)>>, QueryError> {
        let Some(samples) = self.clip_set_participates(graph, diagnostics, resolved, query)? else {
            return Ok(None);
        };
        Ok(Some(resolved.set.stage_samples(&samples.per_clip, &samples.gap)))
    }

    /// Generates a manifest for `resolved` from the clips its `active` schedule
    /// names, queried under the set's `primPath` (C++
    /// `UsdClipsAPI::GenerateClipManifest`). `write_blocks` authors a value
    /// block at each clip's activation time for the attributes that clip
    /// carries no samples for; `tag` names the anonymous layer produced.
    ///
    /// Also reports the clips that could not be read. `None` when a clip is
    /// one the stage's query loop has yet to open, so there is no manifest to
    /// build until it has. A clip that fails to resolve or parse contributes
    /// nothing rather than failing the whole manifest — one damaged file in a
    /// sequence must not make the prim unreadable at every time — so the
    /// result is provisional and the caller decides whether it may be cached.
    ///
    /// Opening the clips is the cost here — the schedule is walked in order so
    /// a clip activated twice contributes twice, matching the sequence value
    /// resolution reads.
    pub(super) fn generate_manifest(
        &mut self,
        graph: &LayerView<'_>,
        resolved: &ResolvedClipSet,
        prim: &Path,
        tag: &str,
        write_blocks: bool,
    ) -> Result<Option<(sdf::Layer, Diagnostics)>, QueryError> {
        let mut scheduled: Vec<(String, Option<f64>)> = Vec::with_capacity(resolved.set.active.len());
        let mut unread = Diagnostics::default();
        let mut pending = false;
        for &(stage_time, index) in &resolved.set.active {
            let Some(asset) = resolved.set.asset_paths.get(index) else {
                continue;
            };
            let reason = match self.ensure_clip_layer(graph, asset.asset_path(), resolved.source.layer) {
                Ok(ClipLayer::Held(id)) => {
                    scheduled.push((id, write_blocks.then_some(stage_time)));
                    continue;
                }
                Ok(ClipLayer::Pending) => {
                    pending = true;
                    continue;
                }
                Ok(ClipLayer::Missing) => "asset path did not resolve".to_owned(),
                Err(error) => tf::error_chain(&error),
            };
            unread.report(CompositionDiagnostic::UnreadableClip {
                asset_path: asset.asset_path().to_owned(),
                clip_set: resolved.set.name.clone(),
                prim_path: prim.clone(),
                reason,
            });
        }
        if pending {
            return Ok(None);
        }
        let clips: Vec<(&sdf::Layer, Option<f64>)> = scheduled
            .iter()
            .filter_map(|(id, active)| self.layer(graph, id).map(|layer| (layer, *active)))
            .collect();
        Ok(Some((
            clip_manifest::generate_manifest(&clips, &resolved.set.prim_path, tag)?,
            unread,
        )))
    }

    /// The identifier of the manifest layer backing `resolved`, queried under
    /// the set's `primPath`: the layer its `manifestAssetPath` names, or a
    /// synthesized one for a set that authors none (C++ `Usd_ClipSet`'s
    /// generated manifest). `None` when an authored manifest asset fails to
    /// resolve, which leaves the set sourcing nothing, and while the manifest
    /// or a clip it is generated from is still to open.
    ///
    /// Synthesis is memoized per (prim, clip set) — the pair identifying the
    /// authored set, rather than the clip-internal prim path several prims may
    /// share — and validated against the resolved set it was generated from, so
    /// any re-authoring of the set supersedes the manifest and frees the layer
    /// it replaces. The probe compares the set in place, resolving no asset
    /// paths, because value resolution reaches here on every clipped attribute
    /// read.
    ///
    /// A manifest generated while a scheduled clip could not be read is
    /// recorded but never reused, so the next read regenerates and picks that
    /// clip up once it becomes readable; the clips that failed are reported
    /// into `diagnostics`.
    fn manifest_id(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        prim: &Path,
    ) -> Result<Option<String>, QueryError> {
        if let Some(manifest) = self.authored_manifest(graph, resolved)? {
            return Ok(match manifest {
                ClipLayer::Held(id) => Some(id),
                ClipLayer::Pending | ClipLayer::Missing => None,
            });
        }

        let key = resolved.key(prim);
        if let Some(entry) = self.manifests.by_set.get(&key)
            && entry.complete
            && entry.generated_from.same_resolution(resolved)
        {
            return Ok(Some(entry.layer.identifier().to_owned()));
        }

        // A synthesized manifest never carries value blocks: they exist to save
        // a reader from opening a clip, and generating them here would have
        // opened it already.
        let Some((manifest, unread)) =
            self.generate_manifest(graph, resolved, prim, clip_manifest::GENERATED_MANIFEST_TAG, false)?
        else {
            return Ok(None);
        };
        let id = manifest.identifier().to_owned();
        let entry = ManifestEntry {
            generated_from: resolved.clone(),
            layer: manifest,
            complete: unread.is_empty(),
        };
        diagnostics.extend(unread);
        Rc::make_mut(&mut self.manifests).insert(key, Rc::new(entry));
        Ok(Some(id))
    }

    /// Records the clip and manifest layers the set `resolved` reads, so a
    /// change to one of them can find its way back here.
    ///
    /// Called as the set is offered to value resolution, before any of its
    /// layers is opened: an identifier that resolves to nothing right now is
    /// precisely the one that must be noticed when a layer later joins the
    /// graph under it. Registering at the offer also leaves out the sets a
    /// stronger opinion kept resolution from ever consulting.
    ///
    /// Re-registration replaces the set's previous sources outright, so an
    /// expression that steps a clip path from one asset to another stops
    /// depending on the one it left, and the manifest generated for the set as
    /// it resolved before goes.
    pub(super) fn register_set_sources(&mut self, graph: &LayerView<'_>, anchor: &Path, resolved: &ResolvedClipSet) {
        if self.forked {
            return;
        }
        // Value resolution reaches here on every clipped attribute read, so the
        // unchanged case must resolve no asset path and build no key: the probe
        // borrows both halves of the identity out of the nested map.
        if self
            .set_sources
            .get(anchor)
            .and_then(|sets| sets.get(&resolved.set.name))
            .is_some_and(|registered| registered.from.same_resolution(resolved))
        {
            return;
        }

        let identifiers = self.set_identifiers(graph, resolved);
        let key = resolved.key(anchor);
        let previous = self
            .set_sources
            .entry(anchor.clone())
            .or_default()
            .insert(
                resolved.set.name.clone(),
                SetSources {
                    from: resolved.clone(),
                    identifiers: identifiers.clone(),
                },
            )
            .map(|entry| entry.identifiers)
            .unwrap_or_default();
        self.drop_generated_manifest(&key);
        self.released |= Self::rewire_dependents(&mut self.dependents, &key, &previous, &identifiers);
    }

    /// The manifest layer `resolved` authors, or `None` where it authors none.
    fn authored_manifest(
        &mut self,
        graph: &LayerView<'_>,
        resolved: &ResolvedClipSet,
    ) -> Result<Option<ClipLayer>, QueryError> {
        let Some(asset) = resolved.set.manifest_asset.as_deref() else {
            return Ok(None);
        };
        self.ensure_clip_layer(graph, asset, resolved.manifest_anchor())
            .map(Some)
    }

    /// The clip and manifest layer identifiers `resolved` reads: every
    /// scheduled clip, plus the manifest it authors if it authors one.
    fn set_identifiers(&mut self, graph: &LayerView<'_>, resolved: &ResolvedClipSet) -> HashSet<String> {
        let mut identifiers: HashSet<String> = resolved
            .set
            .resolution_paths()
            .map(|path| self.anchor(graph, path, resolved.source.layer))
            .collect();
        if let Some(asset) = resolved.set.manifest_asset.as_deref() {
            identifiers.insert(self.anchor(graph, asset, resolved.manifest_anchor()));
        }
        identifiers
    }

    /// The identifier a clip or manifest `asset_path` is keyed under: the
    /// anchored canonical form, or — when the graph already interns the layer
    /// that path names — the identifier the graph knows it by.
    ///
    /// Anchoring against `anchor_layer`, the layer that authored the clip
    /// metadata, is what makes a relative path resolve like any other
    /// dependency, and it is tried first so a relative path against a
    /// filesystem-backed layer never resolves to an unrelated layer that merely
    /// happens to be interned under the bare string. An in-memory layer has no
    /// location to anchor against, so the bare spelling, looked up among every
    /// layer the graph holds, settles the rest: keying such a clip by its
    /// anchored form would leave it unreadable, and would key its registrations
    /// under a name no edit to it is ever reported with.
    ///
    /// The form [`anchor`](Self::anchor) kept answers again while the graph
    /// holds the layer it names, as C++ `Usd_Clip` keeps the layer it first
    /// opened; any other path is anchored afresh, so a clip that has yet to
    /// open or resolve is looked for again on each read.
    fn identifier(&mut self, graph: &LayerView<'_>, asset_path: &str, anchor_layer: LayerId) -> String {
        if let Some(anchored) = self.anchored.get(&anchor_layer).and_then(|paths| paths.get(asset_path))
            && graph.id_of(anchored).is_some()
        {
            return anchored.clone();
        }
        self.anchor(graph, asset_path, anchor_layer)
    }

    /// The [`identifier`](Self::identifier) of `asset_path`, derived afresh
    /// through the resolver. A clip set registering derives its clips' this
    /// way, as C++ resolves the clips of each clip set it builds, and it
    /// registers again once its anchor prim composes again or its clip
    /// metadata resolves differently.
    ///
    /// An anchored form that names a layer the graph holds is kept in
    /// [`anchored`](Self::anchored), replacing the one kept before; one that
    /// names none drops it.
    fn anchor(&mut self, graph: &LayerView<'_>, asset_path: &str, anchor_layer: LayerId) -> String {
        let anchored = graph.shared().absolute_path(anchor_layer, asset_path);
        if graph.id_of(&anchored).is_some() {
            Rc::make_mut(&mut self.anchored)
                .entry(anchor_layer)
                .or_default()
                .insert(asset_path.to_owned(), anchored.clone());
            return anchored;
        }
        if self
            .anchored
            .get(&anchor_layer)
            .is_some_and(|paths| paths.contains_key(asset_path))
            && let Some(paths) = Rc::make_mut(&mut self.anchored).get_mut(&anchor_layer)
        {
            paths.remove(asset_path);
        }
        // A clip reads any layer the graph holds, not only those composition
        // uses, so the bare in-memory spelling is looked up the same way.
        match graph.id_of(&graph.layer_registry().in_memory_identifier(asset_path)) {
            Some(interned) => graph.identifier(interned).to_owned(),
            None => anchored,
        }
    }

    /// Everything a change to the layer `identifier` invalidates: the clip sets
    /// that read it, returned as the anchor prims whose composed values may
    /// have moved, having first dropped the synthesized manifests generated
    /// from its content. Every caller reports a layer the stage's graph has
    /// joined, edited or lost.
    ///
    /// A synthesized manifest is derived from what its source clips declare, so
    /// an edit to one restales it; an authored manifest and the clips
    /// themselves are read live and need no eviction. The dependents are
    /// snapshotted before anything is dropped, since dropping mutates the very
    /// map the answer is read from.
    pub(super) fn invalidate_layer(&mut self, identifier: &str) -> Vec<Path> {
        let Some(dependents) = self.dependents.get(identifier) else {
            return Vec::new();
        };
        let keys: Vec<ClipSetKey> = dependents.iter().cloned().collect();
        let anchors: Vec<Path> = keys.iter().map(|key| key.prim.clone()).collect();
        for key in &keys {
            self.drop_generated_manifest(key);
        }
        anchors
    }

    /// Whether any clip set has registered sources at all — the cheap gate a
    /// caller checks before deriving an identifier to ask about.
    pub(super) fn has_clip_sources(&self) -> bool {
        !self.dependents.is_empty()
    }

    /// Forgets the clip sets anchored at `anchor`, a prim that left the work
    /// set without an index of its own (retired, served from elsewhere, or
    /// moved with a prototype's work): they resolve afresh when it next
    /// composes, and until then name no layer to keep.
    pub(super) fn forget_prim(&mut self, anchor: &Path) {
        self.stale.remove(anchor);
        let Some(sets) = self.set_sources.remove(anchor) else {
            return;
        };
        for sources in sets.into_values() {
            self.release_set(anchor, &sources);
        }
    }

    /// Drops what the set registered at `anchor` as `sources` held: the
    /// layers it named stop depending on it, and a manifest generated for it
    /// goes. A set is registered as it is offered to value resolution,
    /// before any manifest is generated for it, so the registrations name
    /// every generated manifest too.
    fn release_set(&mut self, anchor: &Path, sources: &SetSources) {
        let key = sources.from.key(anchor);
        self.released |= Self::rewire_dependents(&mut self.dependents, &key, &sources.identifiers, &HashSet::new());
        self.drop_generated_manifest(&key);
    }

    /// Records that a restale reached the subtrees at `roots` in a way that
    /// can point a clip set at other clips: the anchors there whose sets are
    /// registered may resolve elsewhere now.
    pub(super) fn mark_stale(&mut self, roots: &[Path]) {
        if roots.is_empty() || self.set_sources.is_empty() {
            return;
        }
        // TODO(perf): every anchor is visited; a prefix-ordered map would visit
        // only the roots' subtrees.
        let roots: sdf::Covering = roots.iter().cloned().collect();
        let anchors = self.set_sources.keys().filter(|anchor| roots.covers(anchor));
        self.stale.extend(anchors.cloned());
    }

    /// Whether an anchor waits for [`refresh`](Self::refresh).
    pub(super) fn has_stale(&self) -> bool {
        !self.stale.is_empty()
    }

    /// Records that `anchor` was composed again: its registered sets keep
    /// the layers they read until [`refresh`](Self::refresh) checks them
    /// against the new index.
    pub(super) fn mark_rebuilt(&mut self, anchor: &Path) {
        if self.set_sources.contains_key(anchor) {
            self.stale.insert(anchor.clone());
        }
    }

    /// The restaled and rebuilt anchors ([`mark_stale`](Self::mark_stale),
    /// [`mark_rebuilt`](Self::mark_rebuilt)).
    pub(super) fn stale(&self) -> Vec<Path> {
        self.stale.iter().cloned().collect()
    }

    /// Settles the marked `anchor` with nothing to refresh.
    pub(super) fn unmark(&mut self, anchor: &Path) {
        self.stale.remove(anchor);
    }

    /// Settles the marked `anchor` against `current`, the sets it resolves
    /// now: each set registered at it is registered again as the set of its
    /// name resolves ([`register_set_sources`](Self::register_set_sources)),
    /// and one no longer resolved is released
    /// ([`release_set`](Self::release_set)). A set only `current` names waits
    /// for a read to offer it.
    pub(super) fn refresh(&mut self, graph: &LayerView<'_>, anchor: &Path, current: &[ResolvedClipSet]) {
        self.stale.remove(anchor);
        let Some(sets) = self.set_sources.get_mut(anchor) else {
            return;
        };
        let gone: Vec<SetSources> = sets
            .extract_if(|name, _| !current.iter().any(|set| &set.set.name == name))
            .map(|(_, sources)| sources)
            .collect();
        let kept: Vec<&ResolvedClipSet> = current.iter().filter(|set| sets.contains_key(&set.set.name)).collect();
        if sets.is_empty() {
            self.set_sources.remove(anchor);
        }
        for sources in &gone {
            self.release_set(anchor, sources);
        }
        for set in kept {
            self.register_set_sources(graph, anchor, set);
        }
    }

    /// Takes whether a clip or manifest layer lost the last set that read
    /// it.
    pub(super) fn take_released(&mut self) -> bool {
        mem::take(&mut self.released)
    }

    /// Discards the synthesized manifest generated for `key`, freeing its
    /// layer, so the next read of the set regenerates it from what the clips
    /// now declare. A set that authored its own manifest has none and is
    /// untouched.
    fn drop_generated_manifest(&mut self, key: &ClipSetKey) {
        Rc::make_mut(&mut self.manifests).remove(key);
    }

    /// Moves `key`'s reverse registrations from `previous` to `current`:
    /// identifiers it no longer names drop it, the ones it gained take it on,
    /// and an identifier nothing depends on any more leaves `dependents`.
    /// Returns whether one did, so its layer may now be reclaimed.
    ///
    /// The caller has the forward entry hold `current`, or drops it, so the two
    /// halves agree about what a set reads.
    fn rewire_dependents(
        dependents: &mut HashMap<String, HashSet<ClipSetKey>>,
        key: &ClipSetKey,
        previous: &HashSet<String>,
        current: &HashSet<String>,
    ) -> bool {
        let mut emptied = false;
        for identifier in previous.difference(current) {
            let Some(entry) = dependents.get_mut(identifier) else {
                continue;
            };
            entry.remove(key);
            if entry.is_empty() {
                dependents.remove(identifier);
                emptied = true;
            }
        }
        for identifier in current.difference(previous) {
            dependents.entry(identifier.clone()).or_default().insert(key.clone());
        }
        emptied
    }

    /// Whether the manifest layer `manifest` declares the attribute at
    /// `clip_path` as clip-sourced: an attribute spec whose variability is
    /// `varying` (C++ `Usd_ClipSet::ContainsValueForAttribute`). A `uniform`
    /// declaration is inert — a clip never sources a uniform attribute.
    ///
    /// A set whose manifest does not declare the attribute never sources it;
    /// one that does owns it authoritatively (spec 12.3.4.6), gap-filling
    /// rather than falling through to weaker sources.
    fn manifest_declares(
        &self,
        graph: &LayerView<'_>,
        manifest: Option<&str>,
        clip_path: &Path,
    ) -> Result<bool, sdf::PathParseError> {
        let Some(layer) = manifest.and_then(|id| self.layer(graph, id)) else {
            return Ok(false);
        };
        Ok(layer
            .attribute(clip_path)?
            .is_some_and(|attr| attr.variability() == sdf::Variability::Varying))
    }

    /// The stage times at which a clip activating there contributes nothing
    /// for `clip_path`, ascending: with `interpolateMissingClipValues` on, each
    /// time the manifest blocks the attribute, unless the manifest authors a
    /// `default` for it, a block included (C++
    /// `Usd_ClipSet::_ClipContributesValue`). The block is the author's
    /// assertion that the clip carries no samples for the attribute, which
    /// lets a read skip the clip without opening it. Test an activation with
    /// [`excludes`].
    ///
    /// The manifest is read straight off its layer, so its sample times are in
    /// the frame the clip metadata was authored in, while `resolved`'s schedule
    /// has already been retimed into stage time. Each block time is mapped
    /// through the same offset, so the two meet in stage time.
    fn excluded_activations(
        &self,
        graph: &LayerView<'_>,
        resolved: &ResolvedClipSet,
        manifest: &str,
        clip_path: &Path,
    ) -> Vec<f64> {
        if !resolved.set.interpolate_missing {
            return Vec::new();
        }
        let Some(layer) = self.layer(graph, manifest) else {
            return Vec::new();
        };
        if layer.data().has_field(clip_path, FieldKey::Default.as_str()) {
            return Vec::new();
        }
        let Ok(Some(field)) = layer.data().try_field(clip_path, FieldKey::TimeSamples.as_str()) else {
            return Vec::new();
        };
        let Value::TimeSamples(samples) = &*field else {
            return Vec::new();
        };
        let mut times: Vec<f64> = samples
            .iter()
            .filter(|(_, value)| value_resolve::is_block(value))
            .map(|(time, _)| resolved.active_offset.apply(*time))
            .collect();
        sdf::normalize_sample_times(&mut times);
        times
    }

    /// Where the value-clip or manifest layer `asset_path` names stands
    /// ([`ClipLayer`]), anchored to the layer `anchor_layer` (the layer that
    /// authored the clip metadata).
    ///
    /// A layer that resolved and could not be read fails with
    /// [`QueryError::ClipLoad`], and is asked for once more after a change of
    /// the stage ([`FailedLoad`](crate::pcp::layer_graph::FailedLoad)). One
    /// that did not resolve is asked for again once the resolver finds it.
    fn ensure_clip_layer(
        &mut self,
        graph: &LayerView<'_>,
        asset_path: &str,
        anchor_layer: LayerId,
    ) -> Result<ClipLayer, QueryError> {
        let clip_id = self.identifier(graph, asset_path, anchor_layer);
        // The graph is checked by identifier alone: an in-memory or anonymous
        // layer used as a clip has no asset the registry could open.
        if graph.id_of(&clip_id).is_some() || self.manifests.by_id.contains_key(&clip_id) {
            return Ok(ClipLayer::Held(clip_id));
        }
        match graph.blocking_failure(&clip_id) {
            Some(LoadFailure::Unreadable(error)) => return Err(ClipLoad::new(clip_id, Arc::clone(error)).into()),
            Some(LoadFailure::Unresolved) => return Ok(ClipLayer::Missing),
            None => {}
        }
        // TODO(perf): a linear scan, quadratic over a long template sequence's
        // first read; a set beside the list would make it constant.
        if !self.pending.contains(&clip_id) {
            self.pending.push(clip_id);
        }
        Ok(ClipLayer::Pending)
    }

    /// The clip or manifest layer `id` names: the graph's, when the identifier
    /// is interned there, else a manifest this cache synthesized.
    fn layer<'a>(&'a self, graph: &'a LayerView<'a>, id: &str) -> Option<&'a sdf::Layer> {
        match graph.id_of(id) {
            Some(interned) => Some(graph.layer(interned)),
            None => self.manifests.by_id.get(id).map(|entry| &entry.layer),
        }
    }

    /// What the resolved clip `set` authors for the attribute of `query` when
    /// it [sources](Self::sourced) it, and `None` when it does not.
    ///
    /// Only the clips the `active` schedule names are read, as C++ builds a
    /// set's clips from its schedule: an unscheduled clip is never selected.
    fn clip_set_participates(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        query: &ClipQuery<'_>,
    ) -> Result<Option<ClipSamples>, QueryError> {
        let Some((clip_path, manifest)) = self.sourced(graph, diagnostics, resolved, query)? else {
            return Ok(None);
        };
        let set = &resolved.set;
        // TODO: with `interpolateMissingClipValues`, C++
        // `Usd_ClipSet::ListTimeSamplesForPath` skips a clip whose manifest
        // blocks the attribute at its start time (`_ClipContributesValue`), and
        // never opens it. That decision is per schedule entry, so `per_clip`,
        // which is per asset, cannot carry it; the value reads, timed and
        // untimed, apply it through `excluded_activations`.
        let mut scheduled: Vec<usize> = set.active.iter().map(|&(_, index)| index).collect();
        scheduled.sort_unstable();
        scheduled.dedup();
        let mut per_clip: Vec<Vec<(f64, Supplied)>> = vec![Vec::new(); set.asset_paths.len()];
        for &index in &scheduled {
            per_clip[index] = self.clip_in_clip_samples(
                graph,
                set.asset_paths[index].asset_path(),
                resolved.source.layer,
                &clip_path,
            )?;
        }
        // A clip authoring no sample for the attribute is filled from the
        // manifest's default (spec 12.3.4.6), so that value is what the set
        // supplies there. With no gap it is never read.
        let gap = match scheduled.iter().any(|&index| per_clip[index].is_empty()) {
            true => self
                .manifest_default(graph, &manifest, &clip_path)?
                .map_or(Supplied::Blocked, |value| Supplied::classify(&value, &|value| value)),
            false => Supplied::Blocked,
        };
        Ok(Some(ClipSamples {
            clip_path,
            manifest,
            per_clip,
            gap,
        }))
    }

    /// The in-clip authored sample times for `clip_path` in a single clip
    /// layer, with what each supplies. Empty when the layer is unresolved or
    /// authors no samples there.
    ///
    /// The samples' kinds say what they supply wherever no sample is of a kind
    /// composition reads, so no value is read; a map holding such a sample is
    /// read whole and classified from its values.
    ///
    /// The times are the clip's own, which the set's schedule maps to stage
    /// time.
    fn clip_in_clip_samples(
        &mut self,
        graph: &LayerView<'_>,
        asset: &str,
        anchor_layer: LayerId,
        clip_path: &Path,
    ) -> Result<Vec<(f64, Supplied)>, QueryError> {
        let Some((_, layer)) = self.held_clip(graph, asset, anchor_layer)? else {
            return Ok(Vec::new());
        };
        let data = layer.data();
        let kinds = data.sample_kinds(clip_path)?;
        if let Some(supplied) = kinds.into_iter().map(Supplied::of_kind).collect::<Option<Vec<_>>>() {
            return Ok(data.sample_times(clip_path)?.into_iter().zip(supplied).collect());
        }
        Ok(
            match data.try_field(clip_path, FieldKey::TimeSamples.as_str())?.as_deref() {
                Some(Value::TimeSamples(samples)) => samples
                    .iter()
                    .map(|(time, value)| (*time, Supplied::classify(value, &|value| value)))
                    .collect(),
                _ => Vec::new(),
            },
        )
    }

    /// The clip layer `asset` names, anchored at `anchor_layer`, with the
    /// identifier the clip resolved to, or `None` when the layer is unresolved
    /// or still to open.
    ///
    /// The identifier travels with the layer because resolving an `asset`
    /// value read out of it anchors on that same clip, and re-deriving it would
    /// repeat the resolver's filesystem work.
    fn held_clip<'a>(
        &'a mut self,
        graph: &'a LayerView<'a>,
        asset: &str,
        anchor_layer: LayerId,
    ) -> Result<Option<(String, &'a sdf::Layer)>, QueryError> {
        let ClipLayer::Held(id) = self.ensure_clip_layer(graph, asset, anchor_layer)? else {
            return Ok(None);
        };
        Ok(self.layer(graph, &id).map(|layer| (id, layer)))
    }

    /// Reads the samples for `clip_path` that bracket `clip_time` from a single
    /// clip layer and interpolates there, returning the value with the
    /// identifier of the clip that sourced it, a block where the sample held
    /// there is one. `None` when the layer is unresolved or no sample answers
    /// there.
    ///
    /// The value comes back unresolved so the caller can resolve only what it
    /// keeps: a gap fill reads both brackets but returns one, and resolving the
    /// discarded one would report its expression failures for a value nobody
    /// sees. The identifier is what anchors it once kept
    /// ([`Self::resolve_asset_in`]).
    fn clip_sample_at(
        &mut self,
        graph: &LayerView<'_>,
        resolved: &ResolvedClipSet,
        asset: &str,
        clip_path: &Path,
        clip_time: f64,
        interp: &dyn Interp,
    ) -> Result<Option<(String, Value)>, QueryError> {
        let Some((clip_id, layer)) = self.held_clip(graph, asset, resolved.source.layer)? else {
            return Ok(None);
        };
        let Some(field) = layer.data().bracketing_samples(clip_path, clip_time)? else {
            return Ok(None);
        };
        // `interp` reads nothing where the sample held at `clip_time` is a
        // block, and the clip answers with that block (C++
        // `Usd_ClipSet::QueryTimeSample` returns it).
        let blocked = |samples: &[(f64, Value)]| {
            let held = samples.partition_point(|(at, _)| sdf::compare_sample_times(*at, clip_time).is_le());
            samples
                .get(held.saturating_sub(1))
                .is_some_and(|(_, value)| value_resolve::is_block(value))
                .then_some(Value::ValueBlock)
        };
        // Samples the read decoded go to `interp` owned, so a decoded sample
        // that answers is moved out of them.
        let value = match field {
            Cow::Borrowed(Value::TimeSamples(samples)) => interp
                .evaluate(Cow::Borrowed(samples), clip_time, sdf::LayerOffset::IDENTITY)
                .or_else(|| blocked(samples)),
            Cow::Owned(Value::TimeSamples(samples)) => {
                let block = blocked(&samples);
                interp
                    .evaluate(Cow::Owned(samples), clip_time, sdf::LayerOffset::IDENTITY)
                    .or(block)
            }
            _ => return Ok(None),
        };
        Ok(value.map(|value| (clip_id, value)))
    }

    /// Anchors and evaluates an `asset` value read out of the clip or manifest
    /// layer `identifier` (C++ `UsdStage::_GetAssetPathContext` takes the layer
    /// from the active clip, or from the manifest when the clip has no authored
    /// values).
    ///
    /// Called on each value the set returns, with the identifier of the layer
    /// that sourced *that* value — never on one the set read but discarded, so
    /// a failed expression is reported only for a value a caller sees. `assets`
    /// says whether the paths are resolved or only anchored.
    #[allow(clippy::too_many_arguments)] // See the `ClipEval` TODO on `interpolate_missing_value`.
    fn resolve_asset_in(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        identifier: &str,
        resolved: &ResolvedClipSet,
        clip_path: &Path,
        value: Value,
        assets: AssetMode,
    ) -> Value {
        // Checked before the site is built: that copies the layer's location
        // and identifier, which an ordinary numeric clip sample has no use for.
        if !assets.reaches(&value) {
            return value;
        }
        let Some(layer) = self.layer(graph, identifier) else {
            return value;
        };
        let site = AssetSite::in_clip(layer, resolved.source.stack, clip_path);
        asset_resolve::resolve_values(graph, value, Some(&site), assets, diagnostics)
    }

    /// Reads the authored `default` for `clip_path` from the manifest layer
    /// `manifest` (spec 12.3.4.6): when the active clip has a gap, the manifest
    /// default stands in as the sample value, and a blocked default blocks the
    /// gap. Returns `None` when the manifest authors no default for the
    /// attribute — as a synthesized one never does, since generation copies
    /// declarations only.
    fn manifest_default(
        &self,
        graph: &LayerView<'_>,
        manifest: &str,
        clip_path: &Path,
    ) -> Result<Option<Value>, QueryError> {
        let Some(layer) = self.layer(graph, manifest) else {
            return Ok(None);
        };
        Ok(layer
            .data()
            .try_field(clip_path, FieldKey::Default.as_str())?
            .map(|value| value.into_owned()))
    }

    /// Fills a gap in the active clip by interpolating across the nearest
    /// surrounding clips that contribute a value (spec 12.3.4.7). Each
    /// contributing clip is anchored on the stage timeline at the active stage
    /// time it owns and valued by its sample there; `interp` then brackets
    /// `time` between the nearest such anchors, exactly as if the clips'
    /// samples formed one virtual sample map. The forward bracket is the next
    /// contributing clip's start time and the backward bracket the previous
    /// one's, matching the C++ resolver. When only one side contributes, its
    /// value is held across the gap.
    ///
    /// The value comes back resolved, anchored on whichever surrounding clip
    /// supplied it — an `asset` path holds rather than blends, so a bracketed
    /// gap keeps the earlier clip's value and its anchor.
    ///
    /// A clip the manifest blocks at its activation time, where the manifest
    /// authors no `default`, is skipped without being opened: the block is the
    /// author's statement that it carries no samples for the attribute (C++
    /// `Usd_ClipSet::_ClipContributesValue`).
    // TODO: the clip context (graph, diagnostics, resolved set, manifest, asset
    // mode) is threaded through ten `ClipCache` methods, most of which only
    // pass it on to reach `manifest_id`. Bundling it into a `ClipEval<'_>` —
    // the shape `ClipProbe` already has one layer up — would collapse the arity
    // here and at every one of them.
    #[allow(clippy::too_many_arguments)]
    fn interpolate_missing_value(
        &mut self,
        graph: &LayerView<'_>,
        diagnostics: &mut Diagnostics,
        resolved: &ResolvedClipSet,
        excluded: &[f64],
        clip_path: &Path,
        time: f64,
        interp: &dyn Interp,
        assets: AssetMode,
    ) -> Result<Option<Value>, QueryError> {
        // A clip still to open, the active one or a neighbour, reads as no
        // sample. The walk stops at the first one: the query loop opens it
        // and reads again.
        if !self.pending.is_empty() {
            return Ok(None);
        }
        let set = &resolved.set;
        // Position of the active clip among the `active` entries at `time`.
        let active_pos = set.active_position(time).unwrap_or(0);

        // Forward: nearest later clip that contributes, anchored at its start.
        let mut upper = None;
        for &(stage, idx) in set.active.iter().skip(active_pos + 1) {
            if excludes(excluded, stage) {
                continue;
            }
            if let Some(asset) = set.asset_paths.get(idx) {
                let clip_time = set.map_stage_to_clip(stage);
                if let Some(sample) =
                    self.clip_sample_at(graph, resolved, asset.asset_path(), clip_path, clip_time, interp)?
                {
                    upper = Some((stage, sample));
                    break;
                }
                if !self.pending.is_empty() {
                    return Ok(None);
                }
            }
        }

        // Backward: nearest earlier clip that contributes, anchored at its
        // start.
        let mut lower = None;
        for &(stage, idx) in set.active[..active_pos].iter().rev() {
            if excludes(excluded, stage) {
                continue;
            }
            if let Some(asset) = set.asset_paths.get(idx) {
                let clip_time = set.map_stage_to_clip(stage);
                if let Some(sample) =
                    self.clip_sample_at(graph, resolved, asset.asset_path(), clip_path, clip_time, interp)?
                {
                    lower = Some((stage, sample));
                    break;
                }
                if !self.pending.is_empty() {
                    return Ok(None);
                }
            }
        }

        // Only the bracket that survives is resolved: resolving the discarded
        // one would report its expression failures for a value nobody sees.
        //
        // An `asset` path cannot be blended, so a bracketed gap holds the
        // earlier clip's value. That is decided here rather than read back off
        // `interp`'s result, because the anchor has to follow the value that
        // survives and this layer stays free of whichever interpolation policy
        // the caller injected.
        Ok(match (lower, upper) {
            (Some((lt, (lid, lv))), Some((ut, (_, uv)))) => {
                if assets.reaches(&lv) || assets.reaches(&uv) {
                    Some(self.resolve_asset_in(graph, diagnostics, &lid, resolved, clip_path, lv, assets))
                } else {
                    interp.evaluate(Cow::Owned(vec![(lt, lv), (ut, uv)]), time, sdf::LayerOffset::IDENTITY)
                }
            }
            (Some((_, (id, value))), None) | (None, Some((_, (id, value)))) => {
                Some(self.resolve_asset_in(graph, diagnostics, &id, resolved, clip_path, value, assets))
            }
            (None, None) => None,
        })
    }
}

/// Whether `activation` is one of the `excluded` activation times, ascending
/// ([`ClipCache::excluded_activations`]): whether the clip activating there
/// contributes nothing.
fn excludes(excluded: &[f64], activation: f64) -> bool {
    excluded
        .binary_search_by(|time| sdf::compare_sample_times(*time, activation))
        .is_ok()
}

/// Whether a set authors explicit `assetPaths` as a strict `asset[]`, mirroring
/// C++ `IsHolding<VtArray<SdfAssetPath>>` so a wrongly-typed opinion reads as
/// unauthored.
///
/// The one authority on whether a set is explicit, and so on which of its asset
/// fields are read at all: an explicit set never reads its `templateAssetPath`,
/// and a template set never reads its `assetPaths`. The evaluation pass
/// consults this for the same reason it must not evaluate a field nobody reads
/// — an expression there is nobody's error.
pub(crate) fn has_explicit_assets(set: &HashMap<String, Value>) -> bool {
    matches!(set.get(keys::ASSET_PATHS), Some(Value::AssetPathVec(_)))
}

/// The explicit `assetPaths` of a set [`has_explicit_assets`] accepts.
fn explicit_asset_paths(set: &HashMap<String, Value>) -> Option<Vec<AssetPath>> {
    has_explicit_assets(set).then(|| get::<Vec<AssetPath>>(set, keys::ASSET_PATHS))?
}

/// The clip sets that participate, strongest first: those the composed
/// `clipSets` ordering names, or every set sorted by name when it is
/// unauthored. A name the ordering lists but no set defines contributes
/// nothing. Shared with the pre-parse evaluation pass, so both exclude the same
/// sets.
pub(crate) fn effective_set_names<'a, T>(sets: &'a HashMap<String, T>, order: Option<&'a [String]>) -> Vec<&'a String> {
    if let Some(order) = order {
        return order.iter().filter(|name| sets.contains_key(*name)).collect();
    }
    let mut names: Vec<&String> = sets.keys().collect();
    names.sort();
    names
}

/// A scalar asset-valued `clips` field as an [`sdf::AssetPath`], whatever type
/// the layer declared it.
///
/// C++ authors `templateAssetPath` as a `std::string`
/// (`UsdClipsAPI::SetClipTemplateAssetPath`) and `manifestAssetPath` as an
/// `SdfAssetPath`, so the two arrive differently typed from the same writer.
/// Coercing here lets one rule cover both: the evaluation pass walks the
/// asset-bearing `Value` variants, which a string-typed field is not one of, so
/// a `` `${VAR}` `` in a C++-authored template would otherwise reach
/// [`HashPattern::parse`](HashPattern::parse) unevaluated.
pub(crate) fn as_asset_field(value: Value) -> Value {
    match value {
        Value::String(path) => Value::AssetPath(AssetPath::new(path)),
        Value::Token(path) => Value::AssetPath(AssetPath::new(path.as_str())),
        other => other,
    }
}

/// An asset-valued clip field as the path to resolve, as
/// [`AssetPath::asset_path`] answers it.
/// A field authored as a plain string still reads through, since a dictionary
/// value's type is whatever the layer declared.
pub(crate) fn asset_input<'a>(set: &'a HashMap<String, Value>, field: &str) -> Option<&'a str> {
    match set.get(field)? {
        Value::AssetPath(asset) => Some(asset.asset_path()),
        other => other.as_str(),
    }
}

/// The attribute's path inside a clip set's namespace: the `attr_prim + suffix`
/// path with the clip `anchor` prim replaced by the set's `base` prim (spec
/// 12.3.4.1.1.1). `query.anchor` is an ancestor of `query.attr_prim`, so the
/// replacement lands on a path boundary; the fallback keeps the path unchanged
/// if it ever is not a prefix.
fn clip_attr_path(query: &ClipQuery<'_>, base: &Path) -> Result<Path, QueryError> {
    let attr = Path::new(&format!("{}{}", query.attr_prim, query.suffix))?;
    Ok(attr.replace_prefix(query.anchor, base).unwrap_or(attr))
}

#[cfg(test)]
pub(crate) mod tests {
    use std::mem;

    use super::*;
    use crate::pcp::LayerGraph;
    use crate::{ar, sdf};

    /// Opens the clip and manifest layers `identifiers` into `graph`, marking
    /// one that does not resolve, as the stage's query loop does.
    pub(crate) fn intern_clips(graph: &mut LayerGraph, identifiers: Vec<String>) -> crate::Result<()> {
        let registry = graph.layer_registry().clone();
        for identifier in identifiers {
            match registry.find_or_read(&identifier, ar::ResolverContext::empty())? {
                Some(layer) => {
                    graph.join_clip(layer);
                }
                None => graph.mark_load_failed(&identifier, LoadFailure::Unresolved),
            }
        }
        Ok(())
    }

    /// A clip the graph does not hold is asked for once, read from the graph
    /// once it joins, and reported missing or unreadable once the graph has
    /// recorded that failure.
    #[test]
    fn clip_layer_pending() -> crate::Result<()> {
        let root = format!(
            "{}vendor/core-spec-supplemental-release_dec2025/value_resolution/tests/assets/clip_basic/usda/root.usda",
            env!("CARGO_WORKSPACE_DIR")
        );
        let registry = sdf::LayerRegistry::default();
        let id = sdf::absolute_path_at(registry.view(ar::ResolverContext::empty()), None, &root);
        let layer = registry
            .open_layer(&id, ar::ResolverContext::empty())
            .expect("open root")
            .expect("root resolves");
        let mut graph = LayerGraph::from_layers(vec![layer], 0, registry);
        let root_id = graph.root_id().expect("root layer");

        let mut clips = ClipCache::default();
        for _ in 0..2 {
            let state = clips.ensure_clip_layer(&graph.read_view(), "./clip.usda", root_id)?;
            assert!(matches!(state, ClipLayer::Pending));
        }
        assert_eq!(clips.pending.len(), 1, "a clip is asked for once");
        intern_clips(&mut graph, mem::take(&mut clips.pending))?;
        let ClipLayer::Held(id) = clips.ensure_clip_layer(&graph.read_view(), "./clip.usda", root_id)? else {
            panic!("the clip joined the graph");
        };
        {
            let view = graph.read_view();
            let clip = clips.layer(&view, &id).expect("the graph holds the clip");
            assert!(clip.data().has_spec(&sdf::path("/Model.size")?));
        }

        let missing = clips.identifier(&graph.read_view(), "./does_not_exist.usda", root_id);
        graph.mark_load_failed(&missing, LoadFailure::Unresolved);
        let state = clips.ensure_clip_layer(&graph.read_view(), "./does_not_exist.usda", root_id)?;
        assert!(matches!(state, ClipLayer::Missing));
        graph.mark_load_failed(
            &missing,
            LoadFailure::Unreadable(Arc::new(sdf::layer_registry::LoadError::Unresolved {
                asset_path: missing.clone(),
            })),
        );
        let state = clips.ensure_clip_layer(&graph.read_view(), "./does_not_exist.usda", root_id);
        assert!(matches!(state, Err(QueryError::ClipLoad(_))));
        Ok(())
    }

    /// A clip the graph already holds is found through the graph, whatever it
    /// is interned under. An in-memory layer has no location to anchor a
    /// relative path against, so keying the clip by its anchored form would
    /// send the lookup to a file that does not exist and leave the clip
    /// unreadable.
    #[test]
    fn in_memory_clip_resolves() -> crate::Result<()> {
        let root = format!(
            "{}/fixtures/clip_manifestless_held/root.usda",
            std::env::var("CARGO_MANIFEST_DIR").unwrap()
        );
        let registry = sdf::LayerRegistry::default();
        let id = sdf::absolute_path_at(registry.view(ar::ResolverContext::empty()), None, &root);
        let layer = registry
            .open_layer(&id, ar::ResolverContext::empty())
            .expect("open root")
            .expect("root resolves");
        // A second layer interned under a bare name, as an in-memory layer is.
        let clip = sdf::Layer::new_in_memory("in_memory_clip.usda");
        let graph = LayerGraph::from_layers(vec![layer, clip], 0, registry);
        let root_id = graph.root_id().expect("root layer");

        let mut clips = ClipCache::default();
        let identifier = clips.identifier(&graph.read_view(), "in_memory_clip.usda", root_id);
        assert_eq!(
            graph.id_of(&identifier),
            graph.id_of("in_memory_clip.usda"),
            "the clip must be keyed under the identifier the graph interns it by",
        );

        let state = clips.ensure_clip_layer(&graph.read_view(), "in_memory_clip.usda", root_id)?;
        assert!(
            matches!(&state, ClipLayer::Held(id) if *id == identifier),
            "resolving must find the interned layer rather than opening a file",
        );
        assert!(
            clips.layer(&graph.read_view(), &identifier).is_some(),
            "and reading it must reach the graph's layer",
        );
        Ok(())
    }
    /// A set that authors no manifest gets one synthesized, and repeat queries
    /// reuse it: the memo returns the same anonymous layer rather than minting
    /// one — and growing `manifests` without bound — per query.
    #[test]
    fn synthesized_manifest_is_memoized() -> crate::Result<()> {
        let root = format!(
            "{}/fixtures/clip_manifestless_held/root.usda",
            std::env::var("CARGO_MANIFEST_DIR").unwrap()
        );
        let registry = sdf::LayerRegistry::default();
        let id = sdf::absolute_path_at(registry.view(ar::ResolverContext::empty()), None, &root);
        let layer = registry
            .open_layer(&id, ar::ResolverContext::empty())
            .expect("open root")
            .expect("root resolves");
        let mut graph = LayerGraph::from_layers(vec![layer], 0, registry);
        let root_id = graph.root_id().expect("root layer");

        let model = sdf::path("/Model")?;
        let resolved = ResolvedClipSet {
            set: ClipSet {
                name: "default".into(),
                prim_path: model.clone(),
                manifest_asset: None,
                asset_paths: vec![AssetPath::new("./clip0.usda"), AssetPath::new("./clip1.usda")],
                active: vec![(0.0, 0), (10.0, 1)],
                times: Vec::new(),
                interpolate_missing: false,
            },
            source: ClipAnchor {
                layer: root_id,
                prim_path: model.clone(),
                stack: LayerStackId::ROOT,
            },
            manifest_layer: None,
            active_offset: LayerOffset::IDENTITY,
        };

        let mut clips = ClipCache::default();
        // The first read asks for the clips; the next reads them.
        clips.manifest_id(&graph.read_view(), &mut Diagnostics::default(), &resolved, &model)?;
        intern_clips(&mut graph, mem::take(&mut clips.pending))?;
        let first = clips
            .manifest_id(&graph.read_view(), &mut Diagnostics::default(), &resolved, &model)?
            .expect("synthesized");
        let layers = clips.manifests.by_id.len();
        assert_eq!(
            clips
                .manifest_id(&graph.read_view(), &mut Diagnostics::default(), &resolved, &model)?
                .as_deref(),
            Some(&*first)
        );
        assert_eq!(clips.manifests.by_id.len(), layers);

        // clip0 samples `size`, so the synthesized manifest declares it as
        // varying and the set owns the attribute.
        assert!(clips.manifest_declares(&graph.read_view(), Some(&first), &sdf::path("/Model.size")?)?);
        assert!(!clips.manifest_declares(&graph.read_view(), Some(&first), &sdf::path("/Model.absent")?)?);

        // Re-authoring the set supersedes the manifest — an edit that only
        // moves an activation time, or one that only changes the clip-internal
        // prim path — and frees the one it replaces, so an editing session does
        // not accumulate a layer per edit.
        let mut retimed = resolved.clone();
        retimed.set.active = vec![(0.0, 0), (5.0, 1)];

        // A fork reads the manifest, and one it generates for another set
        // supersedes nothing here.
        let mut fork = clips.fork();
        let id = |clips: &mut ClipCache, set| {
            clips.manifest_id(&graph.read_view(), &mut Diagnostics::default(), set, &model)
        };
        assert_eq!(id(&mut fork, &resolved)?.as_deref(), Some(&*first));
        assert_ne!(id(&mut fork, &retimed)?.as_deref(), Some(&*first));
        assert_eq!(id(&mut clips, &resolved)?.as_deref(), Some(&*first));
        assert_eq!(clips.manifests.by_id.len(), layers);

        let second = clips
            .manifest_id(&graph.read_view(), &mut Diagnostics::default(), &retimed, &model)?
            .expect("synthesized");
        assert_ne!(second, first);
        assert!(!clips.manifests.by_id.contains_key(&first));
        assert_eq!(clips.manifests.by_id.len(), layers);

        let mut repathed = retimed.clone();
        repathed.set.prim_path = sdf::path("/Other")?;
        let third = clips
            .manifest_id(&graph.read_view(), &mut Diagnostics::default(), &repathed, &model)?
            .expect("synthesized");
        assert_ne!(third, second);
        assert!(!clips.manifests.by_id.contains_key(&second));
        assert_eq!(clips.manifests.by_id.len(), layers);

        // Two prims naming the same clip-internal prim path hold separate
        // manifests: the memo is keyed by the prim carrying the set, so their
        // lookups cannot evict one another.
        let other_prim = sdf::path("/Other")?;
        let mut elsewhere = resolved.clone();
        elsewhere.set.asset_paths = vec![AssetPath::new("./clip1.usda")];
        elsewhere.set.active = vec![(0.0, 0)];
        let mine = clips
            .manifest_id(&graph.read_view(), &mut Diagnostics::default(), &resolved, &model)?
            .expect("synthesized");
        let theirs = clips
            .manifest_id(&graph.read_view(), &mut Diagnostics::default(), &elsewhere, &other_prim)?
            .expect("synthesized");
        assert_ne!(mine, theirs);
        assert_eq!(
            clips
                .manifest_id(&graph.read_view(), &mut Diagnostics::default(), &resolved, &model)?
                .as_deref(),
            Some(&*mine)
        );
        assert_eq!(
            clips
                .manifest_id(&graph.read_view(), &mut Diagnostics::default(), &elsewhere, &other_prim)?
                .as_deref(),
            Some(&*theirs)
        );
        Ok(())
    }

    /// Builds a `double2[]` knot list (`active` / `times`) from `(x, y)` pairs.
    fn knots(pairs: &[(f64, f64)]) -> Vec<gf::Vec2d> {
        pairs.iter().map(|&(x, y)| gf::vec2d(x, y)).collect()
    }

    // Template hash substitution (clipsAPI.h doc examples).

    #[test]
    fn hash_substitution_integer() {
        // foo.##.usd  @ 12  => foo.12.usd
        assert_eq!(HashPattern::parse("foo.##.usd").unwrap().format(12.0), "foo.12.usd");
        // foo.###.usd @ 12  => foo.012.usd
        assert_eq!(HashPattern::parse("foo.###.usd").unwrap().format(12.0), "foo.012.usd");
        // foo.#.usd   @ 333 => foo.333.usd
        assert_eq!(HashPattern::parse("foo.#.usd").unwrap().format(333.0), "foo.333.usd");
        // Fractional clip times truncate toward zero, not round:
        // foo.#.usd @ 1.6 => foo.1.usd.
        assert_eq!(HashPattern::parse("foo.#.usd").unwrap().format(1.6), "foo.1.usd");
    }

    #[test]
    fn hash_substitution_subinteger() {
        // foo.#.###.usd @ 1.15 => foo.1.150.usd
        assert_eq!(
            HashPattern::parse("foo.#.###.usd").unwrap().format(1.15),
            "foo.1.150.usd"
        );
        // foo.#.##.usd  @ 1.1  => foo.1.10.usd
        assert_eq!(HashPattern::parse("foo.#.##.usd").unwrap().format(1.1), "foo.1.10.usd");
    }

    #[test]
    fn hash_pattern_rejects_three_groups() {
        assert!(HashPattern::parse("foo.#.#.#.usd").is_none());
        assert!(HashPattern::parse("foo.usd").is_none());
    }

    #[test]
    fn template_expands_to_explicit_clip_set() {
        let mut set = named_set();
        set.insert(
            keys::TEMPLATE_ASSET_PATH.to_string(),
            Value::AssetPath("clip.##.usd".into()),
        );
        set.insert(keys::TEMPLATE_START_TIME.to_string(), Value::Double(101.0));
        set.insert(keys::TEMPLATE_END_TIME.to_string(), Value::Double(103.0));
        set.insert(keys::TEMPLATE_STRIDE.to_string(), Value::Double(1.0));

        let parsed = ClipSet::parse_set("default", &set).expect("template set");
        assert_eq!(
            parsed.asset_paths,
            vec![
                "clip.101.usd".to_string(),
                "clip.102.usd".to_string(),
                "clip.103.usd".to_string()
            ],
        );
        assert_eq!(parsed.active, vec![(101.0, 0), (102.0, 1), (103.0, 2)]);
        assert_eq!(parsed.times, knots(&[(101.0, 101.0), (102.0, 102.0), (103.0, 103.0)]));
    }

    #[test]
    fn template_active_offset_shifts_active_times() {
        let mut set = named_set();
        set.insert(
            keys::TEMPLATE_ASSET_PATH.to_string(),
            Value::AssetPath("c.#.usd".into()),
        );
        set.insert(keys::TEMPLATE_START_TIME.to_string(), Value::Double(0.0));
        set.insert(keys::TEMPLATE_END_TIME.to_string(), Value::Double(2.0));
        set.insert(keys::TEMPLATE_STRIDE.to_string(), Value::Double(1.0));
        set.insert(keys::TEMPLATE_ACTIVE_OFFSET.to_string(), Value::Double(-0.5));

        let parsed = ClipSet::parse_set("default", &set).expect("template set");
        // Active stage times shift by the offset; `times` keeps the clip-time
        // knots plus boundary knots expanded by |offset| at each end.
        assert_eq!(parsed.active, vec![(-0.5, 0), (0.5, 1), (1.5, 2)]);
        assert_eq!(
            parsed.times,
            knots(&[(-0.5, -0.5), (0.0, 0.0), (1.0, 1.0), (2.0, 2.0), (2.5, 2.5)])
        );
    }

    #[test]
    fn template_rejects_invalid_metadata() {
        let base = |off: f64, stride: f64| {
            let mut set = named_set();
            set.insert(
                keys::TEMPLATE_ASSET_PATH.to_string(),
                Value::AssetPath("c.#.usd".into()),
            );
            set.insert(keys::TEMPLATE_START_TIME.to_string(), Value::Double(0.0));
            set.insert(keys::TEMPLATE_END_TIME.to_string(), Value::Double(2.0));
            set.insert(keys::TEMPLATE_STRIDE.to_string(), Value::Double(stride));
            set.insert(keys::TEMPLATE_ACTIVE_OFFSET.to_string(), Value::Double(off));
            set
        };
        // |activeOffset| > stride is rejected (spec 12.3.4.1.3).
        assert!(ClipSet::parse_set("default", &base(2.0, 1.0)).is_none());
        // Non-positive stride is rejected.
        assert!(ClipSet::parse_set("default", &base(0.0, 0.0)).is_none());
    }

    /// An activation that cannot name a clip rejects the whole set, as C++
    /// does. Dropping just that entry would silently widen the preceding clip
    /// over the window, and a bare `as usize` would land a negative or NaN
    /// index on clip 0 — both serve a clip the author never scheduled there.
    #[test]
    fn active_rejects_unusable_index() {
        let parse = |active: Vec<gf::Vec2d>| {
            let mut set = named_set();
            set.insert(
                keys::ASSET_PATHS.to_string(),
                Value::AssetPathVec(vec!["a.usd".into(), "b.usd".into()].into()),
            );
            set.insert(keys::ACTIVE.to_string(), Value::Vec2dVec(active.into()));
            ClipSet::parse_set("default", &set)
        };

        assert_eq!(
            parse(knots(&[(0.0, 0.0), (10.0, 1.0)])).expect("valid set").active,
            vec![(0.0, 0), (10.0, 1)]
        );
        // Past the end, negative, fractional, NaN index, and a NaN stage time.
        assert!(parse(knots(&[(0.0, 0.0), (5.0, 7.0)])).is_none());
        assert!(parse(knots(&[(0.0, 0.0), (5.0, -1.0)])).is_none());
        assert!(parse(knots(&[(0.0, 0.0), (5.0, 0.5)])).is_none());
        assert!(parse(vec![gf::vec2d(0.0, f64::NAN)]).is_none());
        assert!(parse(vec![gf::vec2d(f64::NAN, 0.0)]).is_none());
    }

    /// Two clips active from one start time, or three `times` entries at one
    /// stage time, reject the set, as C++ `_ValidateClipFields` does; two
    /// entries at one stage time are a jump discontinuity and stay.
    #[test]
    fn schedule_rejects_duplicates() {
        let parse = |active: Vec<gf::Vec2d>, times: Vec<gf::Vec2d>| {
            let mut set = named_set();
            set.insert(
                keys::ASSET_PATHS.to_string(),
                Value::AssetPathVec(vec!["a.usd".into(), "b.usd".into()].into()),
            );
            set.insert(keys::ACTIVE.to_string(), Value::Vec2dVec(active.into()));
            set.insert(keys::TIMES.to_string(), Value::Vec2dVec(times.into()));
            ClipSet::parse_set("default", &set)
        };
        let active = knots(&[(0.0, 0.0), (10.0, 1.0)]);

        assert!(parse(knots(&[(0.0, 0.0), (0.0, 1.0)]), Vec::new()).is_none());
        assert!(parse(active.clone(), knots(&[(10.0, 10.0), (10.0, 0.0)])).is_some());
        assert!(parse(active, knots(&[(10.0, 10.0), (10.0, 0.0), (10.0, 5.0)])).is_none());
    }

    #[test]
    fn explicit_asset_paths_win_over_template() {
        let mut set = named_set();
        set.insert(
            keys::ASSET_PATHS.to_string(),
            Value::AssetPathVec(vec!["explicit.usd".into()].into()),
        );
        set.insert(
            keys::TEMPLATE_ASSET_PATH.to_string(),
            Value::AssetPath("c.#.usd".into()),
        );
        set.insert(keys::TEMPLATE_START_TIME.to_string(), Value::Double(0.0));
        set.insert(keys::TEMPLATE_END_TIME.to_string(), Value::Double(2.0));
        set.insert(keys::TEMPLATE_STRIDE.to_string(), Value::Double(1.0));

        let parsed = ClipSet::parse_set("default", &set).expect("explicit set");
        assert_eq!(parsed.asset_paths, vec!["explicit.usd".to_string()]);
    }

    /// The metadata of a clip set that names its prim and nothing else.
    fn named_set() -> HashMap<String, Value> {
        HashMap::from([(keys::PRIM_PATH.to_string(), Value::String("/P".into()))])
    }

    fn clip_set(active: Vec<(f64, usize)>, times: Vec<gf::Vec2d>) -> ClipSet {
        ClipSet {
            name: "default".into(),
            prim_path: Path::new("/P").unwrap(),
            manifest_asset: None,
            asset_paths: Vec::new(),
            active,
            times,
            interpolate_missing: false,
        }
    }

    #[test]
    fn active_clip_ranges() {
        // active = [(0,0),(1,1),(2,2)] (spec 12.3.4.3 example).
        let cs = clip_set(vec![(0.0, 0), (1.0, 1), (2.0, 2)], vec![]);
        assert_eq!(cs.active_entry(-5.0).map(|(_, i)| i), Some(0)); // before first → first
        assert_eq!(cs.active_entry(0.0).map(|(_, i)| i), Some(0));
        assert_eq!(cs.active_entry(1.5).map(|(_, i)| i), Some(1));
        assert_eq!(cs.active_entry(2.0).map(|(_, i)| i), Some(2));
        assert_eq!(cs.active_entry(100.0).map(|(_, i)| i), Some(2)); // after last → last
    }

    #[test]
    fn active_clip_empty() {
        assert_eq!(clip_set(vec![], vec![]).active_entry(0.0), None);
    }

    #[test]
    fn map_times_linear() {
        // times = [(0,1),(1,2),(2,3)] (spec 12.3.4.4 example).
        let cs = clip_set(vec![], knots(&[(0.0, 1.0), (1.0, 2.0), (2.0, 3.0)]));
        assert_eq!(cs.map_stage_to_clip(0.0), 1.0);
        assert_eq!(cs.map_stage_to_clip(1.0), 2.0);
        assert_eq!(cs.map_stage_to_clip(1.5), 2.5); // interpolated
        assert_eq!(cs.map_stage_to_clip(-3.0), 1.0); // clamp low
        assert_eq!(cs.map_stage_to_clip(9.0), 3.0); // clamp high
    }

    #[test]
    fn map_times_identity() {
        // No times authored → stage time passes through.
        assert_eq!(clip_set(vec![], vec![]).map_stage_to_clip(7.5), 7.5);
    }

    #[test]
    fn stage_times_identity() {
        // Two clips, identity timing: each clip's in-clip samples are stage
        // times, clamped to that clip's active interval, plus the boundaries.
        let cs = clip_set(vec![(0.0, 0), (10.0, 1)], vec![]);
        // clip 0 authors {0,5,12} (12 is outside its [0,10) interval); clip 1
        // {10,15}.
        let times = cs.stage_sample_times(&[vec![0.0, 5.0, 12.0], vec![10.0, 15.0]]);
        assert_eq!(times, vec![0.0, 5.0, 10.0, 15.0]);
    }

    #[test]
    fn stage_times_empty_window_boundary() {
        // An active clip authoring no samples still reports the boundary where
        // it becomes active: clip 1's window opens at stage 10, a value-change
        // point (the active clip switches there), so 10 is reported alongside
        // clip 0's samples.
        let cs = clip_set(vec![(0.0, 0), (10.0, 1)], vec![]);
        let times = cs.stage_sample_times(&[vec![0.0, 5.0], vec![]]);
        assert_eq!(times, vec![0.0, 5.0, 10.0]);
    }

    #[test]
    fn stage_times_linear_timing() {
        // times maps stage→clip as clip = stage/2, so a clip time maps back to
        // stage 2*clip. Boundary 0 and timing knots {0,10} join the mapped
        // sample stage times {0,5,10}.
        let cs = clip_set(vec![(0.0, 0)], knots(&[(0.0, 0.0), (10.0, 5.0)]));
        let times = cs.stage_sample_times(&[vec![0.0, 2.5, 5.0]]);
        assert_eq!(times, vec![0.0, 5.0, 10.0]);
    }

    #[test]
    fn stage_times_jump() {
        // times = [(0,0),(16,16),(16,0),(32,16)] loops two clips at stage 16.
        // The earlier knot of the jump lists just before it, inside the first
        // clip's window, and no clip time maps through the jump itself.
        let cs = clip_set(
            vec![(0.0, 0), (16.0, 1)],
            knots(&[(0.0, 0.0), (16.0, 16.0), (16.0, 0.0), (32.0, 16.0)]),
        );
        let times = cs.stage_sample_times(&[vec![5.0], vec![3.0]]);
        assert_eq!(times, vec![0.0, 5.0, 16.0 - JUMP_STEP, 16.0, 19.0, 32.0]);
    }

    #[test]
    fn stage_times_before_first_active() {
        // The first clip is active from -∞ (matches active_entry), so a sample
        // mapping before its activation time is still reported — alongside the
        // activation time itself, which every clip contributes.
        let cs = clip_set(vec![(10.0, 0)], vec![]);
        let times = cs.stage_sample_times(&[vec![5.0, 15.0]]);
        assert_eq!(times, vec![5.0, 10.0, 15.0]);
    }

    #[test]
    fn stage_times_no_active() {
        // No active entries → no clip is scheduled → no sample times.
        assert!(
            clip_set(vec![], vec![])
                .stage_sample_times(&[vec![0.0, 1.0]])
                .is_empty()
        );
    }

    #[test]
    fn map_times_jump_discontinuity() {
        // times = [(0,0),(10,10),(10,25),(20,35)] (spec 12.3.4.8).
        // [0,10): first clip [0,10); [10,20]: second clip [25,35].
        let cs = clip_set(vec![], knots(&[(0.0, 0.0), (10.0, 10.0), (10.0, 25.0), (20.0, 35.0)]));
        assert_eq!(cs.map_stage_to_clip(5.0), 5.0);
        assert!((cs.map_stage_to_clip(9.999) - 9.999).abs() < 1e-6); // left of jump
        assert_eq!(cs.map_stage_to_clip(10.0), 25.0); // at jump → "at and after"
        assert_eq!(cs.map_stage_to_clip(15.0), 30.0); // second segment
        assert_eq!(cs.map_stage_to_clip(20.0), 35.0);
    }

    #[test]
    fn map_times_initial_jump() {
        // At a duplicated first stage time, the right-hand entry applies
        // exactly at the jump.
        let cs = clip_set(vec![], knots(&[(0.0, 0.0), (0.0, 25.0), (10.0, 35.0)]));
        assert_eq!(cs.map_stage_to_clip(-1.0), 0.0);
        assert_eq!(cs.map_stage_to_clip(0.0), 25.0);
        assert_eq!(cs.map_stage_to_clip(5.0), 30.0);
    }

    #[test]
    fn map_times_looping() {
        // times = [(0,0),(25,25),(25,0),(50,25)] — 25 frames looped twice.
        let cs = clip_set(vec![], knots(&[(0.0, 0.0), (25.0, 25.0), (25.0, 0.0), (50.0, 25.0)]));
        assert_eq!(cs.map_stage_to_clip(20.0), 20.0);
        assert_eq!(cs.map_stage_to_clip(45.0), 20.0); // one loop later → same clip time
    }

    /// Parses a clip set from a real USDA `clips` metadata opinion, mirroring
    /// the spec 12.3.4.1.2.4 example.
    #[test]
    fn parse_explicit_from_usda() {
        use crate::sdf::AbstractData;

        let parsed = sdf::usda::parser::Parser::new(
            r#"#usda 1.0
def Xform "Geo" (
    clips = {
        dictionary default = {
            double2[] active = [(0, 0), (1, 1), (2, 2)]
            asset[] assetPaths = [@./quad_1.usda@, @./quad_2.usda@, @./quad_3.usda@]
            asset manifestAssetPath = @./manifest.usda@
            string primPath = "/Geo"
            double2[] times = [(0, 1), (1, 2), (2, 3)]
        }
    }
)
{
}
"#,
        )
        .parse()
        .expect("parse usda");
        let data = sdf::Data::from_specs(parsed);

        let clips = data
            .try_field(&Path::new("/Geo").unwrap(), "clips")
            .expect("try_field")
            .expect("clips authored")
            .into_owned();

        let sets = ClipSet::parse(&clips, None);
        assert_eq!(sets.len(), 1);
        let cs = &sets[0];
        assert_eq!(cs.name, "default");
        assert_eq!(cs.prim_path, Path::new("/Geo").unwrap());
        assert_eq!(cs.manifest_asset.as_deref(), Some("./manifest.usda"));
        assert_eq!(cs.asset_paths, vec!["./quad_1.usda", "./quad_2.usda", "./quad_3.usda"]);
        assert_eq!(cs.active, vec![(0.0, 0), (1.0, 1), (2.0, 2)]);
        assert_eq!(cs.times, knots(&[(0.0, 1.0), (1.0, 2.0), (2.0, 3.0)]));
    }
}
