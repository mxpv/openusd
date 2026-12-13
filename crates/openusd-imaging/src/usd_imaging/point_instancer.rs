//! The `instancerTopology` of `PointInstancer` prims, as UsdImaging's
//! `UsdImagingDataSourcePointInstancerTopology`:
//!
//! - `prototypes`: the prototypes relationship's forwarded targets; when the
//!   prim authors `inactiveIds`, its (unforwarded) targets without the
//!   prototypes whose every instance is inactive;
//! - `instanceIndices`: `protoIndices` flipped, one array per prototype index
//!   up to the largest one used, without the fully inactive prototypes'
//!   entries; inactive instances stay;
//! - `mask`: USD's `ComputeMaskAtTime`, `false` for inactive and invisible
//!   ids, empty when nothing is masked.
//!
//! The instance positions, rotations and scales reach `primvars` as
//! `hydra:instance*`.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use openusd::tf;
use openusd::usd;
use openusd::vt;
use openusd_schemas::geom::{PointInstancer, PrimMetadata};

use crate::hd::data_source::retained::value;
use crate::hd::data_source::{Container, DataSource, Sampled, Vector};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::instancing as t;
use crate::hd::tokens::prim_type;
use crate::usd_imaging::adapter::Adapter;
use crate::usd_imaging::{Globals, PrimContext};

/// The adapter of `PointInstancer` prims.
pub struct PointInstancerAdapter;

impl Adapter for PointInstancerAdapter {
    fn prim_type(&self, _ctx: &PrimContext) -> tf::Token {
        tf::Token::from(prim_type::INSTANCER)
    }

    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(t::INSTANCER_TOPOLOGY)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        if name == t::INSTANCER_TOPOLOGY {
            Some(DataSource::Container(Rc::new(Topology(ctx.clone()))))
        } else {
            None
        }
    }

    /// As `UsdImagingDataSourcePointInstancerPrim::Invalidate`: `prototypes`
    /// dirties the whole topology, `protoIndices` its `instanceIndices`,
    /// `invisibleIds` its `mask`. `inactiveIds` is metadata, a plugin field,
    /// whose edit resyncs the prim.
    ///
    /// Two dependencies UsdImaging does not track dirty here too. The mask
    /// places the invisible ids through `ids`, and an `ids` edit dirties it.
    /// Where the prim has `inactiveIds`, the pruned `prototypes` and
    /// `instanceIndices` follow `protoIndices` and `ids`, and an edit to
    /// either dirties the whole topology. UsdImaging dirties only
    /// `instanceIndices` for `protoIndices` and nothing for `ids`, which
    /// leaves its `prototypes` stale beside the indices.
    fn invalidate(&self, ctx: &PrimContext, name: &str) -> LocatorSet {
        let pruned = || ctx.prim().is_some_and(|p| p.inactive_ids().ok().flatten().is_some());
        let topology = || LocatorSet::from(Locator::new([t::INSTANCER_TOPOLOGY]));
        match name {
            "prototypes" => topology(),
            "protoIndices" | "ids" if pruned() => topology(),
            "protoIndices" => LocatorSet::from(Locator::new([t::INSTANCER_TOPOLOGY, t::INSTANCE_INDICES])),
            "invisibleIds" | "ids" => LocatorSet::from(Locator::new([t::INSTANCER_TOPOLOGY, t::MASK])),
            _ => LocatorSet::new(),
        }
    }
}

/// `instanceIndices`: one array per prototype index up to the largest one
/// `protoIndices` uses, empty for the indices it skips, without the
/// `pruned` ones.
///
/// UsdImaging allocates every array (`resize(protoIndex + 1)`), so a stray
/// huge index (2 000 000 000) exhausts memory. Only the arrays used are kept,
/// the skipped ones answered empty, which reads the same.
struct InstanceIndices {
    /// Prototype index to its instances, for the indices used.
    used: BTreeMap<usize, Vec<i32>>,
    /// The largest index used, plus one.
    count: usize,
    /// The fully inactive prototype indices, left out, ascending.
    pruned: Vec<usize>,
}

impl Vector for InstanceIndices {
    fn len(&self) -> usize {
        self.count - self.pruned.len()
    }

    fn get(&self, index: usize) -> Option<DataSource> {
        if index >= self.len() {
            return None;
        }
        // The `index`-th prototype index that is not pruned. The pruned index
        // `pruned[j]` has `pruned[j] - j` kept ones below it, and the `index`-th
        // kept one lies above every pruned index with at most `index` below.
        let (mut lo, mut hi) = (0, self.pruned.len());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.pruned[mid] - mid <= index {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let k = index + lo;
        Some(value(vt::Value::IntVec(
            self.used.get(&k).cloned().unwrap_or_default().into(),
        )))
    }
}

/// `mask` (`UsdImagingDataSourcePointInstancerMask`): USD's
/// `ComputeMaskAtTime` at the index's time when the value is read.
struct Mask {
    instancer: PointInstancer,
    globals: Rc<Globals>,
}

impl Sampled for Mask {
    fn value(&self, _offset: f32) -> Option<vt::Value> {
        let mask = self.instancer.mask_at(self.globals.time(), None).unwrap_or_default();
        Some(vt::Value::BoolVec(mask.into()))
    }

    fn sample_times(&self, _start: f32, _end: f32) -> Option<Vec<f32>> {
        None
    }
}

/// `instancerTopology`, each member read when asked for.
struct Topology(PrimContext);

impl Container for Topology {
    fn names(&self) -> Vec<tf::Token> {
        [t::PROTOTYPES, t::INSTANCE_INDICES, t::MASK]
            .map(tf::Token::from)
            .to_vec()
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        let ctx = &self.0;
        let prim = ctx.prim()?;
        let time = ctx.globals.time();
        let read = |name: &str| ints(prim.attribute(name).get_at::<vt::Value>(time).ok().flatten());
        let flag = |attributes: &[&str], member: &str| {
            for attribute in attributes {
                ctx.flag_if_varying(
                    &prim.attribute(*attribute),
                    Locator::new([t::INSTANCER_TOPOLOGY, member]),
                );
            }
        };
        match name.as_str() {
            t::PROTOTYPES => {
                let relationship = prim.relationship("prototypes");
                let Some(inactive) = inactive_ids(&prim) else {
                    let targets = relationship.forwarded_targets().unwrap_or_default();
                    return Some(value(vt::Value::PathVec(targets)));
                };
                // The pruned list follows `protoIndices` and `ids`.
                flag(&["protoIndices", "ids"], t::PROTOTYPES);
                let targets = relationship.targets().unwrap_or_default();
                let pruned = fully_inactive(&inactive, &read("protoIndices"), &read("ids"), targets.len());
                let kept = match pruned {
                    None => relationship.forwarded_targets().unwrap_or_default(),
                    Some(pruned) => targets
                        .into_iter()
                        .enumerate()
                        .filter(|(k, _)| !pruned.contains(k))
                        .map(|(_, target)| target)
                        .collect(),
                };
                Some(value(vt::Value::PathVec(kept)))
            }
            t::INSTANCE_INDICES => {
                let inactive = inactive_ids(&prim);
                flag(&["protoIndices"], t::INSTANCE_INDICES);
                let proto_indices = read("protoIndices");
                // [0, 1, 0] gives 0: [0, 2], 1: [1].
                let mut used: BTreeMap<usize, Vec<i32>> = BTreeMap::new();
                for (i, &k) in proto_indices.iter().enumerate() {
                    let (Ok(k), Ok(i)) = (usize::try_from(k), i32::try_from(i)) else {
                        continue;
                    };
                    used.entry(k).or_default().push(i);
                }
                let count = used.last_key_value().map_or(0, |(k, _)| k.saturating_add(1));
                let pruned = match inactive {
                    // Pruned, the indices also follow `ids`.
                    Some(inactive) => {
                        flag(&["ids"], t::INSTANCE_INDICES);
                        fully_inactive(&inactive, &proto_indices, &read("ids"), count)
                            .unwrap_or_default()
                            .into_iter()
                            .collect()
                    }
                    None => Vec::new(),
                };
                Some(DataSource::Vector(Rc::new(InstanceIndices { used, count, pruned })))
            }
            t::MASK => {
                // The mask places the invisible ids through `ids`.
                flag(&["invisibleIds", "ids"], t::MASK);
                Some(DataSource::Sampled(Rc::new(Mask {
                    instancer: PointInstancer::from_prim_unchecked(prim),
                    globals: ctx.globals.clone(),
                })))
            }
            _ => None,
        }
    }
}

/// An `int[]` or `int64[]` value as 64-bit ints, empty for any other.
fn ints(value: Option<vt::Value>) -> Vec<i64> {
    match value {
        Some(vt::Value::IntVec(v)) => v.iter().map(|&id| i64::from(id)).collect(),
        Some(vt::Value::Int64Vec(v)) => v.into(),
        _ => Vec::new(),
    }
}

/// The ids `inactiveIds` deactivates, `None` when it names none: as
/// UsdImaging, the explicit items of the composed list op, whose opinions
/// the stage folds into one explicit list.
fn inactive_ids(prim: &usd::Prim) -> Option<BTreeSet<i64>> {
    let inactive: BTreeSet<i64> = match prim.inactive_ids().ok()?? {
        vt::Value::Int64ListOp(op) => op.explicit_items().iter().copied().collect(),
        _ => return None,
    };
    (!inactive.is_empty()).then_some(inactive)
}

/// Which of `count` prototypes have every one of their instances in
/// `inactive` (UsdImaging's `_ComputeFullyInactiveProtoMask`), or `None`
/// when none is.
///
/// UsdImaging counts into arrays of `count` entries; this counts only the
/// prototype indices used, as `count` follows the largest `protoIndices`
/// value for `instanceIndices`, which a stray index makes huge.
fn fully_inactive(
    inactive: &BTreeSet<i64>,
    proto_indices: &[i64],
    ids: &[i64],
    count: usize,
) -> Option<BTreeSet<usize>> {
    // Prototype index to (instances, inactive instances).
    let mut counts: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
    for (i, &k) in proto_indices.iter().enumerate() {
        let Some(k) = usize::try_from(k).ok().filter(|k| *k < count) else {
            continue;
        };
        let id = if ids.is_empty() {
            i64::try_from(i).unwrap_or(i64::MAX)
        } else {
            ids.get(i).copied().unwrap_or(i64::MAX)
        };
        let entry = counts.entry(k).or_default();
        entry.0 += 1;
        if inactive.contains(&id) {
            entry.1 += 1;
        }
    }
    let pruned: BTreeSet<usize> = counts
        .into_iter()
        .filter(|(_, (total, inactive))| total == inactive)
        .map(|(k, _)| k)
        .collect();
    (!pruned.is_empty()).then_some(pruned)
}
