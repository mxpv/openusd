//! Hydra parity: UsdImaging's chain over a corpus of scenes, against what
//! C++ UsdImaging and Hydra (OpenUSD 26.08) give.
//!
//! `fixtures/hydra` holds, for each scene of its corpus, an edit script and
//! two baselines that C++ wrote (`hydradump.cpp`, see its `README.md`): the
//! prims, their types and, in `read` mode, every data source; then the
//! notices each edit gives, and the index again after the edits. This test
//! builds the same chain over the same stage, applies the same edits,
//! writes the same dump, and normalizes it as the baselines were
//! ([`normalize`]): each must come out byte for byte as the baseline,
//! but for the differences [`KNOWN`] lists, which must still differ.
//!
//! `HYDRA_PARITY_BLESS=<dir>` rewrites the baselines from the C++ dumps
//! `generate.sh` wrote in `<dir>`, and `HYDRA_PARITY_WRITE=<dir>` writes
//! this side's normalized dumps there, for a diff.

#![allow(clippy::unwrap_used)]

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use common::{Notice, RecordingObserver};
use openusd::sdf::{self, AbstractData};
use openusd::tf::Token;
use openusd::usd::{InitialLoadSet, Stage, TimeCode};
use openusd::vt::Value;
use openusd_imaging::hd::data_source::DataSource;
use openusd_imaging::hd::{DependencyForwardingSceneIndex, MergingSceneIndex, SceneIndex};
use openusd_imaging::hdsi::LightLinkingSceneIndex;
use openusd_imaging::usd_imaging::{StageSceneIndex, chain};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// An edit to the transform of a prototype's source, the prim its instances
/// reference: openusd-imaging dirties the propagated prototype root's
/// `xform`, where Hydra sends nothing for it.
const SOURCE: &str = "an edit to a prototype's source transform";

/// An instance made non-instanceable: openusd's notices resync every
/// instance of its prototype, where USD's name the prototype's prims removed,
/// so the index adds the group, its instancer and the remaining instances
/// again; and after it, Hydra keeps the remaining instance's
/// `instance/instanceIndex`, which its instancer's topology renumbers.
const INSTANCEABLE: &str = "an instance made non-instanceable";

/// openusd interpolates between time samples as `a + (b - a) * t`, C++
/// `GfLerp` as `(1 - t) * a + t * b`: the last bits differ.
const LERP: &str = "time samples interpolated";

/// A root layer whose `timeCodesPerSecond` is 0 or negative: openusd and USD
/// map its sublayer's time samples differently.
const TIME_CODES: &str = "a timeCodesPerSecond of 0 or less";

/// A rotation decomposed from a matrix (`geomXformVectors`) with a zero of
/// another sign.
const ROTATION: &str = "a decomposed rotation's signed zero";

/// The differences from C++ that remain, each a unit of a scene's dump
/// that does not match its baseline, and why: `static <prim>` or
/// `final <prim>`, a prim's type and data before or after the edits; `none
/// <edit>` or `read <edit>`, the notices of the edit on that line of the
/// script in either mode.
const KNOWN: &[(&str, &str, &str)] = &[
    ("chain_1", "none 0", SOURCE),
    ("chain_1", "read 0", SOURCE),
    ("draw_mode_2", "none 0", SOURCE),
    ("draw_mode_2", "read 0", SOURCE),
    ("instance_proxy_path_translation_0", "none 0", SOURCE),
    ("instance_proxy_path_translation_0", "read 0", SOURCE),
    ("native_instancing_3", "none 0", SOURCE),
    ("native_instancing_3", "read 0", SOURCE),
    ("native_instancing_6", "none 0", SOURCE),
    ("native_instancing_6", "read 0", SOURCE),
    ("points_1", "none 0", SOURCE),
    ("points_1", "read 0", SOURCE),
    ("prim_info_1", "none 0", SOURCE),
    ("prim_info_1", "read 0", SOURCE),
    ("rerooting_0", "none 0", SOURCE),
    ("rerooting_0", "read 0", SOURCE),
    ("stage_5", "none 0", SOURCE),
    ("stage_5", "read 0", SOURCE),
    ("chain_1", "none 14", INSTANCEABLE),
    ("chain_1", "read 14", INSTANCEABLE),
    ("draw_mode_2", "final /set/b", INSTANCEABLE),
    ("draw_mode_2", "none 9", INSTANCEABLE),
    ("draw_mode_2", "read 9", INSTANCEABLE),
    ("instance_proxy_path_translation_0", "none 10", INSTANCEABLE),
    ("instance_proxy_path_translation_0", "read 10", INSTANCEABLE),
    ("native_instancing_3", "final /world/b", INSTANCEABLE),
    ("native_instancing_3", "none 9", INSTANCEABLE),
    ("native_instancing_3", "read 9", INSTANCEABLE),
    ("native_instancing_4", "final /asset/i1", INSTANCEABLE),
    ("native_instancing_4", "none 9", INSTANCEABLE),
    ("native_instancing_4", "read 9", INSTANCEABLE),
    ("native_instancing_6", "final /world/t1", INSTANCEABLE),
    ("native_instancing_6", "none 9", INSTANCEABLE),
    ("native_instancing_6", "read 9", INSTANCEABLE),
    ("native_instancing_7", "final /world/i1", INSTANCEABLE),
    ("native_instancing_7", "none 9", INSTANCEABLE),
    ("native_instancing_7", "read 9", INSTANCEABLE),
    ("point_instancing_5", "none 10", INSTANCEABLE),
    ("point_instancing_5", "read 10", INSTANCEABLE),
    ("points_1", "final /b", INSTANCEABLE),
    ("points_1", "none 10", INSTANCEABLE),
    ("points_1", "read 10", INSTANCEABLE),
    ("prim_info_1", "none 3", INSTANCEABLE),
    ("prim_info_1", "read 3", INSTANCEABLE),
    ("rerooting_0", "final /world/b", INSTANCEABLE),
    ("rerooting_0", "none 11", INSTANCEABLE),
    ("rerooting_0", "read 11", INSTANCEABLE),
    ("stage_5", "none 9", INSTANCEABLE),
    ("stage_5", "read 9", INSTANCEABLE),
    (
        "test_assets_USDZ_InterpolationTest_InterpolationTest.usdz",
        "final /InterpolationTest/Geom/Cube_001",
        LERP,
    ),
    (
        "test_assets_USDZ_InterpolationTest_InterpolationTest.usdz",
        "final /InterpolationTest/Geom/Cube_009",
        LERP,
    ),
    (
        "test_assets_foundation_stage_configuration_timeCodesPerSecond_timeCodesPerSecond_-1.usda",
        "final /World/animatedCube",
        TIME_CODES,
    ),
    (
        "test_assets_foundation_stage_configuration_timeCodesPerSecond_timeCodesPerSecond_0.usda",
        "final /World/animatedCube",
        TIME_CODES,
    ),
    (
        "test_assets_RoughnessTest_RoughnessTest.usdz",
        "static /Roughness",
        ROTATION,
    ),
];

/// The baselines, the edit scripts and the corpus's own scenes.
fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/hydra")
}

/// One scene of the corpus (`corpus.txt`).
struct Scene {
    name: String,
    path: PathBuf,
    /// Whether the baselines hold each prim's data, or its hash.
    detail: bool,
}

/// The scenes of `corpus.txt`: a name, then `scenes/<file>` under
/// `fixtures/hydra` (with each prim's data written in full) or
/// `usd-wg-assets/<file>` under `vendor` (with its hash).
fn corpus() -> Vec<Scene> {
    let text = fs::read_to_string(fixtures().join("corpus.txt")).unwrap();
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| {
            let (name, file) = line.split_once(' ').unwrap();
            let detail = file.starts_with("scenes/");
            let path = if detail {
                fixtures().join(file)
            } else {
                Path::new(env!("CARGO_WORKSPACE_DIR")).join("vendor").join(file)
            };
            Scene {
                name: name.to_owned(),
                path,
                detail,
            }
        })
        .collect()
}

#[test]
fn hydra_parity() {
    if let Ok(dir) = std::env::var("HYDRA_PARITY_BLESS") {
        bless(Path::new(&dir));
        return;
    }
    let only = std::env::var("HYDRA_PARITY_ONLY").ok();
    let scenes: Vec<Scene> = corpus()
        .into_iter()
        .filter(|scene| only.as_deref().is_none_or(|o| scene.name.contains(o)))
        .collect();
    assert!(!scenes.is_empty(), "no scene to compare");
    // Each scene on a thread of its own: a stage and its scene indices stay
    // on the thread that builds them.
    let next = AtomicUsize::new(0);
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let units: Vec<(String, String, Option<String>)> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                s.spawn(|| {
                    let mut units = Vec::new();
                    while let Some(scene) = scenes.get(next.fetch_add(1, Ordering::Relaxed)) {
                        units.extend(compare(scene));
                    }
                    units
                })
            })
            .collect();
        handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    let mut failures = Vec::new();
    let mut known_seen = BTreeSet::new();
    for (scene, unit, failure) in units {
        if KNOWN.iter().any(|(s, u, _)| *s == scene && *u == unit) {
            known_seen.insert((scene, unit));
        } else if let Some(failure) = failure {
            failures.push(failure);
        }
    }
    if only.is_none() {
        for (scene, unit, reason) in KNOWN {
            if !known_seen.contains(&((*scene).to_owned(), (*unit).to_owned())) {
                failures.push(format!("{scene} {unit}: listed as known ({reason}) but matches C++"));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} differences from C++:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// The units of `scene`'s dumps that differ from its baselines: the scene,
/// the unit and what differs. With `HYDRA_PARITY_WRITE` set, writes the
/// dumps there.
fn compare(scene: &Scene) -> Vec<(String, String, Option<String>)> {
    let edits = fs::read_to_string(fixtures().join("edits").join(format!("{}.txt", scene.name))).unwrap();
    let mut out = Vec::new();
    for mode in ["none", "read"] {
        let ours = normalize(&dump(mode == "read", &scene.path, &edits), scene.detail);
        let baseline = fixtures().join("baselines").join(format!("{}.{mode}.txt", scene.name));
        let theirs = fs::read_to_string(&baseline)
            .unwrap_or_else(|e| panic!("{}: {e}", baseline.display()))
            .replace("\r\n", "\n");
        if let Ok(dir) = std::env::var("HYDRA_PARITY_WRITE") {
            fs::create_dir_all(&dir).unwrap();
            fs::write(Path::new(&dir).join(format!("{}.{mode}.txt", scene.name)), &ours).unwrap();
        }
        for (unit, got, want) in differing_units(mode, &ours, &theirs) {
            let failure = format!("{} {unit}:\n  ours:\n{got}  C++:\n{want}", scene.name);
            out.push((scene.name.clone(), unit, Some(failure)));
        }
    }
    out
}

/// Rewrites each baseline from `dir/<scene>/cpp.<mode>.txt`.
fn bless(dir: &Path) {
    let out = fixtures().join("baselines");
    fs::create_dir_all(&out).unwrap();
    for scene in corpus() {
        for mode in ["none", "read"] {
            let raw = fs::read_to_string(dir.join(&scene.name).join(format!("cpp.{mode}.txt"))).unwrap();
            fs::write(
                out.join(format!("{}.{mode}.txt", scene.name)),
                normalize(&raw, scene.detail),
            )
            .unwrap();
        }
    }
}

// ---------------------------------------------------------------------------
// The dump, as `hydradump.cpp` writes it.

/// The dump of `scene` with `edits` applied, in `read` mode or not.
fn dump(read: bool, scene: &Path, edits: &str) -> String {
    let mut out = String::new();
    if let Err(error) = run(&mut out, read, scene, edits) {
        let _ = writeln!(out, "error {}", one_line(&error.to_string()));
    }
    out
}

fn run(out: &mut String, read: bool, scene: &Path, edits: &str) -> Result<()> {
    // The reference build has no usdMtlx: the stage opens no `.mtlx` document.
    let stage = Stage::builder()
        .schema_registry(openusd_schemas::schema_registry())
        .load(InitialLoadSet::LoadAll)
        .open(scene.to_str().ok_or("a scene path in UTF-8")?)?;
    let index = StageSceneIndex::new();
    // As a render index with the filters hdPrman or arnold-usd add: the
    // filters over the merge first, then the scene added to it.
    let merging = MergingSceneIndex::new();
    let terminal = DependencyForwardingSceneIndex::new(LightLinkingSceneIndex::new(merging.clone()));
    merging.add_input_scene(chain::standard(index.clone()), sdf::Path::abs_root());
    index.set_stage(stage.clone());
    index.apply_pending_updates();
    writeln!(out, "section static")?;
    prototypes(out, &stage)?;
    prims(out, terminal.as_ref(), read);
    let recorder = RecordingObserver::on(terminal.as_ref());
    for (n, line) in edits.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        writeln!(out, "edit {n} {line}")?;
        if let Err(error) = apply(&stage, &index, line) {
            writeln!(out, "editerror {}", one_line(&error.to_string()))?;
        }
        index.apply_pending_updates();
        notices(out, &recorder.take());
        prototypes(out, &stage)?;
    }
    if read {
        writeln!(out, "section final")?;
        prototypes(out, &stage)?;
        prims(out, terminal.as_ref(), true);
    }
    writeln!(out, "end")?;
    Ok(())
}

/// Each USD prototype and the smallest path among its instances.
fn prototypes(out: &mut String, stage: &Stage) -> Result<()> {
    for prototype in stage.prototypes()? {
        let smallest = stage
            .prim(&prototype)?
            .instances()?
            .into_iter()
            .map(|p| p.as_str().to_owned())
            .min()
            .unwrap_or_default();
        writeln!(out, "proto {prototype} {smallest}")?;
    }
    Ok(())
}

/// Every prim under the absolute root, depth first, with its type and, when
/// `read`, every data source.
fn prims(out: &mut String, index: &dyn SceneIndex, read: bool) {
    let mut stack = vec![sdf::Path::abs_root()];
    while let Some(path) = stack.pop() {
        let prim = index.prim(&path);
        let _ = writeln!(out, "prim {path} {}", prim.ty);
        if read && let Some(data) = &prim.data {
            source(out, &path, "", &DataSource::Container(data.clone()));
        }
        let mut children = index.children(&path);
        children.reverse();
        stack.extend(children);
    }
}

fn source(out: &mut String, path: &sdf::Path, locator: &str, data: &DataSource) {
    let join = |name: &str| {
        if locator.is_empty() {
            name.to_owned()
        } else {
            format!("{locator}/{name}")
        }
    };
    match data {
        DataSource::Container(container) => {
            let mut names: Vec<String> = container.names().iter().map(|n| n.as_str().to_owned()).collect();
            names.sort();
            for name in names {
                match container.get(&Token::from(name.as_str())) {
                    Some(child) => source(out, path, &join(&name), &child),
                    None => {
                        let _ = writeln!(out, "ds {path} {} =null", join(&name));
                    }
                }
            }
        }
        DataSource::Vector(vector) => {
            for i in 0..vector.len() {
                let element = join(&format!("[{i}]"));
                match vector.get(i) {
                    Some(child) => source(out, path, &element, &child),
                    None => {
                        let _ = writeln!(out, "ds {path} {element} =null");
                    }
                }
            }
        }
        DataSource::Sampled(sampled) => {
            let _ = match sampled.value(0.0) {
                Some(value) => writeln!(out, "ds {path} {locator} = {}", one_line(&value.to_string())),
                None => writeln!(out, "ds {path} {locator} =none"),
            };
        }
        DataSource::Block => {
            let _ = writeln!(out, "ds {path} {locator} =block");
        }
    }
}

fn notices(out: &mut String, notices: &[Notice]) {
    for notice in notices {
        let _ = match notice {
            Notice::Added(e) => writeln!(out, "added {} {}", e.path, e.ty),
            Notice::Removed(e) => writeln!(out, "removed {}", e.path),
            Notice::Dirtied(e) => {
                let mut locators: Vec<String> = e.locators.iter().map(ToString::to_string).collect();
                locators.sort();
                writeln!(out, "dirtied {} {}", e.path, locators.join(" "))
            }
            Notice::Renamed(e) => writeln!(out, "renamed {} {}", e.old, e.new),
        };
    }
}

/// Applies one line of an edit script (`README.md`), as `hydradump.cpp`
/// does.
fn apply(stage: &Stage, index: &StageSceneIndex, line: &str) -> Result<()> {
    let mut words = line.split_whitespace();
    let op = words.next().unwrap_or_default();
    let target = words.next().ok_or("an edit needs a path")?;
    match op {
        "set" => {
            let ty = words.next().ok_or("set needs a type")?;
            let text = words.collect::<Vec<_>>().join(" ");
            let value = parse_value(ty, &text)?;
            let path = sdf::path(target)?;
            let (prim, name) = path.split_property().ok_or("set needs a property path")?;
            // `UsdPrim::GetAttribute`, created by `CreateAttribute` when
            // nothing defines it, then `Set`.
            let prim = stage.prim(&prim)?;
            let attribute = prim.attribute(name);
            let attribute = if attribute.is_defined()? {
                attribute
            } else {
                prim.create_attribute(name, ty)?
            };
            attribute.set(value)?;
        }
        "define" => {
            let ty = words.next().ok_or("define needs a type")?;
            stage.define_typed_prim(target, ty)?;
        }
        "remove" => {
            // `UsdStage::RemovePrim` fails for a prim the edit target holds
            // no spec of.
            if !stage.remove_prim(target)? {
                return Err("remove failed".into());
            }
        }
        "instanceable" => {
            stage.prim(target)?.set_instanceable(words.next() == Some("true"))?;
        }
        "targets" => {
            let targets = words.map(sdf::path).collect::<std::result::Result<Vec<_>, _>>()?;
            stage.create_relationship(target)?.set_targets(targets)?;
        }
        "time" => index.set_time(TimeCode::new(target.parse()?)),
        _ => return Err(format!("unknown edit {op}").into()),
    }
    Ok(())
}

/// The value `text` holds as an attribute of type `ty`, read through a
/// one-attribute usda layer.
fn parse_value(ty: &str, text: &str) -> Result<Value> {
    let data = sdf::usda::parse(&format!("#usda 1.0\ndef \"X\"\n{{\n    {ty} a = {text}\n}}\n"))?;
    let value = data
        .try_field(&sdf::path("/X.a")?, &Token::from("default"))?
        .ok_or("no value parsed")?;
    Ok(value.into_owned())
}

/// `text` on one line.
fn one_line(text: &str) -> String {
    text.replace('\n', "\\n")
}

// ---------------------------------------------------------------------------
// The normalization, the same for both sides.

/// A dump, parsed.
#[derive(Default)]
struct Dump {
    static_: Section,
    edits: Vec<Edit>,
    final_: Option<Section>,
    errors: Vec<String>,
}

#[derive(Default)]
struct Section {
    protos: Vec<(String, String)>,
    /// Each prim, in order: its path, type and data lines (`locator value`).
    prims: Vec<(String, String, Vec<String>)>,
}

#[derive(Default)]
struct Edit {
    line: String,
    error: Option<String>,
    notices: Vec<String>,
    protos: Vec<(String, String)>,
}

fn parse(raw: &str) -> Dump {
    let mut dump = Dump::default();
    // Where lines go: 0 static, 1 the last edit, 2 final.
    let mut at = 0;
    for line in raw.lines() {
        let (word, rest) = line.split_once(' ').unwrap_or((line, ""));
        let section = match at {
            0 => Some(&mut dump.static_),
            2 => dump.final_.as_mut(),
            _ => None,
        };
        match word {
            "section" if rest == "final" => {
                dump.final_ = Some(Section::default());
                at = 2;
            }
            "section" => at = 0,
            "proto" => {
                let (prototype, instance) = rest.split_once(' ').unwrap_or((rest, ""));
                let entry = (prototype.to_owned(), instance.to_owned());
                match section {
                    Some(section) => section.protos.push(entry),
                    None => dump.edits.last_mut().unwrap().protos.push(entry),
                }
            }
            "prim" => {
                let (path, ty) = rest.split_once(' ').unwrap_or((rest, ""));
                if let Some(section) = section {
                    section.prims.push((path.to_owned(), ty.to_owned(), Vec::new()));
                }
            }
            "ds" => {
                let (_, data) = rest.split_once(' ').unwrap_or((rest, ""));
                if let Some(section) = section
                    && let Some(prim) = section.prims.last_mut()
                {
                    prim.2.push(data.to_owned());
                }
            }
            "edit" => {
                at = 1;
                dump.edits.push(Edit {
                    line: rest.to_owned(),
                    ..Edit::default()
                });
            }
            "editerror" => dump.edits.last_mut().unwrap().error = Some(rest.to_owned()),
            "added" | "removed" | "dirtied" | "renamed" => {
                dump.edits.last_mut().unwrap().notices.push(line.to_owned());
            }
            "end" => {}
            _ => dump.errors.push(line.to_owned()),
        }
    }
    dump
}

/// The locators a light names its categories under.
const LINKS: [&str; 4] = [
    "light/lightLink",
    "light/shadowLink",
    "light/lightFilterLink",
    "light/filterLink",
];

/// Where native instancing propagates its groups of prototypes.
const GROUPS: &str = "/UsdNiPropagatedPrototypes/";

/// The names one side gives things the other names its own way, each
/// renamed after what it stands for.
#[derive(Default)]
struct Names {
    /// A USD prototype (`/__Prototype_N`), named by its smallest instance:
    /// USD numbers the prototypes composed together in a hash map's order,
    /// openusd in path order.
    protos: BTreeMap<String, String>,
    /// A propagated group (`/UsdNiPropagatedPrototypes/<name>`), named by
    /// the prototypes it holds: its name ends in `HdDataSourceHash`es of
    /// the data its instances share, which openusd-imaging does not compute
    /// as C++ does.
    groups: BTreeMap<String, String>,
    /// A light linking category id (`group_N`), named by the light links
    /// that use it: ids are given in the order collections are met, which
    /// follows the merging's child order (hash order in C++).
    categories: BTreeMap<String, String>,
}

impl Names {
    fn learn_protos(&mut self, protos: &[(String, String)]) {
        for (prototype, instance) in protos {
            self.protos
                .insert(prototype.clone(), format!("/__Prototype[{instance}]"));
        }
    }

    fn prototypes(&self, text: &str) -> String {
        replace_tokens(text, "/__Prototype_", |rest| {
            let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
            let key = format!("/__Prototype_{}", &rest[..end]);
            (self.protos.get(&key).cloned().unwrap_or(key), end)
        })
    }

    fn learn_groups(&mut self, paths: impl IntoIterator<Item = String>) {
        let mut held: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for path in paths {
            let path = self.prototypes(&path);
            for (at, _) in path.match_indices(GROUPS) {
                let rest = &path[at + GROUPS.len()..];
                let Some((group, below)) = rest.split_once('/') else {
                    continue;
                };
                // A renamed prototype, `__Prototype[<instance path>]`.
                if let Some(inner) = below.strip_prefix("__Prototype[")
                    && let Some(end) = inner.find(']')
                {
                    let prototype = format!("__Prototype[{}]", &inner[..end]);
                    held.entry(group.to_owned()).or_default().insert(prototype);
                }
            }
        }
        for (group, prototypes) in held {
            let joined: Vec<String> = prototypes.into_iter().collect();
            self.groups.insert(group, format!("Group{{{}}}", joined.join(",")));
        }
    }

    fn learn_categories(&mut self, section: &Section) {
        let mut uses: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (path, _, data) in &section.prims {
            for line in data {
                let (locator, value) = line.split_once(' ').unwrap_or((line, ""));
                if !LINKS.contains(&locator) {
                    continue;
                }
                let name = locator.rsplit('/').next().unwrap_or(locator);
                for category in categories_in(value) {
                    uses.entry(category)
                        .or_default()
                        .insert(format!("{}:{name}", self.prototypes(path)));
                }
            }
        }
        for (category, uses) in uses {
            let joined: Vec<String> = uses.into_iter().collect();
            self.categories
                .insert(category, format!("Category{{{}}}", joined.join(",")));
        }
    }

    fn rename(&self, text: &str) -> String {
        let text = self.prototypes(text);
        let text = replace_tokens(&text, GROUPS, |rest| {
            let end = rest.find(['/', ' ', ']', ',']).unwrap_or(rest.len());
            let name = self.groups.get(&rest[..end]).map_or(&rest[..end], String::as_str);
            (format!("{GROUPS}{name}"), end)
        });
        if self.categories.is_empty() {
            return text;
        }
        let mut out = String::with_capacity(text.len());
        let mut word = String::new();
        for c in text.chars().chain(std::iter::once('\0')) {
            if c.is_ascii_alphanumeric() || c == '_' {
                word.push(c);
                continue;
            }
            match self.categories.get(&word) {
                Some(name) => out.push_str(name),
                None => out.push_str(&word),
            }
            word.clear();
            if c != '\0' {
                out.push(c);
            }
        }
        out
    }
}

/// Replaces each occurrence of `prefix` in `text` with what `f` gives for
/// the text after it, which also says how much of that text it consumed.
fn replace_tokens(text: &str, prefix: &str, f: impl Fn(&str) -> (String, usize)) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(prefix) {
        out.push_str(&rest[..at]);
        let (replacement, used) = f(&rest[at + prefix.len()..]);
        out.push_str(&replacement);
        rest = &rest[at + prefix.len() + used..];
    }
    out.push_str(rest);
    out
}

/// The `group_N` ids in `value`.
fn categories_in(value: &str) -> Vec<String> {
    value
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|w| {
            w.strip_prefix("group_")
                .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        })
        .map(str::to_owned)
        .collect()
}

/// Whether the data at `locator` is left out of the comparison: data
/// openusd-imaging does not give.
fn dropped(path: &str, locator: &str) -> bool {
    // `skelBinding`, which UsdImaging's keyless API schema adapters name on
    // every prim: UsdSkelImaging is not ported.
    locator.starts_with("skelBinding")
        // The stage's resolver context, which openusd has no notion of.
        || (path == "/" && locator.starts_with("system/assetResolution"))
}

/// A value's text, as both sides compare it.
fn value_text(locator: &str, value: &str) -> String {
    // A path vector `[ a b ]` (openusd's `PathVec`) and a path array `[a, b]`
    // (C++ `VtArray<SdfPath>`) holding the same paths.
    let value = match value.strip_prefix("= [ ").and_then(|v| v.strip_suffix(" ]")) {
        Some(paths) => format!("= [{}]", paths.split(' ').collect::<Vec<_>>().join(", ")),
        None if value == "= [ ]" => "= []".to_owned(),
        None => value.to_owned(),
    };
    if locator.ends_with("membershipExpression") {
        return expression_text(&value);
    }
    numbers_text(&value)
}

/// `value` with each floating-point number written to [`DIGITS`]
/// significant digits, one smaller than [`ZERO`] as `0`: transcendental
/// functions round differently on each platform's math library (a rotation's
/// `cos` gives `2.220446049250313e-16` on one, `-2.220446049250313e-16` on
/// another), so the last digits of a matrix built from angles are not the
/// same everywhere, in C++ or here.
fn numbers_text(value: &str) -> String {
    let mut out = String::with_capacity(value.len());
    let mut token = String::new();
    let flush = |token: &mut String, out: &mut String| {
        let float = token.contains(['.', 'e', 'E'])
            && !token.contains(|c: char| c.is_ascii_alphabetic() && c != 'e' && c != 'E');
        match token.parse::<f64>() {
            Ok(x) if float && x.is_finite() => {
                if x.abs() < ZERO {
                    out.push('0');
                } else {
                    let rounded: f64 = format!("{x:.*e}", DIGITS - 1).parse().unwrap_or(x);
                    out.push_str(&rounded.to_string());
                }
            }
            _ => out.push_str(token),
        }
        token.clear();
    };
    for c in value.chars() {
        if c.is_ascii_alphanumeric() || matches!(c, '.' | '-' | '+' | '_' | '/' | ':' | '#' | '@') {
            token.push(c);
        } else {
            flush(&mut token, &mut out);
            out.push(c);
        }
    }
    flush(&mut token, &mut out);
    out
}

/// The significant digits a floating-point number is compared to.
const DIGITS: usize = 10;

/// The magnitude under which a floating-point number is compared as zero.
const ZERO: f64 = 1e-12;

/// A path expression's text with its terms in order and no quotes: C++
/// writes an explicit collection's union in hash order and quotes a
/// predicate's argument; openusd does neither. The same expressions.
fn expression_text(value: &str) -> String {
    let mut terms: Vec<String> = value
        .trim_start_matches("= ")
        .split(' ')
        .map(|t| t.replace('"', ""))
        .collect();
    terms.sort();
    format!("= {}", terms.join(" "))
}

/// A data line too long to write in full: its head, length and hash.
const LONG: usize = 200;

/// FNV-1a, 64 bits: a hash both sides compute the same.
fn fnv(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

/// `raw`, a dump either side wrote, as the baselines hold it: renamed as
/// [`Names`] says, with the data [`dropped`] and null data sources (no data
/// in Hydra, listed or not) left out, values as [`value_text`] writes them,
/// each prim's data lines in order and once, prims in path order, each edit's notices as a set (C++ walks the
/// hierarchy in parallel, so their order and repeats vary between runs),
/// and after the edits only the prims that changed. With `detail`, each
/// prim's data is written in full (a long line cut, with its hash), else as
/// one hash.
fn normalize(raw: &str, detail: bool) -> String {
    let dump = parse(raw);
    let mut names = Names::default();
    names.learn_protos(&dump.static_.protos);
    for edit in &dump.edits {
        names.learn_protos(&edit.protos);
    }
    let mut paths: Vec<String> = dump.static_.prims.iter().map(|p| p.0.clone()).collect();
    for edit in &dump.edits {
        paths.extend(
            edit.notices
                .iter()
                .filter_map(|n| n.split(' ').nth(1).map(str::to_owned)),
        );
    }
    if let Some(section) = &dump.final_ {
        names.learn_protos(&section.protos);
        paths.extend(section.prims.iter().map(|p| p.0.clone()));
    }
    names.learn_groups(paths);
    names.learn_categories(&dump.static_);
    if let Some(section) = &dump.final_ {
        names.learn_categories(section);
    }

    let mut out = String::new();
    for error in &dump.errors {
        let _ = writeln!(out, "{}", names.rename(error));
    }
    out.push_str("section static\n");
    protos_text(&mut out, &names, &dump.static_.protos);
    let prims = |section: &Section| -> BTreeMap<String, String> {
        section
            .prims
            .iter()
            .map(|(path, ty, data)| {
                let path = names.rename(path);
                (path.clone(), prim_text(&names, &path, ty, data, detail))
            })
            .collect()
    };
    let before = prims(&dump.static_);
    for text in before.values() {
        out.push_str(text);
    }
    for edit in &dump.edits {
        let _ = writeln!(out, "edit {}", edit.line);
        if let Some(error) = &edit.error {
            let _ = writeln!(out, "editerror {error}");
        }
        let notices: BTreeSet<String> = edit.notices.iter().map(|n| names.rename(n)).collect();
        for notice in notices {
            let _ = writeln!(out, "{notice}");
        }
        protos_text(&mut out, &names, &edit.protos);
    }
    if let Some(section) = &dump.final_ {
        out.push_str("section final\n");
        protos_text(&mut out, &names, &section.protos);
        let after = prims(section);
        for (path, text) in &after {
            if before.get(path) != Some(text) {
                out.push_str(text);
            }
        }
        for path in before.keys().filter(|p| !after.contains_key(*p)) {
            let _ = writeln!(out, "gone {path}");
        }
    }
    out.push_str("end\n");
    out
}

fn protos_text(out: &mut String, names: &Names, protos: &[(String, String)]) {
    for (prototype, instance) in protos {
        let _ = writeln!(out, "proto {} {instance}", names.rename(prototype));
    }
}

/// One prim's lines: `prim <path> <type>`, then its data.
fn prim_text(names: &Names, path: &str, ty: &str, data: &[String], detail: bool) -> String {
    let mut lines = Vec::new();
    for line in data {
        let (locator, value) = line.split_once(' ').unwrap_or((line, ""));
        if value == "=null" || dropped(path, locator) {
            continue;
        }
        let value = value_text(locator, &names.rename(value));
        lines.push(format!("{} {value}", names.rename(locator)));
    }
    // C++ may list a name twice in a container (an overlay's), so its data
    // repeats.
    lines.sort();
    lines.dedup();
    let mut text = format!("prim {path} {ty}\n");
    if detail {
        for line in lines {
            if line.len() > LONG {
                let mut head = LONG / 2;
                while !line.is_char_boundary(head) {
                    head -= 1;
                }
                let _ = writeln!(text, "  {} ... #{}:{:016x}", &line[..head], line.len(), fnv(&line));
            } else {
                let _ = writeln!(text, "  {line}");
            }
        }
    } else if !lines.is_empty() {
        let _ = writeln!(text, "  #{}:{:016x}", lines.len(), fnv(&lines.join("\n")));
    }
    text
}

/// The units of two normalized dumps that differ, each with both sides'
/// text.
fn differing_units(mode: &str, ours: &str, theirs: &str) -> Vec<(String, String, String)> {
    let a = units(mode, ours);
    let b = units(mode, theirs);
    let keys: BTreeSet<&String> = a.keys().chain(b.keys()).collect();
    keys.into_iter()
        .filter(|k| a.get(*k) != b.get(*k))
        .map(|k| {
            (
                k.clone(),
                a.get(k).cloned().unwrap_or_default(),
                b.get(k).cloned().unwrap_or_default(),
            )
        })
        .collect()
}

/// A normalized dump's units, by name: `static <prim>` and `final <prim>`
/// (a prim's lines in that section), `<section> protos`, `<mode> <edit
/// line number>` (an edit's lines), and `head` for what precedes them.
fn units(mode: &str, text: &str) -> BTreeMap<String, String> {
    let mut units: BTreeMap<String, String> = BTreeMap::new();
    let mut section = "head".to_owned();
    let mut key = "head".to_owned();
    for line in text.lines() {
        let (word, rest) = line.split_once(' ').unwrap_or((line, ""));
        match word {
            "section" => {
                section = rest.to_owned();
                key = format!("{section} protos");
            }
            "prim" | "gone" => key = format!("{section} {}", rest.split(' ').next().unwrap_or(rest)),
            "edit" => key = format!("{mode} {}", rest.split(' ').next().unwrap_or(rest)),
            _ => {}
        }
        let unit = units.entry(key.clone()).or_default();
        unit.push_str(line);
        unit.push('\n');
    }
    units
}
