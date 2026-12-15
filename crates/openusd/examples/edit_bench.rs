//! Cost of editing a composed stage as its history, its loaded layers and
//! its clip changes grow, on synthetic scenes written to a temporary
//! directory.
//!
//! Each scenario runs at growing sizes and prints, per size, the time an
//! operation takes and what composing it cost ([`pcp::Tally`]), so a cost
//! that grows with the size shows as a per-operation time that grows with
//! it:
//!
//! - `cascade` loads a payload whose layer references a chain of layers
//!   (depth) or a fan of them (width), each opened on demand.
//! - `undo` builds an undo history of `h` value edits, then times further
//!   value edits and payload unload/load pairs, whose reclaims collect the
//!   layers the history names.
//! - `clips` re-points a clip set again and again, rotating through a pool
//!   of clip files, reading the clipped value after each change; the layer
//!   count it ends with shows whether retracted clips are released.
//! - `reclaim` unloads and loads one payload among `n` loaded ones, each
//!   with a layer of its own.
//! - `loadable` asks for every loadable prim and the load set of a stage of
//!   payloads that each nest one, with nothing loaded and everything loaded.
//! - `define` defines 10,000 prims in one edit of the root layer
//!   ([`Stage::edit_layer`]), reads each, then removes them in another;
//!   then authors and removes 10,000 subtrees. It runs with the
//!   `--listeners` given; under an [`UndoStage`] it also undoes each
//!   authoring of subtrees, and authors them again.
//! - `prune` removes the attribute of each of 10,000 prims in one edit of the
//!   root layer.
//!
//! The change-notice scenarios time one authoring call each and print, apart,
//! the time the call spent queueing its edit (`plan`), committing and
//! draining it (`commit`, which includes what the listeners did), a
//! following [`Stage::flush`] (`flush`), and the listeners' own work
//! (`listener`), with the paths and fields the listeners read and the heap
//! each of the commit and the flush peaked at and kept:
//!
//! - `field` makes one-field value edits, one transaction each, on a stage
//!   of 10,000 prims.
//! - `metadata` sets `documentation` on 10,000 prims in one edit of the root
//!   layer ([`Stage::edit_layer`]).
//! - `properties` sets 2,000 attributes of one prim in one [`Stage::edit`].
//! - `interleaved` sets 5 attributes on each of 2,000 prims in one
//!   [`Stage::edit`], attribute by attribute: consecutive writes land on
//!   different prims.
//! - `mounts` edits a value in a layer 1,000 prims reference, directly
//!   through [`Stage::edit_layer`].
//! - `shared` makes that edit on one of 4 stages sharing the layer through
//!   one registry, then flushes each.
//! - `reentrant` sets a value whose notice makes a sink set it again, 8
//!   generations deep.
//! - `instanced` resyncs `/` (a `fallbackPrimTypes` edit) on a scene of
//!   2,000 instances.
//! - `vars` sets `expressionVariables` on a layer 1,000 prims reference, each
//!   composing 10 prims below the reference.
//! - `pseudoroot` sets `documentation` on `/` of a layer 20 prims reference,
//!   and on `/` of the root layer, on a stage that composes the 20,000 prims
//!   below those references.
//! - `default` moves the `defaultPrim` of a layer 20 prims reference, 10 of
//!   them through the field, and adds a prim spec to it while the field is
//!   absent, on a stage that composes the 20,000 prims below those
//!   references.
//! - `completion` resyncs the `instanced` scene while a sink asks for
//!   complete prototype notices ([`usd::Interests::PROTOTYPES`]), and again
//!   after it left.
//! - `fallback` composes 10,000 prims whose variant set's selection a
//!   variant fallback chooses ([`pcp::VariantFallbackMap`]), then adds to one
//!   of the sets a variant the fallback does not list, to another the variant
//!   it prefers, and to every other set the preferred variant.
//! - `moves` renames 1,000 `def`s, each with a `kind`, an attribute and a
//!   child, in one [`usd::NamespaceEditor`] batch, then reparents 1,000 inert
//!   `over`s in another, then renames the 1,000 attributes in a third.
//!
//! # Usage
//! ```bash
//! cargo run --release -p openusd --example edit_bench -- [--no-heap] [--listeners <set>] [<scenario>]...
//! ```
//!
//! With no scenario named, every one runs. `--listeners` picks what listens
//! on each stage of the change-notice scenarios:
//!
//! - `none`, the default: no listener beside those a scenario installs
//!   itself.
//! - `undo`: an [`UndoStage`], which observes transactions and has no
//!   listener time of its own.
//! - `noop`: one sink that asks for each composed notice and reads none of
//!   it, so its `listener` time is zero. It adds building and delivering
//!   each composed notice, and recording each transaction where no other
//!   sink already does, as `reentrant`'s does.
//! - `rows`: one sink that reads every row of each notice
//!   ([`usd::ObjectChanges::iter`]) and the changed fields of each info-only
//!   row ([`usd::PathChange::changed_fields`]).
//! - `closure`: one sink that reads the resynced, info-only and asset path
//!   sets of each notice and asks [`usd::ObjectsChanged::changed_fields`] of
//!   every info-only path.
//! - `four`: four `closure` sinks.
//!
//! The heap is tracked by a wrapping global allocator, as `open_bench` tracks
//! it, which costs an atomic update per allocation. `--no-heap` turns it off
//! for a timing run, and the rows then leave the heap figures out.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::hint::black_box;
use std::path::Path;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use std::{env, fs, io};

use openusd::usd::{InitialLoadSet, LoadPolicy, Stage, UndoStage};
use openusd::{ar, gf, pcp, sdf, usd, vt};

fn main() -> openusd::Result<()> {
    let mut named = Vec::new();
    let mut listeners = Listeners::None;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--no-heap" => TRACKED.store(false, Ordering::Relaxed),
            "--listeners" => {
                let set = args.next().unwrap_or_default();
                listeners = Listeners::parse(&set).ok_or_else(|| {
                    io::Error::other(format!(
                        "--listeners takes none|undo|noop|rows|closure|four, not {set:?}"
                    ))
                })?;
            }
            _ => named.push(arg),
        }
    }
    let runs = |name: &str| named.is_empty() || named.iter().any(|n| n == name);
    if runs("cascade") {
        cascade()?;
    }
    if runs("undo") {
        undo()?;
    }
    if runs("clips") {
        clips()?;
    }
    if runs("reclaim") {
        reclaim()?;
    }
    if runs("loadable") {
        loadable()?;
    }
    if runs("define") {
        define(listeners)?;
    }
    if runs("prune") {
        prune()?;
    }
    let scenarios: [(&str, Scenario); 14] = [
        ("field", field),
        ("metadata", metadata),
        ("properties", properties),
        ("interleaved", interleaved),
        ("mounts", mounts),
        ("shared", shared),
        ("reentrant", reentrant),
        ("instanced", instanced),
        ("vars", vars),
        ("pseudoroot", pseudoroot),
        ("default", default_prim),
        ("completion", completion),
        ("fallback", fallback),
        ("moves", moves),
    ];
    for (name, scenario) in scenarios {
        if runs(name) {
            println!("{name}: listeners {}", listeners.name());
            scenario(listeners)?;
        }
    }
    Ok(())
}

/// Loads a payload whose layer reaches others on demand: a chain of
/// references `depth` long, then a fan of `width` references.
fn cascade() -> openusd::Result<()> {
    println!("cascade: load /P, whose payload reaches the layers below on demand");
    for depth in [8, 32, 80] {
        let dir = tempfile::tempdir()?;
        for i in 0..depth {
            let next = if i + 1 < depth {
                format!(" (references = @c{}.usda@</X>)", i + 1)
            } else {
                String::new()
            };
            write(
                dir.path(),
                &format!("c{i}.usda"),
                &format!("def \"X\"{next} {{\n    def \"C{i}\" {{}}\n}}\n"),
            )?;
        }
        let stage = open_none(dir.path(), "def \"P\" (payload = @c0.usda@</X>) {}\n")?;
        let (time, tally) = timed(&stage, || {
            stage.load("/P", LoadPolicy::WithDescendants)?;
            stage.prim("/P")?.child_names()?;
            Ok(())
        })?;
        row(&format!("chain depth {depth}"), time, 1, tally, &stage);
    }
    for width in [100, 1_000, 5_000] {
        let dir = tempfile::tempdir()?;
        let mut hub = String::from("def \"X\" {\n");
        for i in 0..width {
            write(
                dir.path(),
                &format!("l{i}.usda"),
                &format!("def \"L\" {{\n    double v = {i}\n}}\n"),
            )?;
            writeln!(hub, "    def \"E{i}\" (references = @l{i}.usda@</L>) {{}}").expect("a string takes text");
        }
        hub.push_str("}\n");
        write(dir.path(), "hub.usda", &hub)?;
        let stage = open_none(dir.path(), "def \"P\" (payload = @hub.usda@</X>) {}\n")?;
        let (time, tally) = timed(&stage, || {
            stage.load("/P", LoadPolicy::WithDescendants)?;
            for i in 0..width {
                stage.prim(format!("/P/E{i}").as_str())?.child_names()?;
            }
            Ok(())
        })?;
        row(&format!("fan width {width}"), time, 1, tally, &stage);
    }
    Ok(())
}

/// Times value edits, and payload unload/load pairs, on an undo stage whose
/// history holds `h` recorded edits.
fn undo() -> openusd::Result<()> {
    println!("undo: per-operation cost with h edits recorded");
    for h in [0, 1_000, 10_000, 50_000] {
        let dir = tempfile::tempdir()?;
        write(dir.path(), "q.usda", "def \"Y\" {\n    def \"C\" {}\n}\n")?;
        let stage = open(
            dir.path(),
            "def \"P\" {\n    double x = 0\n}\ndef \"Q\" (payload = @q.usda@</Y>) {}\n",
        )?;
        let stage = UndoStage::from(stage);
        stage.prim("/Q/C")?.is_valid()?;
        let x = stage.attribute("/P.x")?;
        for i in 0..h {
            x.set(f64::from(i))?;
        }
        const EDITS: u32 = 200;
        let (time, tally) = timed(&stage, || {
            for i in 0..EDITS {
                x.set(f64::from(i))?;
            }
            Ok(())
        })?;
        row(&format!("h {h:>6}: value edit"), time, EDITS, tally, &stage);
        const PAIRS: u32 = 20;
        let (time, tally) = timed(&stage, || {
            for _ in 0..PAIRS {
                stage.unload("/Q")?;
                stage.load("/Q", LoadPolicy::WithDescendants)?;
                stage.prim("/Q/C")?.is_valid()?;
            }
            Ok(())
        })?;
        row(&format!("h {h:>6}: unload+load"), time, PAIRS, tally, &stage);
    }
    Ok(())
}

/// Re-points a clip set `changes` times, rotating through `pool` clip files,
/// reading the clipped value after each change.
fn clips() -> openusd::Result<()> {
    println!("clips: re-point a clip set, read the clipped value");
    for (pool, changes) in [(2, 2_000), (50, 2_000), (500, 2_000)] {
        let dir = tempfile::tempdir()?;
        for i in 0..pool {
            write(
                dir.path(),
                &format!("clip{i}.usda"),
                &format!("def \"M\" {{\n    double x.timeSamples = {{\n        0: {i},\n    }}\n}}\n"),
            )?;
        }
        let stage = open(dir.path(), "def \"A\" {\n    double x\n}\n")?;
        let x = stage.attribute("/A.x")?;
        let point = |i: usize| -> openusd::Result<()> {
            stage.prim("/A")?.set_metadata(
                sdf::FieldKey::Clips.as_str(),
                clip_set(&format!("./clip{}.usda", i % pool)),
            )?;
            let read = x.get_at::<f64>(usd::TimeCode::new(0.0))?;
            assert_eq!(read, Some((i % pool) as f64), "the clip the set names answers");
            Ok(())
        };
        point(0)?;
        let first = 100;
        let (time, tally) = timed(&stage, || (1..=first).try_for_each(point))?;
        row(
            &format!("pool {pool:>3}: first {first}"),
            time,
            first as u32,
            tally,
            &stage,
        );
        (first + 1..changes - first).try_for_each(point)?;
        let (time, tally) = timed(&stage, || (changes - first..changes).try_for_each(point))?;
        row(
            &format!("pool {pool:>3}: last {first}"),
            time,
            first as u32,
            tally,
            &stage,
        );
        // The same edit and read with the set left alone: what a change
        // costs beyond authoring metadata and reading a value.
        let (time, tally) = timed(&stage, || {
            (0..first).try_for_each(|i| -> openusd::Result<()> {
                stage.prim("/A")?.set_metadata("documentation", format!("{i}"))?;
                x.get_at::<f64>(usd::TimeCode::new(0.0))?;
                Ok(())
            })
        })?;
        row(&format!("pool {pool:>3}: control"), time, first as u32, tally, &stage);
    }
    Ok(())
}

/// Unloads and loads one payload among `n` loaded ones, each with a layer of
/// its own.
fn reclaim() -> openusd::Result<()> {
    println!("reclaim: unload+load one payload among n loaded");
    for n in [100, 1_000, 5_000] {
        let dir = tempfile::tempdir()?;
        let mut root = String::new();
        for i in 0..n {
            write(dir.path(), &format!("p{i}.usda"), "def \"Y\" {\n    def \"C\" {}\n}\n")?;
            writeln!(root, "def \"P{i}\" (payload = @p{i}.usda@</Y>) {{}}").expect("a string takes text");
        }
        let stage = open(dir.path(), &root)?;
        for i in 0..n {
            stage.prim(format!("/P{i}/C").as_str())?.is_valid()?;
        }
        const PAIRS: u32 = 20;
        let (time, tally) = timed(&stage, || {
            for _ in 0..PAIRS {
                stage.unload("/P0")?;
                stage.load("/P0", LoadPolicy::WithDescendants)?;
                stage.prim("/P0/C")?.is_valid()?;
            }
            Ok(())
        })?;
        row(&format!("n {n:>5}: unload+load"), time, PAIRS, tally, &stage);
    }
    Ok(())
}

/// Asks for every loadable prim ([`Stage::find_loadable`]) and the load set
/// ([`Stage::load_set`]) of a stage of `n` payloads, each composing 10
/// prims and a payload nested in one of them, opened with nothing loaded
/// and with everything loaded.
fn loadable() -> openusd::Result<()> {
    println!("loadable: find_loadable and load_set over n payloads, each nesting one");
    for n in [100, 1_000] {
        let dir = tempfile::tempdir()?;
        write(dir.path(), "leaf.usda", "def \"Z\" {\n    def \"C\" {}\n}\n")?;
        let mut body = String::from("def \"Y\" {\n    def \"N\" (payload = @leaf.usda@</Z>) {}\n");
        for i in 0..10 {
            writeln!(body, "    def \"C{i}\" {{}}").expect("a string takes text");
        }
        body.push_str("}\n");
        write(dir.path(), "p.usda", &body)?;
        let mut root = String::new();
        for i in 0..n {
            writeln!(root, "def \"P{i}\" (payload = @p.usda@</Y>) {{}}").expect("a string takes text");
        }
        for (label, stage) in [
            ("none", open_none(dir.path(), &root)?),
            ("all", open(dir.path(), &root)?),
        ] {
            stage.traverse(usd::PrimPredicate::default(), |_| {})?;
            const CALLS: u32 = 5;
            let (time, tally) = timed(&stage, || {
                for _ in 0..CALLS {
                    stage.find_loadable("/")?;
                }
                Ok(())
            })?;
            row(
                &format!("n {n:>5} {label:>4}: find_loadable"),
                time,
                CALLS,
                tally,
                &stage,
            );
            let (time, tally) = timed(&stage, || {
                for _ in 0..CALLS {
                    stage.load_set()?;
                }
                Ok(())
            })?;
            row(&format!("n {n:>5} {label:>4}: load_set"), time, CALLS, tally, &stage);
        }
    }
    Ok(())
}

/// Defines 10,000 prims in one edit of the root layer, reads each, then
/// removes them all in another: the significant tier at its widest. Then
/// authors and removes 10,000 inert `over` subtrees, and 10,000 `over`
/// subtrees a `def` deep inside makes significant, each read in between.
fn define(listeners: Listeners) -> openusd::Result<()> {
    const PRIMS: usize = 10_000;
    println!("define: define {PRIMS} prims in one root-layer edit, read them, then remove them in one; then subtrees");
    let dir = tempfile::tempdir()?;
    let stage = open(dir.path(), "")?;
    let listening = Listening::install(&stage, listeners, &Rc::default())?;
    let root = stage.root_layer().identifier().to_owned();
    let paths = (0..PRIMS)
        .map(|i| sdf::path(format!("/P{i}")))
        .collect::<Result<Vec<_>, _>>()?;
    let (time, tally) = timed(&stage, || {
        stage.edit_layer(&root, |e| {
            for path in &paths {
                sdf::PrimSpec::new(e.data_mut(), path.clone(), sdf::Specifier::Def, "")?;
            }
            Ok(())
        })?;
        Ok(())
    })?;
    row(&format!("{PRIMS} prims: define"), time, 1, tally, &stage);
    for path in &paths {
        stage.prim(path.clone())?.is_valid()?;
    }
    let (time, tally) = timed(&stage, || {
        stage.edit_layer(&root, |e| {
            for path in &paths {
                e.remove_spec(path)?;
            }
            Ok(())
        })?;
        Ok(())
    })?;
    row(&format!("{PRIMS} prims: remove"), time, 1, tally, &stage);
    // An `over` with an `over` child holding an attribute of required
    // fields only is an inert subtree, each spec of which the removal weighs.
    // One whose child holds a `def` weighs down to it.
    for (label, leaf) in [
        ("inert overs", sdf::Specifier::Over),
        ("overs over a def", sdf::Specifier::Def),
    ] {
        let author = || -> openusd::Result<()> {
            stage.edit_layer(&root, |e| {
                for path in &paths {
                    let child = path.append_child("C")?;
                    sdf::PrimSpec::over(e.data_mut(), child.clone())?;
                    sdf::AttributeSpec::new(
                        e.data_mut(),
                        child.append_property("x")?,
                        "double",
                        sdf::Variability::Varying,
                        false,
                    )?;
                    sdf::PrimSpec::new(e.data_mut(), child.append_child("D")?, leaf, "")?;
                }
                Ok(())
            })?;
            Ok(())
        };
        let read = || -> openusd::Result<()> {
            for path in &paths {
                stage.prim(path.clone())?.is_valid()?;
            }
            Ok(())
        };
        let (time, tally) = timed(&stage, author)?;
        row(&format!("{PRIMS} {label}: author"), time, 1, tally, &stage);
        read()?;
        if let Some(undo) = &listening.undo {
            let (time, tally) = timed(&stage, || {
                undo.undo()?;
                Ok(())
            })?;
            row(&format!("{PRIMS} {label}: undo author"), time, 1, tally, &stage);
            author()?;
            read()?;
        }
        let (time, tally) = timed(&stage, || {
            stage.edit_layer(&root, |e| {
                for path in &paths {
                    e.remove_spec(path)?;
                }
                Ok(())
            })?;
            Ok(())
        })?;
        row(&format!("{PRIMS} {label}: remove"), time, 1, tally, &stage);
    }
    Ok(())
}

/// Removes the attribute of each of 10,000 prims in one root-layer edit.
fn prune() -> openusd::Result<()> {
    const PRIMS: usize = 10_000;
    println!("prune: remove the attribute of each of {PRIMS} prims in one root-layer edit");
    let dir = tempfile::tempdir()?;
    let stage = open(dir.path(), &prims_with_x(PRIMS))?;
    read_x(&stage, PRIMS)?;
    let root = stage.root_layer().identifier().to_owned();
    let paths = (0..PRIMS)
        .map(|i| sdf::path(format!("/P{i}.x")))
        .collect::<Result<Vec<_>, _>>()?;
    let (time, tally) = timed(&stage, || {
        stage.edit_layer(&root, |e| {
            for path in &paths {
                e.remove_spec(path)?;
            }
            Ok(())
        })?;
        Ok(())
    })?;
    row(&format!("{PRIMS} attributes: remove"), time, 1, tally, &stage);
    Ok(())
}

/// One-field value edits, one transaction each, on a stage of 10,000 prims.
fn field(listeners: Listeners) -> openusd::Result<()> {
    const PRIMS: usize = 10_000;
    const EDITS: u32 = 1_000;
    let dir = tempfile::tempdir()?;
    let stage = open(dir.path(), &prims_with_x(PRIMS))?;
    read_x(&stage, PRIMS)?;
    let attributes = (0..EDITS)
        .map(|i| stage.attribute(format!("/P{i}.x").as_str()))
        .collect::<Result<Vec<_>, _>>()?;
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    measure("1000 one-field edits", EDITS, &[&stage], &heard, |_| {
        for attribute in &attributes {
            attribute.set(1.0)?;
        }
        Ok(())
    })
}

/// Sets `documentation` on 10,000 prims in one edit of the root layer.
fn metadata(listeners: Listeners) -> openusd::Result<()> {
    const PRIMS: usize = 10_000;
    let dir = tempfile::tempdir()?;
    let stage = open(dir.path(), &prims_with_x(PRIMS))?;
    read_x(&stage, PRIMS)?;
    let root = stage.root_layer().identifier().to_owned();
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    measure("10000 prims", 1, &[&stage], &heard, |queued| {
        stage.edit_layer(&root, |e| {
            for i in 0..PRIMS {
                if let Some(mut prim) = e.prim_mut(format!("/P{i}").as_str())? {
                    prim.set("documentation", "edited");
                }
            }
            queued.mark();
            Ok(())
        })?;
        Ok(())
    })
}

/// Sets 2,000 attributes of one prim in one [`Stage::edit`].
fn properties(listeners: Listeners) -> openusd::Result<()> {
    const PROPERTIES: usize = 2_000;
    let dir = tempfile::tempdir()?;
    let mut body = String::from("def \"P\" {\n");
    for i in 0..PROPERTIES {
        writeln!(body, "    double a{i} = 0").expect("a string takes text");
    }
    body.push_str("}\n");
    let stage = open(dir.path(), &body)?;
    for attribute in stage.prim("/P")?.attributes()? {
        attribute.get::<f64>()?;
    }
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    measure("2000 attributes", 1, &[&stage], &heard, |queued| {
        stage.edit(|edit| -> openusd::Result<()> {
            let prim = edit.prim("/P")?;
            for i in 0..PROPERTIES {
                prim.attribute_builder(format!("a{i}"), "double").set(1.0).build()?;
            }
            queued.mark();
            Ok(())
        })
    })
}

/// Sets 5 attributes on each of 2,000 prims in one [`Stage::edit`],
/// attribute by attribute: consecutive writes land on different prims.
fn interleaved(listeners: Listeners) -> openusd::Result<()> {
    const PRIMS: usize = 2_000;
    const ATTRIBUTES: usize = 5;
    let dir = tempfile::tempdir()?;
    let mut body = String::new();
    for i in 0..PRIMS {
        writeln!(body, "def \"P{i}\" {{").expect("a string takes text");
        for a in 0..ATTRIBUTES {
            writeln!(body, "    double a{a} = 0").expect("a string takes text");
        }
        body.push_str("}\n");
    }
    let stage = open(dir.path(), &body)?;
    for i in 0..PRIMS {
        stage.attribute(format!("/P{i}.a0").as_str())?.get::<f64>()?;
    }
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    measure("2000 prims x 5", 1, &[&stage], &heard, |queued| {
        stage.edit(|edit| -> openusd::Result<()> {
            for a in 0..ATTRIBUTES {
                for i in 0..PRIMS {
                    edit.attribute_builder(format!("/P{i}.a{a}").as_str(), "double")
                        .set(1.0)
                        .build()?;
                }
            }
            queued.mark();
            Ok(())
        })
    })
}

/// Edits a value directly in a layer 1,000 prims reference.
fn mounts(listeners: Listeners) -> openusd::Result<()> {
    const MOUNTS: usize = 1_000;
    let dir = tempfile::tempdir()?;
    write(dir.path(), "ref.usda", "def \"R\" {\n    double v = 0\n}\n")?;
    let stage = open(dir.path(), &mounting("ref.usda", MOUNTS))?;
    read_v(&stage, MOUNTS)?;
    let layer = identifier_by_leaf(&stage, "ref.usda");
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    measure("1000 mounts", 1, &[&stage], &heard, |queued| {
        set_v(&stage, &layer, queued)
    })
}

/// Edits a value in a layer that 4 stages on one registry reference at 250
/// mounts each, through one of them, then flushes every stage.
fn shared(listeners: Listeners) -> openusd::Result<()> {
    const STAGES: usize = 4;
    const MOUNTS: usize = 250;
    let dir = tempfile::tempdir()?;
    write(dir.path(), "ref.usda", "def \"R\" {\n    double v = 0\n}\n")?;
    let registry = sdf::LayerRegistry::new(Box::new(ar::DefaultResolver::new()));
    let heard = Rc::new(Heard::default());
    let mut stages = Vec::new();
    let mut listening = Vec::new();
    for s in 0..STAGES {
        let name = format!("root{s}.usda");
        write(dir.path(), &name, &mounting("ref.usda", MOUNTS))?;
        let stage = Stage::builder()
            .registry(registry.clone())
            .open(dir.path().join(name).to_string_lossy())?;
        read_v(&stage, MOUNTS)?;
        listening.push(Listening::install(&stage, listeners, &heard)?);
        stages.push(stage);
    }
    let layer = identifier_by_leaf(&stages[0], "ref.usda");
    measure(
        "4 stages x 250 mounts",
        1,
        &stages.iter().collect::<Vec<_>>(),
        &heard,
        |queued| set_v(&stages[0], &layer, queued),
    )
}

/// Sets a value 100 times, each notice making a sink set it again until 8
/// generations have committed.
fn reentrant(listeners: Listeners) -> openusd::Result<()> {
    const CHAINS: u32 = 100;
    const GENERATIONS: u32 = 8;
    let dir = tempfile::tempdir()?;
    let stage = open(dir.path(), "def \"P\" {\n    double x = 0\n}\n")?;
    let x = stage.attribute("/P.x")?;
    x.get::<f64>()?;
    let remaining = Rc::new(Cell::new(0));
    let left = Rc::clone(&remaining);
    let _chain = stage.add_sink(move |stage: &Stage, _: &usd::CommittedChange<'_>| {
        let n = left.get();
        if n > 0 {
            left.set(n - 1);
            if let Ok(x) = stage.attribute("/P.x") {
                x.set(f64::from(n)).expect("the sink's edit commits");
            }
        }
    })?;
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    measure("100 chains of 8", CHAINS, &[&stage], &heard, |_| {
        for chain in 0..CHAINS {
            remaining.set(GENERATIONS - 1);
            x.set(f64::from(GENERATIONS + chain))?;
            assert_eq!(remaining.get(), 0, "every generation drained with the call");
        }
        Ok(())
    })
}

/// Resyncs `/` on a scene of 2,000 instances whose prototype reads composed.
fn instanced(listeners: Listeners) -> openusd::Result<()> {
    let dir = tempfile::tempdir()?;
    let stage = instances(dir.path())?;
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    measure("2000 instances", 1, &[&stage], &heard, |queued| {
        resync_root(&stage, "Scope", queued)
    })
}

/// Sets `expressionVariables` on a layer that 1,000 prims reference, each
/// composing the 10 prims below the reference.
fn vars(listeners: Listeners) -> openusd::Result<()> {
    const MOUNTS: usize = 1_000;
    const CHILDREN: usize = 10;
    let dir = tempfile::tempdir()?;
    let mut body = String::from("(\n    expressionVariables = { string NAME = \"a\" }\n)\ndef \"R\" {\n");
    for c in 0..CHILDREN {
        writeln!(body, "    def \"C{c}\" {{}}").expect("a string takes text");
    }
    body.push_str("}\n");
    write(dir.path(), "ref.usda", &body)?;
    let stage = open(dir.path(), &mounting("ref.usda", MOUNTS))?;
    for i in 0..MOUNTS {
        for c in 0..CHILDREN {
            stage.prim(format!("/P{i}/C{c}").as_str())?.is_valid()?;
        }
    }
    let layer = identifier_by_leaf(&stage, "ref.usda");
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    measure("1000 mounts", 1, &[&stage], &heard, |queued| {
        stage.edit_layer(&layer, |e| {
            e.set_expression_variables(HashMap::from([(
                "NAME".to_string(),
                vt::Value::String("b".to_string()),
            )]))?;
            queued.mark();
            Ok(())
        })?;
        Ok(())
    })
}

/// Sets `documentation` on `/` of a layer that 20 prims reference, each
/// composing the 1,000 prims below the reference, then on `/` of the root
/// layer.
fn pseudoroot(listeners: Listeners) -> openusd::Result<()> {
    const MOUNTS: usize = 20;
    const CHILDREN: usize = 500;
    let dir = tempfile::tempdir()?;
    write(dir.path(), "ref.usda", &grandchildren("", CHILDREN))?;
    let stage = open(dir.path(), &mounting("ref.usda", MOUNTS))?;
    compose_grandchildren(&stage, "P", MOUNTS, CHILDREN)?;
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    for (label, layer) in [
        ("/ of ref.usda", identifier_by_leaf(&stage, "ref.usda")),
        ("/ of the root layer", stage.root_layer().identifier().to_owned()),
    ] {
        measure(label, 1, &[&stage], &heard, |queued| {
            stage.edit_layer(&layer, |e| {
                e.pseudo_root_mut()?.set("documentation", "edited");
                queued.mark();
                Ok(())
            })?;
            Ok(())
        })?;
    }
    Ok(())
}

/// One authoring step of [`default_prim`] on the referenced layer.
type LayerStep = fn(&mut sdf::LayerEdit<'_>) -> Result<(), sdf::AuthoringError>;

/// Moves the `defaultPrim` of a layer that 10 prims reference through the
/// field and 10 by naming `/R`, each composing the 1,000 prims below it, read
/// again before each step: from `/R` to `/S`, then cleared, then a prim spec
/// added while it is absent, then authored again as `/R`.
fn default_prim(listeners: Listeners) -> openusd::Result<()> {
    const MOUNTS: usize = 10;
    const CHILDREN: usize = 500;
    let dir = tempfile::tempdir()?;
    let mut body = grandchildren("(\n    defaultPrim = \"R\"\n)\n", CHILDREN);
    body.push_str("def \"S\" {}\n");
    write(dir.path(), "ref.usda", &body)?;
    let mut root = mounting("ref.usda", MOUNTS);
    for i in 0..MOUNTS {
        writeln!(root, "def \"D{i}\" (references = @./ref.usda@) {{}}").expect("a string takes text");
    }
    let stage = open(dir.path(), &root)?;
    compose_grandchildren(&stage, "P", MOUNTS, CHILDREN)?;
    let layer = identifier_by_leaf(&stage, "ref.usda");
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    let steps: [(&str, LayerStep); 4] = [
        ("/R to /S", |e| e.set_default_prim("S")),
        ("cleared", |e| e.clear_default_prim()),
        ("/Z added, no default", |e| {
            sdf::PrimSpec::new(e.data_mut(), "/Z", sdf::Specifier::Def, "")?;
            Ok(())
        }),
        ("authored as /R", |e| e.set_default_prim("R")),
    ];
    for (label, step) in steps {
        compose_grandchildren(&stage, "P", MOUNTS, CHILDREN)?;
        compose_grandchildren(&stage, "D", MOUNTS, CHILDREN)?;
        measure(label, 1, &[&stage], &heard, |queued| {
            stage.edit_layer(&layer, |e| {
                step(e)?;
                queued.mark();
                Ok(())
            })?;
            Ok(())
        })?;
    }
    Ok(())
}

/// Composes 10,000 prims whose variant set `w`, holding `b`, selects by a
/// fallback preferring `a` to `b`, then adds `c`, which the fallback does not
/// list, to one set, `a` to another, and `a` to every other set.
fn fallback(listeners: Listeners) -> openusd::Result<()> {
    const PRIMS: usize = 10_000;
    let dir = tempfile::tempdir()?;
    let mut root = String::new();
    for i in 0..PRIMS {
        writeln!(
            root,
            "def \"P{i}\" (\n    prepend variantSets = \"w\"\n) {{\n    variantSet \"w\" = {{\n        \"b\" {{\n            \
             def \"Old\" {{\n            }}\n        }}\n    }}\n}}"
        )
        .expect("a string takes text");
    }
    write(dir.path(), "root.usda", &root)?;
    let stage = Stage::builder()
        .variant_fallbacks(pcp::VariantFallbackMap::new().add("w", ["a", "b"]))
        .open(dir.path().join("root.usda").to_string_lossy())?;
    let children = |stage: &Stage| -> openusd::Result<()> {
        for i in 0..PRIMS {
            black_box(stage.prim(format!("/P{i}").as_str())?.child_names()?);
        }
        Ok(())
    };
    let (time, tally) = timed(&stage, || children(&stage))?;
    row("compose 10k", time, PRIMS as u32, tally, &stage);
    let layer = stage.root_layer().identifier().to_string();
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    let steps: [(&str, LayerStep); 3] = [
        ("unlisted variant, one", |e| {
            sdf::PrimSpec::new(e.data_mut(), "/P0{w=c}New", sdf::Specifier::Def, "")?;
            Ok(())
        }),
        ("preferred variant, one", |e| {
            sdf::PrimSpec::new(e.data_mut(), "/P1{w=a}New", sdf::Specifier::Def, "")?;
            Ok(())
        }),
        ("preferred variant, rest", |e| {
            for i in 2..PRIMS {
                let path = format!("/P{i}{{w=a}}New");
                sdf::PrimSpec::new(e.data_mut(), path.as_str(), sdf::Specifier::Def, "")?;
            }
            Ok(())
        }),
    ];
    for (label, step) in steps {
        children(&stage)?;
        measure(label, 1, &[&stage], &heard, |queued| {
            stage.edit_layer(&layer, |e| {
                step(e)?;
                queued.mark();
                Ok(())
            })?;
            Ok(())
        })?;
    }
    Ok(())
}

/// Renames 1,000 `def`s, each with a `kind`, an attribute and a child, in one
/// [`usd::NamespaceEditor`] batch, then reparents 1,000 inert `over`s in
/// another, then renames the 1,000 attributes in a third.
fn moves(listeners: Listeners) -> openusd::Result<()> {
    const PRIMS: usize = 1_000;
    let dir = tempfile::tempdir()?;
    let mut root = String::from("def \"X\" {\n}\n");
    for i in 0..PRIMS {
        writeln!(
            root,
            "def Xform \"P{i}\" (\n    kind = \"component\"\n) {{\n    double x = 1\n    def \"C\" {{\n    }}\n}}\n\
             over \"O{i}\" {{\n}}"
        )
        .expect("a string takes text");
    }
    let stage = open(dir.path(), &root)?;
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    for (label, src, dst) in [("rename 1k defs", "/P", "/Q"), ("reparent 1k overs", "/O", "/X/O")] {
        for i in 0..PRIMS {
            black_box(stage.prim(format!("{src}{i}").as_str())?.child_names()?);
        }
        measure(label, PRIMS as u32, &[&stage], &heard, |_| {
            let mut editor = usd::NamespaceEditor::new(&stage);
            for i in 0..PRIMS {
                editor.move_prim(format!("{src}{i}").as_str(), format!("{dst}{i}").as_str())?;
            }
            editor.apply()?;
            Ok(())
        })?;
    }
    for i in 0..PRIMS {
        black_box(stage.attribute(format!("/Q{i}.x").as_str())?.get::<f64>()?);
    }
    measure("rename 1k attributes", PRIMS as u32, &[&stage], &heard, |_| {
        let mut editor = usd::NamespaceEditor::new(&stage);
        for i in 0..PRIMS {
            editor.move_property(format!("/Q{i}.x").as_str(), format!("/Q{i}.y").as_str())?;
        }
        editor.apply()?;
        Ok(())
    })?;
    measure(
        "rename 1k attributes and a prim",
        PRIMS as u32,
        &[&stage],
        &heard,
        |_| {
            let mut editor = usd::NamespaceEditor::new(&stage);
            for i in 0..PRIMS {
                editor.move_property(format!("/Q{i}.y").as_str(), format!("/Q{i}.x").as_str())?;
            }
            editor.move_prim("/X/O0", "/X/R0")?;
            editor.apply()?;
            Ok(())
        },
    )?;
    Ok(())
}

/// Resyncs `/` on the scene [`instanced`] resyncs while a sink asks for
/// complete prototype notices, and again after it leaves.
fn completion(listeners: Listeners) -> openusd::Result<()> {
    /// A sink that asks only for complete prototype notices.
    struct Complete;
    impl usd::StageSink for Complete {
        fn interests(&self) -> usd::Interests {
            usd::Interests::all()
        }
    }
    let dir = tempfile::tempdir()?;
    let stage = instances(dir.path())?;
    let heard = Rc::new(Heard::default());
    let _listening = Listening::install(&stage, listeners, &heard)?;
    let complete = stage.add_sink(Complete)?;
    measure("while asked", 1, &[&stage], &heard, |queued| {
        resync_root(&stage, "Scope", queued)
    })?;
    complete.detach().map_err(|(_, error)| error)?;
    measure("first after it left", 1, &[&stage], &heard, |queued| {
        resync_root(&stage, "Xform", queued)
    })
}

/// A root layer body of `prims` prims `/P{i}`, each with `double x = 0`.
fn prims_with_x(prims: usize) -> String {
    let mut body = String::new();
    for i in 0..prims {
        writeln!(body, "def \"P{i}\" {{\n    double x = 0\n}}").expect("a string takes text");
    }
    body
}

/// Reads `/P{i}.x` for each of `prims` prims, composing them.
fn read_x(stage: &Stage, prims: usize) -> openusd::Result<()> {
    for i in 0..prims {
        stage.attribute(format!("/P{i}.x").as_str())?.get::<f64>()?;
    }
    Ok(())
}

/// A root layer body of `mounts` prims `/P{i}`, each referencing `/R` in
/// `layer`.
fn mounting(layer: &str, mounts: usize) -> String {
    let mut body = String::new();
    for i in 0..mounts {
        writeln!(body, "def \"P{i}\" (references = @./{layer}@</R>) {{}}").expect("a string takes text");
    }
    body
}

/// A layer body of `header` and a prim `/R` with `children` children
/// `/R/C{c}`, each with a child `G`.
fn grandchildren(header: &str, children: usize) -> String {
    let mut body = format!("{header}def \"R\" {{\n");
    for c in 0..children {
        writeln!(body, "    def \"C{c}\" {{\n        def \"G\" {{}}\n    }}").expect("a string takes text");
    }
    body.push_str("}\n");
    body
}

/// Composes `/{prefix}{i}/C{c}/G` for each of `mounts` mounts of a
/// [`grandchildren`] layer.
fn compose_grandchildren(stage: &Stage, prefix: &str, mounts: usize, children: usize) -> openusd::Result<()> {
    for i in 0..mounts {
        for c in 0..children {
            stage.prim(format!("/{prefix}{i}/C{c}/G").as_str())?.is_valid()?;
        }
    }
    Ok(())
}

/// Reads `/P{i}.v` for each of `mounts` prims, composing them.
fn read_v(stage: &Stage, mounts: usize) -> openusd::Result<()> {
    for i in 0..mounts {
        stage.attribute(format!("/P{i}.v").as_str())?.get::<f64>()?;
    }
    Ok(())
}

/// Sets `/R.v` to a new value in `layer`, directly.
fn set_v(stage: &Stage, layer: &str, queued: &Queued) -> openusd::Result<()> {
    stage.edit_layer(layer, |e| {
        if let Some(mut v) = e.attribute_mut("/R.v")? {
            v.set(sdf::FieldKey::Default.as_str(), 1.0);
        }
        queued.mark();
        Ok(())
    })?;
    Ok(())
}

/// A stage of 2,000 instances of `/Asset` in `asset.usda`, with every
/// instance and its prototype composed.
fn instances(dir: &Path) -> openusd::Result<Stage> {
    const INSTANCES: usize = 2_000;
    write(
        dir,
        "asset.usda",
        "def \"Asset\" {\n    def \"G\" {\n        double x = 0\n    }\n}\n",
    )?;
    let mut body = String::new();
    for i in 0..INSTANCES {
        writeln!(
            body,
            "def \"I{i}\" (\n    instanceable = true\n    references = @./asset.usda@</Asset>\n) {{}}"
        )
        .expect("a string takes text");
    }
    let stage = open(dir, &body)?;
    for i in 0..INSTANCES {
        if let Some(prototype) = stage.prim(format!("/I{i}").as_str())?.prototype()? {
            stage.prim(prototype.append_child("G")?)?.is_valid()?;
        }
    }
    Ok(stage)
}

/// Resyncs `/` by setting the root layer's `fallbackPrimTypes` to map
/// `Light` to `fallback`.
fn resync_root(stage: &Stage, fallback: &str, queued: &Queued) -> openusd::Result<()> {
    let root = stage.root_layer().identifier().to_owned();
    let fallbacks = vt::Dictionary::from([("Light".to_string(), vt::Value::token_vec([fallback]))]);
    stage.edit_layer(&root, |e| {
        e.pseudo_root_mut()?
            .set("fallbackPrimTypes", vt::Value::Dictionary(fallbacks));
        queued.mark();
        Ok(())
    })?;
    Ok(())
}

/// The identifier of the loaded layer whose file name is `leaf`.
fn identifier_by_leaf(stage: &Stage, leaf: &str) -> String {
    stage
        .layer_identifiers()
        .into_iter()
        .find(|id| Path::new(id).ends_with(leaf))
        .expect("the layer is loaded")
}

/// Times one authoring call, `author`, and a [`Stage::flush`] of each of
/// `stages` after it, and prints the row for `ops` operations.
///
/// `author` may call [`Queued::mark`] once its edit is queued, just before
/// the commit: the time before the mark is the planning, the time after it
/// the commit and drain. Without a mark the whole call is the commit.
fn measure(
    label: &str,
    ops: u32,
    stages: &[&Stage],
    heard: &Heard,
    author: impl FnOnce(&Queued) -> openusd::Result<()>,
) -> openusd::Result<()> {
    heard.take();
    let queued = Queued(Cell::new(None));
    let call = Phase::start();
    author(&queued)?;
    let (plan, commit) = match queued.0.take() {
        Some(mark) => (mark.start - call.start, mark.end()),
        None => (Duration::ZERO, call.end()),
    };
    let flush = Phase::start();
    for stage in stages {
        stage.flush()?;
    }
    let flush = flush.end();
    let (work, paths, fields) = heard.take();
    let heap = if TRACKED.load(Ordering::Relaxed) {
        format!(
            "  commit peak {:>9} kept {:>10}  flush peak {:>9} kept {:>10}",
            mib(commit.peak),
            commit.kept(),
            mib(flush.peak),
            flush.kept()
        )
    } else {
        String::new()
    };
    println!(
        "  {label:<24} plan {:>8.3} ms  commit {:>9.3} ms  flush {:>8.3} ms  listener {:>8.3} ms  \
         {:>9.1} us/op  paths {:>6}  fields {:>6}{heap}",
        ms(plan),
        ms(commit.time),
        ms(flush.time),
        ms(work),
        (plan + commit.time).as_secs_f64() * 1e6 / f64::from(ops),
        paths,
        fields,
    );
    Ok(())
}

/// `time` in milliseconds.
fn ms(time: Duration) -> f64 {
    time.as_secs_f64() * 1e3
}

/// `bytes` as mebibytes with one decimal.
fn mib(bytes: usize) -> String {
    format!("{:.1} MiB", bytes as f64 / (1024.0 * 1024.0))
}

/// A change-notice scenario, run with the listeners it is given.
type Scenario = fn(Listeners) -> openusd::Result<()>;

/// The listeners a change-notice scenario runs with (`--listeners`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Listeners {
    /// Nothing listens.
    None,
    /// An [`UndoStage`] records each transaction.
    Undo,
    /// One sink asks for each composed notice and reads none of it.
    Noop,
    /// One sink reads each composed notice row by row.
    Rows,
    /// One sink reads the resynced, info-only and asset path sets of each
    /// composed notice.
    Closure,
    /// Four sinks read the resynced, info-only and asset path sets of each
    /// composed notice.
    Four,
}

impl Listeners {
    /// The set `--listeners` names, `None` for a name it does not know.
    fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "none" => Self::None,
            "undo" => Self::Undo,
            "noop" => Self::Noop,
            "rows" => Self::Rows,
            "closure" => Self::Closure,
            "four" => Self::Four,
            _ => return None,
        })
    }

    /// The name `--listeners` takes for the set.
    fn name(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Undo => "undo",
            Self::Noop => "noop",
            Self::Rows => "rows",
            Self::Closure => "closure",
            Self::Four => "four",
        }
    }
}

/// The listeners installed on one stage, held while the scenario runs: each
/// stops hearing the stage once dropped.
struct Listening {
    /// The undo stage recording each transaction, for [`Listeners::Undo`].
    undo: Option<UndoStage>,
    /// The subscriptions of the sinks.
    _sinks: Vec<usd::Subscription>,
}

impl Listening {
    /// Installs `listeners` on `stage`. A sink that reads a notice adds what
    /// it read to `heard`.
    fn install(stage: &Stage, listeners: Listeners, heard: &Rc<Heard>) -> openusd::Result<Self> {
        let (sinks, read): (usize, Option<Reader>) = match listeners {
            Listeners::None | Listeners::Undo => (0, None),
            Listeners::Noop => (1, None),
            Listeners::Rows => (1, Some(read_rows)),
            Listeners::Closure => (1, Some(read_sets)),
            Listeners::Four => (4, Some(read_sets)),
        };
        let sinks = (0..sinks)
            .map(|_| {
                let heard = Rc::clone(heard);
                stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &usd::ObjectsChanged<'_>| {
                    if let Some(read) = read {
                        heard.hear(change, read);
                    }
                }))
            })
            .collect::<openusd::Result<_>>()?;
        Ok(Self {
            undo: (listeners == Listeners::Undo).then(|| UndoStage::from(stage.clone())),
            _sinks: sinks,
        })
    }
}

/// What the sinks read, summed over every sink and notice.
#[derive(Default)]
struct Heard {
    /// The time the sinks spent reading.
    work: Cell<Duration>,
    /// The paths they read.
    paths: Cell<usize>,
    /// The changed fields they read.
    fields: Cell<usize>,
}

impl Heard {
    /// Reads `change` with `read`, adding the time it took and the paths
    /// and fields it read.
    fn hear(&self, change: &usd::ObjectsChanged<'_>, read: Reader) {
        let start = Instant::now();
        let (paths, fields) = read(change);
        self.paths.set(self.paths.get() + paths);
        self.fields.set(self.fields.get() + fields);
        self.work.set(self.work.get() + start.elapsed());
    }

    /// The time, paths and fields read since the last call, which are reset.
    fn take(&self) -> (Duration, usize, usize) {
        (self.work.take(), self.paths.take(), self.fields.take())
    }
}

/// How a sink reads a composed notice, returning the paths and the changed
/// fields it read.
type Reader = fn(&usd::ObjectsChanged<'_>) -> (usize, usize);

/// Reads the resynced, info-only and asset path sets of `change`, and the
/// changed fields of every info-only path.
fn read_sets(change: &usd::ObjectsChanged<'_>) -> (usize, usize) {
    let paths = change
        .resynced
        .iter()
        .chain(change.changed_info_only)
        .chain(change.asset_paths_resynced)
        .map(black_box)
        .count();
    let fields = change
        .changed_info_only
        .iter()
        .map(|path| change.changed_fields(path).map(black_box).count())
        .sum();
    (paths, fields)
}

/// Reads every row of `change`, and the changed fields of each info-only
/// row.
fn read_rows(change: &usd::ObjectsChanged<'_>) -> (usize, usize) {
    let (mut paths, mut fields) = (0, 0);
    for row in change.objects.iter() {
        black_box(row.path());
        paths += 1;
        if row.coverage() == Some(usd::ObjectCoverage::Info) {
            fields += row.changed_fields().map(black_box).count();
        }
    }
    (paths, fields)
}

/// Where an authoring call [`measure`] times has queued its edit.
struct Queued(Cell<Option<Phase>>);

impl Queued {
    /// Marks the edit queued: what follows is its commit.
    fn mark(&self) {
        self.0.set(Some(Phase::start()));
    }
}

/// One measured phase: the instant it began and the heap it began with.
struct Phase {
    start: Instant,
    live: usize,
}

/// What a [`Phase`] took.
struct Measured {
    time: Duration,
    /// The most heap held above the phase's start.
    peak: usize,
    /// The heap at the start and at the end.
    live: (usize, usize),
}

impl Phase {
    /// Starts a phase and resets the phase peak to the current heap.
    fn start() -> Self {
        let live = LIVE.load(Ordering::Relaxed);
        PHASE_PEAK.store(live, Ordering::Relaxed);
        Phase {
            start: Instant::now(),
            live,
        }
    }

    /// Ends the phase.
    fn end(self) -> Measured {
        let time = self.start.elapsed();
        Measured {
            time,
            peak: PHASE_PEAK.load(Ordering::Relaxed).saturating_sub(self.live),
            live: (self.live, LIVE.load(Ordering::Relaxed)),
        }
    }
}

impl Measured {
    /// The heap the phase kept, signed.
    fn kept(&self) -> String {
        match self.live {
            (before, after) if after >= before => format!("+{}", mib(after - before)),
            (before, after) => format!("-{}", mib(before - after)),
        }
    }
}

/// A one-clip set sourcing `/M` from `asset` over all time.
fn clip_set(asset: &str) -> vt::Value {
    let set = vt::Dictionary::from([
        (
            "assetPaths".to_string(),
            vt::Value::AssetPathVec(vec![asset.into()].into()),
        ),
        ("primPath".to_string(), vt::Value::String("/M".to_string())),
        (
            "active".to_string(),
            vt::Value::Vec2dVec(vec![gf::vec2d(0.0, 0.0)].into()),
        ),
    ]);
    vt::Value::Dictionary(vt::Dictionary::from([(
        "default".to_string(),
        vt::Value::Dictionary(set),
    )]))
}

/// Writes `body` under a `#usda 1.0` header as `dir/name`.
fn write(dir: &Path, name: &str, body: &str) -> std::io::Result<()> {
    fs::write(dir.join(name), format!("#usda 1.0\n{body}"))
}

/// Opens a stage on a root layer holding `body`, loading every payload.
fn open(dir: &Path, body: &str) -> openusd::Result<Stage> {
    write(dir, "root.usda", body)?;
    Stage::open(dir.join("root.usda").to_string_lossy())
}

/// Opens a stage on a root layer holding `body`, loading no payload.
fn open_none(dir: &Path, body: &str) -> openusd::Result<Stage> {
    write(dir, "root.usda", body)?;
    Stage::builder()
        .load(InitialLoadSet::LoadNone)
        .open(dir.join("root.usda").to_string_lossy())
}

/// Runs `work`, returning how long it took and what composing it cost.
fn timed(stage: &Stage, work: impl FnOnce() -> openusd::Result<()>) -> openusd::Result<(Duration, pcp::Tally)> {
    let before = stage.tally();
    let start = Instant::now();
    work()?;
    let time = start.elapsed();
    let after = stage.tally();
    Ok((
        time,
        pcp::Tally {
            visits: after.visits - before.visits,
            population_checks: after.population_checks - before.population_checks,
            builds: after.builds - before.builds,
            demands: after.demands - before.demands,
        },
    ))
}

/// Prints one measured row: the total and per-operation time over `ops`
/// operations, what composing cost, and the layers the stage holds after.
fn row(label: &str, time: Duration, ops: u32, tally: pcp::Tally, stage: &Stage) {
    println!(
        "  {label:<28} {:>10.3} ms  {:>9.1} us/op  builds {:>6}  demands {:>5}  visits {:>6}  layers {:>5}",
        time.as_secs_f64() * 1e3,
        time.as_secs_f64() * 1e6 / f64::from(ops),
        tally.builds,
        tally.demands,
        tally.visits,
        stage.layer_count(),
    );
}

/// System allocator wrapper that tracks live heap bytes and the peak since
/// the current phase began.
struct Tracking;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PHASE_PEAK: AtomicUsize = AtomicUsize::new(0);
/// Whether allocations are counted. `--no-heap` clears it.
static TRACKED: AtomicBool = AtomicBool::new(true);

impl Tracking {
    /// Records `delta` more live bytes and bumps the phase peak. The peak is
    /// written only when passed, so an allocation below it costs one atomic
    /// update and a load.
    fn add(delta: usize) {
        if !TRACKED.load(Ordering::Relaxed) {
            return;
        }
        let live = LIVE.fetch_add(delta, Ordering::Relaxed) + delta;
        if live > PHASE_PEAK.load(Ordering::Relaxed) {
            PHASE_PEAK.fetch_max(live, Ordering::Relaxed);
        }
    }

    /// Records `delta` fewer live bytes.
    fn sub(delta: usize) {
        if TRACKED.load(Ordering::Relaxed) {
            LIVE.fetch_sub(delta, Ordering::Relaxed);
        }
    }
}

// A `GlobalAlloc` implementation cannot be written in safe Rust: the trait is
// unsafe to implement and its methods take raw pointers. The crate denies
// `unsafe_code` everywhere else, so the exemption stops at this impl.
#[allow(unsafe_code)]
// SAFETY: every method forwards to the system allocator with the same arguments,
// only updating the byte counters around the real call.
unsafe impl GlobalAlloc for Tracking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: `layout` is passed through untouched, so it upholds whatever
        // the caller already guaranteed for it.
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            Tracking::add(layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` is the caller's, allocated by this allocator — and so by
        // `System` — with the same `layout`.
        unsafe { System.dealloc(ptr, layout) };
        Tracking::sub(layout.size());
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: as for `dealloc`, plus `new_size` reaches `System` unchanged.
        let new_ptr = unsafe { System.realloc(ptr, layout, new_size) };
        if !new_ptr.is_null() {
            if new_size >= layout.size() {
                Tracking::add(new_size - layout.size());
            } else {
                Tracking::sub(layout.size() - new_size);
            }
        }
        new_ptr
    }
}

#[global_allocator]
static ALLOCATOR: Tracking = Tracking;
