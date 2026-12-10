//! Stage sinks: installing them, and the composition hooks that deliver
//! what a recompose found to them.

use std::cell::Cell;
use std::collections::HashSet;
use std::rc::Rc;

use crate::usd::composition;
use crate::usd::sink::{Cause, Interests, StageSink, Subscription, TxnObserver};
use crate::{Result, pcp, sdf};

use super::commit::StageRecorder;
use super::{Installed, Stage, TargetLayer};

impl composition::CompositionHooks for Stage {
    fn subscribe_layer(&self, id: pcp::LayerId, layer: &sdf::LayerHandle) -> sdf::Subscription {
        layer
            .subscribe(Rc::new(StageRecorder::new(self.downgrade(), id)))
            .expect("a layer joins the stage between edits of its layers")
    }

    fn wants_notice(&self) -> bool {
        self.listeners.get().sinks > 0 || !self.observers.borrow().is_empty()
    }

    fn wants_objects(&self) -> bool {
        self.listeners.get().objects > 0
    }

    fn delivers(&self) -> bool {
        self.listeners.get().sinks > 0
    }

    fn deliver(&self, outgoing: &composition::Outgoing, next: &Cell<u64>) {
        match outgoing {
            composition::Outgoing::Record(notice) => {
                let change = notice.record.committed_change();
                self.each_sink_from(next, Interests::empty(), |sink| sink.after_commit(self, &change));
            }
            // What the transaction changed follows its record, to every sink
            // asking for it; an edit a sink makes in either is queued behind
            // both.
            composition::Outgoing::Objects(notice) => {
                let Some(payload) = &notice.payload else {
                    return;
                };
                let record = &notice.record;
                let cause = Cause::Commit(record.generation);
                let objects = payload.objects_changed(&cause, &record.layer_changes);
                self.each_sink_from(next, Interests::OBJECTS, |sink| sink.objects_changed(self, &objects));
            }
            composition::Outgoing::Aborted(generation) => {
                self.each_sink_from(next, Interests::empty(), |sink| sink.aborted(self, *generation));
            }
            composition::Outgoing::Stage(_, notice) => match &**notice {
                composition::StageNotice::EditTarget => {
                    self.each_sink_from(next, Interests::empty(), |sink| sink.edit_target_changed(self));
                }
                composition::StageNotice::Muting { layer, muted } => {
                    self.each_sink_from(next, Interests::empty(), |sink| {
                        sink.layer_muting_changed(self, layer, *muted);
                    });
                }
                composition::StageNotice::Objects(cause, payload) => {
                    let change = payload.objects_changed(cause, &[]);
                    self.each_sink_from(next, Interests::OBJECTS, |sink| sink.objects_changed(self, &change));
                }
            },
        }
    }

    fn observe(&self, notice: &composition::CompositionNotice) {
        let observers = self.observers.borrow().snapshot();
        if observers.is_empty() {
            return;
        }
        let change = notice.record.committed_change();
        for observer in observers {
            observer.committed(self, &change, &notice.footprints);
        }
    }

    fn observe_abort(&self, generation: u64) {
        for observer in self.observers.borrow().snapshot() {
            observer.aborted(generation);
        }
    }

    fn departed(&self, layers: &HashSet<pcp::LayerId>) {
        for observer in self.observers.borrow().snapshot() {
            observer.departed(layers);
        }
    }

    fn edit_target_layers(&self) -> Vec<TargetLayer> {
        let mut layers = self.saved_edit_targets.borrow().clone();
        layers.push(self.edit_target.borrow().target_layer().clone());
        layers
    }

    fn held_layers(&self) -> HashSet<pcp::LayerId> {
        let mut layers = HashSet::new();
        for observer in self.observers.borrow().snapshot() {
            observer.held_layers(&mut layers);
        }
        layers
    }

    fn match_interests(&self) {
        // Completion switches whenever no composition operation is
        // part-way, which a fan-out is not: a later sink's read composes
        // only what it asks for.
        if self.sinks_changed.get() && self.composition.is_idle() {
            self.composition.set_complete(self.listeners.get().prototypes > 0);
        }
    }

    fn reap_sinks(&self) {
        self.match_interests();
        if !self.sinks_changed.get() || !self.composition.at_sink_boundary() {
            return;
        }
        let Ok(mut sinks) = self.sinks.try_borrow_mut() else {
            return;
        };
        let ended = sinks.take_if(|installed| !installed.active.get());
        drop(sinks);
        self.sinks_changed.set(false);
        if self.listeners.get().objects == 0 {
            self.composition.forget_discovered();
        }
        // The ended sinks drop last, with no borrow held: dropping one runs
        // user code, which may call the stage.
        drop(ended);
    }
}

impl Stage {
    /// Install a [`StageSink`] (C++ `TfNotice::Register`, generalized) and
    /// return its [`Subscription`], which keeps it installed: the sink stays
    /// until the subscription drops, or until the stage drops. A bare
    /// `Fn(&Stage, &CommittedChange)` closure is a sink, so this takes either a
    /// full sink type or a closure observer.
    ///
    /// Sinks observe each transaction
    /// ([`after_commit`](StageSink::after_commit)), each composed change
    /// ([`objects_changed`](StageSink::objects_changed)) and lifecycle changes,
    /// fired after composition is invalidated and the stage borrows are
    /// released, so a sink may read or re-author the stage, and end any sink's
    /// subscription, but not install a sink from within a callback. A sink that
    /// retains stage access should capture a [`WeakStage`](super::WeakStage)
    /// from [`downgrade`](Self::downgrade), not a [`Stage`] clone (which would
    /// leak the stage through a reference cycle). To observe a single layer's
    /// edits regardless of composition, install an [`sdf::LayerSink`] on the
    /// layer instead.
    ///
    /// Fails with [`sdf::LayerError::Busy`], installing nothing, where what
    /// is pending cannot be delivered to the sinks already installed first
    /// ([`flush`](Self::flush)): inside an edit of a layer on the stage's
    /// registry, from user code composition runs, from a sink's callback, or
    /// where a sink read during that delivery and what it found is left for a
    /// later one. A stage poisoned before or during the delivery installs the
    /// sink, which hears nothing.
    pub fn add_sink<S: StageSink + 'static>(&self, sink: S) -> Result<Subscription> {
        // Asked first: what the answer's user code finds goes out before the
        // sink joins.
        let interests = sink.interests();
        // Any edit already committed (e.g. a direct commit through a `layer`
        // handle awaiting drain), and what reads found, go to the current set
        // before this sink joins, so a sink only ever observes what happened
        // after it was installed.
        self.flush_sinks()?;
        let active = Rc::new(Cell::new(true));
        let installed = Installed {
            active: Rc::clone(&active),
            interests,
        };
        self.sinks
            .try_borrow_mut()
            .map_err(|_| sdf::LayerError::Busy)?
            .insert(Rc::new(sink), installed);
        if interests.contains(Interests::OBJECTS) {
            self.composition.listen();
        }
        self.count_sinks(interests, true);
        Ok(Subscription::new(self.downgrade(), active, interests))
    }

    /// Counts a sink asking for `interests` joining the stage's
    /// [`listeners`](super::StageInner::listeners), or leaving them, then
    /// catches up with the changed sink set if the stage is at a boundary
    /// ([`reap_sinks`](composition::CompositionHooks::reap_sinks)).
    pub(in crate::usd) fn count_sinks(&self, interests: Interests, joining: bool) {
        let mut listeners = self.listeners.get();
        listeners.count(interests, joining);
        self.listeners.set(listeners);
        self.sinks_changed.set(true);
        composition::CompositionHooks::reap_sinks(self);
    }

    /// Delivers what is pending to the installed sinks before the set
    /// changes ([`flush`](Self::flush)). A poisoned stage delivers nothing,
    /// so its set changes freely, and so does one a sink poisons during the
    /// delivery. Fails with [`sdf::LayerError::Busy`] where `flush` does,
    /// where what a sink found during the delivery is left for a later one,
    /// and from a sink's callback, whose fan-out would deliver what is
    /// pending only after the set changed.
    pub(in crate::usd) fn flush_sinks(&self) -> Result<()> {
        if self.sinks.try_borrow_mut().is_err() {
            return Err(sdf::LayerError::Busy.into());
        }
        if self.composition.is_poisoned() {
            return Ok(());
        }
        match self.composition.flush(self) {
            Err(_) if self.composition.is_poisoned() => return Ok(()),
            result => result?,
        }
        if self.composition.has_undelivered() {
            return Err(sdf::LayerError::Busy.into());
        }
        Ok(())
    }

    /// Delivers to the stage's sinks what reads found since the last drain
    /// ([`Cause::Found`]), with every edit pending: a read that
    /// loads a layer recomposes prims, and tells the sinks no earlier than
    /// the next drain of an edit, or this call.
    ///
    /// Fails with [`sdf::LayerError::Busy`], delivering nothing, where it
    /// could not deliver everything: inside an edit of a layer on the stage's
    /// registry, or from user code composition runs. Fails with
    /// [`pcp::QueryError::Poisoned`] on a poisoned stage, and on one a sink
    /// poisons during the delivery. A sink that reads during the delivery
    /// and finds more has that delivered too, before the call returns, unless
    /// the stage is then busy: what it found waits for the next delivery, and
    /// the call still succeeds. Called from a sink, the notice follows the
    /// ones being delivered.
    pub fn flush(&self) -> Result<()> {
        Ok(self.composition.flush(self)?)
    }

    /// Install `observer` to hear each transaction outcome as it is
    /// reconciled.
    pub(in crate::usd) fn add_observer(&self, observer: Rc<dyn TxnObserver>) -> sdf::sink::Id<dyn TxnObserver> {
        // The observer hears only of later edits, unless an edit of the
        // stage's layers holds them: what it keeps queued then reconciles
        // after the observer joins.
        // TODO: refuse with `Busy` there, as `add_sink` does, once
        // `UndoStage` and `ReplayStage` construct fallibly.
        self.process_pending();
        self.observers.borrow_mut().add(observer)
    }

    /// Remove the observer with `id`.
    pub(in crate::usd) fn remove_observer(&self, id: sdf::sink::Id<dyn TxnObserver>) {
        // The observer hears of every edit made while it was installed,
        // unless an edit of the stage's layers holds them; it is removed
        // regardless, since a wrapper's drop removes it.
        self.process_pending();
        self.observers.borrow_mut().remove(id);
    }
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::fs;
    use std::path::Path as FsPath;

    use crate::usd::stage::WeakStage;
    use crate::usd::stage::tests::{
        Endings, Events, Heard, NESTED, Recomposed, Slot, clip_fixture, clip_x, define_raw, ending, found,
        hooked_stage, recorder_counts, scene,
    };
    use crate::{usd, vt};

    use super::*;

    /// A stage over [`clip_fixture`] in `dir` whose clip a read found
    /// missing, with a [`Recomposed`] sink installed, after the clip's file
    /// appears; returns the stage, what the sink heard and its subscription.
    fn clip_missing(dir: &FsPath) -> Result<(Stage, Heard, Subscription)> {
        let stage = Stage::open(clip_fixture(dir, "late.usda")?)?;
        let heard = Rc::new(RefCell::new(Vec::new()));
        let sink = stage.add_sink(Recomposed(Rc::clone(&heard)))?;
        assert_eq!(clip_x(&stage)?, None);
        fs::copy(dir.join("clip.usda"), dir.join("late.usda"))?;
        Ok((stage, heard, sink))
    }

    /// A flush delivers what a read found, with no edit to drain.
    #[test]
    fn flush_delivers_discovery() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, heard, _sink) = clip_missing(dir.path())?;
        let commits = Rc::new(Cell::new(0));
        let counted = Rc::clone(&commits);
        let _sink = stage.add_sink(move |_: &Stage, _: &usd::CommittedChange<'_>| counted.set(counted.get() + 1))?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        assert!(heard.borrow().is_empty());

        stage.flush()?;
        assert_eq!(*heard.borrow(), [vec![sdf::path("/A")?]]);
        // The recovered clip reaches sinks as one subtree of a
        // `Cause::Found` notice, with no `after_commit`, and a second flush
        // has nothing more to deliver.
        stage.flush()?;
        assert_eq!(*heard.borrow(), [vec![sdf::path("/A")?]]);
        assert_eq!(commits.get(), 0);
        Ok(())
    }

    /// What a read found goes out once, ahead of an interpolation change.
    #[test]
    fn interpolation_after_found() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, heard, _sink) = clip_missing(dir.path())?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        stage.set_interpolation(usd::InterpolationType::Held);
        assert_eq!(*heard.borrow(), [vec![sdf::path("/A")?], vec![sdf::Path::abs_root()]]);
        Ok(())
    }

    /// A retry's notice follows what reads found before it.
    #[test]
    fn retry_after_discovery() -> Result<()> {
        struct Order(Rc<RefCell<Vec<&'static str>>>);
        impl StageSink for Order {
            fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
                let heard = match change.cause {
                    usd::Cause::LoadsRetried => "retried",
                    _ => "found",
                };
                self.0.borrow_mut().push(heard);
            }
        }
        let dir = tempfile::tempdir()?;
        let root = clip_fixture(dir.path(), "late.usda")?;
        let text = fs::read_to_string(&root)?;
        fs::write(&root, format!("{text}def \"P\" (references = @./broken.usda@) {{}}\n"))?;
        fs::write(dir.path().join("broken.usda"), "#usda 1.0\ndef Broken {{{ not valid\n")?;
        let stage = Stage::open(&root)?;
        assert!(stage.prim("/P")?.is_valid()?);
        let heard = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Order(Rc::clone(&heard)))?;
        assert_eq!(clip_x(&stage)?, None);
        fs::copy(dir.path().join("clip.usda"), dir.path().join("late.usda"))?;
        assert_eq!(clip_x(&stage)?, Some(5.0));

        stage.retry_loads()?;
        assert_eq!(*heard.borrow(), ["found", "retried"]);
        Ok(())
    }

    /// A flush inside an edit of the stage's layers fails with `Busy`, and
    /// what reads found waits for the next one.
    #[test]
    fn flush_busy_in_edit() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, heard, _sink) = clip_missing(dir.path())?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        let handle = stage.root_layer();

        let inside = sdf::layer_store::tests::inside_edit(&handle, || stage.flush());
        assert!(
            matches!(
                inside,
                Err(crate::Error::Query(pcp::QueryError::Layer(ref e))) if matches!(**e, sdf::LayerError::Busy)
            ),
            "{inside:?}"
        );
        assert!(heard.borrow().is_empty());
        stage.flush()?;
        assert_eq!(*heard.borrow(), [vec![sdf::path("/A")?]]);
        Ok(())
    }

    /// Whether `result` failed with [`sdf::LayerError::Busy`].
    fn is_busy<T>(result: &Result<T>) -> bool {
        matches!(result, Err(crate::Error::Query(pcp::QueryError::Layer(error))) if matches!(**error, sdf::LayerError::Busy))
    }

    /// Where what reads found cannot be delivered — inside an edit of the
    /// stage's layers — neither adding a sink nor detaching one changes the
    /// set: a new sink would hear what predates it, and a leaving one would
    /// miss what it was installed for. Detaching hands the subscription back.
    #[test]
    fn sink_busy_in_edit() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, first, _sink) = clip_missing(dir.path())?;
        let second: Heard = Rc::default();
        let sink = stage.add_sink(Recomposed(Rc::clone(&second)))?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        let handle = stage.root_layer();

        let third: Heard = Rc::default();
        let (added, detached) = sdf::layer_store::tests::inside_edit(&handle, || {
            (is_busy(&stage.add_sink(Recomposed(Rc::clone(&third)))), sink.detach())
        });
        assert!(added, "an edit holds the layers too");
        let (sink, error) = detached.expect_err("the stage is busy");
        assert!(is_busy::<()>(&Err(error)));

        stage.flush()?;
        let heard = [vec![sdf::path("/A")?]];
        assert_eq!(*first.borrow(), heard);
        assert_eq!(*second.borrow(), heard, "the sink stayed installed");
        assert!(third.borrow().is_empty(), "the sink was never installed");
        sink.detach().map_err(|(_, error)| error)?;
        assert_eq!(Rc::strong_count(&second), 1, "the detached sink is gone");
        Ok(())
    }

    /// Adding a sink delivers what reads found to the sinks already there,
    /// and the new one hears none of it.
    #[test]
    fn add_sink_flushes() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, first, _sink) = clip_missing(dir.path())?;
        assert_eq!(clip_x(&stage)?, Some(5.0));

        let second = Rc::new(RefCell::new(Vec::new()));
        let _second = stage.add_sink(Recomposed(Rc::clone(&second)))?;
        assert_eq!(*first.borrow(), [vec![sdf::path("/A")?]], "adding a sink flushes");
        assert!(second.borrow().is_empty(), "the new sink hears nothing older");
        stage.flush()?;
        assert_eq!(first.borrow().len(), 1, "nothing is left to deliver");
        Ok(())
    }

    /// What a sink's callback reads during the flush adding a sink finds is
    /// delivered to the sinks already there, and the new one hears none of
    /// it.
    #[test]
    fn add_sink_reflushes() -> Result<()> {
        /// Reads `/B.x`, whose clip a read found missing, on hearing a
        /// discovery.
        struct Reader;
        impl StageSink for Reader {
            fn objects_changed(&self, stage: &Stage, change: &usd::ObjectsChanged<'_>) {
                if found(change.cause) {
                    assert_eq!(b_x(stage).expect("the clip reads"), Some(5.0));
                }
            }
        }
        /// The value of `/B.x` at time 0.
        fn b_x(stage: &Stage) -> Result<Option<f64>> {
            stage.attribute("/B.x")?.get_at::<f64>(usd::TimeCode::new(0.0))
        }
        let dir = tempfile::tempdir()?;
        let root = clip_fixture(dir.path(), "late.usda")?;
        let text = fs::read_to_string(&root)?;
        let b = text
            .replace("#usda 1.0\n", "")
            .replace("\"A\"", "\"B\"")
            .replace("late.usda", "late_b.usda");
        fs::write(&root, format!("{text}{b}"))?;
        let stage = Stage::open(&root)?;
        let first: Heard = Rc::default();
        let _first = stage.add_sink(Recomposed(Rc::clone(&first)))?;
        let _reader = stage.add_sink(Reader)?;
        assert_eq!((clip_x(&stage)?, b_x(&stage)?), (None, None));
        fs::copy(dir.path().join("clip.usda"), dir.path().join("late.usda"))?;
        fs::copy(dir.path().join("clip.usda"), dir.path().join("late_b.usda"))?;
        assert_eq!(clip_x(&stage)?, Some(5.0));

        let second: Heard = Rc::default();
        let _second = stage.add_sink(Recomposed(Rc::clone(&second)))?;
        let heard = [vec![sdf::path("/A")?], vec![sdf::path("/B")?]];
        assert_eq!(*first.borrow(), heard, "the read's discovery went out");
        assert!(second.borrow().is_empty(), "the new sink hears nothing older");
        Ok(())
    }

    /// A read that recovers a clip it found missing earlier tells the
    /// stage's sinks at the next drain of an edit, not during the read: the
    /// clip's anchor is recomposed.
    #[test]
    fn clip_recovery_reported() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let (stage, heard, _sink) = clip_missing(dir.path())?;
        assert_eq!(clip_x(&stage)?, Some(5.0));
        assert!(heard.borrow().is_empty(), "a read delivers nothing");
        stage.process_pending();
        assert!(heard.borrow().is_empty(), "nothing is queued to drain");
        stage.define_prim("/Unrelated")?;
        assert_eq!(*heard.borrow(), [vec![sdf::path("/A")?]]);
        Ok(())
    }

    /// A layer sink can read the stage from its `after_commit` during a stage
    /// edit, as it can during a direct edit: the stage delivers its commit
    /// once it has released the graph.
    #[test]
    fn sink_reads_stage_edit() -> Result<()> {
        let stage = Stage::builder().in_memory("root.usda")?;
        stage.define_prim("/A")?;
        let root = stage.root_layer().identifier().to_string();
        let seen = Rc::new(Cell::new(None));
        let sink = {
            let (stage, seen) = (stage.clone(), seen.clone());
            stage.root_layer().add_sink(move |_: &str, _: &sdf::ChangeList| {
                seen.set(Some(stage.root_layer().identifier().to_owned()));
            })?
        };
        stage.define_prim("/Outer")?;
        stage.root_layer().remove_sink(sink)?;
        assert_eq!(seen.take().as_deref(), Some(root.as_str()));
        Ok(())
    }

    /// The stage asks a sink for complete notices once, when it is
    /// installed: removing another sink asks no one, so a sink that reads
    /// the stage as it answers is never asked while the set is borrowed.
    #[test]
    fn complete_asked_once() -> Result<()> {
        struct Reading(WeakStage, Rc<Cell<u32>>);
        impl usd::StageSink for Reading {
            fn interests(&self) -> usd::Interests {
                self.1.set(self.1.get() + 1);
                let stage = self.0.upgrade().expect("the stage is alive");
                let _ = stage.prim("/A").expect("a prim path").is_valid();
                usd::Interests::all()
            }
        }
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), NESTED, &[], "none.usda")?;
        let asked = Rc::new(Cell::new(0));
        let _reading = stage.add_sink(Reading(stage.downgrade(), Rc::clone(&asked)))?;
        let other = stage.add_sink(Events(Rc::default(), true))?;
        drop(other);
        assert_eq!(asked.get(), 1);
        Ok(())
    }

    /// A sink asking only for transaction records hears each edit's layer
    /// records and never a composed report: the report is built once a
    /// sink asking for it joins (a closure observing commits does not, one
    /// observing composed changes does), and reaches that sink alone.
    #[test]
    fn interests_gate_report() -> Result<()> {
        /// Each transaction's record count and how many paths what it
        /// changed resyncs.
        struct Records(Rc<RefCell<Vec<(usize, usize)>>>);
        impl usd::StageSink for Records {
            fn interests(&self) -> usd::Interests {
                usd::Interests::TRANSACTIONS
            }
            fn after_commit(&self, _: &Stage, change: &usd::CommittedChange<'_>) {
                self.0.borrow_mut().push((change.layer_changes.len(), 0));
            }
            fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
                if let Some((_, resynced)) = self.0.borrow_mut().last_mut() {
                    *resynced = change.resynced.len();
                }
            }
        }
        let stage = Stage::builder().in_memory("anon.usda")?;
        let heard = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Records(Rc::clone(&heard)))?;
        stage.define_prim("/A")?;
        assert_eq!(*heard.borrow(), [(1, 0)]);
        let _commits = stage.add_sink(|_: &Stage, _: &usd::CommittedChange<'_>| {})?;
        stage.define_prim("/B")?;
        assert_eq!(*heard.borrow(), [(1, 0), (1, 0)]);
        let objects = Rc::new(Cell::new(0));
        let count = Rc::clone(&objects);
        let _objects = stage.add_sink(usd::ObjectsSink(move |_: &Stage, change: &usd::ObjectsChanged<'_>| {
            count.set(count.get() + change.resynced.len());
        }))?;
        stage.define_prim("/C")?;
        // The report reaches the sink asking for it alone.
        assert_eq!(*heard.borrow(), [(1, 0), (1, 0), (1, 0)]);
        assert_eq!(objects.get(), 1);
        Ok(())
    }

    /// What a read found while no sink asks for composed reports is not
    /// kept: a sink asking for them, installed later, hears nothing of it,
    /// while a sink asking for transactions alone stays installed
    /// throughout.
    #[test]
    fn read_unheard_forgotten() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), NESTED, &[], "none.usda")?;
        let _commits = stage.add_sink(|_: &Stage, _: &usd::CommittedChange<'_>| {})?;
        let first = stage.add_sink(Events(Rc::new(RefCell::new(Vec::new())), true))?;
        drop(first);
        stage.flush()?;
        stage.prim("/A")?.prototype()?.expect("/A is an instance");
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        stage.flush()?;
        assert!(events.borrow().is_empty(), "{:?}", events.borrow());
        Ok(())
    }

    /// What a read registered, and the prototype nested in it that settles
    /// later, go out together ahead of an edit queued after the read, at a
    /// flush.
    #[test]
    fn flush_read_before_queued() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let stage = hooked_stage(dir.path(), NESTED, &[], "none.usda")?;
        let events = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&events), true))?;
        let outer = stage.prim("/A")?.prototype()?.expect("/A is an instance");
        let layer = stage.root_layer();
        {
            let _layers = stage.layers();
            define_raw(&layer, "/Later");
        }
        stage.flush()?;
        let prototypes = stage.prototypes()?;
        assert_eq!(prototypes.len(), 2, "{prototypes:?}");
        assert!(prototypes.contains(&outer));
        // The read discovered the outer prototype, and the nested one the
        // work it left composed, in the same notice.
        assert_eq!(
            *events.borrow(),
            [("discovered", prototypes), ("commit", vec![sdf::path("/Later")?])]
        );
        Ok(())
    }

    /// A sink that ends its own subscription hears nothing more, and is
    /// let go once the delivery it ended in is over.
    #[test]
    fn sink_ends_itself() -> Result<()> {
        let stage = Stage::builder().in_memory("anon.usda")?;
        let log = Endings::default();
        let _slot = ending(&stage, "a", &log, None, false)?;
        stage.define_prim("/A")?;
        assert_eq!(*log.borrow(), ["a before", "a after", "a dropped"]);
        stage.define_prim("/B")?;
        assert_eq!(log.borrow().len(), 3, "the ended sink hears nothing more");
        assert_eq!(recorder_counts(&stage).0, 0);
        Ok(())
    }

    /// A sink that ends a later sink's subscription, from `after_commit` or
    /// `before_commit`, keeps it from hearing the rest of the notice under
    /// way.
    #[test]
    fn sink_ends_later() -> Result<()> {
        for before in [false, true] {
            let stage = Stage::builder().in_memory("anon.usda")?;
            let log = Endings::default();
            let later = Slot::default();
            let _first = ending(&stage, "a", &log, Some(&later), before)?;
            later.replace(ending(&stage, "b", &log, None, false)?.take());
            stage.define_prim("/A")?;
            let heard: &[&str] = match before {
                true => &["a before", "a after", "b dropped"],
                false => &["a before", "b before", "a after", "b dropped"],
            };
            assert_eq!(*log.borrow(), heard, "before: {before}");
            stage.define_prim("/B")?;
            assert_eq!(log.borrow()[heard.len()..], ["a before", "a after"], "before: {before}");
        }
        Ok(())
    }

    /// A subscription dropped inside an edit of the stage's layers ends at
    /// once, so its sink hears nothing of the edit, but the sink itself is
    /// let go only once the edit is over.
    #[test]
    fn sink_ends_in_edit() -> Result<()> {
        let stage = Stage::builder().in_memory("anon.usda")?;
        let log = Endings::default();
        let slot = ending(&stage, "a", &log, None, false)?;
        stage.root_layer().edit(|e| {
            sdf::PrimSpec::new(e.data_mut(), "/A", sdf::Specifier::Def, "")?;
            drop(slot.take());
            assert_eq!(recorder_counts(&stage).0, 0, "the subscription ended");
            assert!(log.borrow().is_empty(), "the sink is kept until the edit ends");
            Ok(())
        })?;
        stage.process_pending();
        assert_eq!(*log.borrow(), ["a dropped"]);
        Ok(())
    }

    /// A library prototype, and `/W` holding an instance of it.
    const HOLDER: &str = "def \"Lib\"\n{\n    def \"m\" {}\n}\ndef \"W\"\n{\n    def \"I\" (\n        instanceable = true\n        references = </Lib>\n    ) {}\n}\n";

    /// An interpolation change composes no prototype a read has not, even
    /// for a sink asking for every prototype.
    #[test]
    fn interpolation_composes_nothing() -> Result<()> {
        let (_dir, stage) = scene(&[("root.usda", HOLDER)])?;
        let heard = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&heard), true))?;
        stage.set_interpolation(usd::InterpolationType::Held);
        stage.flush()?;
        assert!(stage.cache().prototypes().is_empty(), "nothing read /W/I");
        assert_eq!(*heard.borrow(), [("recomposed", vec![sdf::Path::abs_root()])]);
        Ok(())
    }

    /// A variable selecting another root sublayer resyncs `/` alone, and its
    /// walk composes again every prototype, the one nested in another
    /// included, for a sink asking for every prototype.
    #[test]
    fn root_resync_walks_nested() -> Result<()> {
        const ROOT: &str = r#"(
    expressionVariables = { string V = "v1" }
    subLayers = [@`"./${V}.usda"`@]
)
class "Inner"
{
    def "Leaf" {}
}
class "Lib"
{
    def "P"
    {
        def "N" (
            instanceable = true
            references = </Inner>
        ) {}
    }
}
def "A" (
    instanceable = true
    references = </Lib/P>
) {}
"#;
        let (_dir, stage) = scene(&[("root.usda", ROOT), ("v1.usda", ""), ("v2.usda", "")])?;
        let heard = Rc::new(RefCell::new(Vec::new()));
        assert_eq!(stage.prototypes()?.len(), 2, "/A and its nested N");
        let _sink = stage.add_sink(Events(Rc::clone(&heard), true))?;
        let v2 = vt::Value::String("v2".into());
        stage.set_expression_variables(HashMap::from([("V".to_string(), v2)]))?;
        stage.flush()?;
        assert_eq!(*heard.borrow(), [("commit", vec![sdf::Path::abs_root()])]);
        assert_eq!(stage.cache().prototypes().len(), 2, "the walk composed both again");
        Ok(())
    }

    /// Edits settling together after one resynced `/` name no prototype root
    /// their settling composed: `/` stands for it, as it does when one
    /// transaction settles, and the sink reading the prototypes in its
    /// delivery finds it composed.
    #[test]
    fn root_resync_batched() -> Result<()> {
        /// The number of prototypes the cache holds at each delivery.
        struct Prototypes(Rc<RefCell<Vec<usize>>>);
        impl StageSink for Prototypes {
            fn interests(&self) -> usd::Interests {
                usd::Interests::PROTOTYPES
            }
            fn objects_changed(&self, stage: &Stage, _: &usd::ObjectsChanged<'_>) {
                self.0.borrow_mut().push(stage.cache().prototypes().len());
            }
        }
        const ROOT: &str = r#"(
    expressionVariables = { string V = "v1" }
    subLayers = [@`"./${V}.usda"`@]
)
class "Inner"
{
    def "Leaf" {}
}
def "A" (
    instanceable = true
    references = </Inner>
) {}
class "Other"
{
    def "Leaf" {}
}
def "B" (
    references = </Other>
) {}
"#;
        let (_dir, stage) = scene(&[("root.usda", ROOT), ("v1.usda", ""), ("v2.usda", "")])?;
        assert_eq!(stage.prototypes()?.len(), 1);
        let heard = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&heard), true))?;
        let counts = Rc::new(RefCell::new(Vec::new()));
        let _prototypes = stage.add_sink(Prototypes(Rc::clone(&counts)))?;
        let layer = stage.root_layer();
        {
            // The layers borrowed, the edits queue to settle together.
            let _layers = stage.layers();
            layer.edit(|e| {
                let v2 = vt::Value::String("v2".into());
                e.pseudo_root_mut()?
                    .set_expression_variables(HashMap::from([("V".to_string(), v2)]));
                Ok(())
            })?;
            layer.edit(|e| {
                if let Some(mut b) = e.prim_mut("/B")? {
                    b.set_instanceable(true);
                }
                Ok(())
            })?;
        }
        stage.flush()?;
        let commits = [
            ("commit", vec![sdf::Path::abs_root()]),
            ("commit", vec![sdf::path("/B")?]),
        ];
        assert_eq!(*heard.borrow(), commits);
        assert_eq!(*counts.borrow(), [2, 2], "/B's prototype is composed before delivery");
        Ok(())
    }

    /// A change resyncing `/` beside a prim of a prototype that stays
    /// registered names `/` alone, and still walks that prim: the instance
    /// the change gave it composes its prototype, for a sink asking for every
    /// prototype.
    #[test]
    fn root_resync_walks_prototype() -> Result<()> {
        const ROOT: &str = r#"class "Inner"
{
    def "Leaf" {}
}
class "Lib"
{
    def "P"
    {
        def "N" (
            references = </Inner>
        ) {}
    }
}
def "A" (
    instanceable = true
    references = </Lib/P>
) {}
def "B" {}
"#;
        let (_dir, stage) = scene(&[("root.usda", ROOT)])?;
        let outer = stage.prototypes()?;
        assert_eq!(outer.len(), 1, "/A alone");
        let heard = Rc::new(RefCell::new(Vec::new()));
        let _sink = stage.add_sink(Events(Rc::clone(&heard), true))?;
        stage.root_layer().edit(|e| {
            let order = vt::Value::TokenVec(vec!["B".into(), "A".into()].into());
            e.data_mut().set_field(&sdf::Path::abs_root(), "primOrder", order);
            let m = sdf::path("/Lib/P/M")?;
            sdf::PrimSpec::new(e.data_mut(), "/Lib/P/M", sdf::Specifier::Def, "")?;
            let references = sdf::ReferenceListOp::explicit([sdf::Reference {
                prim_path: sdf::path("/Inner")?,
                ..Default::default()
            }]);
            let data = e.data_mut();
            data.set_field(&m, "references", vt::Value::ReferenceListOp(references));
            data.set_field(&m, "instanceable", vt::Value::Bool(true));
            Ok(())
        })?;
        stage.flush()?;
        assert_eq!(*heard.borrow(), [("commit", vec![sdf::Path::abs_root()])]);
        let cache = stage.cache();
        assert!(cache.is_prototype(&outer[0]), "the change keeps /A's prototype");
        let m = outer[0].append_child("M")?;
        let registered = (cache.prototypes().iter()).any(|inner| cache.instances_of(inner).contains(&m));
        assert!(registered, "the walk registered {m}");
        Ok(())
    }

    /// Resyncs [`HOLDER`]'s `/W`, which nothing has read, by authoring its
    /// `active` opinion, returning how many prototypes the stage registered.
    fn resync_holder(stage: &Stage) -> Result<usize> {
        assert!(stage.cache().prototypes().is_empty(), "nothing read /W/I");
        stage.root_layer().edit(|e| {
            e.data_mut()
                .set_field(&sdf::path("/W")?, "active", vt::Value::Bool(true));
            Ok(())
        })?;
        stage.process_pending();
        Ok(stage.cache().prototypes().len())
    }

    /// [`resync_holder`] on a stage over [`HOLDER`] with an ordinary sink and
    /// `asked` sinks asking for every prototype, the first `dropped` of
    /// them dropped first; returns what it registered and whether the
    /// ordinary sink heard the resync.
    fn completed(asked: usize, dropped: usize) -> Result<(usize, bool)> {
        let (_dir, stage) = scene(&[("root.usda", HOLDER)])?;
        let heard = Rc::new(RefCell::new(Vec::new()));
        let _ordinary = stage.add_sink(Events(Rc::clone(&heard), false))?;
        let mut asking = (0..asked)
            .map(|_| stage.add_sink(Events(Rc::default(), true)))
            .collect::<Result<Vec<_>>>()?;
        asking.drain(..dropped);
        let registered = resync_holder(&stage)?;
        assert!(stage.prim("/W/I")?.prototype()?.is_some(), "a read composes it");
        Ok((registered, !heard.borrow().is_empty()))
    }

    /// A resync composes its subtree whole for the prototypes it holds only
    /// while a sink asks for them: once the last one's subscription ends,
    /// settling composes only what is read, though an ordinary sink stays.
    #[test]
    fn completion_ends_with_last() -> Result<()> {
        assert_eq!(completed(1, 0)?, (1, true), "the walk registered /W/I");
        assert_eq!(completed(2, 1)?, (1, true), "a requester remains");
        assert_eq!(completed(1, 1)?, (0, true), "nothing composed /W/I");
        Ok(())
    }

    /// The last subscription asking for every prototype, ended from another
    /// sink's delivery, ends the completion at once.
    #[test]
    fn completion_ends_in_delivery() -> Result<()> {
        let (_dir, stage) = scene(&[("root.usda", HOLDER)])?;
        let last = Slot::default();
        let ending = Rc::clone(&last);
        let _ends = stage.add_sink(move |stage: &Stage, _: &usd::CommittedChange<'_>| {
            drop(ending.take());
            assert!(!stage.cache().is_complete(), "completion ended at once");
        })?;
        last.replace(Some(stage.add_sink(Events(Rc::default(), true))?));
        assert!(stage.cache().is_complete());
        stage.define_prim("/Other")?;
        assert!(last.borrow().is_none());
        assert_eq!(resync_holder(&stage)?, 0, "nothing composed /W/I");
        Ok(())
    }

    /// The last subscription asking for every prototype, ended from a
    /// sink's `before_commit`, ends the completion for the edit under way,
    /// made through the stage or through a layer handle.
    #[test]
    fn completion_ends_before_commit() -> Result<()> {
        for direct in [false, true] {
            let (_dir, stage) = scene(&[("root.usda", HOLDER)])?;
            let last = Slot::default();
            let log = Endings::default();
            let _ending = ending(&stage, "a", &log, Some(&last), true)?;
            last.replace(Some(stage.add_sink(Events(Rc::default(), true))?));
            let registered = if direct {
                resync_holder(&stage)?
            } else {
                stage.prim("/W")?.set_active(true)?;
                stage.cache().prototypes().len()
            };
            assert!(last.borrow().is_none());
            assert_eq!(registered, 0, "nothing composed /W/I, direct: {direct}");
        }
        Ok(())
    }

    /// A layer whose last handle a sink drops while the stage delivers to it
    /// is freed once the delivery is over, with no borrow of the stage held:
    /// its own sink, which reads and authors the stage as it drops, gets an
    /// answer, and the edit it makes is delivered.
    #[test]
    fn freed_after_delivery() -> Result<()> {
        struct ReadOnDrop {
            stage: Stage,
            root: String,
            read: Rc<Cell<Option<bool>>>,
        }
        impl sdf::LayerSink for ReadOnDrop {}
        impl Drop for ReadOnDrop {
            fn drop(&mut self) {
                let read = self.stage.prim("/Child").is_ok();
                let authored = self.stage.edit_layer(&self.root, |e| {
                    sdf::PrimSpec::new(e.data_mut(), "/Late", sdf::Specifier::Def, "")?;
                    Ok(())
                });
                self.read.set(Some(read && authored.is_ok()));
            }
        }
        /// Drops the extra layer's handle when the edit target changes, then
        /// reads the stage inside the delivery.
        struct DropOnTarget {
            handle: RefCell<Option<sdf::LayerHandle>>,
            read: Rc<Cell<Option<bool>>>,
            during: Rc<Cell<Option<(bool, bool)>>>,
            late: Rc<Cell<bool>>,
        }
        impl StageSink for DropOnTarget {
            fn objects_changed(&self, _: &Stage, change: &usd::ObjectsChanged<'_>) {
                self.late
                    .set(self.late.get() || change.resynced.iter().any(|path| path.as_str() == "/Late"));
            }
            fn edit_target_changed(&self, stage: &Stage) {
                drop(self.handle.borrow_mut().take());
                // Each read releases a borrow of the layers, which sweeps
                // when nothing holds the sweeps.
                drop(stage.root_layer());
                let answered = stage.prim("/Child").is_ok();
                self.during.set(Some((answered, self.read.get().is_none())));
            }
        }

        let dir = tempfile::tempdir()?;
        fs::write(
            dir.path().join("root.usda"),
            "#usda 1.0\ndef \"Child\" (references = @ref.usda@</R>) {}\n",
        )?;
        fs::write(dir.path().join("ref.usda"), "#usda 1.0\ndef \"R\" {}\n")?;
        let registry = sdf::LayerRegistry::default();
        let root = dir.path().join("root.usda");
        let stage = Stage::builder()
            .registry(registry.clone())
            .open(root.to_string_lossy())?;
        let read = Rc::new(Cell::new(None));
        let mut extra = sdf::Layer::new_anonymous("extra.usda");
        extra.add_sink(ReadOnDrop {
            stage: stage.clone(),
            root: stage.root_layer().identifier().to_owned(),
            read: Rc::clone(&read),
        });
        let during = Rc::new(Cell::new(None));
        let late = Rc::new(Cell::new(false));
        let _sink = stage.add_sink(DropOnTarget {
            handle: RefCell::new(registry.adopt(extra).ok()),
            read: Rc::clone(&read),
            during: Rc::clone(&during),
            late: Rc::clone(&late),
        })?;
        let target = stage
            .prim("/Child")?
            .edit_target_for_arc(usd::EditTargetArc::Reference)?;
        stage.set_edit_target(target)?;
        assert_eq!(during.get(), Some((true, true)), "held through the delivery");
        assert_eq!(read.get(), Some(true), "freed after the delivery, reading the stage");
        assert!(late.get(), "the edit the freed sink made was delivered");
        Ok(())
    }
}
