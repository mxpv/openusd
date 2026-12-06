//! The thread-safe side of a renderer: its run state, stop, pause, wait,
//! and frame snapshots.
//!
//! [`Shared`] is the state a renderer's threads and the host share. Render
//! threads publish to it; the host reads it through a [`ControlHandle`]
//! from any thread; the owning thread takes what changed
//! ([`take_changes`](Shared::take_changes)) to notify the output index's
//! observers.
//!
//! Each render is an epoch. A render thread holds the epoch it was started
//! with, and what it publishes after a newer render started, or after the
//! host stopped it, is dropped. So a render thread can finish a sample
//! after `stop` without changing what the host sees.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use openusd::{sdf, tf, vt};

use crate::render::tokens::stats;
use crate::render::types::{Frame, RunState};

/// The host's view of a running renderer, usable from any thread.
pub trait Control: Send + Sync {
    /// The current run state.
    fn state(&self) -> RunState;
    /// Ends sampling. The last frame of each var stays readable. Does nothing
    /// when the renderer cannot stop or no render is under way.
    fn stop(&self);
    /// Pauses a render, loading or sampling, keeping its samples. Answers
    /// false, changing nothing, when the renderer cannot pause or no render
    /// is under way or it is already paused.
    fn pause(&self) -> bool;
    /// Resumes a paused render. Answers false, changing nothing, when the
    /// renderer cannot pause or nothing is paused.
    fn resume(&self) -> bool;
    /// The latest snapshot of `var`, or `None` when it is not rendered.
    fn frame(&self, var: &sdf::Path) -> Option<Arc<Frame>>;
    /// The renderer's stats, `hostBytes` and `deviceBytes` among them.
    fn stats(&self) -> BTreeMap<tf::Token, vt::Value>;
    /// Blocks until the run state is of another kind than `seen` (see
    /// [`RunState::same_kind`]), or `timeout` passes, and returns the
    /// current state.
    fn wait(&self, seen: &RunState, timeout: Duration) -> RunState;
}

/// A shared [`Control`], usable from any thread.
pub type ControlHandle = Arc<dyn Control>;

/// What changed since the owning thread last took the changes.
#[derive(Debug, Default)]
pub struct Changes {
    /// The run state, when it changed at all (kind, samples or progress).
    pub state: Option<RunState>,
    /// The vars with a snapshot not yet taken, with their latest one.
    pub frames: Vec<(sdf::Path, Arc<Frame>)>,
    /// Products written, with the file written.
    pub written: Vec<(sdf::Path, String)>,
    /// The stats, when they changed.
    pub stats: Option<BTreeMap<tf::Token, vt::Value>>,
    /// Whether a render began, though its state may read as the last one
    /// taken did.
    pub begun: bool,
    /// The current render's epoch: a frame of an earlier one, still the
    /// latest of a kept var, names another.
    pub render: u64,
}

/// The state a renderer's threads and the host share.
pub struct Shared {
    pause_supported: bool,
    stop_supported: bool,
    inner: Mutex<Inner>,
    changed: Condvar,
}

#[derive(Default)]
struct Inner {
    epoch: u64,
    state: RunState,
    state_changed: bool,
    /// The vars of the current render.
    vars: BTreeSet<sdf::Path>,
    frames: BTreeMap<sdf::Path, Arc<Frame>>,
    /// Each var's last generation, kept across renders so generations only
    /// grow.
    // TODO: a renderer-wide counter, so the map holds only the vars being
    // rendered.
    generations: BTreeMap<sdf::Path, u64>,
    unseen: BTreeSet<sdf::Path>,
    written: Vec<(sdf::Path, String)>,
    stats: BTreeMap<tf::Token, vt::Value>,
    stats_changed: bool,
    begun: bool,
    /// The current render has reported a sample, so it is past loading.
    sampled: bool,
}

impl Shared {
    /// Shared state for a renderer that can pause and stop as given.
    pub fn new(pause_supported: bool, stop_supported: bool) -> Arc<Self> {
        // The memory stats exist from the start, zero until reported.
        let stats = [stats::HOST_BYTES, stats::DEVICE_BYTES]
            .into_iter()
            .map(|key| (tf::Token::new(key), vt::Value::Int64(0)))
            .collect();
        Arc::new(Self {
            pause_supported,
            stop_supported,
            inner: Mutex::new(Inner {
                stats,
                stats_changed: true,
                ..Inner::default()
            }),
            changed: Condvar::new(),
        })
    }

    /// Sets the memory the renderer holds: the `hostBytes` and
    /// `deviceBytes` stats.
    pub fn set_held(&self, host_bytes: u64, device_bytes: u64) {
        let bytes = |b: u64| vt::Value::Int64(i64::try_from(b).unwrap_or(i64::MAX));
        self.set_stat(stats::HOST_BYTES, bytes(host_bytes));
        self.set_stat(stats::DEVICE_BYTES, bytes(device_bytes));
    }

    /// The lock, taken over from a thread that panicked holding it: the
    /// state is plain data, valid at every step.
    fn lock(&self) -> MutexGuard<'_, Inner> {
        self.inner.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn set(&self, inner: &mut Inner, state: RunState) {
        if inner.state != state {
            inner.state = state;
            inner.state_changed = true;
            self.changed.notify_all();
        }
    }

    /// Starts a render of `vars` and returns its epoch. The state becomes
    /// `Loading`; frames of other vars are dropped, a kept var's latest frame
    /// stays readable (and is reported if it was not yet), and products the
    /// earlier renders wrote and the owning thread has not taken are
    /// forgotten, so they are never reported as this render's. Called on the
    /// owning thread before starting render threads.
    pub fn begin(&self, vars: impl IntoIterator<Item = sdf::Path>) -> u64 {
        let mut inner = self.lock();
        inner.epoch += 1;
        let vars: BTreeSet<sdf::Path> = vars.into_iter().collect();
        inner.frames.retain(|var, _| vars.contains(var));
        inner.unseen.retain(|var| vars.contains(var));
        inner.vars = vars;
        inner.written.clear();
        inner.begun = true;
        inner.sampled = false;
        self.set(&mut inner, RunState::Loading);
        inner.epoch
    }

    /// Ends the current epoch without a state change, so its render threads
    /// stop publishing (before a renderer restarts or drops them).
    pub fn retire(&self) {
        let mut inner = self.lock();
        inner.epoch += 1;
        self.changed.notify_all();
    }

    /// Ends the current epoch for good, as [`retire`](Self::retire) does,
    /// and stops a render under way: the renderer is going away, or failed
    /// to start its render threads, so nothing will finish it.
    pub fn close(&self) {
        let mut inner = self.lock();
        inner.epoch += 1;
        if inner.state.is_active() {
            let samples = inner.state.samples().unwrap_or(0);
            self.set(&mut inner, RunState::Stopped { samples });
        }
        self.changed.notify_all();
    }

    /// Whether `epoch` is the current render and it is not stopped, failed
    /// or converged: whether its render thread should go on.
    pub fn is_current(&self, epoch: u64) -> bool {
        let inner = self.lock();
        inner.epoch == epoch && inner.state.is_active()
    }

    /// Sets the state for `epoch`'s render. Ignored, answering false, when
    /// `epoch` is not current or the render no longer runs (a stop the host
    /// made wins over a render thread's later state).
    pub fn set_state(&self, epoch: u64, state: RunState) -> bool {
        let mut inner = self.lock();
        if inner.epoch != epoch || !inner.state.is_active() {
            return false;
        }
        if let RunState::Rendering { .. } = state {
            inner.sampled = true;
        }
        // A paused render stays paused while its thread reports progress;
        // only an end state takes it out.
        let state = match (&inner.state, state) {
            (RunState::Paused { .. }, RunState::Rendering { samples, .. }) => RunState::Paused { samples },
            (RunState::Paused { .. }, RunState::Loading) => return true,
            (_, state) => state,
        };
        self.set(&mut inner, state);
        true
    }

    /// Publishes `frame` as `var`'s latest snapshot for `epoch`'s render,
    /// giving it the var's next generation, which it returns. Ignored,
    /// answering `None`, as [`set_state`](Self::set_state) is.
    pub fn publish_frame(&self, epoch: u64, var: &sdf::Path, mut frame: Frame) -> Option<u64> {
        let mut inner = self.lock();
        if inner.epoch != epoch || !inner.state.is_active() || !inner.vars.contains(var) {
            return None;
        }
        let generation = inner.generations.entry(var.clone()).or_default();
        *generation += 1;
        let generation = *generation;
        frame.generation = generation;
        frame.render = epoch;
        inner.frames.insert(var.clone(), Arc::new(frame));
        inner.unseen.insert(var.clone());
        Some(generation)
    }

    /// Records that `epoch`'s render wrote `product` to `file`, before or
    /// after it converged. Ignored when `epoch` is not current or the host
    /// stopped the render, or it failed.
    pub fn record_written(&self, epoch: u64, product: &sdf::Path, file: impl Into<String>) {
        let mut inner = self.lock();
        let ended = matches!(inner.state, RunState::Stopped { .. } | RunState::Failed { .. });
        if inner.epoch == epoch && !ended {
            inner.written.push((product.clone(), file.into()));
        }
    }

    /// Sets a stat, shown under `renderer/stats`.
    pub fn set_stat(&self, key: impl Into<tf::Token>, value: impl Into<vt::Value>) {
        let mut inner = self.lock();
        let (key, value) = (key.into(), value.into());
        if inner.stats.get(&key) != Some(&value) {
            inner.stats.insert(key, value);
            inner.stats_changed = true;
        }
    }

    /// Blocks `epoch`'s render thread while the render is paused. Answers
    /// whether it should go on ([`is_current`](Self::is_current)).
    pub fn wait_while_paused(&self, epoch: u64) -> bool {
        let mut inner = self.lock();
        while inner.epoch == epoch && matches!(inner.state, RunState::Paused { .. }) {
            inner = self
                .changed
                .wait(inner)
                .unwrap_or_else(|poisoned| poisoned.into_inner());
        }
        inner.epoch == epoch && inner.state.is_active()
    }

    /// What changed since the last call. Taking it clears it.
    pub fn take_changes(&self) -> Changes {
        let mut inner = self.lock();
        let state = mem::take(&mut inner.state_changed).then(|| inner.state.clone());
        let unseen = mem::take(&mut inner.unseen);
        let frames = unseen
            .into_iter()
            .filter_map(|var| inner.frames.get(&var).map(|f| (var, f.clone())))
            .collect();
        let written = mem::take(&mut inner.written);
        let stats = mem::take(&mut inner.stats_changed).then(|| inner.stats.clone());
        Changes {
            state,
            frames,
            written,
            stats,
            begun: mem::take(&mut inner.begun),
            render: inner.epoch,
        }
    }
}

impl Control for Shared {
    fn state(&self) -> RunState {
        self.lock().state.clone()
    }

    fn stop(&self) {
        if !self.stop_supported {
            return;
        }
        let mut inner = self.lock();
        if inner.state.is_active() {
            let samples = inner.state.samples().unwrap_or(0);
            self.set(&mut inner, RunState::Stopped { samples });
        }
    }

    fn pause(&self) -> bool {
        if !self.pause_supported {
            return false;
        }
        let mut inner = self.lock();
        let samples = match inner.state {
            RunState::Loading => 0,
            RunState::Rendering { samples, .. } => samples,
            _ => return false,
        };
        self.set(&mut inner, RunState::Paused { samples });
        true
    }

    fn resume(&self) -> bool {
        if !self.pause_supported {
            return false;
        }
        let mut inner = self.lock();
        let RunState::Paused { samples } = inner.state else {
            return false;
        };
        // A render paused before its first sample is still loading.
        let resumed = if inner.sampled {
            RunState::Rendering {
                samples,
                progress: None,
            }
        } else {
            RunState::Loading
        };
        self.set(&mut inner, resumed);
        true
    }

    fn frame(&self, var: &sdf::Path) -> Option<Arc<Frame>> {
        self.lock().frames.get(var).cloned()
    }

    fn stats(&self) -> BTreeMap<tf::Token, vt::Value> {
        self.lock().stats.clone()
    }

    fn wait(&self, seen: &RunState, timeout: Duration) -> RunState {
        // A timeout past what an instant holds waits without a deadline.
        let deadline = Instant::now().checked_add(timeout);
        let mut inner = self.lock();
        while inner.state.same_kind(seen) {
            inner = match deadline {
                Some(deadline) => {
                    let now = Instant::now();
                    if now >= deadline {
                        break;
                    }
                    self.changed
                        .wait_timeout(inner, deadline - now)
                        .map_or_else(|poisoned| poisoned.into_inner().0, |(guard, _)| guard)
                }
                None => self
                    .changed
                    .wait(inner)
                    .unwrap_or_else(|poisoned| poisoned.into_inner()),
            };
        }
        inner.state.clone()
    }
}

#[cfg(test)]
mod tests {
    use std::thread;

    use super::*;
    use crate::render::targets::RenderView;
    use crate::render::types::{PixelFormat, PixelRect};

    fn p(s: &str) -> sdf::Path {
        sdf::path(s).unwrap()
    }

    fn frame(samples: u32, byte: u8) -> Frame {
        Frame::new(
            PixelFormat::U8x4,
            PixelRect::of_size(1, 1),
            PixelRect::of_size(1, 1),
            samples,
            Arc::from(vec![byte; 4]),
        )
    }

    fn rendering(samples: u32) -> RunState {
        RunState::Rendering {
            samples,
            progress: None,
        }
    }

    #[test]
    fn the_handle_crosses_threads() {
        fn send_sync<T: Send + Sync>() {}
        send_sync::<ControlHandle>();
        send_sync::<Frame>();
        // The openusd values render threads hold.
        send_sync::<sdf::Path>();
        send_sync::<tf::Token>();
        send_sync::<vt::Value>();
        send_sync::<RenderView>();
    }

    #[test]
    fn wait_returns_on_change() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(1));
        let render = {
            let shared = shared.clone();
            thread::spawn(move || {
                thread::sleep(Duration::from_millis(20));
                shared.set_state(epoch, rendering(2));
                shared.set_state(epoch, RunState::Converged { samples: 3 });
            })
        };
        let state = shared.wait(&rendering(1), Duration::from_secs(10));
        assert_eq!(state, RunState::Converged { samples: 3 });
        render.join().unwrap();
    }

    #[test]
    fn wait_times_out() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(1));
        let state = shared.wait(&rendering(1), Duration::from_millis(10));
        assert_eq!(state, rendering(1));
    }

    #[test]
    fn stop_from_another_thread() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(4));
        shared.publish_frame(epoch, &p("/v"), frame(4, 1));
        let handle = shared.clone() as ControlHandle;
        thread::spawn(move || handle.stop()).join().unwrap();
        assert_eq!(shared.state(), RunState::Stopped { samples: 4 });
        assert!(!shared.is_current(epoch));
        // The render thread's later work changes nothing.
        assert!(!shared.set_state(epoch, rendering(5)));
        assert_eq!(shared.publish_frame(epoch, &p("/v"), frame(5, 2)), None);
        assert_eq!(shared.frame(&p("/v")).unwrap().samples, 4);
    }

    #[test]
    fn held_frame_survives() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(1));
        shared.publish_frame(epoch, &p("/v"), frame(1, 1));
        let held = shared.frame(&p("/v")).unwrap();
        shared.publish_frame(epoch, &p("/v"), frame(2, 2));
        let newer = shared.frame(&p("/v")).unwrap();
        assert_eq!(&*held.read_pixels().unwrap(), &[1, 1, 1, 1]);
        assert_eq!(held.generation, 1);
        assert!(newer.generation > held.generation);
    }

    #[test]
    fn unknown_var_no_frame() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(1));
        assert_eq!(shared.publish_frame(epoch, &p("/other"), frame(1, 1)), None);
        assert!(shared.frame(&p("/other")).is_none());
    }

    #[test]
    fn generations_grow_across_renders() {
        let shared = Shared::new(true, true);
        let first = shared.begin([p("/v")]);
        shared.set_state(first, rendering(1));
        shared.publish_frame(first, &p("/v"), frame(1, 1));
        let second = shared.begin([p("/v")]);
        shared.set_state(second, rendering(1));
        assert_eq!(shared.publish_frame(second, &p("/v"), frame(1, 1)), Some(2));
        // The first render's thread is retired.
        assert!(!shared.is_current(first));
    }

    #[test]
    fn frames_name_their_render() {
        let shared = Shared::new(true, true);
        let first = shared.begin([p("/v")]);
        shared.set_state(first, rendering(1));
        shared.publish_frame(first, &p("/v"), frame(1, 1));
        let before = shared.frame(&p("/v")).unwrap();
        let second = shared.begin([p("/v")]);
        shared.set_state(second, rendering(1));
        shared.publish_frame(second, &p("/v"), frame(1, 2));
        let after = shared.frame(&p("/v")).unwrap();
        assert_eq!(before.render, first);
        assert!(after.render > before.render);
    }

    #[test]
    fn memory_stats_before_render() {
        let shared = Shared::new(true, true);
        let handle = shared.clone() as ControlHandle;
        let stats = thread::spawn(move || handle.stats()).join().unwrap();
        assert_eq!(stats.get(&tf::Token::new("hostBytes")), Some(&vt::Value::Int64(0)));
        assert_eq!(stats.get(&tf::Token::new("deviceBytes")), Some(&vt::Value::Int64(0)));
        shared.set_held(1024, 0);
        assert_eq!(
            shared.stats().get(&tf::Token::new("hostBytes")),
            Some(&vt::Value::Int64(1024))
        );
    }

    #[test]
    fn pause_where_unsupported() {
        let shared = Shared::new(false, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(2));
        assert!(!shared.pause());
        assert_eq!(shared.state(), rendering(2));
    }

    #[test]
    fn pause_resume_keep_samples() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(3));
        assert!(shared.pause());
        assert_eq!(shared.state(), RunState::Paused { samples: 3 });
        assert!(shared.resume());
        assert_eq!(shared.state(), rendering(3));
    }

    #[test]
    fn changes_are_taken_once() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(1));
        for samples in 1..=3 {
            shared.publish_frame(epoch, &p("/v"), frame(samples, 0));
        }
        let changes = shared.take_changes();
        assert_eq!(changes.state, Some(rendering(1)));
        assert_eq!(changes.frames.len(), 1);
        assert_eq!(changes.frames[0].1.generation, 3);
        let again = shared.take_changes();
        assert!(again.state.is_none() && again.frames.is_empty());
    }

    #[test]
    fn begin_forgets_written() {
        let shared = Shared::new(true, true);
        let first = shared.begin([p("/v"), p("/w")]);
        shared.set_state(first, rendering(1));
        shared.publish_frame(first, &p("/v"), frame(1, 1));
        shared.publish_frame(first, &p("/w"), frame(1, 1));
        shared.record_written(first, &p("/product"), "beauty.raw");
        shared.take_changes();
        shared.publish_frame(first, &p("/v"), frame(2, 2));
        shared.publish_frame(first, &p("/w"), frame(2, 2));
        shared.record_written(first, &p("/product"), "beauty.raw");
        shared.begin([p("/v")]);
        let changes = shared.take_changes();
        assert!(changes.begun && changes.written.is_empty());
        let vars: Vec<_> = changes
            .frames
            .iter()
            .map(|(var, frame)| (var.clone(), frame.render))
            .collect();
        assert_eq!(vars, [(p("/v"), first)], "the kept var's frame is still reported");
    }

    #[test]
    fn close_stops_render() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(2));
        shared.close();
        assert_eq!(shared.state(), RunState::Stopped { samples: 2 });
        assert!(!shared.set_state(epoch, rendering(3)));
    }

    #[test]
    fn pause_while_loading() {
        let shared = Shared::new(true, true);
        shared.begin([p("/v")]);
        assert!(shared.pause());
        assert_eq!(shared.state(), RunState::Paused { samples: 0 });
        assert!(shared.resume());
        assert_eq!(shared.state(), RunState::Loading);
    }

    /// A render sampling with no sample done yet resumes sampling.
    #[test]
    fn pause_at_zero_samples() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(0));
        assert!(shared.pause());
        assert!(shared.resume());
        assert_eq!(shared.state(), rendering(0));
    }

    /// A render thread reporting its loading does not undo a host pause.
    #[test]
    fn pause_outlasts_loading() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        assert!(shared.pause());
        assert!(shared.set_state(epoch, RunState::Loading));
        assert_eq!(shared.state(), RunState::Paused { samples: 0 });
    }

    #[test]
    fn wait_without_deadline() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, rendering(1));
        let render = {
            let shared = shared.clone();
            thread::spawn(move || shared.set_state(epoch, RunState::Converged { samples: 1 }))
        };
        let state = shared.wait(&rendering(1), Duration::MAX);
        assert_eq!(state, RunState::Converged { samples: 1 });
        render.join().unwrap();
    }

    /// A converged render still writes its products; a stopped one does not.
    #[test]
    fn written_after_end() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        shared.set_state(epoch, RunState::Converged { samples: 1 });
        shared.record_written(epoch, &p("/P"), "a.exr");
        assert_eq!(shared.take_changes().written, vec![(p("/P"), "a.exr".to_string())]);

        let epoch = shared.begin([p("/v")]);
        shared.stop();
        shared.record_written(epoch, &p("/P"), "b.exr");
        assert!(shared.take_changes().written.is_empty());
    }

    #[test]
    fn begin_reported_once() {
        let shared = Shared::new(true, true);
        let epoch = shared.begin([p("/v")]);
        let changes = shared.take_changes();
        assert!(changes.begun);
        assert_eq!(changes.render, epoch);
        assert!(!shared.take_changes().begun);
    }
}
