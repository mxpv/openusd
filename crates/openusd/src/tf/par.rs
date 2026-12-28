//! Iteration that runs on the thread pool under the `rayon` feature and on
//! the calling thread without it, so a call site reads the same either way.
//!
//! A call site glob-imports the module, which brings the iterator traits its
//! adapters need in either build:
//!
//! ```text
//! use crate::tf::par::*;
//! let built: Vec<_> = jobs.maybe_par_iter().map(compose).collect();
//! ```

#[cfg(feature = "rayon")]
pub(crate) use rayon::iter::ParallelIterator as _;
use std::mem;
#[cfg(feature = "rayon")]
use std::sync::atomic::{AtomicUsize, Ordering};

/// A collection iterated by reference, on the thread pool under the `rayon`
/// feature and in order on the calling thread without it.
///
/// The closures given to the adapters must be `Fn + Send + Sync` for the
/// pool, a bound the serial build does not check, so a build without the
/// feature can accept a closure a build with it rejects.
pub(crate) trait MaybeParIter<'a> {
    /// The iterator over the collection's items.
    type Iter;

    /// Iterates the collection's items by reference.
    fn maybe_par_iter(&'a self) -> Self::Iter;
}

impl<'a, T: ?Sized + 'a> MaybeParIter<'a> for T
where
    &'a T: MaybeIntoParIter,
{
    type Iter = <&'a T as MaybeIntoParIter>::Iter;

    fn maybe_par_iter(&'a self) -> Self::Iter {
        self.maybe_into_par_iter()
    }
}

/// A collection iterated by value, on the thread pool under the `rayon`
/// feature and in order on the calling thread without it, with the bounds
/// [`MaybeParIter`] describes.
pub(crate) trait MaybeIntoParIter {
    /// The iterator over the collection's items.
    type Iter;

    /// Iterates the collection's items, consuming it.
    fn maybe_into_par_iter(self) -> Self::Iter;
}

#[cfg(feature = "rayon")]
use rayon::iter::IntoParallelIterator as IntoMaybePar;
#[cfg(not(feature = "rayon"))]
use std::iter::IntoIterator as IntoMaybePar;

impl<T: IntoMaybePar> MaybeIntoParIter for T {
    #[cfg(feature = "rayon")]
    type Iter = T::Iter;
    #[cfg(not(feature = "rayon"))]
    type Iter = T::IntoIter;

    fn maybe_into_par_iter(self) -> Self::Iter {
        #[cfg(feature = "rayon")]
        return self.into_par_iter();
        #[cfg(not(feature = "rayon"))]
        return self.into_iter();
    }
}

/// The threads work handed to [`MaybeParIter`] runs on: the pool's under the
/// `rayon` feature, else the calling thread alone.
pub(crate) fn threads() -> usize {
    #[cfg(feature = "rayon")]
    return rayon::current_num_threads();
    #[cfg(not(feature = "rayon"))]
    return 1;
}

/// Whether the calling thread is one of the pool's.
pub(crate) fn on_worker() -> bool {
    #[cfg(feature = "rayon")]
    return rayon::current_thread_index().is_some();
    #[cfg(not(feature = "rayon"))]
    return false;
}

/// Whether work handed to [`MaybeParIter`] runs on more than one thread:
/// the `rayon` feature is on and its pool has more than one thread.
pub(crate) fn is_parallel() -> bool {
    threads() > 1
}

/// Runs `a` and `b` and returns both results: together on the thread pool
/// under the `rayon` feature (`rayon::join`), else one after the other on
/// the calling thread. The bounds are the pool's in either build.
pub(crate) fn join<A, B, RA, RB>(a: A, b: B) -> (RA, RB)
where
    A: FnOnce() -> RA + Send,
    B: FnOnce() -> RB + Send,
    RA: Send,
    RB: Send,
{
    #[cfg(feature = "rayon")]
    return rayon::join(a, b);
    #[cfg(not(feature = "rayon"))]
    return (a(), b());
}

/// Takes what `value` holds, leaving it empty, and drops that on the thread
/// pool when it has threads to share the work (C++ `WorkSwapDestroyAsync`),
/// else here: freeing a large structure does not hold up the thread that is
/// done with it.
///
/// What a thread of the pool hands off waits until a thread is free, so the
/// pool's threads leave at most as many values unfreed as the pool has
/// threads, and drop any more here.
pub fn drop_async<T: Default + Send + 'static>(value: &mut T) {
    let value = mem::take(value);
    #[cfg(feature = "rayon")]
    if is_parallel() {
        let counted = on_worker();
        let reserve = |drops| (drops < threads()).then_some(drops + 1);
        if !counted
            || WORKER_DROPS
                .fetch_update(Ordering::Relaxed, Ordering::Relaxed, reserve)
                .is_ok()
        {
            rayon::spawn(move || {
                mem::drop(value);
                if counted {
                    WORKER_DROPS.fetch_sub(1, Ordering::Relaxed);
                }
            });
            return;
        }
    }
    mem::drop(value);
}

/// The drops threads of a pool handed off in [`drop_async`] that have not
/// ended, over every pool of the process.
#[cfg(feature = "rayon")]
static WORKER_DROPS: AtomicUsize = AtomicUsize::new(0);

#[cfg(test)]
pub(crate) mod tests {
    use std::sync::{Arc, mpsc};
    use std::thread;

    use super::{drop_async, join};
    use crate::Result;

    /// A small stack lets a short chain expose a recursive walk.
    pub(crate) fn on_small_stack(test: impl FnOnce() + Send + 'static) {
        thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(test)
            .unwrap()
            .join()
            .unwrap();
    }

    /// Runs `test` on a pool of `threads` threads under the `rayon` feature,
    /// so the load passes read ahead whatever the host's thread count, and on
    /// the calling thread without it.
    pub(crate) fn on_threads<T: Send>(threads: usize, test: impl FnOnce() -> Result<T> + Send) -> Result<T> {
        #[cfg(feature = "rayon")]
        return rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap()
            .install(test);
        #[cfg(not(feature = "rayon"))]
        {
            let _ = threads;
            test()
        }
    }

    /// A thread of a busy pool leaves no more drops waiting than the pool has
    /// threads.
    #[test]
    fn drop_async_limit() -> Result<()> {
        // The pool's other thread waits for the drops to be handed off, so it
        // takes none of them.
        let (done, ended) = mpsc::channel::<()>();
        let hand_off = move || {
            let _done = done;
            let marker = Arc::new(());
            for _ in 0..10 {
                drop_async(&mut vec![Arc::clone(&marker)]);
            }
            Arc::strong_count(&marker) - 1
        };
        let waiting = on_threads(2, move || Ok(join(hand_off, move || ended.recv()).0))?;
        assert!(waiting <= 2, "{waiting} drops wait");
        Ok(())
    }
}
