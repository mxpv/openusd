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
// TODO(rayon): what a busy pool thread hands off waits until a thread is
// free, so one that drops large values in a loop piles them up. C++ drains
// its detached tasks from a thread of their own
// (`WorkTBB_EnsureDetachedTaskProgress`).
pub fn drop_async<T: Default + Send + 'static>(value: &mut T) {
    let value = mem::take(value);
    #[cfg(feature = "rayon")]
    if is_parallel() {
        rayon::spawn(move || mem::drop(value));
        return;
    }
    mem::drop(value);
}

#[cfg(test)]
pub(crate) mod tests {
    use std::thread;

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
}
