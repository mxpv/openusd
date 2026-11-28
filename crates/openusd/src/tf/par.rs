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
use rayon::current_num_threads;
#[cfg(feature = "rayon")]
use rayon::iter::IntoParallelRefIterator;
#[cfg(feature = "rayon")]
pub(crate) use rayon::iter::ParallelIterator as _;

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

#[cfg(feature = "rayon")]
impl<'a, T: IntoParallelRefIterator<'a> + ?Sized> MaybeParIter<'a> for T {
    type Iter = T::Iter;

    fn maybe_par_iter(&'a self) -> Self::Iter {
        self.par_iter()
    }
}

#[cfg(not(feature = "rayon"))]
impl<'a, T: ?Sized + 'a> MaybeParIter<'a> for T
where
    &'a T: IntoIterator,
{
    type Iter = <&'a T as IntoIterator>::IntoIter;

    fn maybe_par_iter(&'a self) -> Self::Iter {
        self.into_iter()
    }
}

/// Whether work handed to [`MaybeParIter`] runs on more than one thread:
/// the `rayon` feature is on and its pool has more than one thread.
pub(crate) fn is_parallel() -> bool {
    #[cfg(feature = "rayon")]
    return current_num_threads() > 1;
    #[cfg(not(feature = "rayon"))]
    return false;
}
