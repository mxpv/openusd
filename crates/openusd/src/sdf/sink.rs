//! The generic sink registry shared by the change-observer registries.
//!
//! [`Set`] is the add / remove / iterate machinery behind the layer-tier
//! [`LayerSink`](super::LayerSink)s and the other change-observer registries,
//! keyed by an [`Id`] that is tagged with the sink kind so an id minted for
//! one registry cannot remove a sink in another.

use std::cell::Cell;
use std::fmt;
use std::marker::PhantomData;
use std::rc::Rc;

/// A sink's rejection of a staged edit, returned from a sink's pre-commit hook
/// to abort and roll the edit back. Shared across the sink tiers.
#[derive(Debug, thiserror::Error)]
#[error("edit rejected by sink: {0}")]
pub struct Error(pub String);

impl Error {
    /// A rejection carrying a human-readable reason.
    pub fn new(reason: impl Into<String>) -> Self {
        Error(reason.into())
    }
}

/// A process-unique identifier for a sink installed in a [`Set`], returned
/// by [`Set::add`] and passed to [`Set::remove`].
///
/// Tagged by the sink kind `K` (the registry's trait-object type), so a
/// `Id<dyn LayerSink>` and an id for another sink trait are distinct types:
/// an id from one registry cannot be passed to another's `remove`.
pub struct Id<K: ?Sized> {
    raw: u64,
    _kind: PhantomData<fn() -> K>,
}

impl<K: ?Sized> Id<K> {
    /// A fresh id, unique among the ids minted for kind `K` and greater than
    /// every id minted before it.
    fn next() -> Self {
        Id {
            raw: crate::next_id(),
            _kind: PhantomData,
        }
    }
}

// `PhantomData<fn() -> K>` keeps `Id` `Copy`/`Send`/`Sync` regardless of `K`,
// but the standard derives would add a spurious `K: Trait` bound, so the marker
// traits are implemented by hand.
impl<K: ?Sized> Clone for Id<K> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K: ?Sized> Copy for Id<K> {}
impl<K: ?Sized> PartialEq for Id<K> {
    fn eq(&self, other: &Self) -> bool {
        self.raw == other.raw
    }
}
impl<K: ?Sized> Eq for Id<K> {}
impl<K: ?Sized> fmt::Debug for Id<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Id").field(&self.raw).finish()
    }
}

/// An ordered set of installed sinks keyed by an [`Id`] — the add / remove /
/// iterate machinery shared by the change-observer registries. Generic over
/// the (unsized) sink trait object type `T`, so the same logic backs
/// `Set<dyn LayerSink>` and the others, and over `M`, what the registry keeps
/// beside each sink (nothing, by default).
///
/// Mutation takes `&mut self`; each registry supplies its own interior
/// mutability where it installs sinks through a shared handle (the stage
/// wraps its observers in a `RefCell`, a layer owns its sinks directly
/// behind `&mut Layer`). Sinks are held by
/// `Rc`: a [`snapshot`](Self::snapshot) taken at a commit notifies them after
/// the borrow that reached the set is released.
pub struct Set<T: ?Sized, M = ()> {
    sinks: Vec<(Id<T>, M, Rc<T>)>,
}

impl<T: ?Sized, M> Default for Set<T, M> {
    fn default() -> Self {
        Self { sinks: Vec::new() }
    }
}

impl<T: ?Sized> Set<T> {
    /// Install `sink` and return its [`Id`].
    pub fn add(&mut self, sink: Rc<T>) -> Id<T> {
        self.insert(sink, ())
    }
}

impl<T: ?Sized, M> Set<T, M> {
    /// Install `sink`, keeping `meta` beside it, and return its [`Id`].
    pub(crate) fn insert(&mut self, sink: Rc<T>, meta: M) -> Id<T> {
        let id = Id::next();
        self.sinks.push((id, meta, sink));
        id
    }

    /// Remove the sink with `id`; a no-op if already gone.
    pub fn remove(&mut self, id: Id<T>) {
        self.sinks.retain(|(sid, ..)| *sid != id);
    }

    /// Remove the sinks whose `meta` satisfies `pred` and return them in
    /// installation order, for the caller to drop once it releases the set.
    /// Their `meta` drops here.
    pub(crate) fn take_if(&mut self, mut pred: impl FnMut(&M) -> bool) -> Vec<Rc<T>> {
        self.sinks
            .extract_if(.., |(_, meta, _)| pred(meta))
            .map(|(.., sink)| sink)
            .collect()
    }

    /// Whether the sink with `id` is installed.
    pub fn contains(&self, id: Id<T>) -> bool {
        self.sinks.iter().any(|(sid, ..)| *sid == id)
    }

    /// Whether no sink is installed — each tier's no-sink fast path.
    pub fn is_empty(&self) -> bool {
        self.sinks.is_empty()
    }

    /// Iterate the installed sinks in installation order.
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.sinks.iter().map(|(.., s)| &**s)
    }

    /// Iterate the installed sinks, each beside its `meta`, in installation
    /// order from the one `cursor` names on, moving `cursor` past each sink
    /// as it is yielded: a caller that stops or unwinds part-way leaves
    /// `cursor` at the sink after the last one yielded, for a later call to
    /// resume from. A cursor of 0 names the first sink. The sinks are in id
    /// order, as ids increase as sinks are added.
    pub(crate) fn iter_from<'a>(&'a self, cursor: &'a Cell<u64>) -> impl Iterator<Item = (&'a M, &'a T)> {
        let start = self.sinks.partition_point(|(id, ..)| id.raw < cursor.get());
        self.sinks[start..].iter().map(|(id, meta, sink)| {
            cursor.set(id.raw + 1);
            (meta, &**sink)
        })
    }

    /// The installed sinks, in installation order, as shared handles that
    /// outlive the borrow of this set.
    pub fn snapshot(&self) -> Vec<Rc<T>> {
        self.sinks.iter().map(|(.., s)| Rc::clone(s)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fan-out resumed from its cursor goes on from the sink after the
    /// last one yielded, past sinks removed meanwhile.
    #[test]
    fn iter_from_resumes() {
        let mut set: Set<str, u8> = Set::default();
        for (n, name) in ["a", "b", "c"].into_iter().enumerate() {
            set.insert(Rc::from(name), n as u8);
        }
        let cursor = Cell::new(0);
        let first: Vec<_> = set.iter_from(&cursor).take(1).map(|(_, s)| s.to_owned()).collect();
        assert_eq!(first, ["a"]);
        let taken = set.take_if(|&n| n == 1);
        assert_eq!(&*taken[0], "b");
        let rest: Vec<_> = set.iter_from(&cursor).map(|(&n, s)| (n, s.to_owned())).collect();
        assert_eq!(rest, [(2, "c".to_owned())]);
        assert_eq!(set.iter_from(&cursor).count(), 0, "the cursor is past every sink");
        assert_eq!(set.iter().collect::<Vec<_>>(), ["a", "c"]);
    }
}
