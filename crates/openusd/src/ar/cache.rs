//! The scope, on one thread, over which resolved results are kept (C++
//! `ArResolverScopedCache`).

use rustc_hash::{FxHashMap, FxHasher};

use super::*;

/// A cache scope (C++ `ArResolverScopedCache`): a span, on one thread,
/// over which work that asks for the same asset several times keeps what
/// it opened, such as a package's directory. The scope ends when the guard
/// drops.
///
/// A scope begun while another is open on the thread shares that scope's
/// cache: an operation holds one without asking whether its caller does.
/// A scope belongs to the thread that began it and the guard stays on that
/// thread; [`handle`](Self::handle) gives the cache for a scope on another
/// thread to share.
pub struct CacheScope {
    handle: CacheHandle,
    /// Keeps the guard on its thread.
    thread: PhantomData<*const ()>,
}

impl CacheScope {
    /// Begins a scope on the calling thread. It shares the cache of the
    /// innermost scope open on the thread, and starts an empty one when
    /// there is none.
    pub fn begin() -> Self {
        Self::begin_shared(&Self::current().unwrap_or_default())
    }

    /// Begins a scope on the calling thread that shares `handle`'s cache,
    /// the cache of a scope open on another thread: each task of work the
    /// scope's thread hands to others begins one, as C++ composes a prim
    /// index task under `ArResolverScopedCache(parentCache)`.
    pub fn begin_shared(handle: &CacheHandle) -> Self {
        SCOPES.with_borrow_mut(|scopes| {
            scopes.push(Open {
                handle: handle.clone(),
                taken: FxHashMap::default(),
            });
        });
        CacheScope {
            handle: handle.clone(),
            thread: PhantomData,
        }
    }

    /// The scope's cache.
    pub fn handle(&self) -> CacheHandle {
        self.handle.clone()
    }

    /// The cache of the innermost scope open on the calling thread.
    pub fn current() -> Option<CacheHandle> {
        SCOPES.with_borrow(|scopes| scopes.last().map(|open| open.handle.clone()))
    }

    /// Runs `f` on the cache of type `T` the innermost scope open on the
    /// calling thread keeps ([`CacheHandle::cache`]), or returns `None` with
    /// no scope open. Each thread takes the cache from the scope once, and
    /// threads sharing one scope's cache contend only within `T`. `f` runs
    /// with the thread's scopes released, so it may ask for, begin or end
    /// one, as the `Eq` of an object a [`ResolverContext`] holds may.
    pub(crate) fn with<T: Any + Default + Send + Sync, R>(f: impl FnOnce(&T) -> R) -> Option<R> {
        let cache = SCOPES.with_borrow_mut(|scopes| {
            let open = scopes.last_mut()?;
            let cache = open.taken.entry(TypeId::of::<T>()).or_insert_with(|| {
                let cache: Arc<dyn Any + Send + Sync> = open.handle.cache::<T>();
                cache
            });
            Some(Arc::clone(cache))
        })?;
        Some(f(cache
            .downcast_ref::<T>()
            .expect("a cache is kept under its own type")))
    }
}

impl Drop for CacheScope {
    fn drop(&mut self) {
        // The innermost scope sharing this cache is the one removed: scopes
        // on one cache are interchangeable, which keeps guards dropped out
        // of the order they were begun in exact. A guard outliving its
        // thread's storage has nothing left to remove.
        let _ = SCOPES.try_with(|scopes| {
            let mut scopes = scopes.borrow_mut();
            if let Some(at) = scopes
                .iter()
                .rposition(|open| Arc::ptr_eq(&open.handle.0, &self.handle.0))
            {
                scopes.remove(at);
            }
        });
    }
}

thread_local! {
    /// The scopes open on this thread, innermost last.
    static SCOPES: RefCell<Vec<Open>> = const { RefCell::new(Vec::new()) };
}

/// A scope open on a thread.
struct Open {
    /// The scope's cache.
    handle: CacheHandle,
    /// The caches of each type the thread has taken from
    /// [`handle`](Self::handle) ([`CacheScope::with`]), which a later ask
    /// reads with no lock.
    taken: FxHashMap<TypeId, Arc<dyn Any + Send + Sync>>,
}

/// A cache scope's cache, by reference: clones share the one cache, and
/// the cache is released when the last of them drops.
///
/// The cache holds one value of each type asked of it. Each kind of work
/// keeps its own, such as the package cache of [`crate::sdf::usdz`].
#[derive(Clone, Default)]
pub struct CacheHandle(Arc<Mutex<HashMap<TypeId, Arc<dyn Any + Send + Sync>>>>);

impl CacheHandle {
    /// The cache of type `T` this scope keeps, made empty when first asked
    /// for.
    pub fn cache<T: Any + Default + Send + Sync>(&self) -> Arc<T> {
        let mut caches = tf::lock(&self.0);
        let cache = caches
            .entry(TypeId::of::<T>())
            .or_insert_with(|| Arc::new(T::default()));
        Arc::clone(cache)
            .downcast()
            .expect("a cache is kept under its own type")
    }
}

/// What resolvers answered within one [`CacheScope`] for each asset path,
/// asked at a location or at none: by the resolver's
/// [`cache_id`](Resolver::cache_id) and the context it answered under, then
/// by location and path. The answers are split into shards by the path's
/// hash. Threads asking about different paths seldom share a lock.
pub(crate) struct Answers<V>([RwLock<Shard<V>>; ANSWER_SHARDS]);

/// How many shards an [`Answers`] splits its answers into.
const ANSWER_SHARDS: usize = 16;

/// One shard of an [`Answers`]: by resolver, the answers under each context.
type Shard<V> = FxHashMap<u64, Vec<(ResolverContext, Located<V>)>>;

/// The answers of one resolver under one context.
struct Located<V> {
    /// For the paths asked at no location.
    unlocated: FxHashMap<String, V>,
    /// For the paths asked at each location.
    at: FxHashMap<String, FxHashMap<String, V>>,
}

impl<V> Default for Located<V> {
    fn default() -> Self {
        Self {
            unlocated: FxHashMap::default(),
            at: FxHashMap::default(),
        }
    }
}

impl<V> Default for Answers<V> {
    fn default() -> Self {
        Self(Default::default())
    }
}

impl<V: Clone> Answers<V> {
    /// The answer the resolver `id` gave for `path` at `location` under
    /// `context`, if it gave one.
    pub(crate) fn get(&self, id: u64, context: &ResolverContext, location: Option<&str>, path: &str) -> Option<V> {
        let shard = self.shard(path).read().unwrap_or_else(PoisonError::into_inner);
        let (_, located) = shard.get(&id)?.iter().find(|(held, _)| held == context)?;
        let paths = match location {
            Some(location) => located.at.get(location)?,
            None => &located.unlocated,
        };
        paths.get(path).cloned()
    }

    /// Keeps `answer` as the one the resolver `id` gave for `path` at
    /// `location` under `context`, unless it gave one already, and returns
    /// the answer kept.
    pub(crate) fn insert(
        &self,
        id: u64,
        context: &ResolverContext,
        location: Option<&str>,
        path: &str,
        answer: V,
    ) -> V {
        let mut shard = self.shard(path).write().unwrap_or_else(PoisonError::into_inner);
        let contexts = shard.entry(id).or_default();
        let at = contexts
            .iter()
            .position(|(held, _)| held == context)
            .unwrap_or_else(|| {
                contexts.push((context.clone(), Located::default()));
                contexts.len() - 1
            });
        let located = &mut contexts[at].1;
        let paths = match location {
            Some(location) => located.at.entry(location.to_owned()).or_default(),
            None => &mut located.unlocated,
        };
        paths.entry(path.to_owned()).or_insert(answer).clone()
    }

    /// The shard holding the answers for `path`.
    fn shard(&self, path: &str) -> &RwLock<Shard<V>> {
        let mut hasher = FxHasher::default();
        path.hash(&mut hasher);
        &self.0[hasher.finish() as usize % ANSWER_SHARDS]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    /// A value a test keeps in a scope's cache.
    #[derive(Default)]
    struct Kept(Mutex<Vec<u32>>);

    /// What the scope open on this thread has kept, `None` with no scope.
    fn kept() -> Option<Vec<u32>> {
        Some(CacheScope::current()?.cache::<Kept>().0.lock().unwrap().clone())
    }

    /// Keeps `value` in the scope open on this thread.
    fn keep(value: u32) {
        let handle = CacheScope::current().expect("a scope is open");
        handle.cache::<Kept>().0.lock().unwrap().push(value);
    }

    /// A scope begun inside another shares its cache; the next scope begun
    /// with none open starts empty.
    #[test]
    fn nested_scope_shares() {
        assert_eq!(kept(), None);
        {
            let _scope = CacheScope::begin();
            keep(1);
            {
                let _nested = CacheScope::begin();
                keep(2);
            }
            assert_eq!(kept(), Some(vec![1, 2]));
        }
        assert_eq!(kept(), None);
        let _sibling = CacheScope::begin();
        assert_eq!(kept(), Some(vec![]));
    }

    /// A scope on another thread has its own cache, and shares one when it
    /// is begun with that cache's handle.
    #[test]
    fn scope_per_thread() {
        let scope = CacheScope::begin();
        keep(1);
        let handle = scope.handle();
        thread::scope(|threads| {
            let own = threads.spawn(|| {
                let _own = CacheScope::begin();
                kept()
            });
            assert_eq!(own.join().unwrap(), Some(vec![]));

            let shared = threads.spawn(|| {
                let _shared = CacheScope::begin_shared(&handle);
                keep(2);
                kept()
            });
            assert_eq!(shared.join().unwrap(), Some(vec![1, 2]));
        });
        assert_eq!(kept(), Some(vec![1, 2]));
    }

    /// Guards dropped out of the order they were begun in leave the
    /// surviving scope open, and no scope once the last is gone.
    #[test]
    fn scope_drop_order() {
        let outer = CacheScope::begin();
        let inner = CacheScope::begin();
        keep(1);
        drop(outer);
        assert_eq!(kept(), Some(vec![1]), "the surviving scope keeps the cache");
        drop(inner);
        assert_eq!(kept(), None);
    }

    /// A cache is kept by its type: two kinds of work in one scope each
    /// have their own.
    #[test]
    fn cache_per_type() {
        #[derive(Default)]
        struct Other(Mutex<u32>);

        let scope = CacheScope::begin();
        keep(1);
        *scope.handle().cache::<Other>().0.lock().unwrap() = 7;
        assert_eq!(kept(), Some(vec![1]));
        assert_eq!(*scope.handle().cache::<Other>().0.lock().unwrap(), 7);
    }

    /// An object of a context that asks for the scope open on the thread
    /// as it is compared.
    #[derive(Debug)]
    struct AsksScope;

    impl PartialEq for AsksScope {
        fn eq(&self, _: &Self) -> bool {
            CacheScope::current().is_some()
        }
    }

    impl Eq for AsksScope {}

    impl Hash for AsksScope {
        fn hash<H: Hasher>(&self, _: &mut H) {}
    }

    /// The answers a scope keeps compare their contexts with the thread's
    /// scopes released: an object whose `Eq` asks for the open scope finds
    /// it.
    #[test]
    fn answers_compare_released() {
        let _scope = CacheScope::begin();
        let context = || ResolverContext::new().with(AsksScope);
        CacheScope::with(|answers: &Answers<u32>| answers.insert(1, &context(), None, "a.usda", 7));
        let kept = CacheScope::with(|answers: &Answers<u32>| answers.get(1, &context(), None, "a.usda"));
        assert_eq!(kept, Some(Some(7)));
    }
}
