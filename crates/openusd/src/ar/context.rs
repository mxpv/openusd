//! The state a resolver resolves under (C++ `ArResolverContext`), and the
//! pairing of a resolver with one ([`ResolverView`]).

use std::sync::LazyLock;

use super::*;

/// The objects a resolver reads while it resolves and identifies asset paths
/// for one consumer, such as a stage: search paths, a tenant, a bucket (C++
/// `ArResolverContext`). It holds at most one object of each type, and each
/// resolver reads the type it knows with [`get`](Self::get).
///
/// A context is immutable once built, cheap to clone, and `Send + Sync`, so
/// threads composing one stage share it, and each layer read under it keeps
/// a clone. Two contexts are equal, and hash
/// equal, when they hold equal objects of the same types, whatever order the
/// objects were added in.
///
/// An object is any `Eq + Hash + Debug` type that is `Send + Sync`:
///
/// ```
/// use openusd::ar::{DefaultResolverContext, ResolverContext};
///
/// #[derive(Debug, PartialEq, Eq, Hash)]
/// struct Tenant(String);
///
/// let context = ResolverContext::new()
///     .with(Tenant("studio".into()))
///     .with(DefaultResolverContext::new(["/show/assets"]));
/// assert_eq!(context.get::<Tenant>(), Some(&Tenant("studio".into())));
/// ```
#[derive(Clone)]
pub struct ResolverContext {
    /// The objects, one per type, sorted by type, shared by every clone.
    objects: Arc<Vec<(TypeId, Arc<dyn Object>)>>,
}

/// An object a [`ResolverContext`] holds, compared and hashed through its
/// concrete type.
trait Object: Any + Send + Sync + fmt::Debug {
    fn as_any(&self) -> &dyn Any;
    fn dyn_eq(&self, other: &dyn Object) -> bool;
    fn dyn_hash(&self, state: &mut dyn Hasher);
}

impl<T: Any + Eq + Hash + Send + Sync + fmt::Debug> Object for T {
    fn as_any(&self) -> &dyn Any {
        self
    }

    fn dyn_eq(&self, other: &dyn Object) -> bool {
        other.as_any().downcast_ref::<T>() == Some(self)
    }

    fn dyn_hash(&self, mut state: &mut dyn Hasher) {
        self.hash(&mut state);
    }
}

impl ResolverContext {
    /// The empty context, which holds no object.
    pub fn new() -> Self {
        Self::empty().clone()
    }

    /// The empty context, shared: what a consumer that names no context
    /// resolves under. Every empty context shares its list of objects.
    pub fn empty() -> &'static Self {
        static EMPTY: LazyLock<ResolverContext> = LazyLock::new(|| ResolverContext {
            objects: Arc::default(),
        });
        &EMPTY
    }

    /// This context with `object` added, unless it holds an object of that
    /// type already: the first added wins, as in C++ `ArResolverContext`.
    pub fn with<T: Any + Eq + Hash + Send + Sync + fmt::Debug>(mut self, object: T) -> Self {
        self.insert(TypeId::of::<T>(), Arc::new(object));
        self
    }

    /// This context with each object of `other` whose type it holds none
    /// of, so an object of this context wins over one of `other` (C++
    /// `ArResolverContext` built from several contexts).
    pub fn merge(mut self, other: &ResolverContext) -> Self {
        if self.is_empty() {
            return other.clone();
        }
        for (id, object) in other.objects.iter() {
            self.insert(*id, Arc::clone(object));
        }
        self
    }

    /// Adds `object`, of the type `id`, in type order, unless the context
    /// holds an object of that type already.
    fn insert(&mut self, id: TypeId, object: Arc<dyn Object>) {
        if let Err(at) = self.objects.binary_search_by_key(&id, |(held, _)| *held) {
            Arc::make_mut(&mut self.objects).insert(at, (id, object));
        }
    }

    /// The object of type `T`, if the context holds one (C++
    /// `ArResolverContext::Get`).
    pub fn get<T: Any>(&self) -> Option<&T> {
        let at = self
            .objects
            .binary_search_by_key(&TypeId::of::<T>(), |(held, _)| *held)
            .ok()?;
        self.objects[at].1.as_any().downcast_ref()
    }

    /// Whether the context holds no object (C++ `ArResolverContext::IsEmpty`).
    pub fn is_empty(&self) -> bool {
        self.objects.is_empty()
    }
}

impl Default for ResolverContext {
    fn default() -> Self {
        Self::new()
    }
}

impl PartialEq for ResolverContext {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.objects, &other.objects)
            || self.objects.len() == other.objects.len()
                && self
                    .objects
                    .iter()
                    .zip(other.objects.iter())
                    .all(|((id, object), (other_id, other))| id == other_id && object.dyn_eq(other.as_ref()))
    }
}

impl Eq for ResolverContext {}

impl Hash for ResolverContext {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.objects.len().hash(state);
        for (id, object) in self.objects.iter() {
            id.hash(state);
            object.dyn_hash(state);
        }
    }
}

impl fmt::Debug for ResolverContext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list()
            .entries(self.objects.iter().map(|(_, object)| object))
            .finish()
    }
}

/// A resolver with the context it resolves under, for a caller that resolves
/// and identifies several asset paths for one consumer.
#[derive(Clone, Copy)]
pub struct ResolverView<'a> {
    /// The resolver.
    pub resolver: &'a dyn Resolver,
    /// The context it resolves and identifies under.
    pub context: &'a ResolverContext,
}

impl<'a> ResolverView<'a> {
    /// `resolver` under `context`.
    pub fn new(resolver: &'a dyn Resolver, context: &'a ResolverContext) -> Self {
        Self { resolver, context }
    }

    /// [`Resolver::resolve`] under the view's context.
    pub fn resolve(&self, asset_path: &str) -> Option<ResolvedPath> {
        self.resolver.resolve(asset_path, self.context)
    }

    /// [`Resolver::create_identifier`] under the view's context.
    pub fn create_identifier(&self, asset_path: &str, anchor: Option<&ResolvedPath>) -> String {
        self.resolver.create_identifier(asset_path, anchor, self.context)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::hash::{BuildHasher, RandomState};

    #[derive(Debug, PartialEq, Eq, Hash)]
    struct Tenant(&'static str);

    /// Contexts holding equal objects are equal and hash equal whatever the
    /// order the objects were added in; the first object of a type wins, and
    /// a differing value compares unequal.
    #[test]
    fn context_equality() {
        let state = RandomState::new();
        let search = || DefaultResolverContext::new(["/show/assets"]);
        let ab = ResolverContext::new().with(Tenant("a")).with(search());
        let ba = ResolverContext::new().with(search()).with(Tenant("a"));
        assert_eq!(ab, ba);
        assert_eq!(state.hash_one(&ab), state.hash_one(&ba));

        let first = ResolverContext::new().with(Tenant("a")).with(Tenant("b"));
        assert_eq!(first.get::<Tenant>(), Some(&Tenant("a")));
        assert_eq!(first, ResolverContext::new().with(Tenant("a")));

        let other = ResolverContext::new().with(Tenant("b")).with(search());
        assert_ne!(ab, other);
        assert_ne!(ab, ResolverContext::new().with(Tenant("a")));
        assert!(ResolverContext::new().is_empty());
        assert_eq!(ResolverContext::new().get::<Tenant>(), None);
    }

    /// A merged context keeps its own object of a type both hold.
    #[test]
    fn context_merge() {
        let context = ResolverContext::new().with(Tenant("a")).merge(
            &ResolverContext::new()
                .with(Tenant("b"))
                .with(DefaultResolverContext::new(["/lib"])),
        );
        assert_eq!(context.get::<Tenant>(), Some(&Tenant("a")));
        assert!(context.get::<DefaultResolverContext>().is_some());
    }

    /// A context is shared across threads.
    #[test]
    fn context_send_sync() {
        fn shared<T: Send + Sync>() {}
        shared::<ResolverContext>();
        shared::<ResolverView<'_>>();
    }
}
