//! Renderer filters: the scene index plugins a render index applies over a
//! host's input before a renderer observes it, in the order
//! `HdSceneIndexPluginRegistry` gives them.
//!
//! A filter is registered at an insertion phase and order
//! (`InsertionPhase`, `InsertionOrder`) and builds a scene index over its
//! input (`AppendSceneIndex`). The host's filters apply to every renderer;
//! a renderer plugin gives its own ([`RendererPlugin::renderer_filters`]).
//! There is no registry and nothing loads at run time: the host passes its
//! filters, and the plugin names its own.
//!
//! The order is `HdSceneIndexPluginRegistry`'s default
//! (`CppRegistrationOnly`): the host's filters and the renderer's are each
//! sorted by phase, then order (`AtStart` before `AtEnd`), then position in
//! their list (where C++ sorts by plugin id), and the two lists are merged
//! by phase, the host's first at an equal phase whatever their orders.
//! The ordering by tags of plugin metadata (`JsonMetadataOnly`, `Hybrid`)
//! has nothing to read here.
//!
//! [`RendererPlugin::renderer_filters`]: crate::hd::renderer::RendererPlugin::renderer_filters

use crate::hd::dependency_forwarding::DependencyForwardingSceneIndex;
use crate::hd::scene_index::SceneIndexHandle;

/// Where a filter goes among those of its phase
/// (`HdSceneIndexPluginRegistry::InsertionOrder`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum InsertionOrder {
    /// Before the phase's `AtEnd` filters.
    AtStart,
    /// After the phase's `AtStart` filters.
    AtEnd,
}

/// One renderer filter: a scene index plugin, with the phase and order it
/// is inserted at, and how it builds its scene index over its input.
pub struct RendererFilter {
    /// The insertion phase (`InsertionPhase`): lower phases are applied
    /// first, nearer the input.
    pub phase: i32,
    pub order: InsertionOrder,
    pub build: Box<dyn Fn(SceneIndexHandle) -> SceneIndexHandle>,
}

impl RendererFilter {
    /// A filter at `phase` and `order` that `build` builds.
    pub fn new(
        phase: i32,
        order: InsertionOrder,
        build: impl Fn(SceneIndexHandle) -> SceneIndexHandle + 'static,
    ) -> Self {
        Self {
            phase,
            order,
            build: Box::new(build),
        }
    }

    /// Dependency forwarding ([`DependencyForwardingSceneIndex`]) at phase
    /// 1000, `AtEnd`, as arnold-usd registers it.
    pub fn dependency_forwarding() -> Self {
        Self::new(1000, InsertionOrder::AtEnd, |input| {
            let index: SceneIndexHandle = DependencyForwardingSceneIndex::new(input);
            index
        })
    }
}

/// `all` (the host's filters, registered for every renderer) and `renderer`
/// (the renderer's own) applied over `input` in `HdSceneIndexPluginRegistry`'s
/// order. Each filter wraps the result of the one before; the last is the
/// terminal scene index.
pub fn renderer_filters(
    input: SceneIndexHandle,
    all: &[RendererFilter],
    renderer: &[RendererFilter],
) -> SceneIndexHandle {
    ordered(all, renderer)
        .into_iter()
        .fold(input, |index, filter| (filter.build)(index))
}

/// `all` and `renderer`, each sorted, merged by phase with `all` first at an
/// equal phase (`_ComputeOrderedEntriesFromRegistration`).
fn ordered<'a>(all: &'a [RendererFilter], renderer: &'a [RendererFilter]) -> Vec<&'a RendererFilter> {
    let sorted = |filters: &'a [RendererFilter]| {
        let mut sorted: Vec<&RendererFilter> = filters.iter().collect();
        // A stable sort keeps the list position among equals.
        sorted.sort_by_key(|f| (f.phase, f.order));
        sorted
    };
    let (all, renderer) = (sorted(all), sorted(renderer));
    let mut merged = Vec::with_capacity(all.len() + renderer.len());
    let (mut a, mut r) = (all.into_iter().peekable(), renderer.into_iter().peekable());
    while let (Some(x), Some(y)) = (a.peek(), r.peek()) {
        if y.phase < x.phase {
            merged.extend(r.next());
        } else {
            merged.extend(a.next());
        }
    }
    merged.extend(a);
    merged.extend(r);
    merged
}

#[cfg(test)]
mod tests {
    use super::*;

    fn filter(phase: i32, order: InsertionOrder) -> RendererFilter {
        RendererFilter::new(phase, order, |input| input)
    }

    fn keys(filters: &[&RendererFilter]) -> Vec<(i32, InsertionOrder)> {
        filters.iter().map(|f| (f.phase, f.order)).collect()
    }

    #[test]
    fn phase_then_order() {
        use InsertionOrder::{AtEnd, AtStart};
        let all = [filter(4, AtEnd), filter(0, AtStart)];
        let renderer = [filter(1000, AtEnd), filter(4, AtStart), filter(4, AtEnd)];
        // At phase 4, the host's `AtEnd` precedes the renderer's `AtStart`,
        // as C++ merges the two lists.
        assert_eq!(
            keys(&ordered(&all, &renderer)),
            [(0, AtStart), (4, AtEnd), (4, AtStart), (4, AtEnd), (1000, AtEnd)]
        );
    }
}
