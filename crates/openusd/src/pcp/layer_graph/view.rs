//! The borrows composition reads layer content through: [`LayerView`] and
//! [`LayerRead`].

use std::ops::Deref;
use std::ptr;

use crate::ar::{self, ResolvedPath};
use crate::sdf::{self, Path};
use crate::tf;
use crate::vt::Value;

use super::state::GraphState;
use super::{LayerGraph, LayerId, LoadFailure, maintenance_read};

/// A [`LayerGraph`] with its layers' content borrowed for reading: what a
/// composition query reads layers through. It derefs to the graph for the
/// structure (stacks, edges, identifiers) and adds [`layer`](Self::layer) for
/// the content.
///
/// A view shares the graph's store for its lifetime. The stage takes one for
/// a whole query and hands it to the builds, which read only through it.
pub(crate) struct LayerView<'a> {
    /// The graph whose layers are borrowed.
    graph: GraphBorrow<'a>,
    /// The borrow of the graph's store.
    pub(super) store: sdf::StoreRead<'a>,
}

/// How a [`LayerView`] holds its graph: borrowed outright, or through the
/// cell the stage keeps it in. The second lets a view outlive the call that
/// borrowed the cell.
enum GraphBorrow<'a> {
    /// A plain borrow.
    Plain(&'a LayerGraph),
    /// A borrow of the cell holding the graph.
    Cell(sdf::Held<'a, LayerGraph>),
}

impl Deref for LayerView<'_> {
    type Target = LayerGraph;

    fn deref(&self) -> &LayerGraph {
        match &self.graph {
            GraphBorrow::Plain(graph) => graph,
            GraphBorrow::Cell(graph) => graph,
        }
    }
}

impl<'a> LayerView<'a> {
    /// A view of the graph in `graph`, whose layers `store` holds: the
    /// graph's own store, kept by its owner beside the cell. Fails with
    /// [`LayerError::Busy`](sdf::LayerError::Busy) while an edit holds them.
    pub(crate) fn of(graph: sdf::Held<'a, LayerGraph>, store: &'a sdf::LayerStore) -> Result<Self, sdf::LayerError> {
        debug_assert!(ptr::eq(&*graph.store, store), "the store is the graph's own");
        Ok(Self {
            store: store.read()?,
            graph: GraphBorrow::Cell(graph),
        })
    }
}

impl LayerView<'_> {
    /// The graph's structure and its layers' content as a plain borrow, for
    /// builds on other threads to share.
    pub(crate) fn shared(&self) -> LayerRead<'_> {
        LayerRead {
            state: &self.state,
            contents: self.store.contents(),
            packages: self.store.packages(),
            retries: true,
        }
    }

    /// The layers' content as it would be once `layer` also held a prim spec at
    /// `prim` ([`sdf::Contents::with_over`]), for
    /// [`shared_over`](Self::shared_over).
    pub(crate) fn with_over(&self, layer: LayerId, prim: &Path) -> Result<sdf::Contents, sdf::AuthoringError> {
        self.store.contents().with_over(self.state.nodes[&layer].slot, prim)
    }

    /// [`shared`](Self::shared), with the layers' content read from `contents`.
    pub(crate) fn shared_over<'b>(&'b self, contents: &'b sdf::Contents) -> LayerRead<'b> {
        LayerRead {
            contents,
            ..self.shared()
        }
    }

    /// The layer with the given id. Panics if the id is unknown.
    pub(crate) fn layer(&self, id: LayerId) -> &sdf::Layer {
        self.store.layer(&self.held[&id].handle)
    }

    /// The layer with the given id, or `None` when the id names no layer in
    /// this graph: the presence-checking counterpart of
    /// [`layer`](Self::layer).
    pub(crate) fn try_layer(&self, id: LayerId) -> Option<&sdf::Layer> {
        Some(self.store.layer(&self.held.get(&id)?.handle))
    }

    /// The layer the graph's registry holds under `identifier` for
    /// `context`, or, with `real_path`, the one it read from that location,
    /// whether or not the graph names it ([`sdf::LayerStore::find`]).
    pub(crate) fn held(
        &self,
        identifier: &str,
        context: &ar::ResolverContext,
        real_path: Option<&str>,
    ) -> Option<&sdf::Layer> {
        self.store.find(identifier, context, real_path)
    }
}

/// A [`LayerGraph`]'s structure with its layers' content, as a plain borrow
/// of each: what a prim build reads layers through, on whichever thread it
/// runs. It derefs to the [`GraphState`] for the structure (stacks, edges,
/// identifiers) and adds [`layer`](Self::layer) for the content. A
/// [`LayerView`] lends one ([`LayerView::shared`]).
#[derive(Clone, Copy)]
pub(crate) struct LayerRead<'a> {
    /// The graph's structure.
    state: &'a GraphState,
    /// The content of every layer the graph's store holds.
    contents: &'a sdf::Contents,
    /// The packages the live layers among them were read from.
    packages: sdf::LivePackages<'a>,
    /// Whether a build demands an asset that is to be tried again
    /// ([`arc_failure`](Self::arc_failure)).
    retries: bool,
}

impl Deref for LayerRead<'_> {
    type Target = GraphState;

    fn deref(&self) -> &GraphState {
        self.state
    }
}

impl<'a> LayerRead<'a> {
    /// The same layers, for a build that reports each recorded failure and
    /// tries no load again.
    pub(crate) fn without_retries(self) -> Self {
        Self { retries: false, ..self }
    }

    /// The failure an arc to `asset_path` reports, or `None` where the asset is
    /// to be loaded.
    pub(crate) fn arc_failure(&self, asset_path: &str) -> Option<&'a LoadFailure> {
        self.state.load_failure(asset_path, self.retries)
    }

    /// `asset_path`, authored in the layer `anchor`, as an identifier through
    /// the graph's registry (C++ `SdfComputeAssetPathRelativeToLayer`). The
    /// packages its rules read are those the store holds beside `anchor`, so
    /// no asset is read.
    pub(crate) fn absolute_path(&self, anchor: LayerId, asset_path: &str) -> String {
        sdf::absolute_path_with(
            ar::ResolverView::new(self.state.resolver.as_ref(), ar::ResolverContext::empty()),
            self.state.anchor_location(Some(anchor)),
            asset_path,
            &mut sdf::HeldListing(self.packages),
        )
    }

    /// `asset_path`, authored in a layer anchored at `anchor`, as an
    /// identifier through the graph's registry under the empty context, as
    /// [`sdf::LayerRegistry::absolute_path`] anchors it: a package the store
    /// holds answers with its listing held, and any other is listed from its
    /// asset.
    pub(crate) fn absolute_path_from(&self, anchor: Option<&ResolvedPath>, asset_path: &str) -> String {
        let resolver = self.state.resolver.as_ref();
        sdf::absolute_path_with(
            ar::ResolverView::new(resolver, ar::ResolverContext::empty()),
            anchor,
            asset_path,
            &mut sdf::ReadListing::new(resolver, Some(self.packages)),
        )
    }

    /// The layer with the given id. Panics if the id is unknown.
    pub(crate) fn layer(&self, id: LayerId) -> &'a sdf::Content {
        self.contents.get(self.state.nodes[&id].slot)
    }

    /// The layer with the given id, or `None` when the id names no layer in
    /// this graph: the presence-checking counterpart of
    /// [`layer`](Self::layer).
    pub(crate) fn try_layer(&self, id: LayerId) -> Option<&'a sdf::Content> {
        Some(self.contents.get(self.state.nodes.get(&id)?.slot))
    }

    /// The root layer (the first non-session layer), if any. Per spec 12.2.7,
    /// pseudo-root layer metadata resolves from this layer alone.
    pub(crate) fn root_layer(&self) -> Option<&'a sdf::Content> {
        self.root.map(|id| self.layer(id))
    }

    /// Pseudo-root layer metadata from the root layer only.
    ///
    /// Session-layer and sublayer opinions are intentionally ignored here,
    /// matching spec 12.2.7.
    pub(crate) fn root_layer_field(&self, field: &str) -> Result<Option<Value>, sdf::DataError> {
        let root = Path::abs_root();
        let Some(root_layer) = self.root_layer() else {
            return Ok(None);
        };
        let Some(value) = root_layer.data().try_field(&root, field)? else {
            return Ok(None);
        };
        if matches!(value.as_ref(), Value::ValueBlock) {
            return Ok(None);
        }
        Ok(Some(value.into_owned()))
    }

    /// The `defaultPrim` token authored on `layer`, if any. Raw metadata: the
    /// caller decides which layer to ask and what the token means (see
    /// [`sdf::default_prim_path`]).
    /// `None` for an id naming no layer here, like
    /// [`try_identifier`](LayerGraph::try_identifier): a queued edit reaches
    /// this holding an id that may have outlived its layer.
    pub(crate) fn default_prim_token(&self, layer: LayerId) -> Option<tf::Token> {
        self.try_layer(layer)?.default_prim()
    }

    /// The `defaultPrim` metadata from the root layer, if set.
    ///
    /// When session layers are present, `defaultPrim` is read from the first
    /// non-session layer (the root layer), matching C++ behavior.
    pub(crate) fn default_prim(&self) -> Option<tf::Token> {
        self.default_prim_token(self.root_id()?)
    }

    /// Whether a layer stage metadata resolves from holds an opinion for
    /// `field`, a [`Value::ValueBlock`] included: blocking a field is
    /// authoring it.
    pub(crate) fn has_stage_metadata(&self, field: &str) -> bool {
        let root = Path::abs_root();
        self.stage_metadata_layers()
            .any(|id| self.layer(id).data().has_field(&root, field))
    }
}

impl LayerGraph {
    /// Borrow the layers' content for a query. Fails with
    /// [`LayerError::Busy`](sdf::LayerError::Busy) while an edit holds them.
    pub(crate) fn view(&self) -> Result<LayerView<'_>, sdf::LayerError> {
        Ok(LayerView {
            graph: GraphBorrow::Plain(self),
            store: self.store.read()?,
        })
    }

    /// A [`view`](Self::view) for the graph's own maintenance and for change
    /// processing, which run between edits of the graph's layers: an
    /// operation that reaches here began by taking a checked `view`, and
    /// nothing it runs edits a layer.
    pub(crate) fn read_view(&self) -> LayerView<'_> {
        LayerView {
            graph: GraphBorrow::Plain(self),
            store: maintenance_read(&self.store),
        }
    }
}

/// Builds on several threads share one [`GraphState`] and the
/// [`LayerRead`] over it, in every build: without the `rayon` feature
/// nothing else asks for these bounds.
const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<GraphState>();
    shared::<LayerRead<'static>>();
};
