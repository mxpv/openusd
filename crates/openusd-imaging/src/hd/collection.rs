//! Collection expressions judged over a scene index, as Hydra's
//! `HdCollectionExpressionEvaluator` with `HdGetCollectionPredicateLibrary`.
//!
//! A path expression's patterns match paths of the scene index's namespace,
//! and its predicates are judged on the scene index's prim at each path (its
//! type and data), not on the USD prim: instance proxies are not traversed,
//! and only prims the scene index holds can match a predicate. The
//! predicates are Hydra's, each under both of its names:
//!
//! - `hdType(t)` / `type(t)`: the prim's type is `t`;
//! - `hdVisible(v)` / `visible(v)`: the prim has `visibility/visibility` and
//!   it equals `v` (default `true`, also named `isVisible`); a prim without
//!   that data matches neither value;
//! - `hdPurpose(p)` / `purpose(p)`: the prim's `purpose/purpose` is `p`;
//! - `hdHasDataSource(l)` / `hasDataSource(l)`: the prim has data at the
//!   locator `l`, written with `.` between its elements (`primvars.ri:bar`);
//! - `hdHasPrimvar(n)` / `hasPrimvar(n)`: the prim has the primvar `n`;
//! - `hdHasMaterialBinding(s)` / `hasMaterialBinding(s)`: the text of the
//!   prim's resolved all-purpose `materialBindings` path contains `s`.
//!
//! An expression that cannot be linked (a predicate outside the library,
//! arguments its binder rejects) or is incomplete yields an empty evaluator,
//! which matches nothing, as Hydra's.

use std::rc::Rc;

use openusd::sdf::path_expr::{FnArg, PathExpressionEval, PredResult, PredicateArg, PredicateFn, PredicateLibrary};
use openusd::{sdf, tf, vt};

use crate::hd::data_source::locate;
use crate::hd::locator::Locator;
use crate::hd::scene_index::{Prim, SceneIndex, prim_view};
use crate::hd::schema::{PrimvarsSchema, PurposeSchema, VisibilitySchema};
use crate::hd::tokens::material_bindings;

/// How [`CollectionExpressionEvaluator::populate_matches`] walks a subtree
/// (`HdCollectionExpressionEvaluator::MatchKind`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MatchKind {
    /// Every matching prim (`MatchAll`).
    All,
    /// The matching prims with no matching ancestor in the walk
    /// (`ShallowestMatches`).
    Shallowest,
    /// The shallowest matches and all their descendants
    /// (`ShallowestMatchesAndAllDescendants`).
    ShallowestAndDescendants,
}

/// A path expression compiled against a predicate library over scene index
/// prims (`HdCollectionExpressionEvaluator`).
pub struct CollectionExpressionEvaluator {
    eval: Option<PathExpressionEval<Prim>>,
}

impl CollectionExpressionEvaluator {
    /// An evaluator of `expression` with Hydra's collection predicates.
    pub fn new(expression: &sdf::PathExpression) -> Self {
        thread_local! {
            /// Hydra's library, built once per thread as C++ builds its
            /// static.
            static LIBRARY: PredicateLibrary<Prim> = predicate_library();
        }
        LIBRARY.with(|library| Self::with_library(expression, library))
    }

    /// An evaluator of `expression` with the predicates of `library`.
    pub fn with_library(expression: &sdf::PathExpression, library: &PredicateLibrary<Prim>) -> Self {
        // As `SdfMakePathExpressionEval`: an expression that does not link
        // gives the empty evaluator.
        let eval = PathExpressionEval::build(expression, library)
            .ok()
            .filter(|eval| !eval.is_empty());
        Self { eval }
    }

    /// Whether the evaluator matches nothing (an empty, incomplete or
    /// unlinkable expression).
    pub fn is_empty(&self) -> bool {
        self.eval.is_none()
    }

    /// Whether `path` is in the expression's set, judged against `index`,
    /// with whether the answer holds for every descendant of `path`.
    pub fn match_path(&self, index: &dyn SceneIndex, path: &sdf::Path) -> PredResult {
        match &self.eval {
            Some(eval) => eval.match_path(path, &|path: &sdf::Path| index.prim(path)),
            None => PredResult::constant(false),
        }
    }

    /// Whether `path` is in the expression's set, judged against `index`.
    pub fn matches(&self, index: &dyn SceneIndex, path: &sdf::Path) -> bool {
        self.match_path(index, path).value
    }

    /// The paths at and under `root` in `index` that match, parents first,
    /// walking as `kind` says.
    pub fn populate_matches(&self, index: &dyn SceneIndex, root: &sdf::Path, kind: MatchKind) -> Vec<sdf::Path> {
        let mut out = Vec::new();
        let mut view = prim_view(index, root);
        while let Some(path) = view.next() {
            let result = self.match_path(index, &path);
            if result.value {
                let all = (result.constant && kind == MatchKind::All) || kind == MatchKind::ShallowestAndDescendants;
                if all {
                    out.extend(prim_view(index, &path));
                } else {
                    out.push(path);
                }
                if all || kind == MatchKind::Shallowest {
                    view.skip_descendants();
                }
            } else if result.constant {
                view.skip_descendants();
            }
        }
        out
    }
}

/// Hydra's collection predicate library (`HdGetCollectionPredicateLibrary`).
pub fn predicate_library() -> PredicateLibrary<Prim> {
    type Binder = fn(&[FnArg]) -> Option<PredicateFn<Prim>>;
    // Each predicate under its name and its deprecated one.
    let predicates: [(&str, &str, Binder); 6] = [
        ("hdType", "type", |args| {
            let ty = string_param(args)?;
            Some(function(move |prim| has_type(prim, &ty)))
        }),
        ("hdVisible", "visible", |args| {
            let visible = bool_param(args, "isVisible", true)?;
            Some(function(move |prim| is_visible(prim, visible)))
        }),
        ("hdPurpose", "purpose", |args| {
            let purpose = token_arg(args);
            Some(function(move |prim| has_purpose(prim, &purpose)))
        }),
        ("hdHasDataSource", "hasDataSource", |args| {
            let locator = locator_arg(args);
            Some(function(move |prim| has_data_source(prim, &locator)))
        }),
        ("hdHasPrimvar", "hasPrimvar", |args| {
            let primvar = token_arg(args);
            Some(function(move |prim| has_primvar(prim, &primvar)))
        }),
        ("hdHasMaterialBinding", "hasMaterialBinding", |args| {
            let material = string_param(args)?;
            Some(function(move |prim| has_material_binding(prim, &material)))
        }),
    ];
    predicates
        .into_iter()
        .fold(PredicateLibrary::new(), |library, (name, deprecated, binder)| {
            library.define(name, binder).define(deprecated, binder)
        })
}

/// A predicate function judging one scene index prim.
fn function(f: impl Fn(&Prim) -> bool + 'static) -> PredicateFn<Prim> {
    Rc::new(move |prim: &Prim| PredResult::varying(f(prim)))
}

/// The one positional string argument of a predicate whose parameter is a
/// string with no default (C++ `Define` with a `std::string` parameter): any
/// other arguments fail the link.
fn string_param(args: &[FnArg]) -> Option<String> {
    match args {
        [
            FnArg {
                name: None,
                value: PredicateArg::String(s),
            },
        ] => Some(s.clone()),
        _ => None,
    }
}

/// The boolean parameter `name`, defaulting to `default` (C++ `Define` with
/// a `bool` parameter and a named default). A numeric argument converts as
/// `VtValue::Cast<bool>` does; a string does not. A keyword argument of
/// another name leaves the default, as C++ binds it.
fn bool_param(args: &[FnArg], name: &str, default: bool) -> Option<bool> {
    let cast = |value: &PredicateArg| match value {
        PredicateArg::Bool(b) => Some(*b),
        PredicateArg::Int(i) => Some(*i != 0),
        PredicateArg::Float(x) => Some(*x != 0.0),
        PredicateArg::String(_) => None,
    };
    match args {
        [FnArg { name: None, value }] => cast(value),
        [FnArg { name: Some(n), value }] if n == name => cast(value),
        [] | [_] => Some(default),
        _ => None,
    }
}

/// The first argument as a token, empty when it is missing or not a string
/// (Hydra's `_BuildTokenFromPredicateArg`).
fn token_arg(args: &[FnArg]) -> tf::Token {
    match args.first() {
        Some(FnArg {
            value: PredicateArg::String(s),
            ..
        }) => tf::Token::from(s.as_str()),
        _ => tf::Token::default(),
    }
}

/// The first argument as a locator, its elements separated by `.`, empty
/// when it is missing, empty or not a string (Hydra's
/// `_BuildLocatorFromPredicateArg`). As `TfStringSplit`, an empty piece is
/// an element: `materialBindings.` names the all-purpose binding.
fn locator_arg(args: &[FnArg]) -> Locator {
    match args.first() {
        Some(FnArg {
            value: PredicateArg::String(s),
            ..
        }) if !s.is_empty() => Locator::new(s.split('.')),
        _ => Locator::default(),
    }
}

/// Whether the prim's type is `ty` (`hdType`).
fn has_type(prim: &Prim, ty: &str) -> bool {
    prim.ty.as_str() == ty
}

/// Whether the prim's `visibility/visibility` is `visible`, never without
/// one (`hdVisible`).
fn is_visible(prim: &Prim, visible: bool) -> bool {
    let schema = prim.data.as_ref().and_then(VisibilitySchema::get);
    schema.and_then(|s| s.visibility()) == Some(visible)
}

/// Whether the prim's `purpose/purpose` is `purpose` (`hdPurpose`).
fn has_purpose(prim: &Prim, purpose: &tf::Token) -> bool {
    let schema = prim.data.as_ref().and_then(PurposeSchema::get);
    schema.and_then(|s| s.purpose()).as_ref() == Some(purpose)
}

/// Whether the prim has data at `locator` (`hdHasDataSource`).
fn has_data_source(prim: &Prim, locator: &Locator) -> bool {
    prim.data.as_ref().is_some_and(|data| locate(data, locator).is_some())
}

/// Whether the prim has the primvar `name` (`hdHasPrimvar`).
fn has_primvar(prim: &Prim, name: &tf::Token) -> bool {
    let schema = prim.data.as_ref().and_then(PrimvarsSchema::get);
    schema.is_some_and(|s| s.primvar(name.as_str()).is_some())
}

/// Whether the text of the prim's all-purpose material binding path
/// contains `material` (`hdHasMaterialBinding`).
fn has_material_binding(prim: &Prim, material: &str) -> bool {
    let locator = Locator::new([
        tf::Token::new(material_bindings::MATERIAL_BINDINGS),
        tf::Token::new(material_bindings::ALL_PURPOSE),
        tf::Token::new(material_bindings::PATH),
    ]);
    let path = prim.data.as_ref().and_then(|data| locate(data, &locator)?.value());
    path.and_then(vt::Value::try_as_path)
        .is_some_and(|path| path.as_str().contains(material))
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use crate::hd::collection::{CollectionExpressionEvaluator, MatchKind};
    use crate::hd::data_source::retained::{RetainedContainer, container, value};
    use crate::hd::scene_index::{Prim, RetainedSceneIndex};
    use openusd::{sdf, tf, vt};

    fn p(s: &str) -> sdf::Path {
        sdf::path(s).unwrap()
    }

    /// `/world` (children listed in name order) holding a visible mesh with
    /// a `ri:bar` primvar, bound to `/looks/GlossyMat`, with purpose
    /// `render`; an invisible camera; and a mesh with no visibility, purpose
    /// or primvars.
    fn scene() -> Rc<RetainedSceneIndex> {
        let index = RetainedSceneIndex::new();
        let geo = RetainedContainer::new([
            ("visibility", container([("visibility", value(true))])),
            (
                "purpose",
                container([("purpose", value(vt::Value::Token(tf::Token::from("render"))))]),
            ),
            (
                "primvars",
                container([("ri:bar", container([("primvarValue", value(1.0f32))]))]),
            ),
            (
                "materialBindings",
                container([("", container([("path", value(vt::Value::Path(p("/looks/GlossyMat"))))]))]),
            ),
        ]);
        let cam = RetainedContainer::new([("visibility", container([("visibility", value(false))]))]);
        index.add_prims([
            (p("/world"), Prim::new("", RetainedContainer::default().into_handle())),
            (p("/world/geo"), Prim::new("mesh", geo.into_handle())),
            (p("/world/cam"), Prim::new("camera", cam.into_handle())),
            (
                p("/world/bare"),
                Prim::new("mesh", RetainedContainer::default().into_handle()),
            ),
        ]);
        index
    }

    fn matches(text: &str) -> Vec<sdf::Path> {
        let index = scene();
        let eval = CollectionExpressionEvaluator::new(&sdf::PathExpression::parse(text));
        eval.populate_matches(index.as_ref(), &sdf::Path::abs_root(), MatchKind::All)
    }

    #[test]
    fn type_predicate_names() {
        assert_eq!(matches("/world//{hdType:mesh}"), [p("/world/bare"), p("/world/geo")]);
        assert_eq!(matches("/world//{type:camera}"), [p("/world/cam")]);
    }

    #[test]
    fn visibility_needs_opinion() {
        assert_eq!(matches("//{hdVisible}"), [p("/world/geo")]);
        assert_eq!(matches("//{visible:false}"), [p("/world/cam")]);
        assert_eq!(matches("//{hdVisible(isVisible=false)}"), [p("/world/cam")]);
        // A prim without `visibility/visibility` matches neither value.
        assert!(!matches("//{hdVisible:true}").contains(&p("/world/bare")));
        assert!(!matches("//{hdVisible:false}").contains(&p("/world/bare")));
    }

    #[test]
    fn purpose_data_source_primvar() {
        assert_eq!(matches("//{hdPurpose:render}"), [p("/world/geo")]);
        assert_eq!(matches("//{purpose:render}"), [p("/world/geo")]);
        assert_eq!(matches("//{hdHasDataSource:\"primvars.ri:bar\"}"), [p("/world/geo")]);
        assert_eq!(
            matches("//{hasDataSource:visibility}"),
            [p("/world/cam"), p("/world/geo")]
        );
        assert_eq!(matches("//{hdHasPrimvar:\"ri:bar\"}"), [p("/world/geo")]);
        assert_eq!(matches("//{hasPrimvar:\"ri:bar\"}"), [p("/world/geo")]);
    }

    #[test]
    fn material_binding_substring() {
        assert_eq!(matches("//{hdHasMaterialBinding:GlossyMat}"), [p("/world/geo")]);
        assert_eq!(matches("//{hasMaterialBinding:\"/looks/\"}"), [p("/world/geo")]);
        assert!(matches("//{hdHasMaterialBinding:Matte}").is_empty());
    }

    #[test]
    fn locator_empty_element() {
        let index = scene();
        let preview = RetainedContainer::new([(
            "materialBindings",
            container([(
                "preview",
                container([("path", value(vt::Value::Path(p("/looks/Preview"))))]),
            )]),
        )]);
        index.add_prims([(p("/world/preview"), Prim::new("mesh", preview.into_handle()))]);
        // `materialBindings.` is `materialBindings`, then the empty element:
        // the all-purpose binding only.
        let expression = sdf::PathExpression::parse("//{hdHasDataSource:\"materialBindings.\"}");
        let eval = CollectionExpressionEvaluator::new(&expression);
        let found = eval.populate_matches(index.as_ref(), &sdf::Path::abs_root(), MatchKind::All);
        assert_eq!(found, [p("/world/geo")]);
    }

    #[test]
    fn unknown_predicate() {
        let index = scene();
        let eval = CollectionExpressionEvaluator::new(&sdf::PathExpression::parse("//{isa:Mesh}"));
        assert!(eval.is_empty());
        assert!(!eval.matches(index.as_ref(), &p("/world/geo")));
        assert!(matches("//{isa:Mesh}").is_empty());
        // Arguments a binder rejects do not link either.
        assert!(matches("//{hdType}").is_empty());
    }

    #[test]
    fn patterns_only() {
        assert_eq!(matches("/world/geo /world/cam"), [p("/world/cam"), p("/world/geo")]);
        let index = scene();
        let eval = CollectionExpressionEvaluator::new(&sdf::PathExpression::parse("/world//"));
        assert_eq!(
            eval.populate_matches(index.as_ref(), &p("/world"), MatchKind::Shallowest),
            [p("/world")]
        );
    }
}
