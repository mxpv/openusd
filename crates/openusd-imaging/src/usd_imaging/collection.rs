//! A collection's complete membership as one path expression, as
//! UsdImaging's collection adapter computes it: rule-based collections
//! (includes, excludes, expansion rule, includeRoot) are converted from
//! their membership query's rule map (`usd::rule_map_expression`, C++
//! `UsdComputePathExpressionFromCollectionMembershipQueryRuleMap`), and
//! expression-based ones resolve their authored expression's references.

use std::rc::Rc;

use openusd::{sdf, tf, usd, vt};

use crate::hd::data_source::retained::{container, value};
use crate::hd::data_source::{Container, DataSource};
use crate::hd::locator::{Locator, LocatorSet};
use crate::hd::tokens::collections as t;
use crate::usd_imaging::PrimContext;
use crate::usd_imaging::adapter::Adapter;

/// The `collections` data of a prim applying a `CollectionAPI` instance:
/// the served instance's complete membership expression, as UsdImaging's
/// collection adapter exposes it. The overlay of the prim's adapters
/// gathers every instance's.
pub struct CollectionsAdapter;

impl Adapter for CollectionsAdapter {
    fn names(&self, _ctx: &PrimContext) -> Vec<tf::Token> {
        vec![tf::Token::from(t::COLLECTIONS)]
    }

    fn get(&self, ctx: &PrimContext, name: &tf::Token) -> Option<DataSource> {
        if name != t::COLLECTIONS {
            return None;
        }
        let instance = ctx.instance.clone()?;
        let collection = usd::CollectionAPI::from_prim_unchecked(ctx.prim()?, instance.clone());
        let entry = DataSource::Container(Rc::new(Collection(collection)));
        Some(container([(instance, entry)]))
    }

    /// As `UsdImagingCollectionAPIAdapter::InvalidateImagingSubprim`: a
    /// property under `collection:<instance>:` dirties that instance's
    /// entry. The served instance name is matched whole, as it may itself
    /// hold a namespace (`lighting:key`).
    fn invalidate(&self, ctx: &PrimContext, name: &str) -> LocatorSet {
        let Some(instance) = &ctx.instance else {
            return LocatorSet::new();
        };
        let owned = name
            .strip_prefix("collection:")
            .and_then(|rest| rest.strip_prefix(instance.as_str()))
            .is_some_and(|rest| rest.starts_with(':'));
        if owned {
            LocatorSet::from(Locator::new([t::COLLECTIONS, instance.as_str()]))
        } else {
            LocatorSet::new()
        }
    }
}

/// One instance's entry, its expression found when it is read
/// (`_CollectionContainerDataSource`).
struct Collection(usd::CollectionAPI);

impl Container for Collection {
    fn names(&self) -> Vec<tf::Token> {
        vec![tf::Token::from(t::MEMBERSHIP_EXPRESSION)]
    }

    fn get(&self, name: &tf::Token) -> Option<DataSource> {
        if name != t::MEMBERSHIP_EXPRESSION {
            return None;
        }
        complete_expression(&self.0).map(|expression| value(vt::Value::PathExpression(expression)))
    }
}

/// The complete membership expression of `collection`.
pub fn complete_expression(collection: &usd::CollectionAPI) -> Option<sdf::PathExpression> {
    let query = collection.membership_query().ok()?;
    if query.uses_rule_map() {
        Some(usd::rule_map_expression(query.rule_map()))
    } else {
        usd::complete_membership_expression(collection).ok()
    }
}
