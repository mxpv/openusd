//! Path expressions (C++ `SdfPathExpression`): a set-algebra over path
//! patterns and collection references, the value type behind pattern-based
//! collection membership.
//!
//! An expression combines [`PathPattern`] atoms and [`ExpressionReference`]
//! atoms with `+` (union), `&` (intersection), `-` (difference), `~`
//! (complement), and whitespace (implied union), as in
//! `/World//Robot* + %/Sets:big - //{isa:Camera}`. Expressions compose across
//! opinion strength through the special weaker reference `%_`, which
//! [`PathExpression::compose_over`] substitutes with the next-weaker
//! expression.
//!
//! Parsing never fails a caller: a malformed string becomes the empty
//! expression carrying [`parse_error`](PathExpression::parse_error), which
//! keeps it distinguishable from a genuinely empty one. This module owns the
//! data model and its algebra; matching is [`PathExpressionEval`]'s job,
//! after references are resolved and paths anchored.

mod eval;
mod glob;
mod parser;
mod pattern;
mod predicate;

use std::borrow::Cow;
use std::convert::Infallible;
use std::fmt;
use std::slice;
use std::str::FromStr;

use crate::sdf::Path;
use crate::vt::Value;

pub use eval::{IncrementalSearcher, PathExpressionEval};
pub use glob::GlobPattern;
pub use pattern::{Component, PathPattern};
pub use predicate::{
    FnArg, FnCall, FnCallKind, PredResult, PredicateArg, PredicateBinder, PredicateExpression, PredicateFn,
    PredicateLibrary, PredicateProgram, link_predicate,
};

/// A path expression that cannot be compiled into an evaluator: incomplete
/// (unresolved references or unanchored relative paths), or naming a
/// predicate function the library does not register.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{message}")]
pub struct EvalError {
    message: String,
}

impl EvalError {
    /// Wraps a compilation-failure message.
    pub(crate) fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }
}

/// A parsed path expression; see the [module docs](self) for the syntax.
///
/// The empty expression ([`nothing`](Self::nothing)) matches no paths.
/// Equality covers the parse error, so an expression built from a malformed
/// string never equals `nothing()` even though both are
/// [`is_empty`](Self::is_empty); in the expression algebra a failed parse
/// participates as the empty expression, dropping its error. Its *display*
/// keeps the authored text, so a rejected opinion survives serialization
/// round trips.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct PathExpression(Repr);

/// The states an expression can be in. The representation stays private to
/// the module, so the wrapper is what the crate surface sees.
#[derive(Debug, Clone, PartialEq, Default)]
enum Repr {
    /// The empty expression.
    #[default]
    Nothing,
    /// An expression of one atom, the common one, held inline.
    Atom(Atom),
    /// An expression of two or more nodes.
    Expr(Postfix),
    /// What a failed parse leaves behind: empty for evaluation, but keeping
    /// the authored text so serializing the value back out preserves the
    /// opinion instead of erasing it.
    Invalid { text: String, message: String },
}

/// An expression as C++ `SdfPathExpression` holds one: its nodes in postfix
/// order, each operator after its operands, and the atoms' patterns and
/// references in the order they are written.
#[derive(Debug, Clone, PartialEq, Default)]
struct Postfix {
    nodes: Vec<ExprNode>,
    patterns: Vec<PathPattern>,
    references: Vec<ExpressionReference>,
}

/// An expression's postfix nodes, patterns and references, borrowed.
pub(super) type Parts<'a> = (&'a [ExprNode], &'a [PathPattern], &'a [ExpressionReference]);

/// One node of an expression's postfix list (C++ `SdfPathExpression::Op`).
/// An atom takes the next pattern or reference of the expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ExprNode {
    Pattern,
    Reference,
    Complement,
    Op(SetOp),
}

/// One atom of an expression.
#[derive(Debug, Clone, PartialEq)]
enum Atom {
    Pattern(PathPattern),
    Reference(ExpressionReference),
}

/// The binary set operators, ordered tightest-binding first. All are
/// left-associative; note `-` binds loosest of all.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SetOp {
    /// Two expressions joined by whitespace.
    ImpliedUnion,
    /// `+`
    Union,
    /// `&`
    Intersection,
    /// `-`
    Difference,
}

/// A reference to another expression (C++
/// `SdfPathExpression::ExpressionReference`).
///
/// `%/World/Sets:big` names the collection `big` on `/World/Sets`; `%:big`
/// names one on the prim the expression itself lives on (empty `path`); and
/// the special weaker reference `%_` (empty `path`, name `_`) stands for the
/// next-weaker opinion's expression during composition.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct ExpressionReference {
    /// The referenced prim, empty for `%_` and `%:name`.
    pub path: Path,
    /// The collection name, or `_` for the weaker reference.
    pub name: String,
}

impl ExpressionReference {
    /// The weaker reference `%_`.
    pub fn weaker() -> Self {
        ExpressionReference {
            path: Path::default(),
            name: "_".to_string(),
        }
    }

    /// Whether this is the weaker reference.
    pub fn is_weaker(&self) -> bool {
        self.path.is_empty() && self.name == "_"
    }
}

impl PathExpression {
    /// Parses `text`. An empty string parses to [`nothing`](Self::nothing);
    /// a malformed one to an empty expression carrying
    /// [`parse_error`](Self::parse_error).
    pub fn parse(text: &str) -> Self {
        if text.is_empty() {
            return Self::nothing();
        }
        parser::parse_path_expression(text)
    }

    /// The expression matching every path: `//`.
    pub fn everything() -> Self {
        Self::make_atom_pattern(PathPattern::everything())
    }

    /// The expression matching every path descendant to an anchor: `.//`.
    pub fn every_descendant() -> Self {
        Self::make_atom_pattern(PathPattern::every_descendant())
    }

    /// The empty expression, matching nothing.
    pub fn nothing() -> Self {
        Self::default()
    }

    /// An expression of one pattern.
    pub fn make_atom_pattern(pattern: PathPattern) -> Self {
        PathExpression(Repr::Atom(Atom::Pattern(pattern)))
    }

    /// An expression of one reference.
    pub fn make_atom_reference(reference: ExpressionReference) -> Self {
        PathExpression(Repr::Atom(Atom::Reference(reference)))
    }

    /// What a failed parse leaves behind: an empty expression carrying the
    /// error and the authored text.
    fn invalid(text: String, message: String) -> Self {
        PathExpression(Repr::Invalid { text, message })
    }

    /// The complement of `expr`, simplifying against the constants:
    /// `~Everything` is `Nothing`, `~Nothing` is `Everything`, and a double
    /// complement cancels.
    pub fn make_complement(expr: PathExpression) -> Self {
        if expr.is_everything() {
            return Self::nothing();
        }
        if expr.is_empty() {
            return Self::everything();
        }
        let mut postfix = Postfix::of(expr.0);
        if postfix.nodes.last() == Some(&ExprNode::Complement) {
            postfix.nodes.pop();
        } else {
            postfix.nodes.push(ExprNode::Complement);
        }
        postfix.into_expression()
    }

    /// Combines two expressions, absorbing the constants: an empty operand
    /// (`Nothing`, or a failed parse) is the identity of the unions and
    /// annihilates intersections, `Everything` the reverse, and a difference
    /// against either constant rewrites to an intersection with a complement
    /// first.
    pub fn make_op(op: SetOp, left: PathExpression, right: PathExpression) -> Self {
        let mut op = op;
        let mut right = right;
        let is_constant = |e: &PathExpression| e.is_empty() || e.is_everything();
        if op == SetOp::Difference && (is_constant(&left) || is_constant(&right)) {
            op = SetOp::Intersection;
            right = Self::make_complement(right);
        }

        if left.is_empty() {
            return if op == SetOp::Intersection {
                Self::nothing()
            } else {
                right
            };
        }
        if right.is_empty() {
            return if op == SetOp::Intersection {
                Self::nothing()
            } else {
                left
            };
        }
        if left.is_everything() {
            return if op == SetOp::Intersection {
                right
            } else {
                Self::everything()
            };
        }
        if right.is_everything() {
            return if op == SetOp::Intersection {
                left
            } else {
                Self::everything()
            };
        }

        let mut postfix = Postfix::of(left.0);
        postfix.push(right.0);
        postfix.nodes.push(ExprNode::Op(op));
        PathExpression(Repr::Expr(postfix))
    }

    /// Whether nothing was parsed — true for both [`nothing`](Self::nothing)
    /// and a failed parse (which still carries its error).
    pub fn is_empty(&self) -> bool {
        !matches!(self.0, Repr::Atom(_) | Repr::Expr(_))
    }

    /// Whether this is [`everything`](Self::everything).
    fn is_everything(&self) -> bool {
        matches!(&self.0, Repr::Atom(Atom::Pattern(pattern)) if pattern.is_everything())
    }

    /// The expression's postfix nodes, patterns and references, `None` for
    /// an empty one.
    pub(super) fn parts(&self) -> Option<Parts<'_>> {
        match &self.0 {
            Repr::Atom(Atom::Pattern(pattern)) => Some((&[ExprNode::Pattern], slice::from_ref(pattern), &[])),
            Repr::Atom(Atom::Reference(reference)) => Some((&[ExprNode::Reference], &[], slice::from_ref(reference))),
            Repr::Expr(postfix) => Some((&postfix.nodes, &postfix.patterns, &postfix.references)),
            Repr::Nothing | Repr::Invalid { .. } => None,
        }
    }

    /// The parse error, when this expression came from a malformed string.
    pub fn parse_error(&self) -> Option<&str> {
        match &self.0 {
            Repr::Invalid { message, .. } => Some(message),
            _ => None,
        }
    }

    /// Whether any expression reference remains.
    pub fn has_references(&self) -> bool {
        self.any_reference(|_| true)
    }

    /// Whether the weaker reference `%_` remains, so composition still has
    /// an opinion slot to fill.
    pub fn has_weaker_reference(&self) -> bool {
        self.any_reference(ExpressionReference::is_weaker)
    }

    /// Whether every pattern prefix and non-empty reference path is absolute.
    pub fn is_absolute(&self) -> bool {
        !self.any_atom(
            |pattern| !pattern.prefix().is_abs(),
            |reference| !reference.path.is_empty() && !reference.path.is_abs(),
        )
    }

    /// Whether the expression can be evaluated as-is: no references remain
    /// and everything is absolute.
    pub fn is_complete(&self) -> bool {
        !self.has_references() && self.is_absolute()
    }

    /// Anchors every relative pattern prefix and reference path to `anchor`.
    /// The empty reference paths of `%_` and `%:name` stay empty — they are
    /// resolved by name, not by path.
    pub fn make_absolute(mut self, anchor: &Path) -> Self {
        let (patterns, references): (&mut [PathPattern], &mut [ExpressionReference]) = match &mut self.0 {
            Repr::Atom(Atom::Pattern(pattern)) => (slice::from_mut(pattern), &mut []),
            Repr::Atom(Atom::Reference(reference)) => (&mut [], slice::from_mut(reference)),
            Repr::Expr(postfix) => (&mut postfix.patterns, &mut postfix.references),
            Repr::Nothing | Repr::Invalid { .. } => return self,
        };
        for pattern in patterns {
            pattern.set_prefix(anchor_path(anchor, pattern.prefix()));
        }
        for reference in references {
            if !reference.path.is_empty() && !reference.path.is_abs() {
                reference.path = anchor.make_absolute(&reference.path);
            }
        }
        self
    }

    /// Rewrites every pattern prefix and reference path with `f`, replacing
    /// an atom whose path `f` refuses with [`nothing`](Self::nothing) — the
    /// shape namespace mapping across composition arcs needs, where an
    /// unmappable path has no meaning in the target namespace. The empty
    /// path of a reference by name stays empty. An expression whose every
    /// path `f` maps to itself comes back as it is; any other rebuilds
    /// through the constructor algebra.
    pub fn map_paths(self, mut f: impl FnMut(&Path) -> Option<Path>) -> Self {
        let Some((_, patterns, references)) = self.parts() else {
            return self;
        };
        let pattern_paths: Vec<Option<Path>> = patterns.iter().map(|pattern| f(pattern.prefix())).collect();
        let reference_paths: Vec<Option<Path>> = references
            .iter()
            .map(|reference| {
                if reference.path.is_empty() {
                    Some(Path::default())
                } else {
                    f(&reference.path)
                }
            })
            .collect();
        let unchanged = pattern_paths
            .iter()
            .zip(patterns)
            .all(|(path, pattern)| path.as_ref() == Some(pattern.prefix()))
            && reference_paths
                .iter()
                .zip(references)
                .all(|(path, reference)| path.as_ref() == Some(&reference.path));
        if unchanged {
            return self;
        }
        let mut pattern_paths = pattern_paths.into_iter();
        let mut reference_paths = reference_paths.into_iter();
        self.map_atoms(&mut |atom| match atom {
            Atom::Pattern(mut pattern) => match pattern_paths.next().expect("a path per pattern") {
                Some(path) => {
                    pattern.set_prefix(path);
                    Self::make_atom_pattern(pattern)
                }
                None => Self::nothing(),
            },
            Atom::Reference(mut reference) => match reference_paths.next().expect("a path per reference") {
                Some(path) => {
                    reference.path = path;
                    Self::make_atom_reference(reference)
                }
                None => Self::nothing(),
            },
        })
    }

    /// Maps the expression across a composition arc's namespace mapping `f`
    /// as [`map_paths`](Self::map_paths) does, except that a pattern opening
    /// with `//` stays as written: it searches every namespace (C++
    /// `PcpMapFunction::MapSourceToTarget` for a path expression).
    pub fn map_across(self, mut f: impl FnMut(&Path) -> Option<Path>) -> Self {
        self.map_atoms(&mut |atom| match atom {
            Atom::Pattern(pattern) if pattern.has_leading_stretch() => Self::make_atom_pattern(pattern),
            atom => Self::map_atom_path(atom, &mut f),
        })
    }

    /// The expression of `atom` with its path rewritten by `f`, or
    /// [`nothing`](Self::nothing) where `f` refuses it. The empty path of a
    /// reference by name stays empty.
    fn map_atom_path(atom: Atom, f: &mut impl FnMut(&Path) -> Option<Path>) -> Self {
        match atom {
            Atom::Pattern(mut pattern) => match f(pattern.prefix()) {
                Some(mapped) => {
                    pattern.set_prefix(mapped);
                    Self::make_atom_pattern(pattern)
                }
                None => Self::nothing(),
            },
            Atom::Reference(mut reference) => {
                if reference.path.is_empty() {
                    return Self::make_atom_reference(reference);
                }
                match f(&reference.path) {
                    Some(mapped) => {
                        reference.path = mapped;
                        Self::make_atom_reference(reference)
                    }
                    None => Self::nothing(),
                }
            }
        }
    }

    /// Replaces the `old` path prefix with `new` in every atom it prefixes;
    /// atoms elsewhere in the namespace are left alone (C++
    /// `SdfPathExpression::ReplacePrefix`).
    pub fn replace_prefix(mut self, old: &Path, new: &Path) -> Self {
        let (patterns, references): (&mut [PathPattern], &mut [ExpressionReference]) = match &mut self.0 {
            Repr::Atom(Atom::Pattern(pattern)) => (slice::from_mut(pattern), &mut []),
            Repr::Atom(Atom::Reference(reference)) => (&mut [], slice::from_mut(reference)),
            Repr::Expr(postfix) => (&mut postfix.patterns, &mut postfix.references),
            Repr::Nothing | Repr::Invalid { .. } => return self,
        };
        for pattern in patterns {
            if let Some(replaced) = pattern
                .prefix()
                .has_prefix(old)
                .then(|| pattern.prefix().replace_prefix(old, new))
                .flatten()
            {
                pattern.set_prefix(replaced);
            }
        }
        for reference in references {
            if let Some(replaced) = reference
                .path
                .has_prefix(old)
                .then(|| reference.path.replace_prefix(old, new))
                .flatten()
            {
                reference.path = replaced;
            }
        }
        self
    }

    /// Substitutes every reference with `resolve`'s expression, rebuilding
    /// through the constructor algebra so a substituted
    /// [`nothing`](Self::nothing) collapses its surroundings.
    pub fn resolve_references(self, resolve: &mut impl FnMut(&ExpressionReference) -> PathExpression) -> Self {
        self.map_atoms(&mut |atom| match atom {
            Atom::Pattern(pattern) => Self::make_atom_pattern(pattern),
            Atom::Reference(reference) => resolve(&reference),
        })
    }

    /// Composes this expression over the next-weaker one: every `%_` becomes
    /// `weaker`. The empty expression stays empty — an absent opinion has no
    /// slot for a weaker one.
    pub fn compose_over(self, weaker: &PathExpression) -> Self {
        if self.is_empty() {
            return self;
        }
        self.resolve_references(&mut |reference| {
            if reference.is_weaker() {
                weaker.clone()
            } else {
                Self::make_atom_reference(reference.clone())
            }
        })
    }

    /// Whether any reference satisfies `wanted`.
    fn any_reference(&self, wanted: impl Fn(&ExpressionReference) -> bool) -> bool {
        self.any_atom(|_| false, wanted)
    }

    /// Whether any atom satisfies its visitor.
    fn any_atom(
        &self,
        pattern: impl Fn(&PathPattern) -> bool,
        reference: impl Fn(&ExpressionReference) -> bool,
    ) -> bool {
        self.parts()
            .is_some_and(|(_, patterns, references)| patterns.iter().any(pattern) || references.iter().any(reference))
    }

    /// Rebuilds the expression with each atom mapped to a replacement one.
    /// Rebuilding runs through the constructor algebra, so a substituted
    /// constant collapses its surroundings.
    fn map_atoms(self, f: &mut impl FnMut(Atom) -> PathExpression) -> Self {
        let Postfix {
            nodes,
            patterns,
            references,
        } = match self.0 {
            Repr::Atom(atom) => return f(atom),
            Repr::Expr(postfix) => postfix,
            Repr::Nothing | Repr::Invalid { .. } => return self,
        };
        let mut patterns = patterns.into_iter();
        let mut references = references.into_iter();
        // The rebuilt operands not yet taken by an operator.
        let mut operands = Vec::new();
        for node in nodes {
            let rebuilt = match node {
                ExprNode::Pattern => f(Atom::Pattern(patterns.next().expect("a pattern per pattern node"))),
                ExprNode::Reference => f(Atom::Reference(
                    references.next().expect("a reference per reference node"),
                )),
                ExprNode::Complement => Self::make_complement(operands.pop().expect("an operand")),
                ExprNode::Op(op) => {
                    let right = operands.pop().expect("a right operand");
                    Self::make_op(op, operands.pop().expect("a left operand"), right)
                }
            };
            operands.push(rebuilt);
        }
        operands.pop().expect("one expression")
    }
}

impl Postfix {
    /// The list of a non-empty expression.
    fn of(repr: Repr) -> Self {
        match repr {
            Repr::Expr(postfix) => postfix,
            Repr::Atom(Atom::Pattern(pattern)) => Self {
                nodes: vec![ExprNode::Pattern],
                patterns: vec![pattern],
                references: Vec::new(),
            },
            Repr::Atom(Atom::Reference(reference)) => Self {
                nodes: vec![ExprNode::Reference],
                patterns: Vec::new(),
                references: vec![reference],
            },
            Repr::Nothing | Repr::Invalid { .. } => unreachable!("empty operands are absorbed"),
        }
    }

    /// Appends a non-empty expression's nodes and atoms.
    fn push(&mut self, repr: Repr) {
        match repr {
            Repr::Atom(Atom::Pattern(pattern)) => {
                self.nodes.push(ExprNode::Pattern);
                self.patterns.push(pattern);
            }
            Repr::Atom(Atom::Reference(reference)) => {
                self.nodes.push(ExprNode::Reference);
                self.references.push(reference);
            }
            Repr::Expr(postfix) => {
                self.nodes.extend(postfix.nodes);
                self.patterns.extend(postfix.patterns);
                self.references.extend(postfix.references);
            }
            Repr::Nothing | Repr::Invalid { .. } => unreachable!("empty operands are absorbed"),
        }
    }

    /// The expression of the list, holding a lone atom inline.
    fn into_expression(mut self) -> PathExpression {
        let repr = match self.nodes.as_slice() {
            [ExprNode::Pattern] => Repr::Atom(Atom::Pattern(self.patterns.pop().expect("a pattern"))),
            [ExprNode::Reference] => Repr::Atom(Atom::Reference(self.references.pop().expect("a reference"))),
            _ => Repr::Expr(self),
        };
        PathExpression(repr)
    }
}

impl ExprNode {
    /// The number of operands the node takes.
    fn arity(self) -> usize {
        match self {
            ExprNode::Pattern | ExprNode::Reference => 0,
            ExprNode::Complement => 1,
            ExprNode::Op(_) => 2,
        }
    }

    /// How loosely the node binds, tightest first.
    fn rank(self) -> u8 {
        match self {
            ExprNode::Pattern | ExprNode::Reference => 0,
            ExprNode::Complement => 1,
            ExprNode::Op(SetOp::ImpliedUnion) => 2,
            ExprNode::Op(SetOp::Union) => 3,
            ExprNode::Op(SetOp::Intersection) => 4,
            ExprNode::Op(SetOp::Difference) => 5,
        }
    }
}

impl fmt::Display for PathExpression {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Printing the authored text keeps a rejected opinion intact across a
        // load/save round trip.
        if let Repr::Invalid { text, .. } = &self.0 {
            return f.write_str(text);
        }
        let Some((nodes, patterns, references)) = self.parts() else {
            return Ok(());
        };
        let mut patterns = patterns.iter();
        let mut references = references.iter();
        write_infix(f, nodes, ExprNode::arity, ExprNode::rank, |f, node, operand| {
            match (node, operand) {
                (ExprNode::Pattern, _) => write!(f, "{}", patterns.next().expect("a pattern per pattern node"))?,
                (ExprNode::Reference, _) => {
                    let reference = references.next().expect("a reference per reference node");
                    // Only the true weaker reference drops the colon; a named
                    // collection that happens to be called `_` keeps it, so
                    // the text re-parses as the same reference.
                    if reference.is_weaker() {
                        write!(f, "%{}_", reference.path)?;
                    } else {
                        write!(f, "%{}:{}", reference.path, reference.name)?;
                    }
                }
                (ExprNode::Complement, 0) => f.write_str("~")?,
                (ExprNode::Op(op), 1) => f.write_str(match op {
                    SetOp::ImpliedUnion => " ",
                    SetOp::Union => " + ",
                    SetOp::Intersection => " & ",
                    SetOp::Difference => " - ",
                })?,
                _ => {}
            }
            Ok(())
        })
    }
}

impl FromStr for PathExpression {
    type Err = Infallible;

    /// Parsing never fails the caller; a malformed string yields an empty
    /// expression carrying [`parse_error`](PathExpression::parse_error).
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(PathExpression::parse(s))
    }
}

impl Value {
    /// This value read as a path expression, or `None` for a kind that is not
    /// one. Borrowed where the value already is one, parsed where it spells
    /// one.
    ///
    /// A `string` or `token` parses leniently into the expression it spells,
    /// which is what lets a collection be read from a layer no schema declared
    /// the property in — and what value resolution composes such an opinion
    /// as. The single source of truth for that reading, so a read and a
    /// composition cannot disagree about which opinions are expressions.
    pub fn as_path_expression(&self) -> Option<Cow<'_, PathExpression>> {
        match self {
            Value::PathExpression(expr) => Some(Cow::Borrowed(expr)),
            Value::String(text) => Some(Cow::Owned(PathExpression::parse(text))),
            Value::Token(text) => Some(Cow::Owned(PathExpression::parse(text.as_str()))),
            _ => None,
        }
    }

    /// [`as_path_expression`](Self::as_path_expression) taking ownership, which
    /// the expression a value already holds is handed over for.
    pub fn into_path_expression(self) -> Option<PathExpression> {
        match self {
            Value::PathExpression(expr) => Some(expr),
            other => other.as_path_expression().map(Cow::into_owned),
        }
    }

    /// This value with every path expression it holds, a `PathExpression` or
    /// `PathExpressionVec`, rewritten through `f` at the reach of
    /// [`try_transform`](Self::try_transform), or `None` where it holds none.
    /// List ops, references, payloads and relocates are left alone: authoring
    /// never transforms them, only [`remap_paths`](Self::remap_paths) does,
    /// for copies.
    pub fn map_path_expressions(&self, mut f: impl FnMut(PathExpression) -> PathExpression) -> Option<Value> {
        self.try_transform(&mut |value| match value {
            Value::PathExpression(expr) => Some(Value::PathExpression(f(expr.clone()))),
            Value::PathExpressionVec(exprs) => {
                Some(Value::PathExpressionVec(exprs.iter().cloned().map(&mut f).collect()))
            }
            _ => None,
        })
    }
}

/// Visits a postfix node list depth first, operands left to right, on a stack
/// of its own (C++ `SdfPathExpression::WalkWithOpStack`). `visit` is called
/// once for an atom and, for an operator, before each operand and after the
/// last. It gets the node, the index of the operand it comes before (the
/// node's arity after the last), and the enclosing operator with the index
/// of the operand the node is.
fn walk<N: Copy, E>(
    nodes: &[N],
    arity: impl Fn(N) -> usize,
    mut visit: impl FnMut(N, usize, Option<(N, usize)>) -> Result<(), E>,
) -> Result<(), E> {
    // A lone atom, the common expression, is visited without the stacks.
    if let [atom] = nodes {
        return visit(*atom, 0, None);
    }
    // The index of the first node of the subtree each node ends.
    let mut starts: Vec<usize> = Vec::with_capacity(nodes.len());
    for (index, &node) in nodes.iter().enumerate() {
        starts.push(match arity(node) {
            0 => index,
            1 => starts[index - 1],
            _ => starts[starts[index - 1] - 1],
        });
    }
    // Each node being visited, with the operand it visits next.
    let mut stack = Vec::with_capacity(nodes.len());
    if !nodes.is_empty() {
        stack.push((nodes.len() - 1, 0));
    }
    while let Some(&(index, operand)) = stack.last() {
        let parent = stack
            .len()
            .checked_sub(2)
            .map(|parent| (nodes[stack[parent].0], stack[parent].1 - 1));
        let node = nodes[index];
        visit(node, operand, parent)?;
        let arity = arity(node);
        if operand == arity {
            stack.pop();
            continue;
        }
        stack.last_mut().expect("the node visited").1 += 1;
        // The last operand ends right before its operator, and each operand
        // before it right before the start of the next.
        let operand_end = if operand + 1 == arity {
            index - 1
        } else {
            starts[index - 1] - 1
        };
        stack.push((operand_end, 0));
    }
    Ok(())
}

/// Writes a postfix node list in infix form through [`walk`], calling
/// `write` where [`walk`] visits a node. A node that binds looser than its
/// parent is parenthesized, as is the right operand of an equal-rank
/// operator (left associativity).
fn write_infix<N: Copy>(
    f: &mut fmt::Formatter<'_>,
    nodes: &[N],
    arity: impl Fn(N) -> usize,
    rank: impl Fn(N) -> u8,
    mut write: impl FnMut(&mut fmt::Formatter<'_>, N, usize) -> fmt::Result,
) -> fmt::Result {
    walk(nodes, &arity, |node, operand, parent| {
        let parenthesize = parent
            .is_some_and(|(parent, index)| rank(node) > rank(parent) || (rank(node) == rank(parent) && index == 1));
        if parenthesize && operand == 0 {
            f.write_str("(")?;
        }
        write(f, node, operand)?;
        if parenthesize && operand == arity(node) {
            f.write_str(")")?;
        }
        Ok(())
    })
}

/// Anchors one pattern prefix: the reflexive `.` becomes the anchor itself,
/// other relative prefixes resolve against it, absolute ones pass through.
fn anchor_path(anchor: &Path, prefix: &Path) -> Path {
    if prefix.is_abs() {
        return prefix.clone();
    }
    if prefix.as_str() == "." {
        return anchor.clone();
    }
    anchor.make_absolute(prefix)
}
