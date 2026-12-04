//! The query engine form (design D1 of `add-query-engine`), mirroring
//! `lean/Metastrudel/Eval.lean` name for name.
//!
//! A [`Query`] is one clause of a decoded program read as answer variables
//! and a conjunction of goals. [`Query::of_decoded`] converts a decoded
//! [`Clause`] and refuses what the engine does not run;
//! [`Query::annotate`] fills the local variables of every negation;
//! [`Query::instantiate`] substitutes arguments; [`Query::flatten`] pushes each
//! `M |- G` onto the Matches inside it.

// @tg: implements:: [[openspec:query#Accepted query form]]
// @tg: implements:: [[openspec:query#Unsupported goals are refused]]

use super::{Clause, MatchPat, Shape as DecodedShape, Slot as DecodedSlot, Term as DecodedTerm};
use crate::store::StoreError;
use crate::types::{Id, Scope, Shape, Term};

/// A variable: its number in the clause.
pub type Var = u32;

/// A slot of a Match, a comparison or a Call: a variable, a Term, or `_`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Slot {
    Var(Var),
    Term(Term),
    Any,
}

impl Slot {
    /// The variable of the slot, if it is one.
    pub fn var(&self) -> Option<Var> {
        match self {
            Slot::Var(v) => Some(*v),
            _ => None,
        }
    }
}

/// The scope of a Match: none of its own (the enclosing one), or a slot
/// holding a variable or an id, set by [`Query::flatten`].
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ScopeRef {
    All,
    Slot(Slot),
}

/// A Match: five slots, an optional shape, the closure flag of the type slot
/// (`q:isa`) and its scope.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Match {
    pub shape: Option<Shape>,
    pub id: Slot,
    pub home: Slot,
    pub ty: Slot,
    pub subject: Slot,
    pub object: Slot,
    pub with_subtypes: bool,
    pub scope: ScopeRef,
}

impl Default for Match {
    fn default() -> Self {
        Match {
            shape: None,
            id: Slot::Any,
            home: Slot::Any,
            ty: Slot::Any,
            subject: Slot::Any,
            object: Slot::Any,
            with_subtypes: false,
            scope: ScopeRef::All,
        }
    }
}

impl Match {
    /// The five slots, in the order id, home, type, subject, object.
    pub fn slots(&self) -> [&Slot; 5] {
        [&self.id, &self.home, &self.ty, &self.subject, &self.object]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
#[allow(clippy::large_enum_variant)] // a query holds a few goals; boxing buys nothing
pub enum Goal {
    Match(Match),
    Cmp(CmpOp, Slot, Slot),
    /// `locals`: the variables that occur only in `body`, filled by [`Query::annotate`].
    Not {
        locals: Vec<Var>,
        body: Vec<Goal>,
    },
    Scoped(Slot, Vec<Goal>),
    /// Refused at planning (`call-needs-reasoner`) when no Reasoner is
    /// supplied; with one, a Call step of `metastrudel-query` (add-reasoning).
    Call(Id, Vec<Slot>),
}

/// A query: the answer variables and a body read as a conjunction.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Query {
    pub answer: Vec<Var>,
    pub body: Vec<Goal>,
}

/// An Answer: one Term per answer variable, sorted by variable.
pub type Answer = Vec<(Var, Term)>;

/// The errors of the engine before a run.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum EngineError {
    /// A construct the engine does not run, named.
    UnsupportedGoal(String),
    /// The first variable, in goal order, that makes the query unsafe.
    UnsafeVariable(Var),
    /// An argument for a variable that is not an answer variable.
    UnknownArgument(Var),
    /// A Call, refused until a Reasoner is supplied.
    CallNeedsReasoner(Id),
    /// A query-level `not` reaches a Call of `of` whose type, named, has an
    /// External refinement in the run's view (add-reasoning, `query` delta).
    ExternalUnderNegation(Id),
    /// A Call's solve ended with a reasoning error (add-reasoning, `query` delta).
    Reason(crate::reason::ReasonError),
}

impl std::fmt::Display for EngineError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EngineError::UnsupportedGoal(w) => write!(f, "unsupported-goal: {w}"),
            EngineError::UnsafeVariable(v) => write!(f, "unsafe-variable: X{v}"),
            EngineError::UnknownArgument(v) => write!(f, "unknown-argument: X{v}"),
            EngineError::CallNeedsReasoner(p) => write!(f, "call-needs-reasoner: {p:?}"),
            EngineError::ExternalUnderNegation(t) => write!(f, "external-under-negation: {t:?}"),
            EngineError::Reason(e) => write!(f, "{e}"),
        }
    }
}
impl std::error::Error for EngineError {}

/// How a run or a solve ended (M3's run outcomes, moved here by
/// add-reasoning design D5 so that reasoners name them while depending on the
/// core only; `metastrudel-query` re-exports it).
// @tg: implements:: [[openspec:reasoning#Solve outcomes]]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Outcome {
    Complete,
    Truncated,
    Exhausted,
    Cancelled,
    Failed(StoreError),
}

impl Outcome {
    /// The rank in the precedence of
    /// [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]: failed,
    /// cancelled, exhausted, truncated, complete (lower wins).
    pub fn precedence(&self) -> u8 {
        match self {
            Outcome::Failed(_) => 0,
            Outcome::Cancelled => 1,
            Outcome::Exhausted => 2,
            Outcome::Truncated => 3,
            Outcome::Complete => 4,
        }
    }

    /// The outcome of two that both apply: the first in precedence order
    /// (on a tie, `self`).
    pub fn compose(self, other: Outcome) -> Outcome {
        if other.precedence() < self.precedence() {
            other
        } else {
            self
        }
    }
}

/// Comparisons (`cmp` of `Eval.lean`): `<` and `=<` only between Values of
/// one Primitive, in its order; false across Primitives and on ids.
// @tg: implements:: [[openspec:query#Comparisons]]
pub fn cmp(op: CmpOp, x: &Term, y: &Term) -> bool {
    use std::cmp::Ordering::*;
    match (op, x, y) {
        (CmpOp::Eq, a, b) => a == b,
        (CmpOp::Ne, a, b) => a != b,
        (CmpOp::Lt, Term::Val(a), Term::Val(b)) => a.prim() == b.prim() && a.cmp_spec(b) == Less,
        (CmpOp::Le, Term::Val(a), Term::Val(b)) => a.prim() == b.prim() && a.cmp_spec(b) != Greater,
        _ => false,
    }
}

/// The shipped builtins the conversion reads (`Vocab.lean`).
pub mod builtin {
    use crate::types::Id;
    pub const FAIL: Id = Id(32896);
    pub const CUT: Id = Id(32897);
    pub const OF: Id = Id(32898);
    pub const HERE: Id = Id(32900);
    pub const EQ: Id = Id(32903);
    pub const NE: Id = Id(32904);
    pub const LT: Id = Id(32905);
    pub const LE: Id = Id(32906);
    pub const GT: Id = Id(32907);
    pub const GE: Id = Id(32908);
    /// `is`, `+`, `-`, `*`, `div`, `mod`.
    pub const ARITHMETIC: [Id; 6] = [Id(32909), Id(32910), Id(32911), Id(32912), Id(32913), Id(32914)];
}

fn unsupported<T>(what: &str) -> Result<T, EngineError> {
    Err(EngineError::UnsupportedGoal(what.to_string()))
}

/// A constant outside a scope position: `q.here` is the run's Context, and has
/// no id in a run in All.
fn of_const(scope: Scope, x: Id) -> Result<Slot, EngineError> {
    if x == builtin::HERE {
        match scope {
            Scope::Ctx(m) => Ok(Slot::Term(Term::Ref(m))),
            Scope::All => unsupported("q.here outside a scope in a run in All"),
        }
    } else {
        Ok(Slot::Term(Term::Ref(x)))
    }
}

fn of_slot(scope: Scope, s: &DecodedSlot) -> Result<Slot, EngineError> {
    match s {
        DecodedSlot::Var(i) => Ok(Slot::Var(*i)),
        DecodedSlot::Const(x) => of_const(scope, *x),
        DecodedSlot::Val(v) => Ok(Slot::Term(Term::Val(v.clone()))),
    }
}

fn of_opt_slot(scope: Scope, s: &Option<DecodedSlot>) -> Result<Slot, EngineError> {
    s.as_ref().map_or(Ok(Slot::Any), |s| of_slot(scope, s))
}

fn of_term(scope: Scope, t: &DecodedTerm) -> Result<Slot, EngineError> {
    match t {
        DecodedTerm::Var(i) => Ok(Slot::Var(*i)),
        DecodedTerm::Const(x) => of_const(scope, *x),
        DecodedTerm::Val(v) => Ok(Slot::Term(Term::Val(v.clone()))),
        DecodedTerm::App(..) => unsupported("a compound term"),
        DecodedTerm::Lam(..) => unsupported("a λ-term"),
    }
}

// @tg: implements:: [[openspec:query#Subtype closure in a Match]] {confidence: partial}
fn of_match(scope: Scope, m: &MatchPat) -> Result<Match, EngineError> {
    if m.with_subtypes && m.ty.is_none() {
        return unsupported("a closure Match with _ in its type slot");
    }
    Ok(Match {
        shape: m.shape.map(|s| match s {
            DecodedShape::Atom => Shape::Atom,
            DecodedShape::Link => Shape::Link,
        }),
        id: of_opt_slot(scope, &m.id)?,
        home: of_opt_slot(scope, &m.home)?,
        ty: of_opt_slot(scope, &m.ty)?,
        subject: of_opt_slot(scope, &m.subject)?,
        object: of_opt_slot(scope, &m.object)?,
        with_subtypes: m.with_subtypes,
        scope: ScopeRef::All,
    })
}

/// A Call: a comparison builtin becomes a comparison (`>` and `>=` with their
/// sides swapped); `!`, `fail`, `is` and arithmetic are refused; every other
/// predicate, `of` included, stays a Call.
fn of_call(scope: Scope, p: Id, args: &[DecodedTerm]) -> Result<Goal, EngineError> {
    let args = args.iter().map(|t| of_term(scope, t)).collect::<Result<Vec<_>, _>>()?;
    let two = |op: CmpOp, swap: bool| -> Result<Goal, EngineError> {
        match <[Slot; 2]>::try_from(args.clone()) {
            Ok([a, b]) if swap => Ok(Goal::Cmp(op, b, a)),
            Ok([a, b]) => Ok(Goal::Cmp(op, a, b)),
            Err(_) => unsupported("a comparison without two arguments"),
        }
    };
    match p {
        builtin::EQ => two(CmpOp::Eq, false),
        builtin::NE => two(CmpOp::Ne, false),
        builtin::LT => two(CmpOp::Lt, false),
        builtin::LE => two(CmpOp::Le, false),
        builtin::GT => two(CmpOp::Lt, true),
        builtin::GE => two(CmpOp::Le, true),
        builtin::CUT => unsupported("cut"),
        builtin::FAIL => unsupported("fail"),
        p if builtin::ARITHMETIC.contains(&p) => unsupported("an arithmetic builtin"),
        p => Ok(Goal::Call(p, args)),
    }
}

fn of_goals(scope: Scope, gs: &[super::Goal], out: &mut Vec<Goal>) -> Result<(), EngineError> {
    use super::Goal as D;
    for g in gs {
        match g {
            D::Match(m) => out.push(Goal::Match(of_match(scope, m)?)),
            D::Call(p, args) => out.push(of_call(scope, *p, args)?),
            D::Or(..) => return unsupported("a disjunction"),
            D::Not(b) => {
                let mut body = Vec::new();
                of_goals(scope, b, &mut body)?;
                out.push(Goal::Not { locals: Vec::new(), body });
            }
            D::Pi(..) => return unsupported("pi"),
            D::Sigma(..) => return unsupported("sigma"),
            D::Hyp(..) => return unsupported("=>"),
            D::Within(sc, b) => {
                let mut body = Vec::new();
                of_goals(scope, b, &mut body)?;
                match (sc, scope) {
                    (DecodedSlot::Const(x), Scope::All) if *x == builtin::HERE => out.extend(body),
                    _ => out.push(Goal::Scoped(of_slot(scope, sc)?, body)),
                }
            }
        }
    }
    Ok(())
}

/// Every variable occurrence, in order, with repeats.
fn slot_vars(s: &Slot, out: &mut Vec<Var>) {
    if let Slot::Var(v) = s {
        out.push(*v);
    }
}

fn goal_vars(g: &Goal, out: &mut Vec<Var>) {
    match g {
        Goal::Match(m) => {
            for s in m.slots() {
                slot_vars(s, out);
            }
            if let ScopeRef::Slot(s) = &m.scope {
                slot_vars(s, out);
            }
        }
        Goal::Cmp(_, a, b) => {
            slot_vars(a, out);
            slot_vars(b, out);
        }
        Goal::Not { body, .. } => goals_vars(body, out),
        Goal::Scoped(s, body) => {
            slot_vars(s, out);
            goals_vars(body, out);
        }
        Goal::Call(_, args) => args.iter().for_each(|s| slot_vars(s, out)),
    }
}

/// Every variable occurrence of a conjunction, in order, with repeats.
pub fn goals_vars(gs: &[Goal], out: &mut Vec<Var>) {
    gs.iter().for_each(|g| goal_vars(g, out));
}

/// Sorted and duplicate-free.
fn sort_vars(mut l: Vec<Var>) -> Vec<Var> {
    l.sort_unstable();
    l.dedup();
    l
}

fn annotate_goal(outside: &[Var], g: Goal) -> Goal {
    match g {
        Goal::Not { body, .. } => {
            let mut vs = Vec::new();
            goals_vars(&body, &mut vs);
            let locals = sort_vars(vs.into_iter().filter(|v| !outside.contains(v)).collect());
            Goal::Not { locals, body: annotate_goals(outside, body) }
        }
        Goal::Scoped(s, body) => {
            let mut o = outside.to_vec();
            slot_vars(&s, &mut o);
            Goal::Scoped(s, annotate_goals(&o, body))
        }
        g => g,
    }
}

fn annotate_goals(outside: &[Var], gs: Vec<Goal>) -> Vec<Goal> {
    let mut before: Vec<Var> = Vec::new();
    let n = gs.len();
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let mut o = outside.to_vec();
        o.extend_from_slice(&before);
        goals_vars(&gs[i + 1..], &mut o);
        goal_vars(&gs[i], &mut before);
        out.push(annotate_goal(&o, gs[i].clone()));
    }
    out
}

fn inst_slot(rho: &Answer, s: &Slot) -> Slot {
    match s {
        Slot::Var(v) => match rho.iter().find(|(w, _)| w == v) {
            Some((_, t)) => Slot::Term(t.clone()),
            None => s.clone(),
        },
        s => s.clone(),
    }
}

fn inst_goal(rho: &Answer, g: &Goal) -> Goal {
    match g {
        Goal::Match(m) => Goal::Match(Match {
            id: inst_slot(rho, &m.id),
            home: inst_slot(rho, &m.home),
            ty: inst_slot(rho, &m.ty),
            subject: inst_slot(rho, &m.subject),
            object: inst_slot(rho, &m.object),
            scope: match &m.scope {
                ScopeRef::All => ScopeRef::All,
                ScopeRef::Slot(s) => ScopeRef::Slot(inst_slot(rho, s)),
            },
            ..m.clone()
        }),
        Goal::Cmp(op, a, b) => Goal::Cmp(*op, inst_slot(rho, a), inst_slot(rho, b)),
        Goal::Not { locals, body } => Goal::Not {
            locals: locals.clone(),
            body: body.iter().map(|g| inst_goal(rho, g)).collect(),
        },
        Goal::Scoped(s, body) => Goal::Scoped(inst_slot(rho, s), body.iter().map(|g| inst_goal(rho, g)).collect()),
        Goal::Call(p, args) => Goal::Call(*p, args.iter().map(|s| inst_slot(rho, s)).collect()),
    }
}

fn flatten_goal(r: &ScopeRef, g: &Goal, out: &mut Vec<Goal>) {
    match g {
        Goal::Match(m) => out.push(Goal::Match(Match { scope: r.clone(), ..m.clone() })),
        Goal::Not { locals, body } => {
            let mut b = Vec::new();
            body.iter().for_each(|g| flatten_goal(r, g, &mut b));
            out.push(Goal::Not { locals: locals.clone(), body: b });
        }
        Goal::Scoped(s, body) => {
            let r = ScopeRef::Slot(s.clone());
            body.iter().for_each(|g| flatten_goal(&r, g, out));
        }
        g => out.push(g.clone()),
    }
}

impl Query {
    /// Convert one decoded clause, run in `scope`, into an annotated query: the
    /// head's distinct variables are the answer variables (`Eval.ofDecoded`).
    pub fn of_decoded(scope: Scope, c: &Clause) -> Result<Query, EngineError> {
        let mut answer: Vec<Var> = Vec::new();
        for a in &c.args {
            match a {
                DecodedTerm::Var(v) if !answer.contains(v) => answer.push(*v),
                DecodedTerm::Var(_) => {}
                _ => return unsupported("a head argument that is not a variable"),
            }
        }
        let mut body = Vec::new();
        of_goals(scope, &c.body, &mut body)?;
        Ok(Query { answer, body }.annotate())
    }

    /// Fill the `locals` of every negation: the variables of its body that
    /// occur nowhere else in the query, answer variables included.
    pub fn annotate(self) -> Query {
        let body = annotate_goals(&self.answer, self.body);
        Query { answer: self.answer, body }
    }

    /// Substitute the arguments `rho`; an argument for a variable that is not
    /// an answer variable is refused. The result's answer variables are those
    /// `rho` leaves open.
    // @tg: implements:: [[openspec:query#Query arguments]] {confidence: partial}
    // @tg: implements:: [[openspec:query#Unknown arguments are refused]] {confidence: partial}
    pub fn instantiate(&self, rho: &Answer) -> Result<Query, EngineError> {
        if let Some((v, _)) = rho.iter().find(|(v, _)| !self.answer.contains(v)) {
            return Err(EngineError::UnknownArgument(*v));
        }
        Ok(Query {
            answer: self.answer.iter().copied().filter(|v| !rho.iter().any(|(w, _)| w == v)).collect(),
            body: self.body.iter().map(|g| inst_goal(rho, g)).collect(),
        })
    }

    /// Remove every `M |- G`, setting the scope of each Match inside to the
    /// innermost scope (design D2).
    pub fn flatten(&self) -> Query {
        let mut body = Vec::new();
        self.body.iter().for_each(|g| flatten_goal(&ScopeRef::All, g, &mut body));
        Query { answer: self.answer.clone(), body }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::{Clause as C, Goal as D, Term as T};
    use crate::types::Value;

    const P: Id = Id(70003);

    fn v(i: u32) -> T {
        T::Var(i)
    }

    // @tg: verifies:: [[openspec:query#Unsupported goals are refused#Hypothetical goal is refused]] {level: unit}
    #[test]
    fn hypothetical_goal_is_refused() {
        let c = C { pred: P, args: vec![v(0)], body: vec![D::Hyp(vec![], vec![D::Call(P, vec![v(0)])])] };
        assert_eq!(Query::of_decoded(Scope::All, &c), Err(EngineError::UnsupportedGoal("=>".into())));
    }

    // @tg: verifies:: [[openspec:query#Accepted query form#Default scope is All]] {level: unit}
    #[test]
    fn default_scope_is_all() {
        // `q.here |- G` in a run that gives no scope (All) is G itself.
        let c = C {
            pred: P,
            args: vec![v(0)],
            body: vec![D::Within(DecodedSlot::Const(builtin::HERE), vec![D::Call(P, vec![v(0)])])],
        };
        assert_eq!(
            Query::of_decoded(Scope::All, &c),
            Ok(Query { answer: vec![0], body: vec![Goal::Call(P, vec![Slot::Var(0)])] })
        );
        // In a Context, it is that Context.
        assert_eq!(
            Query::of_decoded(Scope::Ctx(Id(70004)), &c),
            Ok(Query {
                answer: vec![0],
                body: vec![Goal::Scoped(Slot::Term(Term::Ref(Id(70004))), vec![Goal::Call(P, vec![Slot::Var(0)])])]
            })
        );
    }

    // @tg: verifies:: [[openspec:query#Accepted query form#Comparison builtin becomes a comparison]] {level: unit}
    #[test]
    fn comparison_builtin_becomes_a_comparison() {
        let c = C { pred: P, args: vec![v(0)], body: vec![D::Call(builtin::NE, vec![v(0), T::Val(Value::str(""))])] };
        assert_eq!(
            Query::of_decoded(Scope::All, &c),
            Ok(Query {
                answer: vec![0],
                body: vec![Goal::Cmp(CmpOp::Ne, Slot::Var(0), Slot::Term(Term::Val(Value::str(""))))]
            })
        );
        // `>` is read with its sides swapped.
        let c = C { pred: P, args: vec![v(0)], body: vec![D::Call(builtin::GT, vec![v(0), T::Val(Value::Int(3))])] };
        assert_eq!(
            Query::of_decoded(Scope::All, &c).unwrap().body,
            vec![Goal::Cmp(CmpOp::Lt, Slot::Term(Term::Val(Value::Int(3))), Slot::Var(0))]
        );
    }

    #[test]
    fn negations_are_annotated() {
        // name X N, not (name X M, M != N): M is local.
        let name = |s: u32, o: u32| {
            Goal::Match(Match { ty: Slot::Term(Term::Ref(P)), subject: Slot::Var(s), object: Slot::Var(o), ..Match::default() })
        };
        let q = Query {
            answer: vec![0],
            body: vec![name(0, 1), Goal::Not { locals: vec![], body: vec![name(0, 2), Goal::Cmp(CmpOp::Ne, Slot::Var(2), Slot::Var(1))] }],
        }
        .annotate();
        assert!(matches!(&q.body[1], Goal::Not { locals, .. } if locals == &vec![2]));
    }

    #[test]
    fn instantiate_and_flatten() {
        let m = Match { id: Slot::Var(0), ..Match::default() };
        let q = Query { answer: vec![0, 1], body: vec![Goal::Scoped(Slot::Var(1), vec![Goal::Match(m.clone())])] };
        assert_eq!(q.instantiate(&vec![(2, Term::Ref(P))]), Err(EngineError::UnknownArgument(2)));
        let qi = q.instantiate(&vec![(1, Term::Ref(P))]).unwrap();
        assert_eq!(qi.answer, vec![0]);
        assert_eq!(
            qi.flatten().body,
            vec![Goal::Match(Match { scope: ScopeRef::Slot(Slot::Term(Term::Ref(P))), ..m })]
        );
    }
}
