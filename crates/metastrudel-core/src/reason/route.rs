//! Routing per SCC, the router's notes and the External-under-negation check:
//! `rbEdges`, `rbSCCs`, `route`, `notes`, `negOfTypes` and `extUnderNeg` of
//! `lean/Metastrudel/Datalog/Route.lean` (design D4), with Lean's orders.
//!
//! The route reads the rule base alone: never data, budgets or past runs.

use super::fragment::{in_fragment, lower, reason, unsafe_variables, FragmentReason};
use super::rulebase::{RClause, RuleBase};
use super::stratify::{first_neg_cycle, sccs, sort_ids, strata_of, Edge, Reach};
use crate::query::engine::builtin;
use crate::query::{Goal, Term};
use crate::types::Id;

/* ---------- the dependency graph of a rule base ---------- */

/// Builtins that are not predicates of the graph (`of` is: a leaf).
pub fn non_pred_builtin(p: Id) -> bool {
    [
        builtin::CUT,
        builtin::FAIL,
        builtin::EQ,
        builtin::NE,
        builtin::LT,
        builtin::LE,
        builtin::GT,
        builtin::GE,
    ]
    .contains(&p)
        || builtin::ARITHMETIC.contains(&p)
}

fn goal_deps(neg: bool, g: &Goal, out: &mut Vec<(Id, bool)>) {
    match g {
        Goal::Match(_) => {}
        Goal::Call(p, _) => {
            if !non_pred_builtin(*p) {
                out.push((*p, neg))
            }
        }
        Goal::Or(l, r) => {
            goals_deps(neg, l, out);
            goals_deps(neg, r, out);
        }
        Goal::Not(b) => goals_deps(true, b, out),
        Goal::Pi(_, b) | Goal::Sigma(_, b) | Goal::Within(_, b) => goals_deps(neg, b, out),
        Goal::Hyp(a, b) => {
            a.iter().for_each(|c| goals_deps(neg, &c.body, out));
            goals_deps(neg, b, out);
        }
    }
}

fn goals_deps(neg: bool, gs: &[Goal], out: &mut Vec<(Id, bool)>) {
    gs.iter().for_each(|g| goal_deps(neg, g, out));
}

/// The dependency edges `(p, q, negative)` of the rule base's clauses, through
/// every goal form.
pub fn rb_edges(rb: &RuleBase) -> Vec<Edge> {
    rb.clauses
        .iter()
        .flat_map(|rc| {
            let mut d = Vec::new();
            goals_deps(false, &rc.clause.body, &mut d);
            d.into_iter().map(move |(q, n)| (rc.clause.pred, q, n))
        })
        .collect()
}

/// The predicates of the rule base, in id order.
pub fn rb_nodes(rb: &RuleBase) -> Vec<Id> {
    let mut l: Vec<Id> = rb.clauses.iter().map(|rc| rc.clause.pred).collect();
    l.extend(rb_edges(rb).iter().map(|e| e.1));
    sort_ids(l)
}

/// The SCCs of the rule base in dependency order (an SCC after every SCC it depends on).
pub fn rb_sccs(rb: &RuleBase) -> Vec<Vec<Id>> {
    let e = rb_edges(rb);
    let n = rb_nodes(rb);
    let r = Reach::new(&e, &n);
    strata_of(&sccs(&n, &r), &e).into_iter().flatten().collect()
}

/* ---------- routing ---------- */

/// The two engines; there is no third.
// @tg: implements:: [[openspec:reasoning#Exactly two engines]]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Route {
    Datalog,
    LeanElpi,
}

impl Route {
    pub fn name(self) -> &'static str {
        match self {
            Route::Datalog => "datalog",
            Route::LeanElpi => "lean-elpi",
        }
    }
}

/// An SCC on its own may run on Datalog: every clause of it is in the
/// fragment and no negated edge stays inside it.
fn scc_local_ok(rb: &RuleBase, e: &[Edge], comp: &[Id]) -> bool {
    rb.clauses
        .iter()
        .filter(|rc| comp.contains(&rc.clause.pred))
        .all(|rc| in_fragment(rc.home, &rc.clause))
        && !e.iter().any(|(a, b, n)| *n && comp.contains(a) && comp.contains(b))
}

/// Each SCC with its route, in dependency order: `datalog` exactly when the
/// SCC and every SCC it depends on are in the fragment and stratified.
// @tg: implements:: [[openspec:reasoning#Static routing per SCC]]
pub fn route(rb: &RuleBase) -> Vec<(Vec<Id>, Route)> {
    let e = rb_edges(rb);
    let mut acc: Vec<(Vec<Id>, Route)> = Vec::new();
    for comp in rb_sccs(rb) {
        let ok = scc_local_ok(rb, &e, &comp)
            && e.iter()
                .filter(|(a, b, _)| comp.contains(a) && !comp.contains(b))
                .all(|(_, b, _)| acc.iter().any(|(c, r)| c.contains(b) && *r == Route::Datalog));
        acc.push((comp, if ok { Route::Datalog } else { Route::LeanElpi }));
    }
    acc
}

/* ---------- router notes ---------- */

/// The closed list of router findings: never errors.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Note {
    /// A clause outside the fragment, with the first reason in precedence.
    Fragment { home: Id, pred: Id, reason: FragmentReason },
    /// Variables used by a `not`, a comparison or a scope before they are bound.
    FlounderingRisk { home: Id, pred: Id, vars: Vec<u32> },
    /// A negative cycle, in cycle order.
    NotStratified(Vec<Id>),
    /// A clause of a collected predicate homed outside its predicate's home:
    /// its home, the predicate and its `q:Clause` id.
    ForeignClause { home: Id, pred: Id, clause: Id },
    /// A clause whose head Calls `of`, not collected: its home and `q:Clause` id.
    TypingClauseIgnored { home: Id, clause: Id },
}

impl Note {
    /// The kebab-case name: the fragment reason's for a fragment note.
    pub fn name(&self) -> &'static str {
        match self {
            Note::Fragment { reason, .. } => reason.name(),
            Note::FlounderingRisk { .. } => "floundering-risk",
            Note::NotStratified(_) => "not-stratified",
            Note::ForeignClause { .. } => "foreign-clause",
            Note::TypingClauseIgnored { .. } => "typing-clause-ignored",
        }
    }
}

/// The router's notes on a rule base.
// @tg: implements:: [[openspec:reasoning#Router notes]]
pub fn notes(rb: &RuleBase) -> Vec<Note> {
    let e = rb_edges(rb);
    let n = rb_nodes(rb);
    let r = Reach::new(&e, &n);
    let mut out = Vec::new();
    for rc in &rb.clauses {
        if let Some(why) = reason(rc.home, &rc.clause) {
            let (home, pred) = (rc.home, rc.clause.pred);
            out.push(Note::Fragment { home, pred, reason: why });
            if why == FragmentReason::UnsafeVariable {
                if let Ok(d) = lower(home, &rc.clause) {
                    out.push(Note::FlounderingRisk { home, pred, vars: unsafe_variables(&d) });
                }
            }
        }
    }
    if let Some(c) = first_neg_cycle(&e, &n, &r) {
        out.push(Note::NotStratified(c));
    }
    out.extend(rb.foreign.iter().map(|s| Note::ForeignClause { home: s.home, pred: s.pred, clause: s.clause }));
    out.extend(rb.typing.iter().map(|s| Note::TypingClauseIgnored { home: s.home, clause: s.clause }));
    out
}

/* ---------- External refinements under negation (design D4, D13) ---------- */

/// The type of a Call of `of`: a constant, or `None` (any type) for a variable.
fn of_type(args: &[Term]) -> Option<Option<Id>> {
    match args {
        [_, _, Term::Const(t)] => Some(Some(*t)),
        [_, _, Term::Var(_)] => Some(None),
        _ => None,
    }
}

type Ofs = (Vec<(Option<Id>, bool)>, Vec<(Id, bool)>);

fn goal_ofs(neg: bool, g: &Goal, out: &mut Ofs) {
    match g {
        Goal::Match(_) => {}
        Goal::Call(p, args) => {
            if *p == builtin::OF {
                out.0.extend(of_type(args).map(|t| (t, neg)));
            } else if !non_pred_builtin(*p) {
                out.1.push((*p, neg));
            }
        }
        Goal::Or(l, r) => {
            goals_ofs(neg, l, out);
            goals_ofs(neg, r, out);
        }
        Goal::Not(b) => goals_ofs(true, b, out),
        Goal::Pi(_, b) | Goal::Sigma(_, b) | Goal::Within(_, b) | Goal::Hyp(_, b) => goals_ofs(neg, b, out),
    }
}

/// The types of the Calls of `of` in a body, and the other predicates it
/// Calls, each with whether under a `not` (`goalsOfs`).
fn goals_ofs(neg: bool, gs: &[Goal], out: &mut Ofs) {
    gs.iter().for_each(|g| goal_ofs(neg, g, out));
}

fn body_ofs(gs: &[Goal]) -> Ofs {
    let mut o = (Vec::new(), Vec::new());
    goals_ofs(false, gs, &mut o);
    o
}

/// The types of the Calls of `of` that a `not` reaches, directly or through
/// Calls, each with the predicate whose clause (or the goal) holds the `not`.
pub fn neg_of_types(rb: &RuleBase) -> Vec<(Id, Option<Id>)> {
    let e = rb_edges(rb);
    let n = rb_nodes(rb);
    let r = Reach::new(&e, &n);
    let goal = RClause { home: Id(0), clause: rb.goal.clone() };
    std::iter::once(&goal)
        .chain(rb.clauses.iter())
        .flat_map(|rc| {
            let (ofs, calls) = body_ofs(&rc.clause.body);
            let negated: Vec<Id> = calls.iter().filter(|c| c.1).map(|c| c.0).collect();
            let reached = |q: Id| negated.iter().any(|&p| p == q || r.reaches(p, q));
            let direct = ofs.iter().filter(|o| o.1).map(|o| o.0);
            let via_calls: Vec<Option<Id>> = rb
                .clauses
                .iter()
                .filter(|c| reached(c.clause.pred))
                .flat_map(|c| body_ofs(&c.clause.body).0.into_iter().map(|o| o.0))
                .collect();
            let pred = rc.clause.pred;
            direct.chain(via_calls).map(move |t| (pred, t)).collect::<Vec<_>>()
        })
        .collect()
}

/// The first `not` reaching an `of` whose type has an External refinement
/// (`extUnderNegHit`): the predicate holding the `not` and the type. A
/// variable type stands for any type of the view: `ids` are the ids of the
/// view's Elements in view order, and `has_external` decides, from the view's
/// Schema, whether a type has an External refinement on itself or on a type it
/// refines (`hasExternalB`, in `metastrudel-types`).
// @tg: implements:: [[openspec:reasoning#External refinements under negation are refused]]
pub fn ext_under_neg_hit(rb: &RuleBase, ids: &[Id], has_external: &dyn Fn(Id) -> bool) -> Option<(Id, Id)> {
    neg_of_types(rb).into_iter().find_map(|(p, t)| {
        let hit = match t {
            Some(ty) => has_external(ty).then_some(ty),
            None => ids.iter().copied().find(|&x| has_external(x)),
        };
        hit.map(|ty| (p, ty))
    })
}

/// `extUnderNeg`: `solve` refuses the rule base with `external-under-negation`.
pub fn ext_under_neg(rb: &RuleBase, ids: &[Id], has_external: &dyn Fn(Id) -> bool) -> bool {
    ext_under_neg_hit(rb, ids, has_external).is_some()
}

#[cfg(test)]
mod tests {
    use super::super::fragment::tests::*;
    use super::*;
    use crate::query::{Clause, Slot};

    const SAFE: Id = Id(70318);
    const TRUSTED: Id = Id(70319);
    const GOAL_P: Id = Id(70314);
    const SUSPICIOUS: Id = Id(70317);
    const EMAIL_T: Id = Id(70315);
    const STR: Id = Id(24);

    fn rb_of(cs: Vec<Clause>) -> RuleBase {
        RuleBase::from_clauses(cl(GOAL_P, vec![], vec![]), cs.into_iter().map(|clause| RClause { home: LIB, clause }).collect())
    }

    /// `safe X :- pi y\ (trusted y => reach X y).`
    fn safe_c() -> Clause {
        cl(
            SAFE,
            vec![v(0)],
            vec![Goal::Pi(1, vec![Goal::Hyp(vec![cl(TRUSTED, vec![v(1)], vec![])], vec![call(REACH, vec![v(0), v(1)])])])],
        )
    }

    // @tg: verifies:: [[openspec:reasoning#Static routing per SCC#Higher-order caller of a Datalog predicate]] {level: unit}
    #[test]
    fn higher_order_caller_of_a_datalog_predicate() {
        assert_eq!(
            route(&rb_of(vec![reach1(), reach2(), safe_c()])),
            vec![(vec![REACH], Route::Datalog), (vec![SAFE], Route::LeanElpi)]
        );
    }

    // @tg: verifies:: [[openspec:reasoning#Static routing per SCC#Datalog never depends on lean-elpi]] {level: unit}
    #[test]
    fn datalog_never_depends_on_lean_elpi() {
        let rb = rb_of(vec![
            cl(P, vec![v(0)], vec![call(Q, vec![v(0)])]),
            cl(Q, vec![v(0)], vec![Goal::Pi(1, vec![call(R, vec![v(0), v(1)])])]),
        ]);
        assert_eq!(
            route(&rb),
            vec![(vec![R], Route::Datalog), (vec![Q], Route::LeanElpi), (vec![P], Route::LeanElpi)]
        );
    }

    // @tg: verifies:: [[openspec:reasoning#Exactly two engines#Every SCC gets a route]] {level: unit}
    #[test]
    fn every_scc_gets_a_route() {
        // five SCCs: reach, safe, and p → q → r with q higher-order
        let rb = rb_of(vec![
            reach1(),
            reach2(),
            safe_c(),
            cl(P, vec![v(0)], vec![call(Q, vec![v(0)])]),
            cl(Q, vec![v(0)], vec![Goal::Pi(1, vec![call(R, vec![v(0), v(1)])])]),
        ]);
        let routes = route(&rb);
        assert_eq!(routes.len(), 5);
        let mut preds: Vec<Id> = routes.iter().flat_map(|(c, _)| c.clone()).collect();
        preds.sort();
        assert_eq!(preds, rb_nodes(&rb));
        assert_eq!(Route::Datalog.name(), "datalog");
        assert_eq!(Route::LeanElpi.name(), "lean-elpi");
    }

    /// `win X :- move X Y, not (win Y).`
    fn win_c() -> Clause {
        cl(WIN, vec![v(0)], vec![link(MOVE, Slot::Var(0), Slot::Var(1)), Goal::Not(vec![call(WIN, vec![v(1)])])])
    }

    // @tg: verifies:: [[openspec:reasoning#Router notes#A note does not fail the solve]] {level: unit}
    #[test]
    fn a_note_does_not_fail_the_solve() {
        let rb = rb_of(vec![win_c()]);
        assert_eq!(route(&rb), vec![(vec![WIN], Route::LeanElpi)]);
        assert_eq!(notes(&rb), vec![Note::NotStratified(vec![WIN])]);
        assert_eq!(notes(&rb)[0].name(), "not-stratified");
    }

    #[test]
    fn floundering_risk_names_the_variable() {
        assert_eq!(
            notes(&rb_of(vec![neg_before()])),
            vec![
                Note::Fragment { home: LIB, pred: P, reason: FragmentReason::UnsafeVariable },
                Note::FlounderingRisk { home: LIB, pred: P, vars: vec![0] }
            ]
        );
        assert_eq!(notes(&rb_of(vec![neg_before()]))[1].name(), "floundering-risk");
    }

    #[test]
    fn of_is_a_datalog_leaf() {
        let rb = rb_of(vec![cl(
            P,
            vec![v(0)],
            vec![call(R, vec![v(0)]), call(builtin::OF, vec![Term::Const(builtin::HERE), v(0), Term::Const(STR)])],
        )]);
        let routes = route(&rb);
        assert!(routes.contains(&(vec![builtin::OF], Route::Datalog)));
        assert!(routes.contains(&(vec![P], Route::Datalog)));
    }

    /// `suspicious X :- str X, not (email X).`
    fn suspicious_rb() -> RuleBase {
        let mut rb = rb_of(vec![cl(
            SUSPICIOUS,
            vec![v(0)],
            vec![
                call(builtin::OF, vec![Term::Const(builtin::HERE), v(0), Term::Const(STR)]),
                Goal::Not(vec![call(builtin::OF, vec![Term::Const(builtin::HERE), v(0), Term::Const(EMAIL_T)])]),
            ],
        )]);
        rb.goal = cl(GOAL_P, vec![v(0)], vec![call(SUSPICIOUS, vec![v(0)])]);
        rb
    }

    // The core half of "External refinement under negation is refused": the
    // check over a Schema in which only Email has an External refinement (the
    // Schema reading is `metastrudel-types`' `has_external`).
    #[test]
    fn external_refinement_under_negation_is_found() {
        let ext = |t: Id| t == EMAIL_T;
        let ids = [STR, EMAIL_T];
        assert_eq!(ext_under_neg_hit(&suspicious_rb(), &ids, &ext), Some((SUSPICIOUS, EMAIL_T)));
        let empty = RuleBase { clauses: vec![], ..suspicious_rb() };
        assert!(!ext_under_neg(&empty, &ids, &ext));
        // through a Call: `goal X :- str X, not (susp2 X).` with `susp2 X :- email X.`
        let susp2 = Id(70320);
        let mut rb = rb_of(vec![cl(
            susp2,
            vec![v(0)],
            vec![call(builtin::OF, vec![Term::Const(builtin::HERE), v(0), Term::Const(EMAIL_T)])],
        )]);
        rb.goal = cl(GOAL_P, vec![v(0)], vec![call(R, vec![v(0)]), Goal::Not(vec![call(susp2, vec![v(0)])])]);
        assert_eq!(ext_under_neg_hit(&rb, &ids, &ext), Some((GOAL_P, EMAIL_T)));
        // a variable type stands for any type of the view
        let mut rb = rb_of(vec![]);
        rb.goal = cl(
            GOAL_P,
            vec![v(0)],
            vec![call(R, vec![v(0)]), Goal::Not(vec![call(builtin::OF, vec![Term::Const(builtin::HERE), v(0), v(1)])])],
        );
        assert_eq!(ext_under_neg_hit(&rb, &ids, &ext), Some((GOAL_P, EMAIL_T)));
        assert_eq!(ext_under_neg_hit(&rb, &[STR], &ext), None);
    }

    /// Comparisons, cut, fail and arithmetic are not graph predicates; `of`
    /// and rule-defined predicates are (cargo-mutants: `non_pred_builtin`).
    #[test]
    fn builtins_that_are_not_predicates() {
        for b in [builtin::CUT, builtin::FAIL, builtin::EQ, builtin::NE, builtin::LT, builtin::LE, builtin::GT, builtin::GE] {
            assert!(non_pred_builtin(b), "{b:?}");
        }
        for b in builtin::ARITHMETIC {
            assert!(non_pred_builtin(b), "{b:?}");
        }
        assert!(!non_pred_builtin(REACH));
        assert!(!non_pred_builtin(builtin::OF));
    }
}

/// Tests that kill the mutants of the first `metastrudel-core` run (add-reasoning 5.4).
#[cfg(test)]
mod mutant_tests {
    use super::super::fragment::tests::*;
    use super::*;

    // kills `of_type` → Some(None): a constant type is read, a variable is any type, other arities are no `of`
    #[test]
    fn of_type_reads_the_third_argument() {
        assert_eq!(of_type(&[v(0), v(1), Term::Const(PERSON)]), Some(Some(PERSON)));
        assert_eq!(of_type(&[v(0), v(1), v(2)]), Some(None));
        assert_eq!(of_type(&[v(0), v(1)]), None);
    }

    // kills `ext_under_neg` → false
    #[test]
    fn ext_under_neg_holds_for_an_external_type_under_not() {
        let neg_of = |t: Id| {
            cl(P, vec![v(0)], vec![call(Q, vec![v(0)]), Goal::Not(vec![call(builtin::OF, vec![Term::Const(builtin::HERE), v(0), Term::Const(t)])])])
        };
        let rb = RuleBase::from_clauses(
            cl(Id(1), vec![], vec![]),
            vec![RClause { home: LIB, clause: neg_of(PERSON) }],
        );
        assert!(ext_under_neg(&rb, &[], &|t| t == PERSON));
        assert_eq!(ext_under_neg_hit(&rb, &[], &|t| t == PERSON), Some((P, PERSON)));
        assert!(!ext_under_neg(&rb, &[], &|_| false));
        assert!(!ext_under_neg(&rb, &[], &|t| t == ALICE));
    }
}
