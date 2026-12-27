//! The Datalog reasoner of change `add-reasoning` (design D6): a semi-naive,
//! stratified, demand-driven engine behind `metastrudel_core::reason::Reasoner`.
//!
//! This crate depends on `metastrudel-core` only: never on a store crate, a
//! query crate or the lean-elpi reasoner (`scripts/check-reasoner-deps.sh`
//! checks it in CI). It lowers rule bases with
//! `metastrudel_core::reason::fragment::lower`, compares Values with
//! `metastrudel_core::query::engine::cmp` and computes `of` through the
//! injected `metastrudel_core::reason::Typer`.
//!
//! The reasoner runs rule bases whose every SCC routes to `datalog`; it does
//! not run lean-elpi. A rule base with an SCC routed to `lean-elpi` is the
//! router's to split (`RoutedReasoner`, design D5), and `solve` refuses it
//! with an `engine` error naming the SCC.

pub mod engine;

pub use metastrudel_core::reason;

use engine::{Meter, Session, Stats, Stop};
use metastrudel_core::query::engine::builtin;
use metastrudel_core::query::{Clause, Goal as QGoal, Term as QTerm};
use metastrudel_core::reason::fragment::lower;
use metastrudel_core::reason::route::{notes, route};
use metastrudel_core::reason::stratify::stratify;
use metastrudel_core::reason::{
    BudgetMeter, CancelToken, Caps, Goal, Negation, Outcome, ReasonError, Reasoner, Route, RuleBase, Solutions,
    Typer, GOAL_HEAD,
};
use metastrudel_core::query::engine::Slot;
use metastrudel_core::{Id, ReadView, Scope, StoreError, Term};
use std::sync::Arc;

/// `extUnderNegHit` over a view (`metastrudel_types::external_under_negation`
/// has this shape): the predicate holding a `not` that reaches an `of` whose
/// type has an External refinement, and that type. The core cannot read a
/// Schema, so the check is injected like the [`Typer`].
pub type ExtCheck = dyn Fn(&RuleBase, &dyn ReadView) -> Result<Option<(Id, Id)>, StoreError> + Send + Sync;

/// The Datalog reasoner: the [`Typer`] that computes `of`, and the check
/// that refuses External refinements under negation (none: not checked).
///
/// It reads stored facts only through the solve's `ReadView` and keeps
/// derived tuples in the solve's [`Session`]: nothing it derives is
/// asserted, and nothing outlives the solve.
// @tg: implements:: [[openspec:reasoning#Derived facts are not stored]]
#[derive(Clone)]
pub struct DatalogReasoner {
    typer: Arc<dyn Typer>,
    ext_check: Option<Arc<ExtCheck>>,
}

/// The goal clause of a solve: its head holds the Call's arguments (each `_`
/// a fresh variable), as `goalClause` of `Datalog/Solve.lean`, so an answer
/// has one Term per goal argument.
pub fn goal_clause(goal: &Goal) -> Clause {
    let mut next = goal.args.iter().filter_map(Slot::var).max().map_or(0, |v| v + 1);
    let args: Vec<QTerm> = goal
        .args
        .iter()
        .map(|a| match a {
            Slot::Var(v) => QTerm::Var(*v),
            Slot::Term(Term::Ref(x)) => QTerm::Const(*x),
            Slot::Term(Term::Val(v)) => QTerm::Val(v.clone()),
            Slot::Any => {
                next += 1;
                QTerm::Var(next - 1)
            }
        })
        .collect();
    Clause { pred: GOAL_HEAD, args: args.clone(), body: vec![QGoal::Call(goal.pred, args)] }
}

/// The errors `solve` raises before evaluation, in the order of `solveError`
/// of `Datalog/Solve.lean`: `unknown-predicate`, then `arity`.
// @tg: implements:: [[openspec:reasoning#Reasoning errors]] {confidence: partial}
pub fn goal_error(rules: &RuleBase, goal: &Goal) -> Option<ReasonError> {
    let n = goal.args.len();
    if goal.pred == builtin::OF {
        return (n != 3).then_some(ReasonError::Arity { pred: goal.pred, expected: 3, got: n });
    }
    let own: Vec<_> = rules.clauses.iter().filter(|rc| rc.clause.pred == goal.pred).collect();
    if own.is_empty() {
        return Some(ReasonError::UnknownPredicate(goal.pred));
    }
    own.iter()
        .find(|rc| rc.clause.args.len() != n)
        .map(|rc| ReasonError::Arity { pred: goal.pred, expected: rc.clause.args.len(), got: n })
}

impl DatalogReasoner {
    pub fn new(typer: Arc<dyn Typer>) -> DatalogReasoner {
        DatalogReasoner { typer, ext_check: None }
    }

    /// With the External-under-negation check.
    pub fn with_ext_check(mut self, check: Arc<ExtCheck>) -> DatalogReasoner {
        self.ext_check = Some(check);
        self
    }

    /// A solve over a new view starts. [`Reasoner::solve`] calls it itself; who
    /// reads [`DatalogReasoner::relation`]s calls it once before the first.
    pub fn begin_solve(&self) {
        self.typer.begin_solve();
    }

    /// [`Reasoner::solve`], with what the evaluation counted.
    pub fn solve_stats(
        &self,
        rules: &RuleBase,
        goal: &Goal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
    ) -> Result<(Solutions, Stats), ReasonError> {
        self.begin_solve();
        self.solve_limited(rules, goal, scope, view, budget, cancel, budget.budget().max_answers)
    }

    /// The rows of `pred` in `scope` that match `args` (`None` unbound; all
    /// `None` for the whole relation), drawing on `budget`'s steps, versions
    /// and deadline but never on its answer limit: what `metastrudel.call`
    /// hands lean-elpi (design D5), where a truncated relation would read as
    /// a complete one.
    #[allow(clippy::too_many_arguments)]
    pub fn relation(
        &self,
        rules: &RuleBase,
        pred: Id,
        args: &[Option<Term>],
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
    ) -> Result<Solutions, ReasonError> {
        let args = args
            .iter()
            .enumerate()
            .map(|(i, a)| a.clone().map_or(Slot::Var(i as u32), Slot::Term))
            .collect();
        let goal = Goal { pred, args };
        self.solve_limited(rules, &goal, scope, view, budget, cancel, None).map(|(s, _)| s)
    }

    // @tg: implements:: [[openspec:reasoning#Semi-naive Datalog engine]] {confidence: partial}
    // @tg: implements:: [[openspec:reasoning#Demand-driven evaluation]] {confidence: partial}
    // @tg: implements:: [[openspec:reasoning#Budget steps]] {confidence: partial}
    // @tg: implements:: [[openspec:reasoning#Partial answers]] {confidence: partial}
    #[allow(clippy::too_many_arguments)]
    fn solve_limited(
        &self,
        rules: &RuleBase,
        goal: &Goal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
        limit: Option<u64>,
    ) -> Result<(Solutions, Stats), ReasonError> {
        let routes = route(rules);
        let notes = notes(rules);
        let start = budget.steps_used();
        let end = |answers: Vec<Vec<Term>>, outcome: Outcome| Solutions {
            answers,
            outcome,
            steps_used: budget.steps_used() - start,
            notes: notes.clone(),
            routes: routes.clone(),
        };
        if let Some(e) = goal_error(rules, goal) {
            return Err(e);
        }
        if let Some(check) = &self.ext_check {
            match check(rules, view) {
                Ok(Some((pred, ty))) => return Err(ReasonError::ExternalUnderNegation { pred, ty }),
                Ok(None) => {}
                Err(f) => return Ok((end(vec![], Outcome::Failed(f)), Stats::default())),
            }
        }
        if let Some((scc, _)) = routes.iter().find(|(_, r)| *r == Route::LeanElpi) {
            return Err(ReasonError::Engine(format!(
                "the SCC {scc:?} routes to lean-elpi, which the Datalog reasoner does not run"
            )));
        }
        let program = rules.program();
        let strata = stratify(&program)
            .map_err(|c| ReasonError::Engine(format!("not stratified: the negative cycle {c:?}")))?;
        let sccs: Vec<Vec<Id>> = strata.into_iter().flatten().collect();
        let gc = lower(Id(0), &goal_clause(goal))
            .map_err(|r| ReasonError::Engine(format!("the goal is outside the fragment: {}", r.name())))?;
        let mut session = Session::new(&program, &sccs, view, self.typer.as_ref(), Meter::new(budget, cancel));
        let run = (|| -> Result<(Vec<Vec<Term>>, bool), Stop> {
            session.meter.check()?;
            if !session.is_context_scope(scope)? {
                return Ok((vec![], false));
            }
            let answers = session.goal_answers(&gc, scope, limit)?;
            let full = limit.is_some_and(|m| answers.len() as u64 >= m);
            Ok((answers, full))
        })();
        let stats = std::mem::take(&mut session.stats);
        let sol = match run {
            Ok((answers, true)) => end(answers, Outcome::Truncated),
            Ok((answers, false)) => end(answers, Outcome::Complete),
            Err(Stop::Exhausted) => end(vec![], Outcome::Exhausted),
            Err(Stop::Cancelled) => end(vec![], Outcome::Cancelled),
            Err(Stop::Failed(f)) => end(vec![], Outcome::Failed(f)),
        };
        Ok((sol, stats))
    }
}

impl Reasoner for DatalogReasoner {
    fn capabilities(&self) -> Caps {
        Caps { route: Route::Datalog, negation: Negation::Stratified, hypothetical: false, higher_order: false }
    }

    fn solve(
        &self,
        rules: &RuleBase,
        goal: &Goal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
    ) -> Result<Solutions, ReasonError> {
        self.solve_stats(rules, goal, scope, view, budget, cancel).map(|(s, _)| s)
    }
}

#[cfg(test)]
mod tests;
