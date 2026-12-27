//! `RoutedReasoner` (change `add-reasoning`, design D4, D5 and D13): the
//! reasoner a query run, a checker or an application calls. It routes each SCC
//! of a rule base (`metastrudel_core::reason::route`), refuses External
//! refinements under negation (`metastrudel_types::external_under_negation`),
//! solves a goal whose SCC routes to `datalog` on
//! `metastrudel_reason_datalog::DatalogReasoner` with `metastrudel_types`'
//! `ViewTyper`, and hands a goal whose SCC routes to `lean-elpi` to a
//! pluggable [`LeanElpiEngine`], with a [`DatalogCalls`] `CallHandler` that
//! serves `metastrudel.call` from a per-solve (predicate, scope) cache of
//! Datalog relations drawing on the enclosing `BudgetMeter`.
//!
//! The lean-elpi reasoner itself (`metastrudel-reason-elpi`, add-reasoning
//! section 6) is gated on an upstream lean-elpi release. Until one is plugged
//! in, a goal that demands a `lean-elpi` SCC fails with `engine`, naming the
//! SCC; a goal whose SCC routes to `datalog` is answered even when other SCCs
//! of its rule base route to `lean-elpi`, since a `datalog` SCC never depends
//! on a `lean-elpi` one (`route_downward_closed`).
//!
//! This crate is where the engines meet, so it may depend on the reasoners and
//! on `metastrudel-types`; the reasoner crates themselves depend on the core
//! only (`scripts/check-reasoner-deps.sh`).

pub mod frontend;
pub mod frontend_config;

use metastrudel_core::query::engine::{builtin, cmp, CmpOp};
use metastrudel_core::query::Codec;
use metastrudel_core::reason::route::{notes, route};
use metastrudel_core::reason::{
    rule_base, BudgetMeter, CallFailure, CallHandler, CancelToken, Caps, CollectFailure, Goal,
    Negation, Outcome, ReasonError, Reasoner, Route, RuleBase, Solutions, Typer,
};
use metastrudel_core::{Id, ReadView, Scope, Term};
use metastrudel_reason_datalog::{goal_error, DatalogReasoner};
use metastrudel_types::{external_under_negation, ViewTyper};
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

/// Makes the [`Typer`] of one solve (`ViewTyper` reads its view once, so
/// each solve gets its own).
pub type TyperFactory = dyn Fn() -> Arc<dyn Typer> + Send + Sync;

/// The lean-elpi slot of [`RoutedReasoner`]: solves a goal whose SCC routes
/// to `lean-elpi`, reaching `datalog` predicates (and `of`) only through
/// `calls`, the `CallHandler` behind `metastrudel.call`. `rules` is the whole
/// rule base; `budget` is the solve's meter, which `calls` draws on too.
pub trait LeanElpiEngine: Send + Sync {
    #[allow(clippy::too_many_arguments)]
    fn solve(
        &self,
        rules: &RuleBase,
        goal: &Goal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
        calls: &dyn CallHandler,
    ) -> Result<Solutions, ReasonError>;
}

// The lean-elpi reasoner is the engine of the `lean-elpi` slot.
impl LeanElpiEngine for metastrudel_reason_elpi::ElpiReasoner {
    fn solve(
        &self,
        rules: &RuleBase,
        goal: &Goal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
        calls: &dyn CallHandler,
    ) -> Result<Solutions, ReasonError> {
        self.solve_with(rules, goal, scope, view, budget, cancel, Some(calls))
    }
}

/// The route of the SCC holding `pred`: `datalog` for a predicate no SCC
/// holds (`of` with no clause calling it, or no predicate at all).
pub fn route_of(routes: &[(Vec<Id>, Route)], pred: Id) -> Route {
    routes
        .iter()
        .find(|(c, _)| c.contains(&pred))
        .map_or(Route::Datalog, |(_, r)| *r)
}

/// The `datalog` part of a rule base: the clauses of the predicates whose
/// SCC routes to `datalog`. It is closed under Calls, since a `datalog` SCC
/// depends only on `datalog` SCCs.
pub fn datalog_part(rules: &RuleBase, routes: &[(Vec<Id>, Route)]) -> RuleBase {
    let clauses = rules
        .clauses
        .iter()
        .filter(|rc| route_of(routes, rc.clause.pred) == Route::Datalog)
        .cloned()
        .collect();
    RuleBase::from_clauses(rules.goal.clone(), clauses)
}

/// The `engine` error of a goal that demands a `lean-elpi` SCC when no
/// lean-elpi engine is configured.
pub fn lean_elpi_unavailable(scc: &[Id]) -> ReasonError {
    ReasonError::Engine(format!(
        "the goal demands the SCC {scc:?}, which routes to lean-elpi, and no lean-elpi engine is configured"
    ))
}

/// Routes, then solves each SCC on its engine (design D5).
///
/// Like the engines it routes to, it reads stored facts only through the
/// solve's `ReadView` and returns derived facts as answers only.
// @tg: implements:: [[openspec:reasoning#Static routing per SCC]] {confidence: partial}
// @tg: implements:: [[openspec:reasoning#Routing preserves answers]] {confidence: partial}
// @tg: implements:: [[openspec:reasoning#Datalog predicates are callable from lean-elpi]] {confidence: partial}
// @tg: implements:: [[openspec:reasoning#Derived facts are not stored]]
// @tg: implements:: [[openspec:reasoning#Typing predicate evaluation]]
#[derive(Clone)]
pub struct RoutedReasoner {
    typer: Arc<TyperFactory>,
    codec: Option<Arc<dyn Codec + Send + Sync>>,
    lean_elpi: Option<Arc<dyn LeanElpiEngine>>,
    /// Run every goal on lean-elpi, whatever the router decides (the agreement law's other side).
    force_lean_elpi: bool,
}

impl Default for RoutedReasoner {
    fn default() -> Self {
        RoutedReasoner::new()
    }
}

impl RoutedReasoner {
    /// `of` through a fresh `ViewTyper` per solve; no codec, no lean-elpi engine.
    pub fn new() -> RoutedReasoner {
        RoutedReasoner {
            typer: Arc::new(|| Arc::new(ViewTyper::new()) as Arc<dyn Typer>),
            codec: None,
            lean_elpi: None,
            force_lean_elpi: false,
        }
    }

    /// Another `Typer` per solve.
    pub fn with_typer(mut self, typer: Arc<TyperFactory>) -> RoutedReasoner {
        self.typer = typer;
        self
    }

    /// The codec that collects rule bases ([`RoutedReasoner::solve_goal`]).
    pub fn with_codec(mut self, codec: Arc<dyn Codec + Send + Sync>) -> RoutedReasoner {
        self.codec = Some(codec);
        self
    }

    /// Send every goal to the lean-elpi engine, which must be configured; `datalog` predicates and
    /// `of` are still reached through `metastrudel.call` (an empty Datalog part: only `of`).
    pub fn forced_lean_elpi(mut self) -> RoutedReasoner {
        self.force_lean_elpi = true;
        self
    }

    /// The engine for `lean-elpi` SCCs.
    pub fn with_lean_elpi(mut self, engine: Arc<dyn LeanElpiEngine>) -> RoutedReasoner {
        self.lean_elpi = Some(engine);
        self
    }

    /// The rule base of `goal` in `view`, through the configured codec (design D3).
    pub fn rule_base(&self, goal: &Goal, view: &dyn ReadView) -> Result<RuleBase, CollectFailure> {
        let Some(codec) = &self.codec else {
            return Err(CollectFailure::Error(ReasonError::Runtime(
                "RoutedReasoner has no codec to collect rule bases with".into(),
            )));
        };
        rule_base(view, codec.as_ref(), goal.clause())
    }

    /// Collect the rule base of `goal` from `view`, then solve it: a store
    /// fault while collecting ends the solve `failed`, a clause that does not
    /// decode fails it with `engine`.
    pub fn solve_goal(
        &self,
        goal: &Goal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
    ) -> Result<Solutions, ReasonError> {
        match self.rule_base(goal, view) {
            Ok(rules) => self.solve(&rules, goal, scope, view, budget, cancel),
            Err(CollectFailure::Error(e)) => Err(e),
            Err(CollectFailure::Failed(f)) => Ok(Solutions {
                answers: vec![],
                outcome: Outcome::Failed(f),
                steps_used: 0,
                notes: vec![],
                routes: vec![],
            }),
        }
    }
}

impl Reasoner for RoutedReasoner {
    fn capabilities(&self) -> Caps {
        match &self.lean_elpi {
            Some(_) => Caps {
                route: Route::LeanElpi,
                negation: Negation::AsFailure,
                hypothetical: true,
                higher_order: true,
            },
            None => Caps {
                route: Route::Datalog,
                negation: Negation::Stratified,
                hypothetical: false,
                higher_order: false,
            },
        }
    }

    // @tg: implements:: [[openspec:frontends#Classes with External refinements]]
    /// The errors of `solveError` first (`unknown-predicate`, `arity`,
    /// `external-under-negation`), then the goal's SCC decides the engine.
    fn solve(
        &self,
        rules: &RuleBase,
        goal: &Goal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
    ) -> Result<Solutions, ReasonError> {
        let routes = route(rules);
        let notes = notes(rules);
        let with_plan = |s: Solutions| Solutions {
            notes: notes.clone(),
            routes: routes.clone(),
            ..s
        };
        if let Some(e) = goal_error(rules, goal) {
            return Err(e);
        }
        match external_under_negation(rules, view) {
            Ok(Some((pred, ty))) => return Err(ReasonError::ExternalUnderNegation { pred, ty }),
            Ok(None) => {}
            Err(f) => {
                let s = Solutions {
                    answers: vec![],
                    outcome: Outcome::Failed(f),
                    steps_used: 0,
                    notes: vec![],
                    routes: vec![],
                };
                return Ok(with_plan(s));
            }
        }
        let datalog = DatalogReasoner::new((self.typer)());
        if self.force_lean_elpi {
            let Some(engine) = &self.lean_elpi else {
                return Err(ReasonError::Engine("forced lean-elpi, and no lean-elpi engine is configured".into()));
            };
            let none = RuleBase::from_clauses(rules.goal.clone(), Vec::new());
            let calls = DatalogCalls::new(&datalog, &none);
            return engine.solve(rules, goal, scope, view, budget, cancel, &calls).map(with_plan);
        }
        let part = datalog_part(rules, &routes);
        if route_of(&routes, goal.pred) == Route::LeanElpi {
            let Some(engine) = &self.lean_elpi else {
                let scc = routes
                    .iter()
                    .find(|(c, _)| c.contains(&goal.pred))
                    .map_or(&[][..], |(c, _)| c);
                return Err(lean_elpi_unavailable(scc));
            };
            let calls = DatalogCalls::new(&datalog, &part);
            return engine
                .solve(rules, goal, scope, view, budget, cancel, &calls)
                .map(with_plan);
        }
        datalog
            .solve(&part, goal, scope, view, budget, cancel)
            .map(with_plan)
    }
}

/* ---------- metastrudel.call ---------- */

/// A cached relation: the predicate, the scope, and the arguments it was
/// evaluated for (all unbound but for `of`).
type CallKey = (Id, Scope, Vec<Option<Term>>);

/// The `CallHandler` of one routed solve: `metastrudel.call` on a `datalog`
/// predicate is answered from that predicate's whole relation in the scope,
/// evaluated at most once per (predicate, scope) in the solve and filtered
/// by the bound arguments; `of` is evaluated for its bound arguments (once
/// per (scope, arguments)), since its whole relation ranges over the active
/// domain three times. The work draws on the meter the caller passes (the
/// enclosing solve's), never on its answer limit. Exhaustion, cancellation
/// and store faults are `CallFailure`s, never an empty relation.
// @tg: implements:: [[openspec:reasoning#Nested calls draw on the enclosing budget]]
pub struct DatalogCalls<'s> {
    datalog: &'s DatalogReasoner,
    rules: &'s RuleBase,
    preds: HashSet<Id>,
    cache: Mutex<HashMap<CallKey, Arc<Vec<Vec<Term>>>>>,
    evaluations: AtomicU64,
}

impl<'s> DatalogCalls<'s> {
    /// Over the `datalog` part of a rule base ([`datalog_part`]).
    pub fn new(datalog: &'s DatalogReasoner, rules: &'s RuleBase) -> DatalogCalls<'s> {
        datalog.begin_solve();
        let preds = rules.clauses.iter().map(|rc| rc.clause.pred).collect();
        DatalogCalls {
            datalog,
            rules,
            preds,
            cache: Mutex::new(HashMap::new()),
            evaluations: AtomicU64::new(0),
        }
    }

    /// How many relations the Datalog engine evaluated for this handler.
    pub fn evaluations(&self) -> u64 {
        self.evaluations.load(Ordering::Acquire)
    }
}

impl CallHandler for DatalogCalls<'_> {
    fn call(
        &self,
        pred: Id,
        scope: Scope,
        args: &[Option<Term>],
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
    ) -> Result<Vec<Vec<Term>>, CallFailure> {
        if pred != builtin::OF && !self.preds.contains(&pred) {
            return Err(CallFailure::Error(ReasonError::Engine(format!(
                "metastrudel.call serves datalog predicates and `of` only, not {pred:?}"
            ))));
        }
        // the whole relation of a predicate; `of` for its bound arguments
        let key_args: Vec<Option<Term>> = if pred == builtin::OF {
            args.to_vec()
        } else {
            vec![None; args.len()]
        };
        let mut cache = self.cache.lock().unwrap_or_else(|e| e.into_inner());
        let rows = match cache.get(&(pred, scope, key_args.clone())) {
            Some(r) => r.clone(),
            None => {
                self.evaluations.fetch_add(1, Ordering::AcqRel);
                let s = self
                    .datalog
                    .relation(self.rules, pred, &key_args, scope, view, budget, cancel)
                    .map_err(CallFailure::Error)?;
                match s.outcome {
                    Outcome::Complete | Outcome::Truncated => {}
                    Outcome::Exhausted => return Err(CallFailure::Exhausted),
                    Outcome::Cancelled => return Err(CallFailure::Cancelled),
                    Outcome::Failed(f) => return Err(CallFailure::Failed(f)),
                }
                let r = Arc::new(s.answers);
                cache.insert((pred, scope, key_args), r.clone());
                r
            }
        };
        drop(cache);
        let fits = |row: &Vec<Term>| {
            row.len() == args.len()
                && row
                    .iter()
                    .zip(args)
                    .all(|(t, a)| a.as_ref().is_none_or(|a| cmp(CmpOp::Eq, t, a)))
        };
        Ok(rows.iter().filter(|r| fits(r)).cloned().collect())
    }
}

#[cfg(test)]
mod tests;
