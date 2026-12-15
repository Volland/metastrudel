//! The lean-elpi reasoner of change `add-reasoning` (design D7, D8): a solve runs
//! in-process on a Lean worker, through `Elpi.Host` (`Elpi/Solve.lean`), in slices.
//!
//! `solve` takes a worker from the pool `metastrudel-lean-sys` owns, starts the query with
//! the rule base's stored Elements, and loops: it asks for a slice of `min(slice, limit − used)`
//! steps, collects a solution, and stops at exhaustion of the search, of the step limit, at the
//! deadline, at the answer limit, on cancellation or on a host failure, then drops the query.
//! Because the last slice is clamped, slice size changes neither the answers nor the outcome
//! nor the steps used ([[tg.md/adr/0074-budgets-across-engines]]).
//!
//! The host predicates read stored facts through the solve's `ReadView`: the Lean worker calls
//! back into [`host_callback`] (synchronously, on its own thread), which answers a scan, a
//! lookup, a membership test or a `metastrudel.call` (through the injected [`CallHandler`]),
//! never unwinding a panic into Lean and never letting a failure look like zero rows.
//!
//! This crate depends on `metastrudel-core`, `metastrudel-codec` (the bytes of the solve calls)
//! and `metastrudel-lean-sys`, and on no store, query or other reasoner crate
//! (`scripts/check-reasoner-deps.sh`).

pub mod checker;
pub mod host;

use host::{HostCtx, Inner};
use metastrudel_codec::wire::{self, Payload};
use metastrudel_core::query::engine::{builtin, Slot};
use metastrudel_core::query::{Clause, Term as QTerm};
use metastrudel_core::reason::route::route;
use metastrudel_core::reason::{
    BudgetMeter, CallHandler, CancelToken, Caps, Goal, Negation, Outcome, ReasonError, Reasoner,
    Route, RuleBase, Solutions, DEFAULT_SLICE, SUPPLIED,
};
use metastrudel_core::vocab::Q_PRED;
use metastrudel_core::{Id, ReadView, Scope, Term};
use metastrudel_lean_sys::{self as sys, EntryPoint, Lane, Pool};
use std::time::Instant;

/// The lean-elpi reasoner.
// @tg: implements:: [[openspec:reasoning#Lean runtime threading]]
// @tg: implements:: [[openspec:reasoning#Reasoning over a post-delta view]]
#[derive(Clone, Copy)]
pub struct ElpiReasoner {
    pool: &'static Pool,
    slice: u64,
    forced: bool,
    lane: Lane,
}

impl ElpiReasoner {
    /// On the process-wide Lean pool, with slices of [`DEFAULT_SLICE`] steps.
    pub fn new() -> Result<ElpiReasoner, ReasonError> {
        let pool = sys::pool()
            .map_err(|e| ReasonError::Runtime(format!("the Lean pool does not start: {e:?}")))?;
        Ok(ElpiReasoner {
            pool,
            slice: DEFAULT_SLICE,
            forced: false,
            lane: Lane::Offline,
        })
    }

    /// On a pool of its own, started from `config`; a pool that does not start (an ABI that does
    /// not match, a runtime that does not initialise) is a `runtime` error. The pool lives as long
    /// as the process.
    pub fn with_config(config: sys::Config) -> Result<ElpiReasoner, ReasonError> {
        let pool = Pool::start(config)
            .map_err(|e| ReasonError::Runtime(format!("the Lean pool does not start: {e:?}")))?;
        Ok(ElpiReasoner {
            pool: Box::leak(Box::new(pool)),
            slice: DEFAULT_SLICE,
            forced: false,
            lane: Lane::Offline,
        })
    }

    /// On another pool (a test's, or an embedder's), with the default slice size.
    pub fn on(pool: &'static Pool) -> ElpiReasoner {
        ElpiReasoner {
            pool,
            slice: DEFAULT_SLICE,
            forced: false,
            lane: Lane::Offline,
        }
    }

    /// Run every clause of the rule base on lean-elpi, whatever the router decided: the other
    /// side of the agreement law (`Datalog` and lean-elpi agree wherever lean-elpi terminates).
    // @tg: implements:: [[openspec:reasoning#Engines agree where lean-elpi terminates]]
    pub fn forced(mut self) -> ElpiReasoner {
        self.forced = true;
        self
    }

    /// Run on another lane of the pool: the checker of a commit uses [`Lane::Reserved`], so an
    /// offline solve never holds the worker a commit waits for (ADR 0088).
    pub fn on_lane(mut self, lane: Lane) -> ElpiReasoner {
        self.lane = lane;
        self
    }

    /// Another slice size (reasoner configuration, not part of the Budget).
    pub fn with_slice(mut self, slice: u64) -> ElpiReasoner {
        self.slice = slice.max(1);
        self
    }

    /// The solve of the lean-elpi part of `rules`, with `calls` serving `metastrudel.call`
    /// (the Datalog relations and `of`); without it a Call is a host error.
    #[allow(clippy::too_many_arguments)]
    pub fn solve_with(
        &self,
        rules: &RuleBase,
        goal: &Goal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
        calls: Option<&dyn CallHandler>,
    ) -> Result<Solutions, ReasonError> {
        let routes = route(rules);
        if let Some(e) = goal_error(rules, goal) {
            return Err(e);
        }
        let goal_route = routes
            .iter()
            .find(|(c, _)| c.contains(&goal.pred))
            .map(|(_, r)| *r);
        if !self.forced && goal_route != Some(Route::LeanElpi) && goal.pred != builtin::OF {
            return Err(ReasonError::Engine(format!(
                "the goal {:?} routes to datalog, not to lean-elpi",
                goal.pred
            )));
        }
        let started = budget.steps_used();
        let ctx = HostCtx::new(view, calls, budget, cancel);
        // clauses a caller supplies (a checker's, a front-end program's) have no stored predicate in
        // the view: they travel as decoded clauses, the stored ones as Elements
        let supplied: Vec<Clause> = rules
            .clauses
            .iter()
            .filter(|rc| {
                rc.home == SUPPLIED
                    || !matches!(view.get(rc.clause.pred), Ok(Some(e)) if e.ty == Q_PRED)
            })
            .map(|rc| rc.clause.clone())
            .collect();
        let outcome_answers = self.run(rules, goal, scope, budget, cancel, &ctx, supplied);
        let steps_used = budget.steps_used() - started;
        let (answers, outcome) = outcome_answers?;
        let mut answers = answers;
        answers.sort();
        answers.dedup();
        Ok(Solutions {
            answers,
            outcome,
            steps_used,
            notes: vec![],
            routes,
        })
    }

    /// Start, slice, drop.
    fn run(
        &self,
        rules: &RuleBase,
        goal: &Goal,
        scope: Scope,
        budget: &BudgetMeter,
        cancel: &CancelToken,
        ctx: &HostCtx,
        supplied: Vec<Clause>,
    ) -> Result<(Vec<Vec<Term>>, Outcome), ReasonError> {
        let tx = rules.elements.iter().map(|e| e.tx.start).max().unwrap_or(0);
        let (kind, m) = match scope {
            Scope::All => (0u128, 0u128),
            Scope::Ctx(c) => (1, c.0),
        };
        let args: Vec<QTerm> = goal
            .args
            .iter()
            .enumerate()
            .map(|(i, a)| match a {
                Slot::Term(Term::Ref(x)) => QTerm::Const(*x),
                Slot::Term(Term::Val(v)) => QTerm::Val(v.clone()),
                // an output, however the slot is named: one variable per argument
                _ => QTerm::Var(i as u32),
            })
            .collect();
        let mut start_req = vec![
            Payload::Ids(
                [
                    kind,
                    m,
                    goal.pred.0,
                    budget.steps_left() as u128,
                    tx as u128,
                    host::callback_address() as u128,
                    ctx.address() as u128,
                    self.forced as u128,
                ]
                .iter()
                .map(|x| Id(*x))
                .collect(),
            ),
            Payload::Clauses(vec![Clause {
                pred: Id(0),
                args,
                body: vec![],
            }]),
            Payload::Elements(rules.elements.clone()),
            Payload::Text(String::new()),
        ];
        if !supplied.is_empty() {
            start_req.push(Payload::Clauses(supplied));
        }
        let Some(reply) = self.call(sys::metastrudel_solve_start, start_req, &|| {
            gave_up(budget, cancel).is_some()
        })?
        else {
            // the deadline passed or the token was set while waiting for a worker
            return Ok((
                vec![],
                gave_up(budget, cancel).unwrap_or(Outcome::Exhausted),
            ));
        };
        let handle = match &reply[..] {
            [Payload::Ids(ok), Payload::Id(h), Payload::Text(msg)]
                if ok.first() == Some(&Id(1)) =>
            {
                let _ = msg;
                *h
            }
            [Payload::Ids(_), _, Payload::Text(msg)] => {
                return Err(ReasonError::Engine(msg.clone()))
            }
            _ => return Err(ReasonError::Runtime("a malformed start reply".into())),
        };
        let result = self.slices(handle, goal, budget, cancel, ctx);
        // always free the query, whatever ended the loop
        let _ = self.call(
            sys::metastrudel_solve_drop,
            vec![Payload::Ids(vec![handle])],
            &|| false,
        );
        result
    }

    // @tg: implements:: [[openspec:reasoning#Slice size changes nothing]]
    // @tg: implements:: [[openspec:reasoning#Cancellation]]
    // @tg: implements:: [[openspec:reasoning#Steps used are reported]]
    fn slices(
        &self,
        handle: Id,
        goal: &Goal,
        budget: &BudgetMeter,
        cancel: &CancelToken,
        ctx: &HostCtx,
    ) -> Result<(Vec<Vec<Term>>, Outcome), ReasonError> {
        let mut answers: Vec<Vec<Term>> = Vec::new();
        loop {
            if let Some(o) = gave_up(budget, cancel) {
                return Ok((answers, o));
            }
            let n = self.slice.min(budget.steps_left());
            if n == 0 {
                return Ok((answers, Outcome::Exhausted));
            }
            let Some(reply) = self.call(
                sys::metastrudel_solve_slice,
                vec![Payload::Ids(vec![handle, Id(n as u128)])],
                &|| gave_up(budget, cancel).is_some(),
            )?
            else {
                // given up while waiting for a worker: the answers so far, and the outcome that says why
                return Ok((
                    answers,
                    gave_up(budget, cancel).unwrap_or(Outcome::Exhausted),
                ));
            };
            let [Payload::Ids(st), Payload::Clauses(cl), Payload::Text(msg)] = &reply[..] else {
                return Err(ReasonError::Runtime("a malformed slice reply".into()));
            };
            let (status, used) = (
                st.first().map_or(99, |x| x.0),
                st.get(1).map_or(0, |x| x.0) as u64,
            );
            // the slice's steps are the run's steps; a slice never goes past its grant
            let charged = budget.try_steps(used);
            match status {
                0 => {
                    let Some(Clause { args, .. }) = cl.first() else {
                        return Err(ReasonError::Runtime("a solution without an answer".into()));
                    };
                    answers.push(
                        args.iter()
                            .map(|t| host::term_of(t))
                            .collect::<Option<Vec<_>>>()
                            .ok_or(ReasonError::NonGroundAnswer(goal.pred))?,
                    );
                    if budget.answers_full(answers.len() as u64) {
                        return Ok((answers, Outcome::Truncated));
                    }
                }
                1 => {}
                2 => return Ok((answers, Outcome::Complete)),
                3 => return Ok((answers, Outcome::Exhausted)),
                4 => return Err(ReasonError::NonGroundAnswer(goal.pred)),
                _ => return self.failure(goal, answers, msg, ctx),
            }
            if !charged {
                return Ok((answers, Outcome::Exhausted));
            }
        }
    }

    /// What ended a run with an error: a store fault (outcome `failed`), a nested exhaustion or
    /// cancellation (that outcome, never an empty relation), a panic in the host, or a
    /// lean-elpi error.
    fn failure(
        &self,
        goal: &Goal,
        answers: Vec<Vec<Term>>,
        msg: &str,
        ctx: &HostCtx,
    ) -> Result<(Vec<Vec<Term>>, Outcome), ReasonError> {
        match ctx.take_inner() {
            Some(Inner::Fault(e)) => Ok((answers, Outcome::Failed(e))),
            Some(Inner::Exhausted) => Ok((answers, Outcome::Exhausted)),
            Some(Inner::Cancelled) => Ok((answers, Outcome::Cancelled)),
            Some(Inner::Error(e)) => Err(e),
            Some(Inner::Panic(m)) => {
                Err(ReasonError::Host(format!("a host predicate panicked: {m}")))
            }
            None if msg.contains("scope-unbound") => Err(ReasonError::ScopeUnbound(goal.pred)),
            None => Err(ReasonError::Engine(msg.to_string())),
        }
    }

    /// One call to an entry point on this reasoner's lane, to completion.
    pub fn raw_call(&self, f: EntryPoint, req: Vec<Payload>) -> Result<Vec<Payload>, ReasonError> {
        self.call(f, req, &|| false)?
            .ok_or_else(|| ReasonError::Runtime("the Lean call was given up".into()))
    }

    /// One call to a solve entry point, on an offline worker. The wait for a worker is
    /// covered by `give_up` (the deadline and the token): a call given up before a worker took it
    /// is `None` and never runs.
    fn call(
        &self,
        f: EntryPoint,
        req: Vec<Payload>,
        give_up: &dyn Fn() -> bool,
    ) -> Result<Option<Vec<Payload>>, ReasonError> {
        let bytes = wire::encode(&req);
        // SAFETY: `f` is a solve entry point of `metastrudel-lean-sys`; any pointer inside the
        // request (the callback, the context) outlives the call, which blocks until it returns.
        let Some((status, body)) = self
            .pool
            .run_until(self.lane, give_up, move || unsafe {
                sys::call_raw(f, &bytes)
            })
            .map_err(|e| ReasonError::Runtime(format!("the Lean call failed: {e:?}")))?
        else {
            return Ok(None);
        };
        if status != 0 {
            return Err(ReasonError::Runtime(format!(
                "the Lean call answered status {status}"
            )));
        }
        wire::decode(&body)
            .map(Some)
            .map_err(|e| ReasonError::Runtime(format!("the reply does not decode: {e:?}")))
    }
}

/// Why a solve must stop now, if it must: the token (`cancelled`) before the deadline (`exhausted`).
// @tg: implements:: [[openspec:reasoning#Cancellation]]
fn gave_up(budget: &BudgetMeter, cancel: &CancelToken) -> Option<Outcome> {
    if cancel.is_cancelled() {
        Some(Outcome::Cancelled)
    } else if budget.expired(Instant::now()) {
        Some(Outcome::Exhausted)
    } else {
        None
    }
}

/// `unknown-predicate` and `arity`, before any evaluation, as `solveError` of `Datalog/Solve.lean`.
fn goal_error(rules: &RuleBase, goal: &Goal) -> Option<ReasonError> {
    let n = goal.args.len();
    if goal.pred == builtin::OF {
        return (n != 3).then_some(ReasonError::Arity {
            pred: goal.pred,
            expected: 3,
            got: n,
        });
    }
    let own: Vec<_> = rules
        .clauses
        .iter()
        .filter(|rc| rc.clause.pred == goal.pred)
        .collect();
    if own.is_empty() {
        return Some(ReasonError::UnknownPredicate(goal.pred));
    }
    own.iter()
        .find(|rc| rc.clause.args.len() != n)
        .map(|rc| ReasonError::Arity {
            pred: goal.pred,
            expected: rc.clause.args.len(),
            got: n,
        })
}

impl Reasoner for ElpiReasoner {
    fn capabilities(&self) -> Caps {
        Caps {
            route: Route::LeanElpi,
            negation: Negation::AsFailure,
            hypothetical: true,
            higher_order: true,
        }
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
        self.solve_with(rules, goal, scope, view, budget, cancel, None)
    }
}
