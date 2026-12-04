//! The Metastrudel query engine (change `add-query-engine`, M3).
//!
//! `safe` checks a query in the engine form of `metastrudel_core::query::engine`,
//! the `Planner` orders it into a `Plan` from the store's advisory statistics,
//! and the `Executor` runs the plan over one read view and streams its Answers.
//! The crate depends only on `metastrudel-core`: it reads stores through the
//! `ReadView` and `Stats` traits, and answers Calls through a supplied
//! `metastrudel_core::reason::Reasoner` ([`Reasoning`], change
//! `add-reasoning`); with none, a Call is refused with `call-needs-reasoner`.

pub mod exec;
pub mod plan;
pub mod safe;

pub use exec::{
    ExtCheck, Executor, Outcome, Reasoning, Run, RunOptions, DEFAULT_STEP_LIMIT, DEFAULT_VERSION_LIMIT,
};
pub use plan::{Access, Plan, Planner, SlotName, Step};
pub use safe::{bound_set, first_unsafe, prepare, prepare_with, safe};

use metastrudel_core::query::engine::{Answer, EngineError, Query};
use metastrudel_core::{ReadView, Scope};

/// Prepare, plan and run a query over one view: the errors of [`prepare`]
/// come before any read; then the Answers and the [`Outcome`].
pub fn answers(
    view: &dyn ReadView,
    scope: Scope,
    args: &Answer,
    q: &Query,
    opts: RunOptions,
) -> Result<(Vec<Answer>, Outcome), EngineError> {
    let q = prepare(args, q)?;
    let plan = Planner::new(view).plan(&q)?;
    let mut run = Executor::run(&plan, view, scope, opts);
    drain(&mut run, args)
}

/// [`answers`] with Calls: planned as Call steps and answered by the
/// Reasoner of `opts.reasoning` over `view` when one is supplied, refused
/// with `call-needs-reasoner` otherwise. An error that ends the run (a
/// reasoning error, `external-under-negation`) is returned in place of the Answers.
pub fn answers_with_calls(
    view: &(dyn ReadView + Sync),
    scope: Scope,
    args: &Answer,
    q: &Query,
    opts: RunOptions,
) -> Result<(Vec<Answer>, Outcome), EngineError> {
    let reasoner = opts.reasoning.is_some();
    let q = prepare_with(args, q, reasoner)?;
    let plan = Planner::new(view).with_reasoner(reasoner).plan(&q)?;
    let mut run = Executor::run_with_calls(&plan, view, scope, opts);
    drain(&mut run, args)
}

fn drain(run: &mut Run<'_, '_>, args: &Answer) -> Result<(Vec<Answer>, Outcome), EngineError> {
    let mut out: Vec<Answer> = run.by_ref().map(|a| extend(a, args)).collect();
    out.sort();
    if let Some(e) = run.error() {
        return Err(e.clone());
    }
    let outcome = run.outcome().cloned().unwrap_or(Outcome::Complete);
    Ok((out, outcome))
}

/// An Answer of the instantiated query, extended by the arguments (`evalArgs`).
fn extend(mut a: Answer, args: &Answer) -> Answer {
    a.extend(args.iter().cloned());
    a.sort_by_key(|(v, _)| *v);
    a
}
