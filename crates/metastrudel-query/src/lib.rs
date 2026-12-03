//! The Metastrudel query engine (change `add-query-engine`, M3).
//!
//! `safe` checks a query in the engine form of `metastrudel_core::query::engine`,
//! the `Planner` orders it into a `Plan` from the store's advisory statistics,
//! and the `Executor` runs the plan over one read view and streams its Answers.
//! The crate depends only on `metastrudel-core`: it reads stores through the
//! `ReadView` and `Stats` traits.

pub mod exec;
pub mod plan;
pub mod safe;

pub use exec::{Executor, Outcome, Run, RunOptions, DEFAULT_VERSION_LIMIT};
pub use plan::{Access, Plan, Planner, SlotName, Step};
pub use safe::{bound_set, first_unsafe, prepare, safe};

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
    let mut out: Vec<Answer> = run.by_ref().map(|a| extend(a, args)).collect();
    out.sort();
    let outcome = run.outcome().cloned().unwrap_or(Outcome::Complete);
    Ok((out, outcome))
}

/// An Answer of the instantiated query, extended by the arguments (`evalArgs`).
fn extend(mut a: Answer, args: &Answer) -> Answer {
    a.extend(args.iter().cloned());
    a.sort_by_key(|(v, _)| *v);
    a
}
