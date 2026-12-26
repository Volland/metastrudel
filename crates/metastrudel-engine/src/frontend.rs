//! End-to-end unstored execution of SPARQL and Cypher front-end queries
//! (`add-query-frontends` design D6, D12; tasks 7.4, 7.6, 7.7).

use crate::RoutedReasoner;
use metastrudel_codec::LeanCodec;
use metastrudel_core::query::engine::{Answer, EngineError, Query};
use metastrudel_core::reason::RClause;
use metastrudel_core::{Id, ReadView, Scope, Term};
use metastrudel_frontends::format::{cypher_results_json, sparql_ask_json, sparql_select_json};
use metastrudel_frontends::rows::{
    accessed_keys, answer_limit_for_run, apply_modifiers, check_outcome, cmp_row, is_ask,
    multi_valued_properties, FrontendNote, RowStream,
};
use metastrudel_frontends::{
    query_clause, CompileError, Compiled, CypherFrontend, Lang, Limits, Modifiers, ResultRow, RunError,
    RunErrorKind, SparqlFrontend,
};
use metastrudel_query::exec::CHECK_EVERY;
use metastrudel_query::{prepare_with, Executor, Outcome, Planner, Reasoning, Run, RunOptions};
use serde_json::Value as Json;
use std::ops::ControlFlow;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Instant;

/// Result of running a front-end query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrontendOutput {
    /// `SELECT` or Cypher `RETURN`: projected rows after request modifiers.
    Rows { compiled: Compiled, rows: Vec<ResultRow>, outcome: Outcome, notes: Vec<FrontendNote> },
    /// SPARQL `ASK`: whether at least one answer existed.
    Ask { compiled: Compiled, answer: bool, outcome: Outcome },
}

impl FrontendOutput {
    /// Serialise the output as SPARQL Results JSON or Cypher row JSON.
    pub fn to_json(&self) -> Json {
        match self {
            FrontendOutput::Ask { answer, .. } => sparql_ask_json(*answer),
            FrontendOutput::Rows { compiled, rows, .. } => match compiled.shape.lang {
                Lang::Sparql => sparql_select_json(&compiled.shape, rows),
                Lang::Cypher => cypher_results_json(&compiled.shape, rows),
            },
        }
    }
}

/// Failure of an end-to-end front-end query run.
#[derive(Clone, Debug)]
pub enum FrontendRunError {
    Compile(CompileError),
    Engine(EngineError),
    Run(RunError),
}

impl From<CompileError> for FrontendRunError {
    fn from(e: CompileError) -> Self {
        FrontendRunError::Compile(e)
    }
}

impl From<EngineError> for FrontendRunError {
    fn from(e: EngineError) -> Self {
        FrontendRunError::Engine(e)
    }
}

impl From<RunError> for FrontendRunError {
    fn from(e: RunError) -> Self {
        FrontendRunError::Run(e)
    }
}

// @tg: implements:: [[openspec:frontends#Requests carry run budgets]]
/// Options for running a front-end query.
#[derive(Clone, Debug, Default)]
pub struct FrontendRunOptions {
    pub limits: Limits,
    pub step_limit: Option<u64>,
    pub version_limit: Option<u64>,
    pub answer_limit: Option<usize>,
    /// The run ends exhausted once this instant has passed.
    pub deadline: Option<Instant>,
    /// The cancellation token: setting it ends the run cancelled.
    pub cancel: Arc<AtomicBool>,
    /// Run the translated program on lean-elpi (every SCC forced there), not on the router's
    /// choice; for the agreement law and the outcome tests on both engines.
    pub lean_elpi: bool,
}

// @tg: implements:: [[openspec:frontends#Front-end queries run unstored]]
// @tg: implements:: [[openspec:frontends#Results carry the run outcome]]
// @tg: implements:: [[openspec:frontends#Requests carry scope and time]]
// @tg: implements:: [[openspec:frontends#Default graph and dataset clauses]]
/// Compile `src` in `lang` against `view` (using `home` as the name-resolution library)
/// and run it unstored over `view` in `scope`, applying request modifiers and checking
/// the run outcome. Nothing is committed.
pub fn run_frontend<V: ReadView + Sync>(
    lang: Lang,
    src: &str,
    home: Id,
    scope: Scope,
    view: &V,
    opts: FrontendRunOptions,
) -> Result<FrontendOutput, FrontendRunError> {
    let compiled = match lang {
        Lang::Sparql => {
            let f = SparqlFrontend::new().map_err(|_| {
                CompileError::Codec(metastrudel_core::query::CodecFailure::NotReady)
            })?;
            f.compile_request(src, home, view)?
        }
        Lang::Cypher => {
            let f = CypherFrontend::new().map_err(|_| {
                CompileError::Codec(metastrudel_core::query::CodecFailure::NotReady)
            })?;
            f.compile_request(src, home, view)?
        }
    };
    run_compiled(compiled, home, scope, view, opts)
}

// @tg: implements:: [[openspec:frontends#Answers are sets]]
/// Run an already-compiled front-end query unstored over `view` in `scope` (design D12),
/// collecting the rows of [`stream_compiled`]. Without `ORDER BY` the rows are returned in
/// whole-row order, so equal runs print alike.
pub fn run_compiled(
    compiled: Compiled,
    home: Id,
    scope: Scope,
    view: &(dyn ReadView + Sync),
    opts: FrontendRunOptions,
) -> Result<FrontendOutput, FrontendRunError> {
    let mut rows = Vec::new();
    let StreamEnd { outcome, notes } = stream_compiled(&compiled, home, scope, view, opts, &mut |row| {
        rows.push(row);
        ControlFlow::Continue(())
    })?;
    if is_ask(&compiled) {
        return Ok(FrontendOutput::Ask { compiled, answer: !rows.is_empty(), outcome });
    }
    if compiled.modifiers.order.is_empty() {
        rows.sort_by(|a, b| cmp_row(&compiled.shape, &compiled.modifiers, a, b));
    }
    Ok(FrontendOutput::Rows { compiled, rows, outcome, notes })
}

/// How a streamed run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamEnd {
    /// `Truncated` also when the sink stopped the run.
    pub outcome: Outcome,
    /// Empty when the sink stopped the run: no note is looked for then.
    pub notes: Vec<FrontendNote>,
}

// @tg: implements:: [[openspec:frontends#Result rows are streamed]]
/// Run a compiled query and hand `sink` each row as its Answer arrives; the sink may stop
/// the run. With `ORDER BY` the rows are collected and sorted first, up to the
/// `sorted-rows` limit. A true `ASK` gives one empty row. Rows are provisional until this
/// returns `Ok`: on an error the caller must discard those it got (ADR 0075).
pub fn stream_compiled(
    compiled: &Compiled,
    home: Id,
    scope: Scope,
    view: &(dyn ReadView + Sync),
    opts: FrontendRunOptions,
    sink: &mut dyn FnMut(ResultRow) -> ControlFlow<()>,
) -> Result<StreamEnd, FrontendRunError> {
    let codec = Arc::new(LeanCodec::new().map_err(|_| {
        CompileError::Codec(metastrudel_core::query::CodecFailure::NotReady)
    })?);
    let reasoner = if opts.lean_elpi {
        let elpi = metastrudel_reason_elpi::ElpiReasoner::new().map_err(|_| {
            CompileError::Codec(metastrudel_core::query::CodecFailure::NotReady)
        })?;
        Arc::new(
            RoutedReasoner::new()
                .with_codec(codec.clone())
                .with_lean_elpi(Arc::new(elpi.forced()))
                .forced_lean_elpi(),
        )
    } else {
        Arc::new(RoutedReasoner::new().with_codec(codec.clone()))
    };
    let supplied: Vec<RClause> = compiled
        .program
        .clauses
        .iter()
        .cloned()
        .map(|clause| RClause { clause, home })
        .collect();

    let fe_limit = answer_limit_for_run(compiled);
    let (answer_limit, frontend_set_limit) = match (fe_limit, opts.answer_limit) {
        (Some(f), Some(c)) if f <= c => (Some(f), true),
        (Some(_), Some(c)) => (Some(c), false),
        (Some(f), None) => (Some(f), true),
        (None, Some(c)) => (Some(c), false),
        (None, None) => (None, false),
    };

    let mut run_opts = RunOptions::default();
    run_opts.answer_limit = answer_limit.map(|n| n as u64);
    if let Some(s) = opts.step_limit {
        run_opts.step_limit = Some(s);
    }
    if let Some(v) = opts.version_limit {
        run_opts.version_limit = Some(v);
    }
    run_opts.deadline = opts.deadline;
    run_opts.cancel = opts.cancel.clone();
    let version_limit = run_opts.version_limit;
    run_opts.reasoning = Some(Reasoning {
        reasoner,
        codec,
        ext_check: None,
        supplied: Arc::new(supplied),
    });

    let clause = query_clause(compiled);
    let query = prepare_with(&Answer::new(), &Query::of_decoded(scope, &clause)?, true)?;
    let plan = Planner::new(view).with_reasoner(true).plan(&query)?;
    let mut run = Executor::run_with_calls(&plan, view, scope, run_opts);

    let arity = 2 * compiled.shape.columns.len() as u32;
    let Modifiers { order, offset, limit, .. } = &compiled.modifiers;
    if order.is_empty() {
        let (offset, limit) = if is_ask(compiled) { (0, None) } else { (*offset, *limit) };
        let answers = run.by_ref().map(|a| entry_terms(&a, arity));
        for row in RowStream::new(answers, compiled.shape.clone(), offset, limit) {
            if sink(row.ok_or_else(malformed_answer)?).is_break() {
                return Ok(StreamEnd { outcome: Outcome::Truncated, notes: Vec::new() });
            }
        }
        // a slice stops pulling at its last row: the run then ends at its answer limit
        finish(&mut run, frontend_set_limit)?;
    } else {
        // one row past the limit is enough for `apply_modifiers` to refuse the sort
        let most = opts.limits.sorted_rows.saturating_add(1);
        let answers = run.by_ref().map(|a| entry_terms(&a, arity));
        let rows = RowStream::new(answers, compiled.shape.clone(), 0, Some(most))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(malformed_answer)?;
        if rows.len() < most {
            finish(&mut run, frontend_set_limit)?;
        }
        let sorted = apply_modifiers(&compiled.shape, &compiled.modifiers, rows, opts.limits.sorted_rows)?;
        for row in sorted {
            if sink(row).is_break() {
                return Ok(StreamEnd { outcome: Outcome::Truncated, notes: Vec::new() });
            }
        }
    }
    let outcome = run.outcome().cloned().unwrap_or(Outcome::Complete);

    // The note's scan draws on what the run left of its budget (design D3).
    let interrupt = || {
        if opts.cancel.load(Ordering::SeqCst) {
            Err(Outcome::Cancelled)
        } else if opts.deadline.is_some_and(|d| Instant::now() >= d) {
            Err(Outcome::Exhausted)
        } else {
            Ok(())
        }
    };
    let mut received = run.received();
    let mut receive = || {
        if version_limit.is_some_and(|l| received >= l) {
            return interrupt().and(Err(Outcome::Exhausted));
        }
        received += 1;
        if received.is_multiple_of(CHECK_EVERY) {
            interrupt()?;
        }
        Ok(())
    };
    let keys = accessed_keys(compiled);
    let notes = if keys.is_empty() {
        Ok(Vec::new())
    } else {
        interrupt().and_then(|()| multi_valued_properties(view, scope, &keys, &mut receive))
    };
    match notes {
        Ok(notes) => Ok(StreamEnd { outcome, notes }),
        Err(o) => {
            check_outcome(&o, false)?;
            unreachable!("the scan for notes ends only exhausted, cancelled or failed")
        }
    }
}

/// Take the run to its end and require an outcome that allows rows.
fn finish(run: &mut Run<'_, '_>, frontend_set_limit: bool) -> Result<(), FrontendRunError> {
    while run.next().is_some() {}
    if let Some(e) = run.error() {
        return Err(e.clone().into());
    }
    if let Some(o) = run.outcome() {
        check_outcome(o, frontend_set_limit)?;
    }
    Ok(())
}

/// The arguments of the entry predicate in an Answer; too few when a variable is missing,
/// which `assemble_row` refuses.
fn entry_terms(ans: &Answer, arity: u32) -> Vec<Term> {
    (0..arity).filter_map(|v| ans.iter().find(|(w, _)| *w == v).map(|(_, t)| t.clone())).collect()
}

fn malformed_answer() -> RunError {
    RunError {
        kind: RunErrorKind::Outcome,
        outcome: Some("internal".into()),
        limit: None,
        message: "missing variable or malformed bound flag in entry answer".into(),
    }
}

/// A plain-text plan of a compiled front-end query: its clause count, the engine each
/// strongly connected component routes to, and the planner's notes. Nothing is run.
pub fn explain(compiled: &Compiled, home: Id) -> String {
    use metastrudel_core::reason::route::{notes, route};
    use metastrudel_core::reason::RuleBase;
    let clauses: Vec<RClause> = compiled
        .program
        .clauses
        .iter()
        .cloned()
        .map(|clause| RClause { clause, home })
        .collect();
    let goal = query_clause(compiled);
    let rb = RuleBase::from_clauses(goal, clauses);
    let mut out = format!(
        "language: {:?}\nclauses: {}\ncolumns: {}\n",
        compiled.shape.lang,
        compiled.program.clauses.len(),
        compiled.shape.columns.len()
    );
    for (preds, r) in route(&rb) {
        out.push_str(&format!("route: {:?} for {} predicate(s)\n", r, preds.len()));
    }
    for n in notes(&rb) {
        out.push_str(&format!("note: {n:?}\n"));
    }
    out
}
