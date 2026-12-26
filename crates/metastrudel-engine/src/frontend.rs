//! End-to-end unstored execution of SPARQL and Cypher front-end queries
//! (`add-query-frontends` design D6, D12; tasks 7.4, 7.6, 7.7).

use crate::RoutedReasoner;
use metastrudel_codec::LeanCodec;
use metastrudel_core::query::engine::{EngineError, Query};
use metastrudel_core::reason::RClause;
use metastrudel_core::{Id, ReadView, Scope};
use metastrudel_frontends::format::{cypher_results_json, sparql_ask_json, sparql_select_json};
use metastrudel_frontends::rows::{
    answer_limit_for_run, apply_modifiers, assemble_row, check_outcome, is_ask,
};
use metastrudel_frontends::{
    query_clause, CompileError, Compiled, CypherFrontend, Lang, Limits, ResultRow, RunError,
    RunErrorKind, SparqlFrontend,
};
use metastrudel_query::{answers_with_calls, Outcome, Reasoning, RunOptions};
use serde_json::Value as Json;
use std::sync::Arc;

/// Result of running a front-end query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrontendOutput {
    /// `SELECT` or Cypher `RETURN`: projected rows after request modifiers.
    Rows { compiled: Compiled, rows: Vec<ResultRow>, outcome: Outcome },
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

// @tg: implements:: [[openspec:frontends#Requests carry run budgets]] {confidence: partial, note: "no deadline and no cancellation token"}
/// Options for running a front-end query.
#[derive(Clone, Debug, Default)]
pub struct FrontendRunOptions {
    pub limits: Limits,
    pub step_limit: Option<u64>,
    pub version_limit: Option<u64>,
    pub answer_limit: Option<usize>,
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
/// Run an already-compiled front-end query unstored over `view` in `scope` (design D12).
pub fn run_compiled(
    compiled: Compiled,
    home: Id,
    scope: Scope,
    view: &(dyn ReadView + Sync),
    opts: FrontendRunOptions,
) -> Result<FrontendOutput, FrontendRunError> {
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

    let fe_limit = answer_limit_for_run(&compiled);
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
    run_opts.reasoning = Some(Reasoning {
        reasoner,
        codec,
        ext_check: None,
        supplied: Arc::new(supplied),
    });

    let clause = query_clause(&compiled);
    let query = Query::of_decoded(scope, &clause)?;
    let no_args = Vec::new();
    let (answers, outcome) = answers_with_calls(view, scope, &no_args, &query, run_opts)?;
    check_outcome(&outcome, frontend_set_limit)?;

    if is_ask(&compiled) {
        return Ok(FrontendOutput::Ask { compiled, answer: !answers.is_empty(), outcome });
    }

    let arity = 2 * compiled.shape.columns.len();
    let mut rows = Vec::with_capacity(answers.len());
    for ans in answers {
        let mut terms = Vec::with_capacity(arity);
        for v in 0..arity as u32 {
            let Some((_, t)) = ans.iter().find(|(var, _)| *var == v) else {
                return Err(FrontendRunError::Run(RunError {
                    kind: RunErrorKind::Outcome,
                    outcome: Some("internal".into()),
                    limit: None,
                    message: format!("missing variable {v} in entry answer"),
                }));
            };
            terms.push(t.clone());
        }
        let Some(row) = assemble_row(&compiled.shape, &terms) else {
            return Err(FrontendRunError::Run(RunError {
                kind: RunErrorKind::Outcome,
                outcome: Some("internal".into()),
                limit: None,
                message: "malformed bound flags in entry answer".into(),
            }));
        };
        rows.push(row);
    }
    let rows = apply_modifiers(
        &compiled.shape,
        &compiled.modifiers,
        rows,
        opts.limits.sorted_rows,
    )?;
    Ok(FrontendOutput::Rows { compiled, rows, outcome })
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
