//! Replay of the format 2 query vectors: their `queries` and `planChecks`
//! entries, read as the engine's types and run through the planner and the
//! executor over a store, against the replies of `metastrudel-ref`.

use metastrudel_core::query::engine::{Answer, CmpOp, EngineError, Goal, Match, Query, ScopeRef, Slot};
use metastrudel_core::*;
use metastrudel_query::{answers, Access, Executor, Outcome, Plan, Planner, RunOptions, SlotName, Step};
use metastrudel_store_conformance::suite::{Harness, Make};
use metastrudel_store_conformance::vectors::{
    self, id_j, parse_as_of, parse_id, parse_term, resolve, term_j, VectorFile, R,
};
use serde_json::{json, Value as J};

fn field<'a>(j: &'a J, k: &str) -> R<&'a J> {
    j.get(k).ok_or_else(|| format!("missing {k} in {j}"))
}

fn arr<'a>(j: &'a J, k: &str) -> R<&'a Vec<J>> {
    field(j, k)?.as_array().ok_or_else(|| format!("{k} is not an array"))
}

fn var(j: &J) -> R<u32> {
    j.as_u64().and_then(|v| u32::try_from(v).ok()).ok_or_else(|| format!("bad variable {j}"))
}

fn vars(j: &J, k: &str) -> R<Vec<u32>> {
    arr(j, k)?.iter().map(var).collect()
}

fn index(j: &J) -> R<usize> {
    j.as_u64().map(|v| v as usize).ok_or_else(|| format!("bad goal index {j}"))
}

/// `{var}`, `{term}` or `"_"`.
pub fn parse_slot(j: &J) -> R<Slot> {
    if j.as_str() == Some("_") {
        return Ok(Slot::Any);
    }
    if let Some(v) = j.get("var") {
        return Ok(Slot::Var(var(v)?));
    }
    if let Some(t) = j.get("term") {
        return Ok(Slot::Term(parse_term(t)?));
    }
    Err(format!("bad slot {j}"))
}

fn slot_at(j: &J, k: &str) -> R<Slot> {
    j.get(k).map(parse_slot).unwrap_or(Ok(Slot::Any))
}

/// A Match; left-out slots are `_`.
pub fn parse_match(j: &J) -> R<Match> {
    Ok(Match {
        shape: match j.get("shape").and_then(J::as_str) {
            None => None,
            Some("atom") => Some(Shape::Atom),
            Some("link") => Some(Shape::Link),
            Some(s) => return Err(format!("bad shape {s}")),
        },
        id: slot_at(j, "id")?,
        home: slot_at(j, "home")?,
        ty: slot_at(j, "type")?,
        subject: slot_at(j, "subject")?,
        object: slot_at(j, "object")?,
        with_subtypes: j.get("withSubtypes").and_then(J::as_bool).unwrap_or(false),
        scope: match j.get("scope") {
            None => ScopeRef::All,
            Some(s) => ScopeRef::Slot(parse_slot(s)?),
        },
    })
}

fn parse_op(j: &J) -> R<CmpOp> {
    match j.as_str() {
        Some("eq") => Ok(CmpOp::Eq),
        Some("ne") => Ok(CmpOp::Ne),
        Some("lt") => Ok(CmpOp::Lt),
        Some("le") => Ok(CmpOp::Le),
        _ => Err(format!("bad comparison {j}")),
    }
}

/// Goals nest at most this deep, as in the reference's parser.
const MAX_DEPTH: usize = 64;

fn goals(j: &J, k: &str, depth: usize) -> R<Vec<Goal>> {
    arr(j, k)?.iter().map(|g| parse_goal(g, depth + 1)).collect()
}

fn parse_goal(j: &J, depth: usize) -> R<Goal> {
    if depth > MAX_DEPTH {
        return Err("goals nest too deep".into());
    }
    if let Some(m) = j.get("match") {
        return Ok(Goal::Match(parse_match(m)?));
    }
    if let Some(c) = j.get("cmp") {
        return Ok(Goal::Cmp(parse_op(field(c, "op")?)?, parse_slot(field(c, "a")?)?, parse_slot(field(c, "b")?)?));
    }
    if let Some(n) = j.get("not") {
        return Ok(Goal::Not { locals: vars(n, "locals")?, body: goals(n, "body", depth)? });
    }
    if let Some(s) = j.get("scoped") {
        return Ok(Goal::Scoped(parse_slot(field(s, "scope")?)?, goals(s, "body", depth)?));
    }
    if let Some(c) = j.get("call") {
        let args = arr(c, "args")?.iter().map(parse_slot).collect::<R<_>>()?;
        return Ok(Goal::Call(parse_id(field(c, "pred")?)?, args));
    }
    Err(format!("bad goal {j}"))
}

pub fn parse_query(j: &J) -> R<Query> {
    Ok(Query { answer: vars(j, "answer")?, body: goals(j, "body", 0)? })
}

fn slot_name(j: &J) -> R<SlotName> {
    match j.as_str() {
        Some("home") => Ok(SlotName::Home),
        Some("type") => Ok(SlotName::Type),
        Some("subject") => Ok(SlotName::Subject),
        Some("object") => Ok(SlotName::Object),
        _ => Err(format!("bad slot name {j}")),
    }
}

fn parse_step(j: &J, depth: usize) -> R<Step> {
    if depth > MAX_DEPTH {
        return Err("steps nest too deep".into());
    }
    if let Some(m) = j.get("match") {
        let access = match field(m, "access")? {
            J::String(s) if s == "lookup" => Access::Lookup,
            a => Access::Scan(arr(a, "scan")?.iter().map(slot_name).collect::<R<_>>()?),
        };
        return Ok(Step::Match { goal: index(field(m, "goal")?)?, m: parse_match(field(m, "match")?)?, access });
    }
    if let Some(c) = j.get("cmp") {
        return Ok(Step::Cmp {
            goal: index(field(c, "goal")?)?,
            op: parse_op(field(c, "op")?)?,
            a: parse_slot(field(c, "a")?)?,
            b: parse_slot(field(c, "b")?)?,
        });
    }
    if let Some(n) = j.get("not") {
        let steps = arr(n, "steps")?.iter().map(|s| parse_step(s, depth + 1)).collect::<R<_>>()?;
        return Ok(Step::Not { goal: index(field(n, "goal")?)?, locals: vars(n, "locals")?, steps });
    }
    Err(format!("bad step {j}"))
}

pub fn parse_plan(j: &J) -> R<Plan> {
    Ok(Plan {
        answer: vars(j, "answer")?,
        steps: arr(j, "steps")?.iter().map(|s| parse_step(s, 0)).collect::<R<_>>()?,
    })
}

pub fn parse_answer(j: &J) -> R<Answer> {
    j.as_array()
        .ok_or("an Answer is an array")?
        .iter()
        .map(|p| match p.as_array().map(Vec::as_slice) {
            Some([v, t]) => Ok((var(v)?, parse_term(t)?)),
            _ => Err(format!("bad binding {p}")),
        })
        .collect()
}

/// An answer set as JSON, each Answer sorted by variable and the set by its
/// text, so that two sets compare equal whatever their order.
pub fn answers_j(l: &[Answer]) -> J {
    let mut v: Vec<J> = l
        .iter()
        .map(|a| {
            let mut a = a.clone();
            a.sort_by_key(|(v, _)| *v);
            J::Array(a.iter().map(|(v, t)| json!([v, term_j(t)])).collect())
        })
        .collect();
    v.sort_by_key(|j| j.to_string());
    v.dedup();
    J::Array(v)
}

pub fn error_j(e: &EngineError) -> J {
    match e {
        EngineError::UnsupportedGoal(w) => json!({ "unsupported-goal": w }),
        EngineError::UnsafeVariable(v) => json!({ "unsafe-variable": v }),
        EngineError::UnknownArgument(v) => json!({ "unknown-argument": v }),
        EngineError::CallNeedsReasoner(p) => json!({ "call-needs-reasoner": id_j(*p) }),
        EngineError::ExternalUnderNegation(t) => json!({ "external-under-negation": id_j(*t) }),
        EngineError::Reason(e) => json!({ "reason": { "kind": e.kind(), "message": e.to_string() } }),
    }
}

/// A reply with its answer set put in the order of [`answers_j`].
fn normal(mut j: J) -> J {
    if let Some(a) = j.get_mut("answers") {
        let l: R<Vec<Answer>> = a.as_array().map(|l| l.iter().map(parse_answer).collect()).unwrap_or(Ok(vec![]));
        if let Ok(l) = l {
            *a = answers_j(&l);
        }
    }
    j
}

fn scope_of(j: &J) -> R<Scope> {
    Ok(match j.get("scope") {
        None => Scope::All,
        Some(m) => Scope::Ctx(parse_id(m)?),
    })
}

/// The reply of the engine to a `queries` entry over `store`.
pub fn query_reply<S: Store>(store: &S, e: &J) -> R<J> {
    let Some(at) = resolve(store.last_commit(), &parse_as_of(field(e, "asOf")?)?) else {
        return Ok(json!("future-view"));
    };
    let args = match e.get("args") {
        None => vec![],
        Some(a) => parse_answer(a)?,
    };
    let q = parse_query(field(e, "query")?)?;
    let view = store.view(at).map_err(|e| format!("{e:?}"))?;
    Ok(match answers(&view, scope_of(e)?, &args, &q, RunOptions::default()) {
        Err(err) => json!({ "error": error_j(&err) }),
        Ok((l, Outcome::Complete)) => json!({ "answers": answers_j(&l) }),
        Ok((_, o)) => json!({ "outcome": format!("{o:?}") }),
    })
}

/// The reply to a `planChecks` entry: `planOk` as the vector states it, with
/// the Answers of running the vector's plan when the reference accepts it.
/// A plan the reference refuses is not run; instead the engine's own plan
/// for the query must differ from it, and the reply then repeats the vector.
pub fn plan_reply<S: Store>(store: &S, e: &J, expected: &J) -> R<J> {
    let Some(at) = resolve(store.last_commit(), &parse_as_of(field(e, "asOf")?)?) else {
        return Ok(json!("future-view"));
    };
    let q = parse_query(field(e, "query")?)?.annotate();
    let plan = parse_plan(field(e, "plan")?)?;
    let view = store.view(at).map_err(|e| format!("{e:?}"))?;
    let ours = Planner::new(&view).plan(&q).map_err(|e| format!("the engine refused a plan-checked query: {e:?}"))?;
    if expected.get("planOk") == Some(&J::Bool(false)) {
        if ours == plan {
            return Err("the engine planned what the reference refuses".into());
        }
        return Ok(normal(expected.clone()));
    }
    let run_of = |p: &Plan| -> R<Vec<Answer>> {
        let mut run = Executor::run(p, &view, scope_of(e)?, RunOptions::default());
        let l: Vec<Answer> = run.by_ref().collect();
        match run.outcome() {
            Some(Outcome::Complete) => Ok(l),
            o => Err(format!("run ended {o:?}")),
        }
    };
    let given = run_of(&plan)?;
    if answers_j(&run_of(&ours)?) != answers_j(&given) {
        return Err("the engine's plan and the vector's plan give different answer sets".into());
    }
    Ok(json!({ "planOk": true, "answers": answers_j(&given) }))
}

/// The number of `queries` and `planChecks` entries of one vector, and the
/// differences between the engine and the reference on them: for each, its
/// name and what each side said.
pub fn replay_queries<S: Store>(make: Make<S>, v: &VectorFile) -> R<(usize, Vec<String>)> {
    let h = Harness::new(make);
    let expected = v.expected.get("commits").and_then(J::as_array).ok_or("no commits in the reply")?;
    let mut diffs = Vec::new();
    let mut checked = 0;
    for (i, (d, clock)) in v.request.commits.iter().enumerate() {
        let _ = h.commit(d, *clock);
        let cq = v.request.query_at(i);
        let want = expected.get(i).ok_or("fewer replies than commits")?;
        let mut check = |kind: &str, name: &str, got: R<J>| {
            checked += 1;
            let exp = want.pointer(&format!("/{kind}/{name}")).cloned().unwrap_or(J::Null);
            match got {
                Ok(g) if g == normal(exp.clone()) => {}
                Ok(g) => diffs.push(format!("{kind}/{name}: engine {g}, reference {exp}")),
                Err(e) => diffs.push(format!("{kind}/{name}: {e}")),
            }
        };
        for e in &cq.queries {
            let name = field(e, "name")?.as_str().unwrap_or_default().to_string();
            check("queries", &name, query_reply(&h.store, e));
        }
        for e in &cq.plan_checks {
            let name = field(e, "name")?.as_str().unwrap_or_default().to_string();
            let exp = want.pointer(&format!("/planChecks/{name}")).cloned().unwrap_or(J::Null);
            check("planChecks", &name, plan_reply(&h.store, e, &exp));
        }
    }
    Ok((checked, diffs))
}

/// Every vector of `testvectors/v2/query/` and `testvectors/v2/regressions/`
/// with a `queries` or `planChecks` entry.
pub fn query_vectors() -> Vec<VectorFile> {
    let v2 = vectors::corpus_v2_dir();
    let mut paths = vectors::vector_paths(&v2.join("query"));
    if v2.join("regressions").is_dir() {
        paths.extend(vectors::vector_paths(&v2.join("regressions")));
    }
    paths
        .iter()
        .map(|p| vectors::read_vector(p).unwrap_or_else(|e| panic!("{e}")))
        .filter(|v| v.request.queries.iter().any(|q| !q.queries.is_empty() || !q.plan_checks.is_empty()))
        .collect()
}

/* ---------- encoders, the inverse of the parsers (task 10.1) ---------- */

pub fn slot_j(s: &Slot) -> J {
    match s {
        Slot::Var(v) => json!({ "var": v }),
        Slot::Term(t) => json!({ "term": term_j(t) }),
        Slot::Any => json!("_"),
    }
}

/// A Match: `_` slots, no shape, no closure and the scope All are left out.
pub fn match_j(m: &Match) -> J {
    let mut o = serde_json::Map::new();
    if let Some(sh) = m.shape {
        o.insert("shape".into(), json!(if sh == Shape::Atom { "atom" } else { "link" }));
    }
    for (k, s) in [("id", &m.id), ("home", &m.home), ("type", &m.ty), ("subject", &m.subject), ("object", &m.object)] {
        if *s != Slot::Any {
            o.insert(k.into(), slot_j(s));
        }
    }
    if m.with_subtypes {
        o.insert("withSubtypes".into(), json!(true));
    }
    if let ScopeRef::Slot(s) = &m.scope {
        o.insert("scope".into(), slot_j(s));
    }
    J::Object(o)
}

fn op_j(op: CmpOp) -> J {
    json!(match op {
        CmpOp::Eq => "eq",
        CmpOp::Ne => "ne",
        CmpOp::Lt => "lt",
        CmpOp::Le => "le",
    })
}

pub fn goal_j(g: &Goal) -> J {
    match g {
        Goal::Match(m) => json!({ "match": match_j(m) }),
        Goal::Cmp(op, a, b) => json!({ "cmp": { "op": op_j(*op), "a": slot_j(a), "b": slot_j(b) } }),
        Goal::Not { locals, body } => {
            json!({ "not": { "locals": locals, "body": body.iter().map(goal_j).collect::<Vec<_>>() } })
        }
        Goal::Scoped(s, body) => {
            json!({ "scoped": { "scope": slot_j(s), "body": body.iter().map(goal_j).collect::<Vec<_>>() } })
        }
        Goal::Call(p, args) => json!({ "call": { "pred": id_j(*p), "args": args.iter().map(slot_j).collect::<Vec<_>>() } }),
    }
}

pub fn query_j(q: &Query) -> J {
    json!({ "answer": q.answer, "body": q.body.iter().map(goal_j).collect::<Vec<_>>() })
}

fn slot_name_j(s: &SlotName) -> J {
    json!(match s {
        SlotName::Home => "home",
        SlotName::Type => "type",
        SlotName::Subject => "subject",
        SlotName::Object => "object",
    })
}

pub fn step_j(s: &Step) -> J {
    match s {
        Step::Match { goal, m, access } => {
            let access = match access {
                Access::Lookup => json!("lookup"),
                Access::Scan(ps) => json!({ "scan": ps.iter().map(slot_name_j).collect::<Vec<_>>() }),
            };
            json!({ "match": { "goal": goal, "match": match_j(m), "access": access } })
        }
        Step::Cmp { goal, op, a, b } => {
            json!({ "cmp": { "goal": goal, "op": op_j(*op), "a": slot_j(a), "b": slot_j(b) } })
        }
        Step::Not { goal, locals, steps } => {
            json!({ "not": { "goal": goal, "locals": locals, "steps": steps.iter().map(step_j).collect::<Vec<_>>() } })
        }
        Step::Call { goal, pred, args, scope } => {
            let scope = match scope {
                ScopeRef::All => J::Null,
                ScopeRef::Slot(s) => slot_j(s),
            };
            json!({ "call": { "goal": goal, "pred": id_j(*pred), "args": args.iter().map(slot_j).collect::<Vec<_>>(), "scope": scope } })
        }
    }
}

pub fn plan_j(p: &Plan) -> J {
    json!({ "answer": p.answer, "steps": p.steps.iter().map(step_j).collect::<Vec<_>>() })
}

/// Arguments, or one Answer, as `[[v, term], ...]`.
pub fn answer_j(a: &Answer) -> J {
    J::Array(a.iter().map(|(v, t)| json!([v, term_j(t)])).collect())
}
