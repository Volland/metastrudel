//! Replay of `testvectors/v1/reasoning/` (add-reasoning task 7.5) through
//! `RoutedReasoner` and the Datalog reasoner, over the in-memory store and
//! `LeanCodec`. The reply shape is `Datalog/Solve.lean`'s
//! ([[tg.md/decisions#The reference answers solves on Datalog only]]).
//!
//! Per solve, the rule base collected through the codec must give the
//! vector's `ruleBase` (the `q:Clause` ids, by `clause_heads`), `routes`,
//! `strata` and `notes`; then the error, or the outcome and the answer set,
//! must be the vector's on both reasoners, and the (predicate, scope) pairs
//! the Datalog engine evaluated must be among the vector's `demanded`. A
//! vector the reference did not run (outcome `not-run`, an SCC routed to
//! lean-elpi) checks the route, the notes and that `RoutedReasoner` with no
//! lean-elpi engine fails with `engine` on the demanded lean-elpi SCC. Step
//! counts are not compared ([[openspec:reasoning#Budget steps]]). The
//! lean-elpi half of the replay is gated (add-reasoning section 6).

use metastrudel_codec::LeanCodec;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::query::Codec;
use metastrudel_core::reason::fragment::{lower, unsafe_head_vars};
use metastrudel_core::reason::route::{notes, route};
use metastrudel_core::reason::stratify::stratify;
use metastrudel_core::reason::{
    rule_base, Budget, BudgetMeter, CancelToken, CollectFailure, FragmentReason, Goal, Note,
    Outcome, ReasonError, Route, RuleBase, Solutions,
};
use metastrudel_core::{Id, OpenStore, ReadView, Scope, Store, Term};
use metastrudel_engine::{route_of, RoutedReasoner};
use metastrudel_reason_datalog::DatalogReasoner;
use metastrudel_core::reason::Reasoner;
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::{self, id_j, parse_as_of, parse_id, parse_term};
use metastrudel_store_mem::MemStore;
use metastrudel_types::{external_under_negation, ViewTyper};
use serde_json::{json, Value as J};
use std::collections::{BTreeSet, HashSet};
use std::sync::Arc;

fn ids_j(l: &[Id]) -> J {
    J::Array(l.iter().map(|&i| id_j(i)).collect())
}

/// `noteWithVars` of `Datalog/Solve.lean`.
fn note_j(rb: &RuleBase, n: &Note) -> J {
    match n {
        Note::Fragment { home, pred, reason } => {
            let mut j = json!({ "note": n.name(), "home": id_j(*home), "pred": id_j(*pred) });
            if *reason == FragmentReason::UnsafeHead {
                let mut vs: Vec<u32> = Vec::new();
                for rc in rb
                    .clauses
                    .iter()
                    .filter(|rc| rc.home == *home && rc.clause.pred == *pred)
                {
                    if let Ok(d) = lower(rc.home, &rc.clause) {
                        for v in unsafe_head_vars(&d) {
                            if !vs.contains(&v) {
                                vs.push(v);
                            }
                        }
                    }
                }
                j["vars"] = json!(vs);
            }
            j
        }
        Note::FlounderingRisk { home, pred, vars } => {
            json!({ "note": n.name(), "home": id_j(*home), "pred": id_j(*pred), "vars": vars })
        }
        Note::NotStratified(c) => json!({ "note": n.name(), "cycle": ids_j(c) }),
        Note::ForeignClause { home, pred, clause } => {
            json!({ "note": n.name(), "home": id_j(*home), "pred": id_j(*pred), "clause": id_j(*clause) })
        }
        Note::TypingClauseIgnored { home, clause } => {
            json!({ "note": n.name(), "home": id_j(*home), "clause": id_j(*clause) })
        }
    }
}

fn routes_j(rs: &[(Vec<Id>, Route)]) -> J {
    J::Array(
        rs.iter()
            .map(|(c, r)| json!({ "scc": ids_j(c), "route": r.name() }))
            .collect(),
    )
}

/// The ids of the collected `q:Clause`s, sorted: per (home, predicate) of
/// the rule base, the stored clauses of that home whose head Calls it.
fn rule_base_ids(rb: &RuleBase, codec: &dyn Codec) -> J {
    let pairs: BTreeSet<(Id, Id)> = rb
        .clauses
        .iter()
        .map(|rc| (rc.home, rc.clause.pred))
        .collect();
    let mut ids: Vec<Id> = Vec::new();
    for (home, pred) in pairs {
        let mut es: Vec<_> = rb
            .elements
            .iter()
            .filter(|e| e.home == home)
            .cloned()
            .collect();
        es.sort_by_key(|e| e.id);
        let heads = codec
            .clause_heads(home, &es)
            .expect("the heads of a collected home read");
        ids.extend(
            heads
                .into_iter()
                .filter(|(_, p)| *p == pred)
                .map(|(c, _)| c),
        );
    }
    ids.sort();
    ids.dedup();
    ids_j(&ids)
}

/// `strata` of the reply: the strata of the `datalog` SCCs' clauses.
fn strata_j(rb: &RuleBase, routes: &[(Vec<Id>, Route)]) -> J {
    let dl: Vec<Id> = routes
        .iter()
        .filter(|(_, r)| *r == Route::Datalog)
        .flat_map(|(c, _)| c.iter().copied())
        .collect();
    let program: Vec<_> = rb
        .program()
        .into_iter()
        .filter(|c| dl.contains(&c.head))
        .collect();
    match stratify(&program) {
        Ok(s) => J::Array(
            s.iter()
                .map(|st| J::Array(st.iter().map(|c| ids_j(c)).collect()))
                .collect(),
        ),
        Err(_) => J::Null,
    }
}

/// The reply's `error` for a reasoning error (the `engine` code and clause
/// are checked against the message separately).
fn error_j(e: &ReasonError) -> J {
    match e {
        ReasonError::UnknownPredicate(p) => json!({ "unknown-predicate": id_j(*p) }),
        ReasonError::Arity { pred, got, .. } => {
            json!({ "arity": { "pred": id_j(*pred), "args": got } })
        }
        ReasonError::ExternalUnderNegation { pred, ty } => {
            json!({ "external-under-negation": { "pred": id_j(*pred), "type": id_j(*ty) } })
        }
        e => json!({ e.kind(): e.to_string() }),
    }
}

fn outcome_name(o: &Outcome) -> &'static str {
    match o {
        Outcome::Complete => "complete",
        Outcome::Truncated => "truncated",
        Outcome::Exhausted => "exhausted",
        Outcome::Cancelled => "cancelled",
        Outcome::Failed(_) => "failed",
    }
}

fn answer_set(a: &[Vec<Term>]) -> BTreeSet<String> {
    a.iter()
        .map(|t| J::Array(t.iter().map(vectors::term_j).collect()).to_string())
        .collect()
}

fn expected_set(j: &J) -> BTreeSet<String> {
    j.as_array()
        .into_iter()
        .flatten()
        .map(|a| a.to_string())
        .collect()
}

/// Compare one reasoner's result with the expected reply.
fn compare(who: &str, got: &Result<Solutions, ReasonError>, want: &J) -> Result<(), String> {
    if let Some(e) = want.get("error") {
        let Err(g) = got else {
            return Err(format!("{who}: expected the error {e}, got {got:?}"));
        };
        if let Some(engine) = e.get("engine") {
            let code = engine["code"].as_str().unwrap_or("");
            let at = parse_id(&engine["at"]).map(|x| format!("{x:?}"));
            let msg = g.to_string();
            if g.kind() != "engine" || !msg.contains(code) || at.is_ok_and(|a| !msg.contains(&a)) {
                return Err(format!(
                    "{who}: expected the engine error {engine}, got {msg}"
                ));
            }
            return Ok(());
        }
        if &error_j(g) != e {
            return Err(format!("{who}: expected the error {e}, got {}", error_j(g)));
        }
        return Ok(());
    }
    let s = got.as_ref().map_err(|e| {
        format!(
            "{who}: expected outcome {}, got the error {e}",
            want["outcome"]
        )
    })?;
    if outcome_name(&s.outcome) != want["outcome"] {
        return Err(format!(
            "{who}: outcome {:?}, expected {}",
            s.outcome, want["outcome"]
        ));
    }
    let (g, w) = (answer_set(&s.answers), expected_set(&want["answers"]));
    if g != w || g.len() != s.answers.len() {
        return Err(format!(
            "{who}: answers {g:?} (returned {}), expected {w:?}",
            s.answers.len()
        ));
    }
    Ok(())
}

/// Replay one vector; the failures, one line each.
fn replay(path: &std::path::Path, codec: &Arc<LeanCodec>, counts: &mut [usize; 5]) -> Vec<String> {
    let raw: J = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let v = vectors::read_vector(path).unwrap();
    let mut fails = Vec::new();
    let h = Harness::new(&|clock| {
        <MemStore as OpenStore>::open(clock, vectors::hash_named(&v.request.hash).unwrap())
    });
    for (i, (d, t)) in v.request.commits.iter().enumerate() {
        let ok = h.commit(d, *t).is_ok();
        let want = raw["expected"]["commits"][i]
            .pointer("/result/ok")
            .is_some();
        if ok != want {
            fails.push(format!("commit {i}: accepted {ok}, expected {want}"));
        }
    }
    let routed = RoutedReasoner::new().with_codec(codec.clone());
    for q in raw["request"]["solves"].as_array().unwrap() {
        let name = q["name"].as_str().unwrap();
        let want = &raw["expected"]["solves"][name];
        let mut fail = |m: String| fails.push(format!("solve {name}: {m}"));
        let pred = parse_id(&q["goal"]["pred"]).unwrap();
        let args: Vec<Slot> = q["goal"]["args"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| match a.get("var") {
                Some(i) => Slot::Var(i.as_u64().unwrap() as u32),
                None => Slot::Term(parse_term(&a["term"]).unwrap()),
            })
            .collect();
        let goal = Goal { pred, args };
        let scope = q
            .get("scope")
            .map_or(Scope::All, |s| Scope::Ctx(parse_id(s).unwrap()));
        let steps = q
            .get("stepLimit")
            .and_then(|s| s.as_str())
            .map_or(1_000_000, |s| s.parse().unwrap());
        let at = vectors::resolve(h.store.last_commit(), &parse_as_of(&q["asOf"]).unwrap())
            .expect("a resolvable as-of");
        let view = h.store.view(at).unwrap();
        let meter = || {
            BudgetMeter::new(Budget {
                steps,
                ..Budget::default()
            })
        };
        let solved = routed.solve_goal(&goal, scope, &view, &meter(), &CancelToken::new());

        let rb = match rule_base(&view, codec.as_ref(), goal.clause()) {
            Ok(rb) => rb,
            Err(CollectFailure::Error(e)) => {
                if let Err(m) = compare("collection", &Err(e), want) {
                    fail(m);
                }
                if let Err(m) = compare("RoutedReasoner", &solved, want) {
                    fail(m);
                }
                counts[2] += 1;
                continue;
            }
            Err(CollectFailure::Failed(f)) => {
                fail(format!("store fault while collecting: {f:?}"));
                continue;
            }
        };
        let routes = route(&rb);
        let head = json!({
            "ruleBase": rule_base_ids(&rb, codec.as_ref()),
            "routes": routes_j(&routes),
            "strata": strata_j(&rb, &routes),
            "notes": J::Array(notes(&rb).iter().map(|n| note_j(&rb, n)).collect()),
        });
        for k in ["ruleBase", "routes", "strata", "notes"] {
            if head[k] != want[k] {
                fail(format!("{k}: {}, expected {}", head[k], want[k]));
            }
        }
        if let Ok(s) = &solved {
            if routes_j(&s.routes) != want["routes"] {
                fail(format!("RoutedReasoner routes {:?}", s.routes));
            }
        }

        if want["outcome"] == "not-run" {
            counts[1] += 1;
            if want.get("notRun").is_some() {
                // an SCC routes to lean-elpi; a goal-collected rule base reaches it from the goal's SCC
                if route_of(&routes, pred) != Route::LeanElpi {
                    fail("not run by the reference, but the goal's SCC routes to datalog".into());
                }
                match &solved {
                    Err(ReasonError::Engine(m)) if m.contains("lean-elpi") => {}
                    other => fail(format!("RoutedReasoner without lean-elpi: {other:?}")),
                }
                // with lean-elpi configured the router runs it: the same answers as everything on lean-elpi
                let with_elpi = RoutedReasoner::new()
                    .with_lean_elpi(Arc::new(ElpiReasoner::new().expect("the reasoner starts")))
                    .solve(&rb, &goal, scope, &view, &meter(), &CancelToken::new());
                let none = RuleBase::from_clauses(rb.goal.clone(), vec![]);
                let dl = DatalogReasoner::new(Arc::new(ViewTyper::new()));
                let calls = metastrudel_engine::DatalogCalls::new(&dl, &none);
                let all = ElpiReasoner::new().unwrap().forced().solve_with(&rb, &goal, scope, &view, &meter(), &CancelToken::new(), Some(&calls));
                match (&with_elpi, &all) {
                    (Ok(a), Ok(b)) if a.outcome == Outcome::Complete && b.outcome == Outcome::Complete => {
                        if answer_set(&a.answers) != answer_set(&b.answers) {
                            fail("routed with lean-elpi and all on lean-elpi answer differently".into());
                        }
                    }
                    (Ok(_), Ok(_)) => {}
                    (Err(a), Err(b)) if a.kind() == b.kind() => {}
                    other => fail(format!("lean-elpi on a not-run vector: {other:?}")),
                }
                counts[3] += 1;
            }
            continue;
        }
        counts[0] += 1;
        if let Err(m) = compare("RoutedReasoner", &solved, want) {
            fail(m);
        }
        let datalog = DatalogReasoner::new(Arc::new(ViewTyper::new())).with_ext_check(Arc::new(
            |rb: &RuleBase, v: &dyn ReadView| external_under_negation(rb, v),
        ));
        let direct = datalog.solve_stats(&rb, &goal, scope, &view, &meter(), &CancelToken::new());
        if let Err(m) = compare("DatalogReasoner", &direct.clone().map(|(s, _)| s), want) {
            fail(m);
        }
        // the lean-elpi half: every SCC forced there; equal answers where it completes, a subset where it does not
        // (a goal that is the builtin `of` itself has no clause to run; the builtin is the Datalog engine's)
        if want["outcome"] == "complete" && want.get("error").is_none() && pred != metastrudel_core::query::engine::builtin::OF {
            let elpi = ElpiReasoner::new().unwrap().forced();
            let budget = BudgetMeter::new(Budget { steps: 20_000, ..Budget::default() });
            // `of` still goes to the Datalog engine, through `metastrudel.call`
            let none = RuleBase::from_clauses(rb.goal.clone(), vec![]);
            let calls = metastrudel_engine::DatalogCalls::new(&datalog, &none);
            match elpi.solve_with(&rb, &goal, scope, &view, &budget, &CancelToken::new(), Some(&calls)) {
                Ok(e) => {
                    let (got, wanted) = (answer_set(&e.answers), expected_set(&want["answers"]));
                    match e.outcome {
                        Outcome::Complete if got != wanted => fail(format!("lean-elpi: {got:?}, expected {wanted:?}")),
                        Outcome::Exhausted if !got.is_subset(&wanted) => {
                            fail(format!("lean-elpi's partial answers {got:?} are not in {wanted:?}"))
                        }
                        Outcome::Complete | Outcome::Exhausted => {}
                        o => fail(format!("lean-elpi outcome {o:?}")),
                    }
                    counts[4] += 1;
                }
                // a goal over a predicate the vector gives no clause (an error vector) or an `of` goal
                Err(ReasonError::UnknownPredicate(_) | ReasonError::Arity { .. }) => {}
                Err(e) => fail(format!("lean-elpi forced: {e:?}")),
            }
        }
        if let (Ok((_, stats)), Some(d)) = (&direct, want.get("demanded")) {
            let demanded: HashSet<String> = d
                .as_array()
                .unwrap()
                .iter()
                .map(|x| x.to_string())
                .collect();
            for (p, s) in &stats.evaluated {
                let sc = match s {
                    Scope::All => json!("all"),
                    Scope::Ctx(m) => id_j(*m),
                };
                let pair = json!({ "scope": sc, "pred": id_j(*p) });
                if !demanded.contains(&pair.to_string()) {
                    fail(format!(
                        "evaluated {pair}, which the reference does not demand"
                    ));
                }
            }
        }
    }
    fails
}

// @tg: verifies:: [[openspec:reasoning#Reasoning test vectors#Corpus replay]] {level: differential}
#[test]
fn reasoning_vectors_replay_on_the_routed_reasoner() {
    let codec = Arc::new(LeanCodec::new().expect("the Lean pool starts"));
    let paths = vectors::vector_paths(&vectors::corpus_dir().join("reasoning"));
    assert_eq!(paths.len(), 45, "the reasoning corpus");
    let mut failures = Vec::new();
    // evaluated, not run by the reference (lean-elpi), collection errors
    let mut counts = [0usize; 5];
    for p in &paths {
        for f in replay(p, &codec, &mut counts) {
            failures.push(format!(
                "{}: {f}",
                p.strip_prefix(vectors::corpus_dir()).unwrap_or(p).display()
            ));
        }
    }
    eprintln!(
        "reasoning vectors: {} files; solves: {} evaluated, {} not run ({} on lean-elpi), {} collection errors, {} replayed on lean-elpi",
        paths.len(),
        counts[0],
        counts[1],
        counts[3],
        counts[2],
        counts[4]
    );
    assert!(
        failures.is_empty(),
        "{} failures:\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert!(
        counts[0] > 0 && counts[1] > 0 && counts[2] > 0 && counts[3] > 0 && counts[4] > 0,
        "{counts:?}"
    );
}
