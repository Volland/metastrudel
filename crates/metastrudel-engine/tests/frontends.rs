//! End-to-end integration tests for unstored SPARQL & Cypher execution, time travel,
//! storing, modifiers and outcome handling (tasks 7.4, 7.6, 7.7).

use metastrudel_codec::q;
use metastrudel_core::identity::{blake3, content_id, key_link_id, KeyEntry};
use metastrudel_core::kernel::Op;
use metastrudel_core::prelude;
use metastrudel_core::store::{NoopChecker, OpenDurable, OpenStore, Store, WriteTx};
use metastrudel_store_redb::RedbStore;
use metastrudel_core::types::{AsOf, Id, NewElement, Scope, Term, Value};
use metastrudel_core::vocab::{Q_LIBRARY, Q_NAME};
use metastrudel_engine::frontend::{
    run_compiled, run_frontend, stream_compiled, FrontendOutput, FrontendRunError, FrontendRunOptions, StreamEnd,
};
use metastrudel_frontends::rows::{accessed_keys, FrontendNote};
use metastrudel_query::Outcome;
use metastrudel_frontends::{Compiled, Lang, RunErrorKind, SparqlFrontend};
use metastrudel_id::SystemClock;
use metastrudel_store_mem::{commit, MemStore};
use serde_json::json;
use smol_str::SmolStr;
use std::ops::ControlFlow;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Instant;

fn atom(id: u128, home: Id, ty: Id) -> NewElement {
    NewElement { id: Id(id), home, ty, link: None, valid: None }
}

fn link(id: u128, home: Id, ty: Id, subj: Id, obj: Term) -> NewElement {
    NewElement { id: Id(id), home, ty, link: Some((subj, obj)), valid: None }
}

fn qname(home: Id, symbol: &str, target: Id) -> Vec<NewElement> {
    let es = [
        KeyEntry { ty: q::SYMBOL, object: Term::Val(Value::Str(symbol.into())), subs: vec![] },
        KeyEntry { ty: q::TARGET, object: Term::Ref(target), subs: vec![] },
    ];
    let n = content_id(blake3, home, Q_NAME, &es);
    let mut out = vec![NewElement { id: n, home, ty: Q_NAME, link: None, valid: None }];
    for e in es {
        out.push(NewElement {
            id: key_link_id(blake3, n, &e),
            home,
            ty: e.ty,
            link: Some((n, e.object.clone())),
            valid: None,
        });
    }
    out
}

fn commit_ops(store: &MemStore, ops: Vec<Op>) {
    let mut tx = store.write().unwrap();
    for op in ops {
        match op {
            Op::Assert(e) => tx.put(e),
            Op::Retract(id) => tx.retract(id),
        }
    }
    commit(tx, &NoopChecker).expect("commit succeeds");
}

struct GraphFixture {
    store: MemStore,
    lib: Id,
    alice: Id,
    bob: Id,
    carol: Id,
    age_ty: Id,
    t1: i64,
}

fn build_fixture() -> GraphFixture {
    let store = MemStore::open(Arc::new(SystemClock), blake3);
    let lib = Id(80_100);
    let person = Id(80_200);
    let knows = Id(80_201);
    let name_ty = Id(80_202);
    let age_ty = Id(80_203);
    let alice = Id(81_001);
    let bob = Id(81_002);
    let carol = Id(81_003);

    let mut ops = vec![
        Op::Assert(atom(lib.0, prelude::ROOT, Q_LIBRARY)),
        Op::Assert(atom(person.0, prelude::ROOT, prelude::TYPE)),
        Op::Assert(atom(knows.0, prelude::ROOT, prelude::LINK_TYPE)),
        Op::Assert(atom(name_ty.0, prelude::ROOT, prelude::ATTRIBUTE)),
        Op::Assert(atom(age_ty.0, prelude::ROOT, prelude::ATTRIBUTE)),
        // Data at t1: alice (age 30) knows bob (age 15); carol has no age
        Op::Assert(atom(alice.0, prelude::ROOT, person)),
        Op::Assert(atom(bob.0, prelude::ROOT, person)),
        Op::Assert(atom(carol.0, prelude::ROOT, person)),
        Op::Assert(link(82_001, prelude::ROOT, knows, alice, Term::Ref(bob))),
        Op::Assert(link(82_002, prelude::ROOT, name_ty, alice, Term::Val(Value::Str(SmolStr::new("Alice"))))),
        Op::Assert(link(82_003, prelude::ROOT, name_ty, bob, Term::Val(Value::Str(SmolStr::new("Bob"))))),
        Op::Assert(link(82_004, prelude::ROOT, age_ty, alice, Term::Val(Value::Int(30)))),
        Op::Assert(link(82_005, prelude::ROOT, age_ty, bob, Term::Val(Value::Int(15)))),
    ];
    for (sym, target) in [
        ("Person", person),
        ("knows", knows),
        ("name", name_ty),
        ("age", age_ty),
        ("alice", alice),
        ("bob", bob),
        ("carol", carol),
    ] {
        ops.extend(qname(lib, sym, target).into_iter().map(Op::Assert));
    }
    commit_ops(&store, ops);
    let t1 = store.last_commit();

    // Commit at t2: carol gets age 25
    commit_ops(
        &store,
        vec![Op::Assert(link(82_006, prelude::ROOT, age_ty, carol, Term::Val(Value::Int(25))))],
    );

    GraphFixture { store, lib, alice, bob, carol, age_ty, t1 }
}

// @tg: verifies:: [[openspec:frontends#Front-end queries run unstored#Compile and run commit nothing]] {level: integration}
// @tg: verifies:: [[openspec:frontends#Front-end queries run unstored#Unstored run as of the past]] {level: integration}
// @tg: verifies:: [[openspec:frontends#Requests carry scope and time#Time travel]] {level: integration}
#[test]
fn unstored_sparql_and_cypher_run_with_time_travel_and_zero_commits() {
    let f = build_fixture();
    let before = f.store.last_commit();
    let _ = f.age_ty;

    // 1. SPARQL SELECT with OPTIONAL + ORDER BY at Now (carol has age 25)
    let now_view = f.store.view(AsOf::Now).unwrap();
    let out = run_frontend(
        Lang::Sparql,
        "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } } ORDER BY ?a",
        f.lib,
        Scope::All,
        &now_view,
        FrontendRunOptions::default(),
    )
    .expect("SPARQL query runs unstored");
    let FrontendOutput::Rows { rows, .. } = &out else { panic!("expected Rows") };
    assert_eq!(
        rows,
        &vec![
            vec![Some(Term::Ref(f.bob)), Some(Term::Val(Value::Int(15)))],
            vec![Some(Term::Ref(f.carol)), Some(Term::Val(Value::Int(25)))],
            vec![Some(Term::Ref(f.alice)), Some(Term::Val(Value::Int(30)))],
        ]
    );

    // 2. Time travel: same query as of t1 (carol's age is unbound -> SPARQL puts unbound first!)
    let past_view = f.store.view(AsOf::Tx(f.t1)).unwrap();
    let past_out = run_frontend(
        Lang::Sparql,
        "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } } ORDER BY ?a",
        f.lib,
        Scope::All,
        &past_view,
        FrontendRunOptions::default(),
    )
    .expect("past SPARQL query runs unstored");
    let FrontendOutput::Rows { rows: past_rows, .. } = &past_out else { panic!("expected Rows") };
    assert_eq!(
        past_rows,
        &vec![
            vec![Some(Term::Ref(f.carol)), None],
            vec![Some(Term::Ref(f.bob)), Some(Term::Val(Value::Int(15)))],
            vec![Some(Term::Ref(f.alice)), Some(Term::Val(Value::Int(30)))],
        ]
    );

    // 3. SPARQL ASK
    let ask_out = run_frontend(
        Lang::Sparql,
        "ASK { ms:alice ms:knows ms:bob }",
        f.lib,
        Scope::All,
        &now_view,
        FrontendRunOptions::default(),
    )
    .expect("SPARQL ASK runs");
    assert_eq!(ask_out.to_json(), json!({"head": {}, "boolean": true}));

    // 4. Cypher MATCH + property access + ORDER BY + LIMIT
    let cy_out = run_frontend(
        Lang::Cypher,
        "MATCH (p:Person) RETURN p, p.age ORDER BY p.age DESC LIMIT 2",
        f.lib,
        Scope::All,
        &now_view,
        FrontendRunOptions::default(),
    )
    .expect("Cypher query runs unstored");
    let FrontendOutput::Rows { rows: cy_rows, .. } = &cy_out else { panic!("expected Rows") };
    assert_eq!(
        cy_rows,
        &vec![
            vec![Some(Term::Ref(f.alice)), Some(Term::Val(Value::Int(30)))],
            vec![Some(Term::Ref(f.carol)), Some(Term::Val(Value::Int(25)))],
        ]
    );

    // Zero commits happened across all 4 unstored runs!
    assert_eq!(f.store.last_commit(), before);

    // 5. Explicit store_compiled makes one commit
    let sp = SparqlFrontend::new().unwrap();
    let compiled = sp
        .compile_request("SELECT ?x WHERE { ?x a ms:Person }", f.lib, &now_view)
        .unwrap();
    let (_, els) = sp.store_compiled(&compiled, f.lib).unwrap();
    commit_ops(&f.store, els.into_iter().map(Op::Assert).collect());
    assert!(f.store.last_commit() > before);
}

// @tg: verifies:: [[openspec:frontends#Results carry the run outcome#Exhausted solve is an error, not false]] {level: integration}
// @tg: verifies:: [[openspec:frontends#Requests carry run budgets#Step limit of the request ends the run]] {level: integration}
#[test]
fn exhausted_budget_returns_outcome_error_not_ask_false() {
    let f = build_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    let opts = FrontendRunOptions {
        step_limit: Some(1),
        ..Default::default()
    };
    let err = run_frontend(
        Lang::Sparql,
        "ASK { ?x a ms:Person . ?x ms:knows ?y }",
        f.lib,
        Scope::All,
        &view,
        opts,
    )
    .expect_err("exhausted step budget must be a run error, not ASK false");
    match err {
        FrontendRunError::Run(r) => {
            assert_eq!(r.kind, RunErrorKind::Outcome);
            assert_eq!(r.outcome.as_deref(), Some("exhausted"));
        }
        other => panic!("expected RunError(Outcome::exhausted), got {other:?}"),
    }
}

// @tg: verifies:: [[openspec:frontends#Results carry the run outcome]] {level: integration}
// @tg: verifies:: [[openspec:frontends#Requests carry run budgets#Step limit of the request ends the run]] {level: integration}
#[test]
fn exhausted_budget_returns_outcome_error_on_lean_elpi_too() {
    let f = build_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    let opts = FrontendRunOptions { step_limit: Some(1), lean_elpi: true, ..Default::default() };
    let err = run_frontend(
        Lang::Sparql,
        "ASK { ?x a ms:Person . ?x ms:knows ?y }",
        f.lib,
        Scope::All,
        &view,
        opts,
    )
    .expect_err("exhausted step budget must be a run error, not ASK false");
    match err {
        FrontendRunError::Run(r) => {
            assert_eq!(r.kind, RunErrorKind::Outcome);
            assert_eq!(r.outcome.as_deref(), Some("exhausted"));
        }
        other => panic!("expected RunError(Outcome::exhausted), got {other:?}"),
    }
}

// @tg: verifies:: [[openspec:frontends#Results carry the run outcome]] {level: integration}
#[test]
fn both_engines_give_the_same_rows_for_the_fixture_queries() {
    let f = build_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    let cases: [(Lang, &str); 3] = [
        (Lang::Sparql, "SELECT ?x WHERE { ?x a ms:Person . ?x ms:knows ?y }"),
        (Lang::Sparql, "ASK { ?x a ms:Person . ?x ms:knows ?y }"),
        (Lang::Cypher, "MATCH (x:Person)-[:knows]->(y) RETURN x"),
    ];
    for (lang, q) in cases {
        let run = |lean_elpi: bool| {
            run_frontend(
                lang,
                q,
                f.lib,
                Scope::All,
                &view,
                FrontendRunOptions { lean_elpi, ..Default::default() },
            )
            .unwrap_or_else(|e| panic!("{q} (lean_elpi {lean_elpi}): {e:?}"))
            .to_json()
        };
        assert_eq!(run(false), run(true), "{q}");
    }
}

#[test]
fn sparql_and_cypher_modifiers_agree_on_second_store_redb() {
    let mem = build_fixture();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("store.redb");
    let (redb, _) = RedbStore::open(
        &path,
        Arc::new(SystemClock),
        blake3,
    )
    .expect("open RedbStore");

    let lib = Id(80_100);
    let person = Id(80_200);
    let knows = Id(80_201);
    let name_ty = Id(80_202);
    let age_ty = Id(80_203);
    let alice = Id(81_001);
    let bob = Id(81_002);
    let carol = Id(81_003);

    let mut ops = vec![
        atom(lib.0, prelude::ROOT, Q_LIBRARY),
        atom(person.0, prelude::ROOT, prelude::TYPE),
        atom(knows.0, prelude::ROOT, prelude::LINK_TYPE),
        atom(name_ty.0, prelude::ROOT, prelude::ATTRIBUTE),
        atom(age_ty.0, prelude::ROOT, prelude::ATTRIBUTE),
        atom(alice.0, prelude::ROOT, person),
        atom(bob.0, prelude::ROOT, person),
        atom(carol.0, prelude::ROOT, person),
        link(82_001, prelude::ROOT, knows, alice, Term::Ref(bob)),
        link(82_002, prelude::ROOT, name_ty, alice, Term::Val(Value::Str(SmolStr::new("Alice")))),
        link(82_003, prelude::ROOT, name_ty, bob, Term::Val(Value::Str(SmolStr::new("Bob")))),
        link(82_004, prelude::ROOT, age_ty, alice, Term::Val(Value::Int(30))),
        link(82_005, prelude::ROOT, age_ty, bob, Term::Val(Value::Int(15))),
        link(82_006, prelude::ROOT, age_ty, carol, Term::Val(Value::Int(25))),
    ];
    for (sym, target) in [
        ("Person", person),
        ("knows", knows),
        ("name", name_ty),
        ("age", age_ty),
        ("alice", alice),
        ("bob", bob),
        ("carol", carol),
    ] {
        ops.extend(qname(lib, sym, target));
    }
    {
        let mut tx = redb.write().unwrap();
        for n in ops {
            tx.put(n);
        }
        metastrudel_core::kernel::commit(tx, &NoopChecker).expect("redb fixture commits");
    }

    let mem_view = mem.store.view(AsOf::Now).unwrap();
    let redb_view = redb.view(AsOf::Now).unwrap();

    for (lang, q) in [
        (Lang::Sparql, "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } } ORDER BY DESC(?a) OFFSET 1 LIMIT 2"),
        (Lang::Sparql, "ASK { ms:alice ms:knows ms:bob }"),
        (Lang::Cypher, "MATCH (p:Person) RETURN p, p.age ORDER BY p.age ASC SKIP 1 LIMIT 2"),
    ] {
        let a = run_frontend(lang, q, lib, Scope::All, &mem_view, FrontendRunOptions::default()).unwrap();
        let b = run_frontend(lang, q, lib, Scope::All, &redb_view, FrontendRunOptions::default()).unwrap();
        assert_eq!(a.to_json(), b.to_json(), "MemStore and RedbStore must agree on {q}");
    }
}

/// A view whose scans fail with a store fault after `after` results; `Sync`, so it
/// can be run by `run_compiled`.
struct FaultyView<V> {
    inner: V,
    after: usize,
}

impl<V: metastrudel_core::ReadView> metastrudel_core::Stats for FaultyView<V> {
    fn versions(&self) -> u64 {
        self.inner.versions()
    }
    fn estimate(&self, p: &metastrudel_core::ScanPattern) -> u64 {
        self.inner.estimate(p)
    }
    fn distinct(&self, key: metastrudel_core::IndexKey) -> u64 {
        self.inner.distinct(key)
    }
}

impl<V: metastrudel_core::ReadView> metastrudel_core::ReadView for FaultyView<V> {
    fn as_of(&self) -> AsOf {
        self.inner.as_of()
    }
    fn get(
        &self,
        id: Id,
    ) -> Result<Option<metastrudel_core::Element>, metastrudel_core::StoreError> {
        if self.after == 0 {
            return Err(injected());
        }
        self.inner.get(id)
    }
    fn scan<'a>(&'a self, p: &metastrudel_core::ScanPattern) -> metastrudel_core::Scan<'a> {
        let mut inner = self.inner.scan(p);
        let mut n = 0;
        let mut failed = false;
        Box::new(std::iter::from_fn(move || {
            if failed {
                return None;
            }
            if n == self.after {
                failed = true;
                return Some(Err(injected()));
            }
            let r = inner.next()?;
            if r.is_ok() {
                n += 1;
            }
            Some(r)
        }))
    }
}

fn injected() -> metastrudel_core::StoreError {
    metastrudel_core::StoreError::Storage {
        op: "read",
        cause: "injected".into(),
        applied: metastrudel_core::Applied::No,
    }
}

// @tg: verifies:: [[openspec:frontends#Results carry the run outcome#Store fault ends the run]] {level: integration}
#[test]
fn store_fault_returns_failed_outcome_error_without_rows_or_boolean() {
    for lean_elpi in [false, true] {
        store_fault_outcomes(lean_elpi);
    }
}

fn store_fault_outcomes(lean_elpi: bool) {
    let f = build_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    let cases: [(Lang, &str); 3] = [
        (Lang::Sparql, "SELECT ?x WHERE { ?x a ms:Person . ?x ms:knows ?y }"),
        (Lang::Sparql, "ASK { ?x a ms:Person . ?x ms:knows ?y }"),
        (Lang::Cypher, "MATCH (x:Person)-[:knows]->(y) RETURN x"),
    ];
    for (lang, q) in cases {
        // Compile on the healthy view, then run on views that fail after 0..4 reads.
        let compiled = match lang {
            Lang::Sparql => SparqlFrontend::new().unwrap().compile_request(q, f.lib, &view),
            Lang::Cypher => metastrudel_frontends::CypherFrontend::new()
                .unwrap()
                .compile_request(q, f.lib, &view),
        }
        .unwrap();
        let healthy = run_compiled(
            compiled.clone(),
            f.lib,
            Scope::All,
            &view,
            FrontendRunOptions { lean_elpi, ..Default::default() },
        )
        .unwrap();
        let mut saw_failed = false;
        for after in 0..4 {
            let faulty = FaultyView { inner: f.store.view(AsOf::Now).unwrap(), after };
            match run_compiled(
                compiled.clone(),
                f.lib,
                Scope::All,
                &faulty,
                FrontendRunOptions { lean_elpi, ..Default::default() },
            ) {
                // A fault must never be turned into an answer: success only if the
                // run read nothing past the fault and matches the healthy result.
                Ok(out) => assert_eq!(out.to_json(), healthy.to_json(), "{q} after {after} (lean_elpi {lean_elpi})"),
                Err(FrontendRunError::Run(r)) => {
                    assert_eq!(r.kind, RunErrorKind::Outcome, "{q} after {after} (lean_elpi {lean_elpi})");
                    assert_eq!(r.outcome.as_deref(), Some("failed"), "{q} after {after} (lean_elpi {lean_elpi})");
                    saw_failed = true;
                }
                Err(other) => panic!("{q} after {after}: unexpected {other:?}"),
            }
        }
        assert!(saw_failed, "no injected fault surfaced as a failed outcome for {q} (lean_elpi {lean_elpi})");
    }
}

// @tg: verifies:: [[openspec:frontends#Translations are safe Datalog#OPTIONAL with a filter routes to Datalog]] {level: integration}
#[test]
fn optional_with_a_filter_routes_to_datalog_without_floundering_notes() {
    use metastrudel_core::reason::route::{notes, route, Route};
    use metastrudel_core::reason::{RClause, RuleBase};

    let f = build_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();
    let compiled = sp
        .compile_request(
            "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a FILTER(?a > 17) } }",
            f.lib,
            &view,
        )
        .unwrap();
    let clauses: Vec<RClause> = compiled
        .program
        .clauses
        .iter()
        .cloned()
        .map(|clause| RClause { clause, home: f.lib })
        .collect();
    let rb = RuleBase::from_clauses(metastrudel_frontends::query_clause(&compiled), clauses);
    let routes = route(&rb);
    assert!(!routes.is_empty());
    assert!(routes.iter().all(|(_, r)| *r == Route::Datalog), "{routes:?}");
    assert!(notes(&rb).iter().all(|n| n.name() != "floundering-risk"), "{:?}", notes(&rb));
}

// @tg: verifies:: [[openspec:frontends#Names resolve to one Element#Names resolve in the home library]] {level: integration}
#[test]
fn names_resolve_in_the_home_library_only() {
    let store = MemStore::open(Arc::new(SystemClock), blake3);
    let (lib, team7) = (Id(80_100), Id(80_300));
    let (p1, p2) = (Id(80_200), Id(80_201));
    let (a1, a2) = (Id(81_001), Id(81_002));
    let mut ops = vec![
        Op::Assert(atom(lib.0, prelude::ROOT, Q_LIBRARY)),
        Op::Assert(atom(team7.0, prelude::ROOT, prelude::CONTEXT)),
        Op::Assert(atom(p1.0, prelude::ROOT, prelude::TYPE)),
        Op::Assert(atom(p2.0, prelude::ROOT, prelude::TYPE)),
        Op::Assert(atom(a1.0, team7, p1)),
        Op::Assert(atom(a2.0, team7, p2)),
    ];
    // `Person` in lib targets P1, and `Person` in team7 targets P2
    ops.extend(qname(lib, "Person", p1).into_iter().map(Op::Assert));
    ops.extend(qname(team7, "Person", p2).into_iter().map(Op::Assert));
    commit_ops(&store, ops);
    let view = store.view(AsOf::Now).unwrap();
    let out = run_frontend(
        Lang::Cypher,
        "MATCH (p:Person) RETURN p",
        lib,
        Scope::Ctx(team7),
        &view,
        FrontendRunOptions::default(),
    )
    .expect("no ambiguous-name error");
    let FrontendOutput::Rows { rows, .. } = out else { panic!("expected rows") };
    assert_eq!(rows, vec![vec![Some(Term::Ref(a1))]], "the label resolves to P1");
}

/* ---------- budgets, streaming and notes of a front-end run (complete-frontend-runs) ---------- */

/// A view that counts the versions its scans give, and fails once it gave `fail_after`.
struct CountingView<V> {
    inner: V,
    given: AtomicUsize,
    fail_after: usize,
}

impl<V> CountingView<V> {
    fn new(inner: V, fail_after: usize) -> Self {
        CountingView { inner, given: AtomicUsize::new(0), fail_after }
    }
    fn given(&self) -> usize {
        self.given.load(Ordering::SeqCst)
    }
}

impl<V: metastrudel_core::ReadView> metastrudel_core::Stats for CountingView<V> {
    fn versions(&self) -> u64 {
        self.inner.versions()
    }
    fn estimate(&self, p: &metastrudel_core::ScanPattern) -> u64 {
        self.inner.estimate(p)
    }
    fn distinct(&self, key: metastrudel_core::IndexKey) -> u64 {
        self.inner.distinct(key)
    }
}

impl<V: metastrudel_core::ReadView> metastrudel_core::ReadView for CountingView<V> {
    fn as_of(&self) -> AsOf {
        self.inner.as_of()
    }
    fn get(&self, id: Id) -> Result<Option<metastrudel_core::Element>, metastrudel_core::StoreError> {
        self.inner.get(id)
    }
    fn scan<'a>(&'a self, p: &metastrudel_core::ScanPattern) -> metastrudel_core::Scan<'a> {
        Box::new(self.inner.scan(p).map(|r| {
            if self.given.fetch_add(1, Ordering::SeqCst) >= self.fail_after {
                return Err(injected());
            }
            r
        }))
    }
}

fn compile(lang: Lang, q: &str, lib: Id, view: &impl metastrudel_core::ReadView) -> Compiled {
    match lang {
        Lang::Sparql => SparqlFrontend::new().unwrap().compile_request(q, lib, view),
        Lang::Cypher => metastrudel_frontends::CypherFrontend::new().unwrap().compile_request(q, lib, view),
    }
    .unwrap()
}

/// The outcome of a run error of kind `outcome`.
fn outcome_of<T: std::fmt::Debug>(r: Result<T, FrontendRunError>) -> String {
    match r {
        Err(FrontendRunError::Run(e)) if e.kind == RunErrorKind::Outcome => e.outcome.unwrap(),
        other => panic!("expected a run error of kind outcome, got {other:?}"),
    }
}

/// The fixture, with Attribute `nick` a subtype of `name`: alice has a name and a nick,
/// bob two names, carol neither.
fn nick_fixture() -> (GraphFixture, Id) {
    let f = build_fixture();
    let (name_ty, nick) = (Id(80_202), Id(80_204));
    let s = |s: &str| Term::Val(Value::Str(SmolStr::new(s)));
    let mut ops = vec![
        Op::Assert(atom(nick.0, prelude::ROOT, prelude::ATTRIBUTE)),
        Op::Assert(link(82_100, prelude::ROOT, prelude::SUB_OF, nick, Term::Ref(name_ty))),
        Op::Assert(link(82_101, prelude::ROOT, nick, f.alice, s("Ali"))),
        Op::Assert(link(82_102, prelude::ROOT, name_ty, f.bob, s("Robert"))),
    ];
    ops.extend(qname(f.lib, "nick", nick).into_iter().map(Op::Assert));
    commit_ops(&f.store, ops);
    (f, name_ty)
}

// @tg: verifies:: [[openspec:frontends#Requests carry run budgets#Passed deadline ends the run]] {level: integration}
// @tg: verifies:: [[openspec:frontends#Requests carry run budgets#Cancelled request ends the run]] {level: integration}
#[test]
fn a_passed_deadline_and_a_set_token_end_the_run_on_both_engines() {
    let f = build_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    for lean_elpi in [false, true] {
        for (lang, q) in [
            (Lang::Sparql, "ASK { ?x a ms:Person . ?x ms:knows ?y }"),
            (Lang::Cypher, "MATCH (p:Person) RETURN p.name"),
        ] {
            let run = |o| run_frontend(lang, q, f.lib, Scope::All, &view, o);
            let late = FrontendRunOptions { lean_elpi, deadline: Some(Instant::now()), ..Default::default() };
            assert_eq!(outcome_of(run(late)), "exhausted", "{q} (lean_elpi {lean_elpi})");
            let set = FrontendRunOptions { lean_elpi, cancel: Arc::new(AtomicBool::new(true)), ..Default::default() };
            assert_eq!(outcome_of(run(set)), "cancelled", "{q} (lean_elpi {lean_elpi})");
            let ahead = Instant::now() + std::time::Duration::from_secs(600);
            let open = FrontendRunOptions { lean_elpi, deadline: Some(ahead), ..Default::default() };
            run(open).unwrap_or_else(|e| panic!("{q} within its deadline (lean_elpi {lean_elpi}): {e:?}"));
        }
    }
}

// @tg: verifies:: [[openspec:frontends#Front-end limits#Rows stream without ORDER BY]] {level: integration}
#[test]
fn rows_without_order_by_stream_past_the_sort_limit() {
    let f = build_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    for (q, sorted) in [("MATCH (p:Person) RETURN p", false), ("MATCH (p:Person) RETURN p ORDER BY p", true)] {
        let c = compile(Lang::Cypher, q, f.lib, &view);
        let mut o = FrontendRunOptions::default();
        o.limits.sorted_rows = 1;
        let mut rows = 0;
        let r = stream_compiled(&c, f.lib, Scope::All, &view, o, &mut |_| {
            rows += 1;
            ControlFlow::Continue(())
        });
        match r {
            Ok(_) => assert_eq!((sorted, rows), (false, 3), "{q}"),
            Err(FrontendRunError::Run(e)) => {
                assert_eq!((sorted, rows, e.kind), (true, 0, RunErrorKind::Limit), "{q}")
            }
            Err(e) => panic!("{q}: {e:?}"),
        }
    }
}

// @tg: verifies:: [[openspec:frontends#Result rows are streamed#A sink stops the run]] {level: integration}
#[test]
fn a_sink_gets_each_row_and_may_stop_the_run() {
    let (f, _) = nick_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    let c = compile(Lang::Cypher, "MATCH (p:Person) RETURN p.name", f.lib, &view);
    let mut rows = Vec::new();
    let end = stream_compiled(&c, f.lib, Scope::All, &view, Default::default(), &mut |r| {
        rows.push(r);
        ControlFlow::Break(())
    })
    .unwrap();
    assert_eq!(rows.len(), 1, "the sink stopped the run at its first row");
    assert_eq!(end, StreamEnd { outcome: Outcome::Truncated, notes: vec![] });

    // the slice of a stream, and a true and a false ASK
    for (lang, q, n) in [
        (Lang::Sparql, "SELECT ?x WHERE { ?x a ms:Person } LIMIT 5 OFFSET 1", 2),
        (Lang::Sparql, "SELECT ?x WHERE { ?x a ms:Person } LIMIT 1 OFFSET 1", 1),
        (Lang::Sparql, "SELECT ?x WHERE { ?x a ms:Person } LIMIT 0 OFFSET 1", 0),
        (Lang::Sparql, "SELECT ?x WHERE { ?x a ms:Person } ORDER BY ?x LIMIT 2", 2),
        (Lang::Sparql, "ASK { ms:alice ms:knows ms:bob }", 1),
        (Lang::Sparql, "ASK { ms:bob ms:knows ms:alice }", 0),
    ] {
        let c = compile(lang, q, f.lib, &view);
        let mut got = 0;
        stream_compiled(&c, f.lib, Scope::All, &view, Default::default(), &mut |_| {
            got += 1;
            ControlFlow::Continue(())
        })
        .unwrap();
        assert_eq!(got, n, "{q}");
    }
}

// @tg: verifies:: [[openspec:frontends#Result rows are streamed#A fault after some rows is a run error]] {level: integration}
#[test]
fn a_fault_after_some_rows_is_a_run_error() {
    let (f, _) = nick_fixture();
    let c = compile(Lang::Cypher, "MATCH (p:Person) RETURN p.name", f.lib, &f.store.view(AsOf::Now).unwrap());
    let go = |view: &CountingView<_>| {
        let mut at = Vec::new();
        let r = stream_compiled(&c, f.lib, Scope::All, view, Default::default(), &mut |_| {
            at.push(view.given());
            ControlFlow::Continue(())
        });
        (at, r)
    };
    let healthy = CountingView::new(f.store.view(AsOf::Now).unwrap(), usize::MAX);
    let (at, r) = go(&healthy);
    r.unwrap();
    assert_eq!(at.len(), 5);
    eprintln!("versions given at each row: {at:?}; in all: {}", healthy.given());
    assert!(at[0] < healthy.given(), "rows reach the sink before the scan for notes");

    let faulty = CountingView::new(f.store.view(AsOf::Now).unwrap(), at[4]);
    let (rows, r) = go(&faulty);
    assert_eq!(rows.len(), 5, "every row was handed out before the fault");
    assert_eq!(outcome_of(r), "failed");
}

// @tg: verifies:: [[openspec:frontends#Multi-valued properties are noted#Only property accesses are inspected]] {level: integration}
#[test]
fn accessed_keys_are_the_property_accesses_of_a_cypher_query() {
    let (f, name_ty) = nick_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    for (lang, q, keys) in [
        (Lang::Cypher, "MATCH (p:Person) RETURN p.name", vec![name_ty]),
        (Lang::Cypher, "MATCH (p:Person) WHERE NOT p.name = \"Bob\" RETURN p.age, p.name", vec![name_ty, f.age_ty]),
        (Lang::Cypher, "MATCH (p:Person) OPTIONAL MATCH (p)-[:knows]->(q) RETURN p, q.name", vec![name_ty]),
        (Lang::Cypher, "MATCH (p:Person {name: \"Alice\"}) RETURN p", vec![]),
        (Lang::Cypher, "MATCH (a)-[:knows]->(b) WHERE b <= b RETURN a", vec![]),
        (Lang::Sparql, "SELECT ?x WHERE { ?x ms:age ?a FILTER(?a <= ?a) }", vec![]),
    ] {
        assert_eq!(accessed_keys(&compile(lang, q, f.lib, &view)), keys, "{q}");
    }
}

// @tg: verifies:: [[openspec:frontends#Multi-valued properties are noted]] {level: integration}
// @tg: verifies:: [[openspec:frontends#Multi-valued properties are noted#A subtype of the key counts]] {level: integration}
// @tg: verifies:: [[openspec:frontends#Cypher properties are Attribute links#Multi-valued property is reported]] {level: integration}
#[test]
fn a_run_over_a_multi_valued_key_carries_the_note() {
    let (f, name_ty) = nick_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    for lean_elpi in [false, true] {
        let notes_of = |q: &str| {
            let o = FrontendRunOptions { lean_elpi, ..Default::default() };
            match run_frontend(Lang::Cypher, q, f.lib, Scope::All, &view, o).unwrap() {
                FrontendOutput::Rows { rows, notes, .. } => (rows.len(), notes),
                other => panic!("expected rows, got {other:?}"),
            }
        };
        // alice's second value is her nick; bob, a later Element, has two names
        let note = FrontendNote::MultiValuedProperty { subject: f.alice, attr: name_ty, count: 2 };
        assert_eq!(note.name(), "multi-valued-property");
        assert_eq!(notes_of("MATCH (p:Person) RETURN p, p.name"), (5, vec![note]));
        assert_eq!(notes_of("MATCH (p:Person) RETURN p, p.age"), (3, vec![]));
    }
}

// @tg: verifies:: [[openspec:frontends#Multi-valued properties are noted#The scan for the note draws on the run's budget]] {level: integration}
#[test]
fn the_scan_for_the_note_draws_on_the_version_limit() {
    let (f, _) = nick_fixture();
    let view = f.store.view(AsOf::Now).unwrap();
    let c = compile(Lang::Cypher, "MATCH (p:Person) RETURN p.name", f.lib, &view);
    let mut ended_in_scan = 0;
    for limit in 1..10_000 {
        let mut rows = 0;
        let o = FrontendRunOptions { version_limit: Some(limit), ..Default::default() };
        let r = stream_compiled(&c, f.lib, Scope::All, &view, o, &mut |_| {
            rows += 1;
            ControlFlow::Continue(())
        });
        if r.is_ok() {
            assert_eq!(ended_in_scan, 4, "the scan reads the four Links of name and its subtype");
            return;
        }
        assert_eq!(outcome_of(r), "exhausted", "limit {limit}");
        ended_in_scan += usize::from(rows == 5);
    }
    panic!("no version limit was enough");
}
