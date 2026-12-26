//! Unit and integration tests for `metastrudel-frontends` (tasks 7.1, 7.2, 7.3).

use metastrudel_codec::q;
use metastrudel_core::identity::{blake3, content_id, key_link_id, KeyEntry};
use metastrudel_core::kernel::Op;
use metastrudel_core::prelude;
use metastrudel_core::query::engine::Outcome;
use metastrudel_core::query::{Clause, Frontend, Goal, NameEntry, Program, QueryGraph, Term as QTerm};
use metastrudel_core::store::{NoopChecker, OpenStore, Store, StoreError, WriteTx};
use metastrudel_core::types::{AsOf, Dec, Id, NewElement, Term as ElTerm, Value};
use metastrudel_core::vocab::{Q_LIBRARY, Q_NAME};
use metastrudel_frontends::ffi;
use metastrudel_frontends::format::{
    cypher_results_json, sparql_ask_json, sparql_select_json, sparql_term_json,
};
use metastrudel_frontends::rows::{
    answer_limit_for_run, apply_modifiers, assemble_row, check_clause_limit, check_outcome,
    cmp_row, is_ask, multi_valued_properties, FrontendNote, RowStream,
};
use metastrudel_frontends::{
    query_clause, CompileError, Compiled, Construct, CypherFrontend, Dir, ErrorKind, Lang,
    Modifiers, ResultShape, RunErrorKind, SparqlFrontend,
};
use metastrudel_id::SystemClock;
use metastrudel_store_mem::{commit, MemStore};
use serde_json::json;
use smol_str::SmolStr;
use std::sync::Arc;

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

fn atom(id: u128, home: Id, ty: Id) -> NewElement {
    NewElement { id: Id(id), home, ty, link: None, valid: None }
}

fn link(id: u128, home: Id, ty: Id, subj: Id, obj: ElTerm) -> NewElement {
    NewElement { id: Id(id), home, ty, link: Some((subj, obj)), valid: None }
}

/// A keyed `q:Name` atom in `home` with its two key Links.
fn qname(home: Id, symbol: &str, target: Id) -> Vec<NewElement> {
    let es = [
        KeyEntry { ty: q::SYMBOL, object: ElTerm::Val(Value::Str(symbol.into())), subs: vec![] },
        KeyEntry { ty: q::TARGET, object: ElTerm::Ref(target), subs: vec![] },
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

/// Build a `MemStore` with a library `lib`, schema (`Person`, `knows`, `name`,
/// refined `Age refines Int`) and `q:Name` atoms in `lib`.
fn fixture_store() -> (MemStore, Id) {
    let store = MemStore::open(Arc::new(SystemClock), blake3);
    let lib = Id(70_100);
    let person = Id(70_200);
    let knows = Id(70_201);
    let name_ty = Id(70_202);
    let age_val_ty = Id(70_203);

    let mut ops = vec![
        // Library context
        Op::Assert(atom(lib.0, prelude::ROOT, Q_LIBRARY)),
        // Schema in Root
        Op::Assert(atom(person.0, prelude::ROOT, prelude::TYPE)),
        Op::Assert(atom(knows.0, prelude::ROOT, prelude::LINK_TYPE)),
        Op::Assert(atom(name_ty.0, prelude::ROOT, prelude::ATTRIBUTE)),
        // Refined value type Age refines Int (prelude id 22)
        Op::Assert(atom(age_val_ty.0, prelude::ROOT, prelude::TYPE)),
        Op::Assert(link(70_210, prelude::ROOT, prelude::REFINES, age_val_ty, ElTerm::Ref(Id(22)))),
    ];

    for (sym, target) in [
        ("Person", person),
        ("knows", knows),
        ("name", name_ty),
        ("Age", age_val_ty),
        // Ambiguous name: "dup" points to both person and knows
        ("dup", person),
        ("dup", knows),
    ] {
        ops.extend(qname(lib, sym, target).into_iter().map(Op::Assert));
    }

    commit_ops(&store, ops);
    (store, lib)
}

fn expect_fe(res: Result<Compiled, CompileError>) -> metastrudel_frontends::FrontendError {
    match res {
        Err(CompileError::Frontend(e)) => e,
        other => panic!("expected FrontendError, got {other:?}"),
    }
}

// @tg: verifies:: [[openspec:frontends#Compile error kinds#Every kind is produced]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Compile errors#Undefined Cypher variable]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Rendering outside the image#A recursive rule is not expressible]] {level: unit}
#[test]
fn all_fourteen_error_kinds_are_produced() {
    let (store, lib) = fixture_store();
    let view = store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();
    let cy = CypherFrontend::new().unwrap();

    // 1. syntax
    let e = expect_fe(sp.compile_request("SELECT ?x WHERE {", lib, &view));
    assert_eq!(e.kind, ErrorKind::Syntax);

    // 2. unsupported
    let e = expect_fe(sp.compile_request("CONSTRUCT { ?x ms:name ?y } WHERE { ?x ms:name ?y }", lib, &view));
    assert_eq!(e.kind, ErrorKind::Unsupported);
    assert_eq!(e.construct, Some(Construct::Construct));

    // 3. read-only
    let e = expect_fe(sp.compile_request("INSERT DATA { ms:Person ms:name \"a\" }", lib, &view));
    assert_eq!(e.kind, ErrorKind::ReadOnly);
    assert_eq!(e.construct, Some(Construct::Insert));

    // 4. unknown-name
    let e = expect_fe(sp.compile_request("SELECT ?x WHERE { ?x ms:nope ?y }", lib, &view));
    assert_eq!(e.kind, ErrorKind::UnknownName);

    // 5. ambiguous-name
    let e = expect_fe(sp.compile_request("SELECT ?x WHERE { ?x ms:dup ?y }", lib, &view));
    assert_eq!(e.kind, ErrorKind::AmbiguousName);

    // 6. value-class (Age sub_of Int)
    let e = expect_fe(sp.compile_request("SELECT ?x WHERE { ?x a ms:Age }", lib, &view));
    assert_eq!(e.kind, ErrorKind::ValueClass);

    // 7. unsupported-literal
    let e = expect_fe(sp.compile_request("SELECT ?x WHERE { ?x ms:name 1.5e2 }", lib, &view));
    assert_eq!(e.kind, ErrorKind::UnsupportedLiteral);

    // 8. literal-out-of-bounds
    let e = expect_fe(sp.compile_request(
        "SELECT ?x WHERE { ?x ms:name 99999999999999999999999999 }",
        lib,
        &view,
    ));
    assert_eq!(e.kind, ErrorKind::LiteralOutOfBounds);

    // 9. not-well-designed
    let e = expect_fe(sp.compile_request(
        "SELECT ?x ?y WHERE { ?x a ms:Person OPTIONAL { ?x ms:knows ?y OPTIONAL { ?y ms:name ?z } } OPTIONAL { ?x ms:name ?z } }",
        lib,
        &view,
    ));
    assert_eq!(e.kind, ErrorKind::NotWellDesigned);

    // 10. optional-var-in-absence
    let e = expect_fe(sp.compile_request(
        "SELECT ?x WHERE { ?x a ms:Person OPTIONAL { ?x ms:knows ?y } FILTER NOT EXISTS { ?y ms:name ?n } }",
        lib,
        &view,
    ));
    assert_eq!(e.kind, ErrorKind::OptionalVarInAbsence);

    // 11. undefined-variable (Cypher)
    let e = expect_fe(cy.compile_request("MATCH (x:Person) RETURN y", lib, &view));
    assert_eq!(e.kind, ErrorKind::UndefinedVariable);

    // 12. order-by-unprojected
    let e = expect_fe(sp.compile_request(
        "SELECT ?x WHERE { ?x ms:name ?n } ORDER BY ?n",
        lib,
        &view,
    ));
    assert_eq!(e.kind, ErrorKind::OrderByUnprojected);

    // 13. limit (source-size > 65536 bytes)
    let big = format!("SELECT ?x WHERE {{ ?x ms:name \"{}\" }}", "a".repeat(70_000));
    let e = expect_fe(sp.compile_request(&big, lib, &view));
    assert_eq!(e.kind, ErrorKind::Limit);
    assert_eq!(e.limit.as_ref().map(|(n, _)| n.as_str()), Some("source-size"));

    // 14. not-expressible (rendering a recursive program to Cypher)
    let reach = Id(90_001);
    let rec = Compiled {
        program: Program {
            clauses: vec![Clause {
                pred: reach,
                args: vec![QTerm::Var(0)],
                body: vec![Goal::Call(reach, vec![QTerm::Var(0)])],
            }],
        },
        entry: reach,
        locals: vec![],
        shape: ResultShape { columns: vec![("x".into(), 0)], lang: Lang::Cypher },
        modifiers: Modifiers::default(),
    };
    let e = match cy.render_compiled(&rec, lib, &[]) {
        Err(CompileError::Frontend(e)) => e,
        other => panic!("expected not-expressible FrontendError, got {other:?}"),
    };
    assert_eq!(e.kind, ErrorKind::NotExpressible);
    assert_eq!(e.construct, Some(Construct::Recursion));
}

// @tg: verifies:: [[openspec:frontends#Front-ends are read-only#SPARQL INSERT DATA is rejected]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Front-ends are read-only#Cypher CREATE is rejected]] {level: unit}
#[test]
fn read_only_rejections_leave_commit_count_unchanged() {
    let (store, lib) = fixture_store();
    let before = store.last_commit();
    let view = store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();
    let cy = CypherFrontend::new().unwrap();

    let e1 = expect_fe(sp.compile_request("INSERT DATA { ms:Person ms:name \"x\" }", lib, &view));
    assert_eq!(e1.kind, ErrorKind::ReadOnly);
    assert_eq!(e1.construct, Some(Construct::Insert));

    let e2 = expect_fe(cy.compile_request("CREATE (n:Person) RETURN n", lib, &view));
    assert_eq!(e2.kind, ErrorKind::ReadOnly);
    assert_eq!(e2.construct, Some(Construct::Create));

    assert_eq!(store.last_commit(), before);
}

// @tg: verifies:: [[openspec:frontends#Front-end queries run unstored#Compile and run commit nothing]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Front-end queries run unstored#Storing is an explicit request]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Storing a Compiled query is explicit#Compiling leaves the store unchanged]] {level: unit}
#[test]
fn compile_request_commits_nothing_and_store_compiled_commits_once() {
    let (store, lib) = fixture_store();
    let before = store.last_commit();
    let view = store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();

    let compiled = sp
        .compile_request("SELECT ?x ?y WHERE { ?x a ms:Person . ?x ms:name ?y }", lib, &view)
        .unwrap();
    assert_eq!(compiled.shape.columns.len(), 2);
    assert_eq!(store.last_commit(), before);

    // query_clause builds q(B0, V0, B1, V1) :- entry(B0, V0, B1, V1)
    let qc = query_clause(&compiled);
    assert_eq!(qc.args.len(), 4);
    assert_eq!(qc.body.len(), 1);

    // Explicit store_compiled commits in one transaction
    let (root, els) = sp.store_compiled(&compiled, lib).unwrap();
    assert!(root.is_hashed());
    let ops: Vec<Op> = els.into_iter().map(Op::Assert).collect();
    commit_ops(&store, ops);
    assert!(store.last_commit() > before);
}

// @tg: verifies:: [[openspec:frontends#Ordering and slicing are request modifiers#Modifiers are not stored]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Ordering and slicing are request modifiers#Paging without ORDER BY]] {level: unit}
#[test]
fn modifiers_are_not_stored_and_paging_sets_answer_limit() {
    let (store, lib) = fixture_store();
    let view = store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();

    let c_plain = sp
        .compile_request("SELECT ?x ?n WHERE { ?x ms:name ?n }", lib, &view)
        .unwrap();
    let c_mod = sp
        .compile_request(
            "SELECT ?x ?n WHERE { ?x ms:name ?n } ORDER BY DESC(?n) OFFSET 5 LIMIT 10",
            lib,
            &view,
        )
        .unwrap();
    let c_page = sp
        .compile_request("SELECT ?x ?n WHERE { ?x ms:name ?n } OFFSET 5 LIMIT 10", lib, &view)
        .unwrap();
    let c_ask = sp
        .compile_request("ASK { ?x ms:name ?n }", lib, &view)
        .unwrap();

    let (r_plain, _) = sp.store_compiled(&c_plain, lib).unwrap();
    let (r_mod, _) = sp.store_compiled(&c_mod, lib).unwrap();
    assert_eq!(r_plain, r_mod, "modifiers must not change stored program root id");

    assert_eq!(answer_limit_for_run(&c_plain), None);
    assert_eq!(answer_limit_for_run(&c_mod), None, "ORDER BY must not push answer limit");
    assert_eq!(answer_limit_for_run(&c_page), Some(15), "OFFSET 5 LIMIT 10 -> limit 15");
    assert!(is_ask(&c_ask));
    assert_eq!(answer_limit_for_run(&c_ask), Some(1));
}

// @tg: verifies:: [[openspec:frontends#Result order#Deterministic LIMIT with ties]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Result order#Null placement]] {level: unit}
#[test]
fn result_order_and_null_placement_match_spec() {
    let row_none = vec![None, Some(ElTerm::Val(Value::Int(1)))];
    let row_ref = vec![Some(ElTerm::Ref(Id(10))), Some(ElTerm::Val(Value::Int(2)))];
    let row_val = vec![Some(ElTerm::Val(Value::Int(5))), Some(ElTerm::Val(Value::Int(3)))];

    // SPARQL: None < Ref < Val
    let sp_shape = ResultShape {
        columns: vec![("a".into(), 0), ("b".into(), 1)],
        lang: Lang::Sparql,
    };
    let asc = Modifiers { order: vec![(0, Dir::Asc)], offset: 0, limit: None };
    let sorted_sp = apply_modifiers(
        &sp_shape,
        &asc,
        vec![row_val.clone(), row_none.clone(), row_ref.clone()],
        100,
    )
    .unwrap();
    assert_eq!(sorted_sp, vec![row_none.clone(), row_ref.clone(), row_val.clone()]);

    // Cypher: Ref < Val < None
    let cy_shape = ResultShape {
        columns: vec![("a".into(), 0), ("b".into(), 1)],
        lang: Lang::Cypher,
    };
    let sorted_cy = apply_modifiers(
        &cy_shape,
        &asc,
        vec![row_none.clone(), row_val.clone(), row_ref.clone()],
        100,
    )
    .unwrap();
    assert_eq!(sorted_cy, vec![row_ref, row_val, row_none]);

    // Tie-break on second column when first column ties, with LIMIT 1
    let tie1 = vec![Some(ElTerm::Val(Value::Int(1))), Some(ElTerm::Val(Value::Int(20)))];
    let tie2 = vec![Some(ElTerm::Val(Value::Int(1))), Some(ElTerm::Val(Value::Int(10)))];
    let lim = Modifiers { order: vec![(0, Dir::Asc)], offset: 0, limit: Some(1) };
    let out = apply_modifiers(&sp_shape, &lim, vec![tie1.clone(), tie2.clone()], 100).unwrap();
    assert_eq!(out, vec![tie2.clone()]);
    assert_eq!(cmp_row(&sp_shape, &lim, &tie2, &tie1), std::cmp::Ordering::Less);

    // sorted-rows limit enforced
    let err = apply_modifiers(&sp_shape, &asc, vec![tie1, tie2], 1).unwrap_err();
    assert_eq!(err.kind, RunErrorKind::Limit);
    assert_eq!(err.limit, Some(("sorted-rows".to_string(), 1)));
}

// @tg: verifies:: [[openspec:frontends#Result rows are streamed]] {level: differential}
#[test]
fn streaming_row_assembly_agrees_with_lean_oracle() {
    let pool = metastrudel_lean_sys::pool().unwrap();
    let shape = ResultShape {
        columns: vec![("a".into(), 0), ("b".into(), 1), ("c".into(), 2)],
        lang: Lang::Sparql,
    };
    let answer = vec![
        ElTerm::Val(Value::Bool(true)),
        ElTerm::Ref(Id(1001)),
        ElTerm::Val(Value::Bool(false)),
        ElTerm::Val(Value::Bool(false)),
        ElTerm::Val(Value::Bool(true)),
        ElTerm::Val(Value::Dec(Dec::new(150, 2))),
    ];
    let rust_row = assemble_row(&shape, &answer).unwrap();
    let lean_row = ffi::assemble_lean(pool, &shape, &answer).unwrap();
    assert_eq!(rust_row, lean_row);
    assert_eq!(
        rust_row,
        vec![
            Some(ElTerm::Ref(Id(1001))),
            None,
            Some(ElTerm::Val(Value::Dec(Dec::new(15, 1)))),
        ]
    );
}

// @tg: verifies:: [[openspec:frontends#SPARQL result format#Dec printed canonically]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Cypher result format#Null column in JSON]] {level: unit}
#[test]
fn sparql_and_cypher_json_serialisers_cover_all_primitives_and_unbound() {
    // Dec 1.50 -> canonical "1.5"
    assert_eq!(
        sparql_term_json(&ElTerm::Val(Value::Dec(Dec::new(150, 2)))),
        json!({
            "type": "literal",
            "value": "1.5",
            "datatype": "http://www.w3.org/2001/XMLSchema#decimal"
        })
    );

    let shape = ResultShape {
        columns: vec![
            ("r".into(), 0),
            ("b".into(), 1),
            ("i".into(), 2),
            ("d".into(), 3),
            ("s".into(), 4),
            ("by".into(), 5),
            ("t".into(), 6),
            ("du".into(), 7),
            ("ir".into(), 8),
            ("u".into(), 9),
        ],
        lang: Lang::Sparql,
    };
    let row = vec![
        Some(ElTerm::Ref(Id(0x1a))),
        Some(ElTerm::Val(Value::Bool(true))),
        Some(ElTerm::Val(Value::Int(-42))),
        Some(ElTerm::Val(Value::Dec(Dec::new(150, 2)))),
        Some(ElTerm::Val(Value::Str(SmolStr::new("hi")))),
        Some(ElTerm::Val(Value::Bytes(vec![1, 2, 3]))),
        Some(ElTerm::Val(Value::Time(0))),
        Some(ElTerm::Val(Value::Duration(90_061_500_000))), // 1d 1h 1m 1.5s
        Some(ElTerm::Val(Value::Iri(SmolStr::new("https://example.org/x")))),
        None,
    ];

    let sp_json = sparql_select_json(&shape, &[row.clone()]);
    let golden_sp: serde_json::Value = serde_json::from_str(include_str!(
        "../../../testvectors/frontends/format/sparql-results.json"
    ))
    .unwrap();
    assert_eq!(sp_json, golden_sp);

    let golden_ask: serde_json::Value = serde_json::from_str(include_str!(
        "../../../testvectors/frontends/format/sparql-ask.json"
    ))
    .unwrap();
    assert_eq!(sparql_ask_json(true), golden_ask);

    let cy_json = cypher_results_json(&shape, &[row]);
    let golden_cy: serde_json::Value = serde_json::from_str(include_str!(
        "../../../testvectors/frontends/format/cypher-results.json"
    ))
    .unwrap();
    assert_eq!(cy_json, golden_cy);
}

// @tg: verifies:: [[openspec:frontends#Results carry the run outcome#Exhausted solve is an error, not false]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Results carry the run outcome#Store fault ends the run]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Results carry the run outcome#Truncation the front-end asked for is success]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Other outcomes are run errors#Truncation at the caller's limit is an error]] {level: unit}
#[test]
fn outcome_checks_enforce_adr_0075() {
    assert!(check_outcome(&Outcome::Complete, false).is_ok());
    assert!(check_outcome(&Outcome::Truncated, true).is_ok());
    assert_eq!(
        check_outcome(&Outcome::Truncated, false).unwrap_err().kind,
        RunErrorKind::Outcome
    );
    assert_eq!(
        check_outcome(&Outcome::Exhausted, true).unwrap_err().kind,
        RunErrorKind::Outcome
    );
    assert_eq!(
        check_outcome(&Outcome::Cancelled, false).unwrap_err().kind,
        RunErrorKind::Outcome
    );
    assert_eq!(
        check_outcome(&Outcome::Failed(StoreError::WriteBusy), false)
            .unwrap_err()
            .kind,
        RunErrorKind::Outcome
    );
}

#[test]
fn frontend_trait_compile_works_for_sparql_and_cypher() {
    let sp = SparqlFrontend::new().unwrap();
    let cy = CypherFrontend::new().unwrap();
    let names = vec![
        NameEntry { symbol: SmolStr::new("Person"), target: Id(70_200), declared_type: prelude::TYPE },
        NameEntry { symbol: SmolStr::new("name"), target: Id(70_202), declared_type: prelude::ATTRIBUTE },
    ];
    let (r1, els1, _) = sp.compile("SELECT ?x ?y WHERE { ?x a ms:Person . ?x ms:name ?y }", &names, Id(70_100)).unwrap();
    assert!(r1.is_hashed());
    assert!(!els1.is_empty());

    let (r2, els2, _) = cy.compile("MATCH (x:Person) RETURN x", &names, Id(70_100)).unwrap();
    assert!(r2.is_hashed());
    assert!(!els2.is_empty());
}

// @tg: verifies:: [[openspec:frontends#Front-end limits#Deep nesting is rejected]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Front-end limits#Sort limit]] {level: unit}
#[test]
fn all_six_compile_and_run_limits_are_enforced() {
    let (store, lib) = fixture_store();
    let view = store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();

    // 1. source-size (> 65,536 bytes)
    let big = format!("SELECT ?x WHERE {{ ?x ms:name \"{}\" }}", "a".repeat(70_000));
    let e = expect_fe(sp.compile_request(&big, lib, &view));
    assert_eq!(e.kind, ErrorKind::Limit);
    assert_eq!(e.limit.as_ref().map(|(n, _)| n.as_str()), Some("source-size"));

    // 2. depth (> 64 nested groups)
    let deep = format!(
        "SELECT ?x WHERE {{ {} ?x ms:name ?y {} }}",
        "{ ".repeat(70),
        "} ".repeat(70)
    );
    let e = expect_fe(sp.compile_request(&deep, lib, &view));
    assert_eq!(e.kind, ErrorKind::Limit);
    assert_eq!(e.limit.as_ref().map(|(n, _)| n.as_str()), Some("depth"));

    // 3. optional-parts (> 64 OPTIONALs)
    let mut opts = String::from("SELECT ?x WHERE { ?x a ms:Person ");
    for i in 0..66 {
        opts.push_str(&format!("OPTIONAL {{ ?x ms:name ?v{i} }} "));
    }
    opts.push('}');
    let e = expect_fe(sp.compile_request(&opts, lib, &view));
    assert_eq!(e.kind, ErrorKind::Limit);
    assert_eq!(e.limit.as_ref().map(|(n, _)| n.as_str()), Some("optional-parts"));

    // 4. union-branches (> 256 UNION branches)
    let branches = (0..260)
        .map(|_| "{ ?x ms:name \"a\" }")
        .collect::<Vec<_>>()
        .join(" UNION ");
    let union_q = format!("SELECT ?x WHERE {{ {branches} }}");
    let e = expect_fe(sp.compile_request(&union_q, lib, &view));
    assert_eq!(e.kind, ErrorKind::Limit);
    assert_eq!(e.limit.as_ref().map(|(n, _)| n.as_str()), Some("union-branches"));

    // 5. program-clauses (enforced via check_clause_limit / Limits.clauses)
    let c = sp
        .compile_request(
            "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:name ?a } }",
            lib,
            &view,
        )
        .unwrap();
    assert!(c.program.clauses.len() > 2);
    let err = check_clause_limit(&c, 2).unwrap_err();
    assert_eq!(err.kind, RunErrorKind::Limit);
    assert_eq!(err.limit, Some(("program-clauses".into(), 2)));

    // 6. sorted-rows (enforced in apply_modifiers)
    let shape = ResultShape { columns: vec![("x".into(), 0)], lang: Lang::Sparql };
    let ord = Modifiers { order: vec![(0, Dir::Asc)], offset: 0, limit: None };
    let rows = vec![
        vec![Some(ElTerm::Val(Value::Int(2)))],
        vec![Some(ElTerm::Val(Value::Int(1)))],
    ];
    let err = apply_modifiers(&shape, &ord, rows, 1).unwrap_err();
    assert_eq!(err.kind, RunErrorKind::Limit);
    assert_eq!(err.limit, Some(("sorted-rows".into(), 1)));
}

// @tg: verifies:: [[openspec:frontends#Cypher properties are Attribute links#Multi-valued property is reported]] {level: unit}
#[test]
fn multi_valued_property_note_is_reported() {
    let (store, _lib) = fixture_store();
    let alice = Id(70_900);
    let name_ty = Id(70_202);
    commit_ops(
        &store,
        vec![
            Op::Assert(atom(alice.0, prelude::ROOT, Id(70_200))),
            Op::Assert(link(70_901, prelude::ROOT, name_ty, alice, ElTerm::Val(Value::Str(SmolStr::new("Alice"))))),
            Op::Assert(link(70_902, prelude::ROOT, name_ty, alice, ElTerm::Val(Value::Str(SmolStr::new("Ali"))))),
        ],
    );
    let view = store.view(AsOf::Now).unwrap();
    let notes = multi_valued_properties(&view, metastrudel_core::types::Scope::All, &[name_ty], &mut || Ok(())).unwrap();
    assert_eq!(
        notes,
        vec![FrontendNote::MultiValuedProperty { subject: alice, attr: name_ty, count: 2 }]
    );
}

// @tg: verifies:: [[openspec:frontends#Front-end limits#Rows stream without ORDER BY]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Result rows are streamed#A stream stops after its slice]] {level: unit}
#[test]
fn rows_stream_yields_first_row_before_underlying_run_ends() {
    use std::cell::Cell;
    use std::rc::Rc;

    let pulled = Rc::new(Cell::new(0usize));
    let pulled_clone = pulled.clone();
    let raw = (0..100i64).map(move |i| {
        pulled_clone.set(pulled_clone.get() + 1);
        vec![ElTerm::Val(Value::Bool(true)), ElTerm::Val(Value::Int(i))]
    });
    let shape = ResultShape { columns: vec![("x".into(), 0)], lang: Lang::Sparql };
    let mut stream = RowStream::new(raw, shape, 2, Some(3));

    // Pulling the first row consumes only offset (2) + 1 = 3 answers, not all 100!
    let first = stream.next().unwrap().unwrap();
    assert_eq!(first, vec![Some(ElTerm::Val(Value::Int(2)))]);
    assert_eq!(pulled.get(), 3, "first row must arrive before the underlying run ends");

    let rest: Vec<_> = stream.map(|r| r.unwrap()).collect();
    assert_eq!(
        rest,
        vec![
            vec![Some(ElTerm::Val(Value::Int(3)))],
            vec![Some(ElTerm::Val(Value::Int(4)))],
        ]
    );
    assert_eq!(pulled.get(), 5, "stream stops at offset + limit");
}

mod assemble_diff {
    use super::*;
    use proptest::prelude::*;

    fn arb_term() -> impl Strategy<Value = ElTerm> {
        prop_oneof![
            (1u128..100_000).prop_map(|i| ElTerm::Ref(Id(i))),
            any::<bool>().prop_map(|b| ElTerm::Val(Value::Bool(b))),
            (-10_000i64..10_000).prop_map(|i| ElTerm::Val(Value::Int(i))),
            (-10_000i128..10_000, 0u8..=4).prop_map(|(m, s)| ElTerm::Val(Value::Dec(Dec::new(m, s)))),
            "[a-zA-Z0-9]{0,8}".prop_map(|s| ElTerm::Val(Value::Str(SmolStr::new(s)))),
            prop::collection::vec(any::<u8>(), 0..6).prop_map(|b| ElTerm::Val(Value::Bytes(b))),
            (-1_000_000i64..1_000_000).prop_map(|t| ElTerm::Val(Value::Time(t))),
            (-1_000_000i64..1_000_000).prop_map(|d| ElTerm::Val(Value::Duration(d))),
            "https://ex\\.org/[a-z]{1,6}".prop_map(|s| ElTerm::Val(Value::Iri(SmolStr::new(s)))),
        ]
    }

    fn arb_answer() -> impl Strategy<Value = (Lang, Vec<(bool, ElTerm)>)> {
        let lang = prop_oneof![Just(Lang::Sparql), Just(Lang::Cypher)];
        (lang, prop::collection::vec((any::<bool>(), arb_term()), 0..=6))
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(200))]
        #[test]
        fn rust_streaming_assembly_matches_lean_oracle((lang, pairs) in arb_answer()) {
            let pool = metastrudel_lean_sys::pool().unwrap();
            let shape = ResultShape {
                columns: (0..pairs.len()).map(|i| (format!("c{i}"), i)).collect(),
                lang,
            };
            let mut answer = Vec::with_capacity(2 * pairs.len());
            for (bound, term) in pairs {
                answer.push(ElTerm::Val(Value::Bool(bound)));
                answer.push(if bound { term } else { ElTerm::Val(Value::Bool(false)) });
            }
            let rust_row = assemble_row(&shape, &answer).unwrap();
            let lean_row = ffi::assemble_lean(pool, &shape, &answer).unwrap();
            prop_assert_eq!(rust_row, lean_row);
        }
    }
}

// @tg: verifies:: [[openspec:frontends#First fault is reported]] {level: integration}
#[test]
fn nul_in_source_is_a_syntax_error_not_a_codec_failure() {
    // Found by fuzzing (task 7.5): a NUL echoed into an error message shifted the
    // NUL-separated error fields and surfaced as `Codec(Internal)`.
    let pool = metastrudel_lean_sys::pool().unwrap();
    for lang in [metastrudel_frontends::Lang::Sparql, metastrudel_frontends::Lang::Cypher] {
        for src in ["\0", "a\0b", "SELECT \0", "MATCH (x) RETURN \0"] {
            match metastrudel_frontends::ffi::names(pool, lang, src) {
                Err(metastrudel_frontends::CompileError::Frontend(e)) => {
                    assert!(!e.message.contains('\0'), "{lang:?} {src:?}");
                }
                other => panic!("{lang:?} {src:?}: expected a FrontendError, got {other:?}"),
            }
        }
    }
}

/* ---------- scenarios of the compile requirements (task 10) ---------- */

use metastrudel_core::query::{Codec, MatchPat, Slot};

/// Every Match of a goal list, however deeply nested.
fn matches_of<'a>(goals: &'a [Goal], out: &mut Vec<&'a MatchPat>) {
    for g in goals {
        match g {
            Goal::Match(m) => out.push(m),
            Goal::Call(..) => {}
            Goal::Or(a, b) => {
                matches_of(a, out);
                matches_of(b, out);
            }
            Goal::Not(b) | Goal::Pi(_, b) | Goal::Sigma(_, b) | Goal::Within(_, b) => matches_of(b, out),
            Goal::Hyp(_, b) => matches_of(b, out),
        }
    }
}

/// The fixture store with the extra names the scenarios use.
fn scenario_store() -> (MemStore, Id) {
    let (store, lib) = fixture_store();
    let (age, unit, homepage, owns) = (Id(70_300), Id(70_301), Id(70_302), Id(70_303));
    let mut ops = vec![
        Op::Assert(atom(age.0, prelude::ROOT, prelude::LINK_TYPE)),
        Op::Assert(atom(unit.0, prelude::ROOT, prelude::LINK_TYPE)),
        Op::Assert(atom(homepage.0, prelude::ROOT, prelude::ATTRIBUTE)),
        Op::Assert(atom(owns.0, prelude::ROOT, prelude::LINK_TYPE)),
        Op::Assert(atom(70_310, prelude::ROOT, Id(70_200))),
    ];
    for (sym, t) in [("age", age), ("unit", unit), ("homepage", homepage), ("owns", owns), ("alice", Id(70_310))] {
        ops.extend(qname(lib, sym, t).into_iter().map(Op::Assert));
    }
    commit_ops(&store, ops);
    (store, lib)
}

// @tg: verifies:: [[openspec:frontends#Front-ends translate into the DSL#A SPARQL query is stored as q: elements]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Front-ends translate into the DSL#Translation equals the hand-written DSL]] {level: unit}
#[test]
fn stored_query_is_q_elements_and_equals_its_printed_dsl() {
    let (store, lib) = scenario_store();
    let view = store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();
    let compiled = sp
        .compile_request("SELECT ?x ?y WHERE { ?x ms:owns ?y }", lib, &view)
        .unwrap();
    let (root, els) = sp.store_compiled(&compiled, lib).unwrap();
    assert!(!els.is_empty());
    for e in &els {
        assert_eq!(e.home, lib, "every element of the QueryGraph is homed in lib");
        assert!((32768..33000).contains(&e.ty.0), "{:?} is typed by the q: vocabulary", e.ty);
    }

    // the DSL text printed for it, compiled by the DSL front-end with home lib
    let codec = metastrudel_codec::LeanCodec::new().unwrap();
    let names = metastrudel_codec::names(&view, lib).unwrap();
    let text = codec.print(&compiled.program, &names, lib, &compiled.locals, &[]).unwrap();
    let (program, locals, _hints) = codec.parse(&text, &names, lib).unwrap();
    let again = codec.encode(lib, &program, &locals).unwrap();
    assert_eq!(metastrudel_codec::root_of(&again), Some(root), "same root id for {text}");
}

// @tg: verifies:: [[openspec:frontends#IRIs denote Elements#Literal id IRI]] {level: unit}
#[test]
fn literal_id_iri_is_a_reference_and_skips_the_name_resolver() {
    let (store, lib) = scenario_store();
    let view = store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();
    // an id no q:Name atom names: only the literal-id rule can resolve it
    let id = Id(0x0186b3d2c4e5f6a7b8c9d0e1f2a3b4c5);
    let src = format!("ASK {{ <urn:metastrudel:id:{:032x}> ms:name ?n }}", id.0);
    let compiled = sp.compile_request(&src, lib, &view).unwrap();
    let mut ms = vec![];
    for c in &compiled.program.clauses {
        matches_of(&c.body, &mut ms);
    }
    assert!(
        ms.iter().any(|m| m.subject == Some(Slot::Const(id))),
        "the subject slot is a reference to the id: {ms:?}"
    );
    // the same IRI spelt as an unnamed IRI is unknown
    let e = expect_fe(sp.compile_request("ASK { <urn:metastrudel:name:nobody> ms:name ?n }", lib, &view));
    assert_eq!(e.kind, ErrorKind::UnknownName);
}

// @tg: verifies:: [[openspec:frontends#IRIs denote Elements#An IRI object is never a Value]] {level: unit}
#[test]
fn an_iri_object_is_never_a_value() {
    let (store, lib) = scenario_store();
    let view = store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();
    let e = expect_fe(sp.compile_request(
        "SELECT ?x WHERE { ?x ms:homepage <http://example.org/> }",
        lib,
        &view,
    ));
    assert_eq!(e.kind, ErrorKind::UnknownName);

    let compiled = sp
        .compile_request(
            "SELECT ?x WHERE { ?x ms:homepage \"http://example.org/\"^^xsd:anyURI }",
            lib,
            &view,
        )
        .unwrap();
    let mut ms = vec![];
    for c in &compiled.program.clauses {
        matches_of(&c.body, &mut ms);
    }
    assert!(
        ms.iter().any(|m| m.object == Some(Slot::Val(Value::Iri("http://example.org/".into())))),
        "the object is the Iri Value: {ms:?}"
    );
}

// @tg: verifies:: [[openspec:frontends#Existence patterns#Optional inside EXISTS is dropped]] {level: unit}
#[test]
fn optional_inside_exists_is_dropped_when_no_filter_reads_it() {
    let (store, lib) = scenario_store();
    let view = store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();
    let compiled = sp
        .compile_request(
            "ASK { ms:alice a ms:Person FILTER EXISTS { ms:alice ms:age ?a OPTIONAL { ?a ms:unit ?u } } }",
            lib,
            &view,
        )
        .unwrap();
    let aux: Vec<&Clause> = compiled.program.clauses.iter().filter(|c| c.pred != compiled.entry).collect();
    assert_eq!(aux.len(), 1, "one auxiliary clause: {aux:?}");
    assert_eq!(aux[0].body.len(), 1, "the single body goal `age alice A`: {:?}", aux[0].body);
    let mut ms = vec![];
    matches_of(&aux[0].body, &mut ms);
    assert_eq!(ms.len(), 1);
    assert_eq!(ms[0].subject, Some(Slot::Const(Id(70_310))));
}

// @tg: verifies:: [[openspec:frontends#Variable names do not change identity#Renamed query has the same id]] {level: unit}
#[test]
fn renamed_variables_give_the_same_root_id() {
    let (store, lib) = fixture_store();
    let view = store.view(AsOf::Now).unwrap();
    let sp = SparqlFrontend::new().unwrap();
    let root = |src: &str| {
        let c = sp.compile_request(src, lib, &view).unwrap();
        sp.store_compiled(&c, lib).unwrap().0
    };
    assert_eq!(
        root("SELECT ?a WHERE { ?a ms:name ?b }"),
        root("SELECT ?x WHERE { ?x ms:name ?y }")
    );
    assert_ne!(
        root("SELECT ?a WHERE { ?a ms:name ?b }"),
        root("SELECT ?a WHERE { ?a ms:knows ?b }")
    );
}

// @tg: verifies:: [[openspec:frontends#Printing back#Round trip through text]] {level: unit}
#[test]
fn rendered_text_compiles_to_the_same_query() {
    let (store, lib) = fixture_store();
    let view = store.view(AsOf::Now).unwrap();
    let names = metastrudel_codec::names(&view, lib).unwrap();
    let sp = SparqlFrontend::new().unwrap();
    let cy = CypherFrontend::new().unwrap();
    for src in [
        "SELECT ?x WHERE { ?x a ms:Person ; ms:name ?n }",
        "SELECT ?x ?n WHERE { ?x a ms:Person OPTIONAL { ?x ms:name ?n } FILTER(!BOUND(?n) || ?n = \"a\") } ORDER BY ?n LIMIT 3",
        "SELECT ?x WHERE { { ?x ms:knows/ms:knows ?y } UNION { ?x ms:name ?y } FILTER NOT EXISTS { ?y ms:knows ?x } }",
    ] {
        let c = sp.compile_request(src, lib, &view).unwrap();
        let text = sp.render_compiled(&c, lib, &names).unwrap();
        assert!(!text.contains("urn:metastrudel:id:"), "{text}");
        assert_eq!(sp.compile_request(&text, lib, &view).unwrap(), c, "{text}");
        assert_eq!(sp.store_compiled(&c, lib).unwrap().0, sp.store_compiled(&sp.compile_request(&text, lib, &view).unwrap(), lib).unwrap().0);
    }
    for src in [
        "MATCH (p:Person) WHERE p.name = 'a' OR NOT (p)-[:knows]->() RETURN p, p.name ORDER BY p.name DESC SKIP 1",
        "MATCH (a:Person)-[r:knows]-(b) OPTIONAL MATCH (b)-[:knows]->(c) RETURN a, r, c",
    ] {
        let c = cy.compile_request(src, lib, &view).unwrap();
        let text = cy.render_compiled(&c, lib, &names).unwrap();
        assert!(!text.contains("urn:metastrudel:id:"), "{text}");
        assert_eq!(cy.compile_request(&text, lib, &view).unwrap(), c, "{text}");
    }
}

// @tg: verifies:: [[openspec:frontends#Printing back]] {level: unit}
#[test]
fn a_stored_query_renders_to_text_with_the_same_root() {
    let (store, lib) = fixture_store();
    let view = store.view(AsOf::Now).unwrap();
    let names = metastrudel_codec::names(&view, lib).unwrap();
    let sp = SparqlFrontend::new().unwrap();
    let src = "SELECT ?x WHERE { ?x a ms:Person ; ms:name ?n }";
    let (root, els, _) = Frontend::compile(&sp, src, &names, lib).unwrap();
    // stored in the library, then read back from the store
    commit_ops(&store, els.into_iter().map(Op::Assert).collect());
    let view = store.view(AsOf::Now).unwrap();
    let graph = metastrudel_codec::load(&view, root).unwrap().unwrap();
    let text = Frontend::render(&sp, &graph, &names).unwrap();
    assert_eq!(Frontend::compile(&sp, &text, &names, lib).unwrap().0, root, "{text}");
}
