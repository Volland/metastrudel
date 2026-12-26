//! The differential scenarios of the front-end spec (add-query-frontends 8.3): for
//! each requirement that states differential verification, queries on a fixed view
//! whose rows are written down (golden rows), run through the Lean reference and
//! the Datalog engine, which must both return exactly those rows.
//!
//! `cargo test -p metastrudel-ref-bridge --features differential --release --test frontend_scenarios`
#![cfg(feature = "differential")]

mod frontend_gen;

use frontend_gen as g;
use metastrudel_core::store::{NoopChecker, OpenStore, Store, WriteTx};
use metastrudel_core::types::{AsOf, Id, Scope};
use metastrudel_core::kernel::Op;
use metastrudel_engine::frontend::{run_frontend, FrontendOutput, FrontendRunOptions};
use metastrudel_frontends::Lang;
use metastrudel_id::SystemClock;
use metastrudel_store_conformance::vectors::{id_j, op_j, term_j};
use metastrudel_store_mem::{commit, MemStore};
use serde_json::{json, Value as J};
use std::collections::BTreeSet;
use std::sync::Arc;

/// A golden cell.
enum C {
    R(Id),
    I(i64),
    S(&'static str),
    Null,
}

use C::*;

fn cell_j(c: &C) -> J {
    match c {
        R(i) => json!({ "ref": id_j(*i) }),
        I(n) => json!({ "val": { "int": n.to_string() } }),
        S(s) => {
            term_j(&metastrudel_core::Term::Val(metastrudel_core::Value::Str((*s).into())))
        }
        Null => J::Null,
    }
}

fn golden(rows: &[&[C]]) -> BTreeSet<String> {
    rows.iter().map(|r| J::Array(r.iter().map(cell_j).collect()).to_string()).collect()
}

fn run(lang: Lang, scope: Scope, query: &str, want: &[&[C]]) {
    run_on(&g::fixture(), lang, scope, query, want)
}

/// Run `query` over `view` through the reference and the engine; both must return
/// exactly the golden rows. An `ASK` is the one empty row when true, no row when false.
fn run_on(view: &g::View, lang: Lang, scope: Scope, query: &str, want: &[&[C]]) {
    let scope_j = match scope {
        Scope::All => json!("all"),
        Scope::Ctx(c) => id_j(c),
    };
    let reply = metastrudel_ref_bridge::ask(&json!({
        "kind": "frontend-eval",
        "lang": match lang { Lang::Sparql => "sparql", Lang::Cypher => "cypher" },
        "home": id_j(g::LIB),
        "scope": scope_j,
        "query": query,
        "commits": [{ "tx": 1000, "delta": view.ops.iter().map(op_j).collect::<Vec<_>>() }],
    }));
    assert!(reply.get("error").is_none(), "{query}: {}", reply["error"]);
    assert_eq!(reply["commits"][0]["ok"], json!(true), "{query}: the fixture commits");
    let want = golden(want);
    let reference: BTreeSet<String> =
        reply["refSet"].as_array().unwrap().iter().map(|r| r.to_string()).collect();
    assert_eq!(reference, want, "reference rows of {query}");
    assert_eq!(reply["agree"], json!(true), "reference translated run of {query}");

    let store = MemStore::open(Arc::new(SystemClock), metastrudel_core::identity::blake3);
    let mut tx = store.write().unwrap();
    for op in &view.ops {
        if let Op::Assert(e) = op {
            tx.put(e.clone());
        }
    }
    commit(tx, &NoopChecker).unwrap();
    let v = store.view(AsOf::Now).unwrap();
    let out = run_frontend(lang, query, g::LIB, scope, &v, FrontendRunOptions::default()).unwrap();
    let rows = match out {
        FrontendOutput::Rows { rows, .. } => rows,
        FrontendOutput::Ask { answer, .. } => if answer { vec![vec![]] } else { vec![] },
    };
    let got: Vec<String> = rows
        .iter()
        .map(|r| J::Array(r.iter().map(|c| c.as_ref().map(term_j).unwrap_or(J::Null)).collect()).to_string())
        .collect();
    assert_eq!(got.len(), got.iter().collect::<BTreeSet<_>>().len(), "{query}: answers are sets");
    assert_eq!(got.into_iter().collect::<BTreeSet<_>>(), want, "engine rows of {query}");
}

const SP: Lang = Lang::Sparql;
const CY: Lang = Lang::Cypher;
const ALL: Scope = Scope::All;
use g::{ALICE, BOB, CAROL, DAN, EVE};

// @tg: verifies:: [[openspec:frontends#Patterns map to Links]] {level: differential}
#[test]
fn patterns_map_to_links() {
    let knows: &[&[C]] = &[&[R(ALICE), R(BOB)], &[R(ALICE), R(CAROL)], &[R(BOB), R(CAROL)], &[R(CAROL), R(ALICE)]];
    run(SP, ALL, "SELECT ?x ?y WHERE { ?x ms:knows ?y }", knows);
    run(CY, ALL, "MATCH (x)-[:knows]->(y) RETURN x, y", knows);
    run(CY, ALL, "MATCH (y)<-[:knows]-(x) RETURN x, y", knows);
}

// @tg: verifies:: [[openspec:frontends#Cypher relationship patterns]] {level: differential}
#[test]
fn cypher_relationship_patterns() {
    // Relationship uniqueness: a and c cannot be reached over the same relationship.
    run(CY, ALL, "MATCH (a)-[:knows]->(b)<-[:knows]-(c) RETURN a, c", &[&[R(ALICE), R(BOB)], &[R(BOB), R(ALICE)]]);
    run(CY, ALL, "MATCH (a {name: \"Bob\"})-[:knows]-(b) RETURN b", &[&[R(ALICE)], &[R(CAROL)]]);
}

// @tg: verifies:: [[openspec:frontends#Property paths expand into patterns]] {level: differential}
#[test]
fn property_paths_expand_into_patterns() {
    run(
        SP, ALL, "SELECT ?x ?z WHERE { ?x ms:knows/ms:knows ?z }",
        &[&[R(ALICE), R(CAROL)], &[R(ALICE), R(ALICE)], &[R(BOB), R(ALICE)], &[R(CAROL), R(BOB)], &[R(CAROL), R(CAROL)]],
    );
    run(SP, ALL, "SELECT ?x WHERE { ms:carol ^ms:knows ?x }", &[&[R(ALICE)], &[R(BOB)]]);
    run(SP, ALL, "SELECT ?y WHERE { ms:alice (ms:knows|ms:parent) ?y }", &[&[R(BOB)], &[R(CAROL)], &[R(EVE)]]);
}

// @tg: verifies:: [[openspec:frontends#Class and label patterns are derived typing]] {level: differential}
#[test]
fn class_and_label_patterns() {
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person }", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)], &[R(EVE)]]);
    run(CY, ALL, "MATCH (x:Person) RETURN x", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)], &[R(EVE)]]);
    run(CY, ALL, "MATCH (x:Robot) RETURN x", &[&[R(DAN)]]);
}

// @tg: verifies:: [[openspec:frontends#Cypher properties are Attribute links#Property map filters]] {level: differential}
#[test]
fn cypher_properties_are_attribute_links() {
    run(CY, ALL, "MATCH (p:Person {name: \"Alice\"}) RETURN p", &[&[R(ALICE)]]);
    run(CY, ALL, "MATCH (p:Person) RETURN p.age", &[&[I(30)], &[I(15)], &[Null], &[I(40)]]);
}

// @tg: verifies:: [[openspec:frontends#Multi-valued properties are noted#Single-valued keys give no note]] {level: differential}
#[test]
fn multi_valued_property_note_appears_exactly_when_single_valued_fails() {
    use metastrudel_frontends::rows::{multi_valued_properties, FrontendNote};
    let view = g::fixture();
    let store = MemStore::open(Arc::new(SystemClock), metastrudel_core::identity::blake3);
    let mut tx = store.write().unwrap();
    for op in &view.ops {
        if let Op::Assert(e) = op {
            tx.put(e.clone());
        }
    }
    commit(tx, &NoopChecker).unwrap();
    let v = store.view(AsOf::Now).unwrap();
    let notes = multi_valued_properties(&v, ALL, &[g::NICK], &mut || Ok(())).unwrap();
    assert_eq!(notes, vec![FrontendNote::MultiValuedProperty { subject: ALICE, attr: g::NICK, count: 2 }]);
    for single in [g::AGE, g::NAME] {
        assert!(multi_valued_properties(&v, ALL, &[single], &mut || Ok(())).unwrap().is_empty());
    }
}

// @tg: verifies:: [[openspec:frontends#GRAPH is a scope#Default graph is the request scope]] {level: differential}
// @tg: verifies:: [[openspec:frontends#GRAPH is a scope#Named graph is a Context]] {level: differential}
// @tg: verifies:: [[openspec:frontends#GRAPH is a scope#GRAPH outside the request scope reads nothing]] {level: differential}
#[test]
fn graph_is_a_scope() {
    run(SP, Scope::Ctx(g::TEAM7), "SELECT ?n WHERE { ?x ms:name ?n }", &[&[S("Bob")]]);
    run(SP, ALL, "SELECT ?n WHERE { GRAPH ms:team42 { ?x ms:name ?n } }", &[&[S("Eve")]]);
    run(SP, Scope::Ctx(g::TEAM7), "SELECT ?n WHERE { GRAPH ms:team42 { ?x ms:name ?n } }", &[]);
}

// @tg: verifies:: [[openspec:frontends#Optional patterns compile to presence masks]] {level: differential}
#[test]
fn optional_patterns_compile_to_presence_masks() {
    run(
        SP, ALL, "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } }",
        &[&[R(ALICE), I(30)], &[R(BOB), I(15)], &[R(CAROL), Null], &[R(EVE), I(40)]],
    );
    run(
        CY, ALL, "MATCH (x:Person) OPTIONAL MATCH (x)-[:knows]->(y) RETURN x, y",
        &[&[R(ALICE), R(BOB)], &[R(ALICE), R(CAROL)], &[R(BOB), R(CAROL)], &[R(CAROL), R(ALICE)], &[R(EVE), Null]],
    );
}

// @tg: verifies:: [[openspec:frontends#Optional patterns are well-designed]] {level: differential}
// @tg: verifies:: [[openspec:frontends#Optional patterns are well-designed#Unbound test after OPTIONAL is accepted]] {level: differential}
// @tg: verifies:: [[openspec:frontends#Filters inside optional parts#Filter inside OPTIONAL on the outer variable alone]] {level: differential}
#[test]
fn well_designed_cases() {
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } FILTER(!BOUND(?a)) }", &[&[R(CAROL)]]);
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person FILTER NOT EXISTS { ?x ms:knows ?y } }", &[&[R(EVE)]]);
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person MINUS { ?x ms:age ?a } }", &[&[R(CAROL)]]);
    // A filter inside OPTIONAL uses the outer variable.
    run(
        SP, ALL, "SELECT ?x ?y WHERE { ?x a ms:Person OPTIONAL { ?x ms:knows ?y FILTER(?x != ms:alice) } }",
        &[&[R(ALICE), Null], &[R(BOB), R(CAROL)], &[R(CAROL), R(ALICE)], &[R(EVE), Null]],
    );
}

// @tg: verifies:: [[openspec:frontends#Absence patterns#MINUS with no shared variable]] {level: differential}
#[test]
fn absence_patterns() {
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person MINUS { ?y a ms:Robot } }", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)], &[R(EVE)]]);
    run(CY, ALL, "MATCH (x:Person) WHERE NOT (x)-[:knows]->() RETURN x", &[&[R(EVE)]]);
}

// @tg: verifies:: [[openspec:frontends#Existence patterns]] {level: differential}
#[test]
fn existence_patterns() {
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person FILTER EXISTS { ?x ms:knows ?y } }", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)]]);
    run(CY, ALL, "MATCH (x:Person) WHERE (x)-[:knows]->(:Person) RETURN x", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)]]);
}

// @tg: verifies:: [[openspec:frontends#Comparisons follow closed primitives]] {level: differential}
#[test]
fn comparisons_follow_closed_primitives() {
    run(SP, ALL, "SELECT ?x WHERE { ?x ms:age ?a FILTER(?a >= 18 && ?a < 40) }", &[&[R(ALICE)]]);
    run(SP, ALL, "SELECT ?x WHERE { ?x ms:age ?a FILTER(?a < 18 || ?a > 35) }", &[&[R(BOB)], &[R(EVE)]]);
    run(CY, ALL, "MATCH (p:Person) WHERE p.age > 20 RETURN p", &[&[R(ALICE)], &[R(EVE)]]);
    // Three-valued: carol's age is null, so NOT null is not true.
    run(CY, ALL, "MATCH (p:Person) WHERE NOT p.age > 20 RETURN p", &[&[R(BOB)]]);
    run(CY, ALL, "MATCH (p:Person) WHERE p.age IS NULL RETURN p", &[&[R(CAROL)]]);
}

// @tg: verifies:: [[openspec:frontends#Answers are sets]] {level: differential}
#[test]
fn answers_are_sets() {
    // alice knows two people, but she is one answer.
    run(SP, ALL, "SELECT ?x WHERE { ?x ms:knows ?y }", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)]]);
    run(CY, ALL, "MATCH (x)-[:knows]->(y) RETURN x", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)]]);
}

/* ---------- scenarios with a view of their own (task 10) ---------- */

/// A small view built for one scenario: a library, types named in it, individuals
/// and Links. Schema is homed in Root; individuals and Links where the scenario says.
struct B {
    ops: Vec<Op>,
    next: u128,
}

const ROOT: Id = metastrudel_core::prelude::ROOT;
const NONE: &[C] = &[];

impl B {
    fn new() -> B {
        B { ops: vec![g::atom(g::LIB, ROOT, metastrudel_core::vocab::Q_LIBRARY)], next: 0 }
    }
    fn id(&mut self) -> u128 {
        self.next += 1;
        96_000 + self.next
    }
    fn ctx(&mut self, c: Id) {
        self.ops.push(g::atom(c, ROOT, metastrudel_core::prelude::CONTEXT));
    }
    /// A named schema Element of `kind` (`TYPE`, `LINK_TYPE`, `ATTRIBUTE`).
    fn schema(&mut self, name: &str, kind: Id) -> Id {
        let id = Id(self.id());
        self.ops.push(g::atom(id, ROOT, kind));
        self.ops.extend(g::qname(g::LIB, name, id));
        id
    }
    fn indiv(&mut self, name: &str, ty: Id, home: Id) -> Id {
        let id = Id(self.id());
        self.ops.push(g::atom(id, home, ty));
        self.ops.extend(g::qname(g::LIB, name, id));
        id
    }
    fn link(&mut self, ty: Id, s: Id, o: Term, home: Id) -> Id {
        let id = self.id();
        self.ops.push(g::link(id, home, ty, s, o));
        Id(id)
    }
    fn sub(&mut self, sub: Id, sup: Id) {
        self.link(metastrudel_core::prelude::SUB_OF, sub, Term::Ref(sup), ROOT);
    }
    fn view(self) -> g::View {
        g::View { ops: self.ops, n: 0, scope: Scope::All }
    }
}

use metastrudel_core::types::Term;
use metastrudel_core::prelude::{ATTRIBUTE, LINK_TYPE, TYPE};

fn int(n: i64) -> Term {
    Term::Val(metastrudel_core::Value::Int(n))
}
fn str_(s: &str) -> Term {
    Term::Val(metastrudel_core::Value::Str(s.into()))
}

// @tg: verifies:: [[openspec:frontends#Patterns map to Links#Relationship binds the Link]] {level: differential}
#[test]
fn relationship_binds_the_link() {
    let mut b = B::new();
    let (laptop, person, owner) = (b.schema("Laptop", TYPE), b.schema("Person", TYPE), b.schema("owner", LINK_TYPE));
    let e = b.indiv("laptop7", laptop, ROOT);
    let alice = b.indiv("alice", person, ROOT);
    let l1 = b.link(owner, e, Term::Ref(alice), ROOT);
    run_on(&b.view(), CY, ALL, "MATCH (e)-[r:owner]->(p) RETURN r", &[&[R(l1)]]);
}

// @tg: verifies:: [[openspec:frontends#Patterns map to Links#Variable predicate skips typing]] {level: differential}
#[test]
fn variable_predicate_skips_typing() {
    let mut b = B::new();
    let (person, name) = (b.schema("Person", TYPE), b.schema("name", ATTRIBUTE));
    let alice = b.indiv("alice", person, ROOT);
    b.link(name, alice, str_("Alice"), ROOT);
    run_on(&b.view(), SP, ALL, "SELECT ?p WHERE { ms:alice ?p ?o }", &[&[R(name)]]);
}

// @tg: verifies:: [[openspec:frontends#Patterns map to Links#Variable predicate with a link subtype]] {level: differential}
#[test]
fn variable_predicate_with_a_link_subtype() {
    let mut b = B::new();
    let (person, knows, friend) = (b.schema("Person", TYPE), b.schema("knows", LINK_TYPE), b.schema("friend", LINK_TYPE));
    b.sub(friend, knows);
    let (alice, bob) = (b.indiv("alice", person, ROOT), b.indiv("bob", person, ROOT));
    b.link(friend, alice, Term::Ref(bob), ROOT);
    run_on(&b.view(), SP, ALL, "SELECT ?p WHERE { ms:alice ms:knows ?o . ms:alice ?p ?o }", &[&[R(friend)]]);
}

// @tg: verifies:: [[openspec:frontends#Cypher relationship patterns#Relationship uniqueness within a MATCH]] {level: differential}
#[test]
fn relationship_uniqueness_within_a_match() {
    let mut b = B::new();
    let (person, knows) = (b.schema("Person", TYPE), b.schema("knows", LINK_TYPE));
    let (alice, bob) = (b.indiv("alice", person, ROOT), b.indiv("bob", person, ROOT));
    b.link(knows, alice, Term::Ref(bob), ROOT);
    run_on(&b.view(), CY, ALL, "MATCH (a)-[r1:knows]-(b)-[r2:knows]-(c) RETURN a, c", &[]);
}

// @tg: verifies:: [[openspec:frontends#Property paths expand into patterns#Sequence path]] {level: differential}
#[test]
fn sequence_path() {
    let mut b = B::new();
    let (person, knows) = (b.schema("Person", TYPE), b.schema("knows", LINK_TYPE));
    let (alice, bob, carol) = (b.indiv("alice", person, ROOT), b.indiv("bob", person, ROOT), b.indiv("carol", person, ROOT));
    b.link(knows, alice, Term::Ref(bob), ROOT);
    b.link(knows, bob, Term::Ref(carol), ROOT);
    run_on(&b.view(), SP, ALL, "SELECT ?z WHERE { ms:alice ms:knows/ms:knows ?z }", &[&[R(carol)]]);
}

// @tg: verifies:: [[openspec:frontends#Class and label patterns are derived typing#Subtype matches a class]] {level: differential}
#[test]
fn subtype_matches_a_class() {
    let mut b = B::new();
    b.ctx(g::TEAM42);
    let (person, employee) = (b.schema("Person", TYPE), b.schema("Employee", TYPE));
    b.sub(employee, person);
    let bob = b.indiv("bob", employee, g::TEAM42);
    run_on(&b.view(), CY, Scope::Ctx(g::TEAM42), "MATCH (p:Person) RETURN p", &[&[R(bob)]]);
}

// @tg: verifies:: [[openspec:frontends#Class and label patterns are derived typing#Two labels]] {level: differential}
#[test]
fn two_labels() {
    let mut b = B::new();
    let (person, employee, manager) = (b.schema("Person", TYPE), b.schema("Employee", TYPE), b.schema("Manager", TYPE));
    b.sub(manager, employee);
    b.sub(manager, person);
    let carol = b.indiv("carol", manager, ROOT);
    run_on(&b.view(), CY, ALL, "MATCH (m:Employee:Person) RETURN m", &[&[R(carol)]]);
}

// @tg: verifies:: [[openspec:frontends#Class and label patterns are derived typing#Non-members are not typed]] {level: differential}
#[test]
fn non_members_are_not_typed() {
    let mut b = B::new();
    b.ctx(g::TEAM7);
    b.ctx(g::TEAM42);
    let person = b.schema("Person", TYPE);
    b.indiv("bob", person, g::TEAM7);
    let eve = b.indiv("eve", person, g::TEAM42);
    run_on(&b.view(), SP, Scope::Ctx(g::TEAM42), "SELECT ?x WHERE { ?x a ms:Person }", &[&[R(eve)]]);
}

// @tg: verifies:: [[openspec:frontends#Cypher properties are Attribute links#Missing property is null]] {level: differential}
#[test]
fn missing_property_is_null() {
    let mut b = B::new();
    let (person, name, age) = (b.schema("Person", TYPE), b.schema("name", ATTRIBUTE), b.schema("age", ATTRIBUTE));
    let alice = b.indiv("alice", person, ROOT);
    b.link(name, alice, str_("Alice"), ROOT);
    let _ = age;
    run_on(&b.view(), CY, ALL, "MATCH (p:Person) RETURN p.name, p.age", &[&[S("Alice"), Null]]);
}

// @tg: verifies:: [[openspec:frontends#Optional patterns compile to presence masks#Optional with no match leaves the variable unbound]] {level: differential}
// @tg: verifies:: [[openspec:frontends#Optional patterns compile to presence masks#Filter inside OPTIONAL]] {level: differential}
#[test]
fn optional_without_a_match_or_failing_its_filter_leaves_the_variable_unbound() {
    let mut b = B::new();
    let (person, age) = (b.schema("Person", TYPE), b.schema("age", ATTRIBUTE));
    let (alice, bob) = (b.indiv("alice", person, ROOT), b.indiv("bob", person, ROOT));
    b.link(age, bob, int(30), ROOT);
    let v = b.view();
    run_on(&v, SP, ALL, "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } }", &[&[R(alice), Null], &[R(bob), I(30)]]);
    // bob's age fails the filter, so his row stays, unbound, and is not absent
    run_on(&v, SP, ALL, "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a FILTER(?a > 40) } }", &[&[R(alice), Null], &[R(bob), Null]]);
}

// Two variables an OPTIONAL left unbound are never equal: the comparison is unknown, and
// the row is dropped. Found by mutation checking of add-query-frontends 8.2: without the
// flag guards the two unbound values compare equal.
// @tg: verifies:: [[openspec:frontends#Filters use three-valued logic#Unknown under OR]] {level: differential}
// @tg: verifies:: [[openspec:frontends#Possibly unbound variables are guarded#Two unbound variables are not equal]] {level: differential}
#[test]
fn two_unbound_variables_are_not_equal() {
    let mut b = B::new();
    let (person, age, shoe) = (b.schema("Person", TYPE), b.schema("age", ATTRIBUTE), b.schema("shoe", ATTRIBUTE));
    let (alice, bob) = (b.indiv("alice", person, ROOT), b.indiv("bob", person, ROOT));
    b.link(age, bob, int(30), ROOT);
    b.link(shoe, bob, int(30), ROOT);
    run_on(
        &b.view(), SP, ALL,
        "SELECT ?x WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } OPTIONAL { ?x ms:shoe ?s } FILTER(?a = ?s) }",
        &[&[R(bob)]],
    );
}

// @tg: verifies:: [[openspec:frontends#Optional patterns compile to presence masks#Filter inside OPTIONAL uses an outer variable]] {level: differential}
#[test]
fn filter_inside_optional_uses_an_outer_variable() {
    let mut b = B::new();
    let (person, age, min) = (b.schema("Person", TYPE), b.schema("age", ATTRIBUTE), b.schema("min", ATTRIBUTE));
    let (alice, bob) = (b.indiv("alice", person, ROOT), b.indiv("bob", person, ROOT));
    b.link(min, alice, int(18), ROOT);
    b.link(age, alice, int(30), ROOT);
    b.link(min, bob, int(40), ROOT);
    b.link(age, bob, int(30), ROOT);
    run_on(
        &b.view(), SP, ALL,
        "SELECT ?x ?a WHERE { ?x ms:min ?m OPTIONAL { ?x ms:age ?a FILTER(?a > ?m) } }",
        &[&[R(alice), I(30)], &[R(bob), Null]],
    );
}

// @tg: verifies:: [[openspec:frontends#Absence patterns#NOT EXISTS in an open context]] {level: differential}
#[test]
fn not_exists_in_an_open_context() {
    let mut b = B::new();
    b.ctx(g::TEAM42);
    let (person, manager) = (b.schema("Person", TYPE), b.schema("manager", LINK_TYPE));
    let (alice, bob) = (b.indiv("alice", person, g::TEAM42), b.indiv("bob", person, g::TEAM42));
    b.link(manager, alice, Term::Ref(bob), g::TEAM42);
    run_on(
        &b.view(), SP, Scope::Ctx(g::TEAM42),
        "SELECT ?x WHERE { ?x a ms:Person FILTER NOT EXISTS { ?x ms:manager ?m } }",
        &[&[R(bob)]],
    );
}

// @tg: verifies:: [[openspec:frontends#Existence patterns#Optional inside EXISTS is kept when a filter reads it]] {level: differential}
#[test]
fn optional_inside_exists_is_kept_when_a_filter_reads_it() {
    let mut b = B::new();
    let (person, age, unit, thing) = (b.schema("Person", TYPE), b.schema("age", LINK_TYPE), b.schema("unit", LINK_TYPE), b.schema("Thing", TYPE));
    let alice = b.indiv("alice", person, ROOT);
    let a1 = b.indiv("a1", thing, ROOT);
    b.link(age, alice, Term::Ref(a1), ROOT);
    let u = b.indiv("u1", thing, ROOT);
    b.link(unit, a1, Term::Ref(u), ROOT);
    let v = b.view();
    run_on(
        &v, SP, ALL,
        "ASK { ms:alice a ms:Person FILTER EXISTS { ms:alice ms:age ?a OPTIONAL { ?a ms:unit ?u } FILTER(!BOUND(?u)) } }",
        &[],
    );
    // without the filter the optional part changes nothing: the EXISTS holds
    run_on(
        &v, SP, ALL,
        "ASK { ms:alice a ms:Person FILTER EXISTS { ms:alice ms:age ?a OPTIONAL { ?a ms:unit ?u } } }",
        &[NONE],
    );
}

// @tg: verifies:: [[openspec:frontends#Filters use three-valued logic#Unknown under OR]] {level: differential}
// @tg: verifies:: [[openspec:frontends#Filters use three-valued logic#Unknown under NOT]] {level: differential}
#[test]
fn unknown_under_or_and_not() {
    let mut b = B::new();
    let (person, age, name) = (b.schema("Person", TYPE), b.schema("age", ATTRIBUTE), b.schema("name", ATTRIBUTE));
    let alice = b.indiv("alice", person, ROOT);
    b.link(name, alice, str_("Alice"), ROOT);
    let bob = b.indiv("bob", person, ROOT);
    b.link(age, bob, int(40), ROOT);
    let v = b.view();
    // alice's age is unknown, and unknown OR true is true
    run_on(&v, CY, ALL, "MATCH (p:Person) WHERE p.age > 30 OR p.name = \"Alice\" RETURN p", &[&[R(alice)], &[R(bob)]]);
    // NOT unknown is unknown, so alice is not returned
    run_on(&v, CY, ALL, "MATCH (p:Person) WHERE NOT p.age > 30 RETURN p", &[]);
}

// @tg: verifies:: [[openspec:frontends#Comparisons follow closed primitives#No numeric promotion]] {level: differential}
#[test]
fn no_numeric_promotion() {
    let mut b = B::new();
    let (item, price) = (b.schema("Item", TYPE), b.schema("price", ATTRIBUTE));
    let (dec_item, int_item) = (b.indiv("decItem", item, ROOT), b.indiv("intItem", item, ROOT));
    b.link(price, dec_item, Term::Val(metastrudel_core::Value::dec(50, 1)), ROOT);
    b.link(price, int_item, int(5), ROOT);
    run_on(&b.view(), SP, ALL, "SELECT ?i WHERE { ?i ms:price ?p FILTER(?p = 5) }", &[&[R(int_item)]]);
}

// @tg: verifies:: [[openspec:frontends#Comparisons follow closed primitives#Ordering across primitives is unknown]] {level: differential}
#[test]
fn ordering_across_primitives_is_unknown() {
    let mut b = B::new();
    let (item, code) = (b.schema("Item", TYPE), b.schema("code", ATTRIBUTE));
    let x = b.indiv("x", item, ROOT);
    b.link(code, x, str_("7"), ROOT);
    let v = b.view();
    run_on(&v, CY, ALL, "MATCH (x) WHERE x.code < 10 RETURN x", &[]);
    run_on(&v, CY, ALL, "MATCH (x) WHERE NOT x.code < 10 RETURN x", &[]);
}

// @tg: verifies:: [[openspec:frontends#Answers are sets#Duplicate witnesses give one row]] {level: differential}
#[test]
fn duplicate_witnesses_give_one_row() {
    let mut b = B::new();
    let (person, laptop, owner) = (b.schema("Person", TYPE), b.schema("Laptop", TYPE), b.schema("owner", LINK_TYPE));
    let alice = b.indiv("alice", person, ROOT);
    for n in ["laptop1", "laptop2"] {
        let l = b.indiv(n, laptop, ROOT);
        b.link(owner, l, Term::Ref(alice), ROOT);
    }
    run_on(&b.view(), CY, ALL, "MATCH (p)<-[:owner]-(e) RETURN p", &[&[R(alice)]]);
}
