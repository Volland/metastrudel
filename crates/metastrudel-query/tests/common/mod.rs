//! The fixture of `lean/Metastrudel/EvalTests.lean`: its vocabulary, schema
//! and goal helpers, over the in-memory store.
#![allow(dead_code)]

use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::{Answer, Goal, Match, Query, Slot};
use metastrudel_core::*;
use metastrudel_query::{answers, Outcome, RunOptions};
use metastrudel_store_conformance::suite::{atom, link, Harness};
use metastrudel_store_mem::MemStore;

pub const PERSON: Id = Id(70000);
pub const ALICE: Id = Id(70001);
pub const BOB: Id = Id(70002);
pub const NAME: Id = Id(70003);
pub const TEAM42: Id = Id(70004);
pub const TEAM7: Id = Id(70005);
pub const CAROL: Id = Id(70006);
pub const EMPLOYEE: Id = Id(70007);
pub const MANAGER: Id = Id(70008);
pub const OWNS: Id = Id(70009);
pub const OWNER: Id = Id(70011);
pub const ITEM: Id = Id(70012);
pub const AGE: Id = Id(70014);
pub const LAPTOP: Id = Id(70015);
pub const PHONE: Id = Id(70016);
pub const E1: Id = Id(70020);
pub const E2: Id = Id(70021);

pub fn r(x: Id) -> Term {
    Term::Ref(x)
}
pub fn t(x: Id) -> Slot {
    Slot::Term(Term::Ref(x))
}
pub fn s(text: &str) -> Term {
    Term::Val(Value::str(text))
}
pub const X: Slot = Slot::Var(0);
pub const Y: Slot = Slot::Var(1);
pub const Z: Slot = Slot::Var(2);

/// `el I H T S O` with an exact type.
pub fn el(id: Slot, home: Slot, ty: Slot, subject: Slot, object: Slot) -> Goal {
    Goal::Match(Match { id, home, ty, subject, object, ..Default::default() })
}
/// `el X _ T _ _` with the closure flag.
pub fn isa(id: Slot, ty: Id) -> Goal {
    Goal::Match(Match { id, ty: t(ty), with_subtypes: true, ..Default::default() })
}
/// A link-type atom `l S O`.
pub fn lk(l: Id, subject: Slot, object: Slot) -> Goal {
    Goal::Match(Match { shape: Some(Shape::Link), ty: t(l), subject, object, with_subtypes: true, ..Default::default() })
}
pub fn person(x: Slot) -> Goal {
    el(x, Slot::Any, t(PERSON), Slot::Any, Slot::Any)
}
pub fn q(answer: &[u32], body: Vec<Goal>) -> Query {
    Query { answer: answer.to_vec(), body }
}

/// The schema of `EvalTests.lean`.
pub fn schema() -> Vec<Op> {
    vec![
        atom(PERSON, p::ROOT, p::TYPE),
        atom(EMPLOYEE, p::ROOT, p::TYPE),
        link(Id(70030), p::SUB_OF, EMPLOYEE, r(PERSON), None),
        atom(NAME, p::ROOT, p::ATTRIBUTE),
        atom(MANAGER, p::ROOT, p::LINK_TYPE),
        atom(OWNS, p::ROOT, p::TYPE),
        atom(OWNER, p::ROOT, p::LINK_TYPE),
        atom(ITEM, p::ROOT, p::LINK_TYPE),
        atom(AGE, p::ROOT, p::ATTRIBUTE),
        atom(TEAM42, p::ROOT, p::CONTEXT),
        atom(TEAM7, p::ROOT, p::CONTEXT),
    ]
}

pub fn store() -> Harness<MemStore> {
    Harness::new(&|clock| MemStore::open(clock, metastrudel_core::identity::blake3))
}

/// The schema at 1, `d` at 2.
pub fn graph(d: Vec<Op>) -> Harness<MemStore> {
    let h = store();
    h.commit(&schema(), 1).unwrap();
    h.commit(&d, 2).unwrap();
    h
}

/// A homed atom.
pub fn at(id: Id, home: Id, ty: Id) -> Op {
    atom(id, home, ty)
}
/// A Link homed in `home`.
pub fn ln(id: u128, home: Id, ty: Id, subject: Id, object: Term) -> Op {
    let mut o = link(Id(id), ty, subject, object, None);
    if let Op::Assert(n) = &mut o {
        n.home = home;
    }
    o
}

pub fn owns_graph() -> Harness<MemStore> {
    graph(vec![
        at(ALICE, p::ROOT, PERSON),
        at(BOB, p::ROOT, PERSON),
        at(LAPTOP, p::ROOT, PERSON),
        at(PHONE, p::ROOT, PERSON),
        at(E1, p::ROOT, OWNS),
        ln(70042, p::ROOT, OWNER, E1, r(ALICE)),
        ln(70043, p::ROOT, ITEM, E1, r(LAPTOP)),
        at(E2, p::ROOT, OWNS),
        ln(70044, p::ROOT, OWNER, E2, r(BOB)),
        ln(70045, p::ROOT, ITEM, E2, r(PHONE)),
    ])
}

pub fn mgr_graph() -> Harness<MemStore> {
    graph(vec![at(ALICE, TEAM42, PERSON), at(BOB, TEAM42, PERSON), ln(70053, TEAM7, MANAGER, ALICE, r(BOB))])
}

/// The Answers of `q` as of the last commit in All, and the outcome.
pub fn run(h: &Harness<MemStore>, q: &Query, args: &Answer) -> Result<(Vec<Answer>, Outcome), query::engine::EngineError> {
    let v = h.store.view(AsOf::Tx(h.store.last_commit())).unwrap();
    answers(&v, Scope::All, args, q, RunOptions::default())
}

/// The Answers of a query that must run to completion.
pub fn ans(h: &Harness<MemStore>, q: &Query) -> Vec<Answer> {
    let (a, o) = run(h, q, &vec![]).unwrap();
    assert_eq!(o, Outcome::Complete);
    a
}
