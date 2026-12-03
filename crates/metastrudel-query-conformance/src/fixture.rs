//! The fixture of `lean/Metastrudel/EvalTests.lean`: its vocabulary, schema
//! and goal helpers, over any store.

use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::{Answer, EngineError, Goal, Match, Query, Slot};
use metastrudel_core::*;
use metastrudel_query::{answers, Outcome, RunOptions};
use metastrudel_store_conformance::suite::{atom, link, Harness, Make};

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
pub fn not(body: Vec<Goal>) -> Goal {
    Goal::Not { locals: vec![], body }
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

/// The schema at 1, `d` at 2.
pub fn graph<S: Store>(make: Make<S>, d: Vec<Op>) -> Harness<S> {
    let h = Harness::new(make);
    h.commit(&schema(), 1).unwrap();
    h.commit(&d, 2).unwrap();
    h
}

/// The schema at 1, then `n` Persons from id 1,000,000, 10,000 to a commit.
pub fn persons<S: Store>(make: Make<S>, n: u128) -> Harness<S> {
    let h = Harness::new(make);
    h.commit(&schema(), 1).unwrap();
    let mut t = 2;
    let mut i = 0;
    while i < n {
        let d: Vec<Op> = (i..(i + 10_000).min(n)).map(|k| at(Id(1_000_000 + k), p::ROOT, PERSON)).collect();
        i += d.len() as u128;
        h.commit(&d, t).unwrap();
        t += 1;
    }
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

pub fn owns_graph<S: Store>(make: Make<S>) -> Harness<S> {
    graph(
        make,
        vec![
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
        ],
    )
}

pub fn mgr_graph<S: Store>(make: Make<S>) -> Harness<S> {
    graph(make, vec![at(ALICE, TEAM42, PERSON), at(BOB, TEAM42, PERSON), ln(70053, TEAM7, MANAGER, ALICE, r(BOB))])
}

/// The view as of the last commit.
pub fn last_view<S: Store>(h: &Harness<S>) -> S::View<'_> {
    h.store.view(AsOf::Tx(h.store.last_commit())).unwrap()
}

/// The Answers of `q` as of the last commit in All, and the outcome.
pub fn run<S: Store>(h: &Harness<S>, q: &Query, args: &Answer) -> Result<(Vec<Answer>, Outcome), EngineError> {
    answers(&last_view(h), Scope::All, args, q, RunOptions::default())
}

/// The Answers of a query that must run to completion.
pub fn ans<S: Store>(h: &Harness<S>, q: &Query) -> Vec<Answer> {
    let (a, o) = run(h, q, &vec![]).unwrap();
    assert_eq!(o, Outcome::Complete);
    a
}

/// The versions the store has touched so far.
pub fn touched<S: Store>(h: &Harness<S>) -> u64 {
    h.store.counters().versions_touched
}
