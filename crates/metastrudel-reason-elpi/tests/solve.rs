//! The lean-elpi reasoner against a store (add-reasoning 6.4): a rule base stored through the
//! codec, solved on a Lean worker whose host predicates read the store's view.

use metastrudel_codec::wire::{self, Payload};
use metastrudel_codec::LeanCodec;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::reason::{
    rule_base, BudgetMeter, CancelToken, Goal, Outcome, Reasoner, RuleBase,
};
use metastrudel_core::{Element, Id, OpenStore, ReadView, ScanPattern, Scope, Store, Term};
use metastrudel_reason_elpi::host::{host_callback, HostCtx};
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_ref_bridge::reason_diff as rd;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use std::collections::BTreeSet;

struct Fixture {
    h: Harness<MemStore>,
    rb: RuleBase,
    goal: Goal,
}

/// A store with the generator's data and one rule `p0 X :- pi y\ el X _ _.` (higher-order, so it
/// routes to lean-elpi), and its rule base.
fn fixture() -> Fixture {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let case = rd::probe(
        &vec![0u32; 300],
        &codec,
        "p0 X :- pi y\\ el X _ _.",
        "p0",
        1,
        None,
    )
    .expect("a case");
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    for (d, t) in &case.commits {
        h.commit(d, *t).expect("the store accepts the commit");
    }
    let goal = Goal {
        pred: case.solves[0].pred,
        args: vec![Slot::Var(0)],
    };
    let at = vectors::resolve(h.store.last_commit(), &case.solves[0].as_of).expect("as-of");
    let view = h.store.view(at).expect("a view");
    let rb = rule_base(&view, &codec, goal.clause())
        .unwrap_or_else(|_| panic!("the rule base collects"));
    Fixture { h, rb, goal }
}

fn view_of(f: &Fixture) -> impl ReadView + '_ {
    let at = f.h.store.last_commit();
    f.h.store
        .view(
            vectors::resolve(
                at,
                &vectors::AsOfSpec {
                    tx: None,
                    valid: None,
                },
            )
            .unwrap(),
        )
        .unwrap()
}

fn ids(answers: &[Vec<Term>]) -> BTreeSet<Id> {
    answers
        .iter()
        .map(|a| match &a[0] {
            Term::Ref(x) => *x,
            t => panic!("an answer that is not an id: {t:?}"),
        })
        .collect()
}

// @tg: verifies:: [[openspec:reasoning#Host predicates for stored facts#Scan from lean-elpi equals a store scan]] {level: integration}
#[test]
fn a_lean_elpi_scan_equals_a_store_scan() {
    let f = fixture();
    let view = view_of(&f);
    let reasoner = ElpiReasoner::new().expect("the reasoner starts");
    for scope in [Scope::All, Scope::Ctx(rd::TEAM42), Scope::Ctx(rd::TEAM7)] {
        let budget = BudgetMeter::default();
        let got = reasoner
            .solve(&f.rb, &f.goal, scope, &view, &budget, &CancelToken::new())
            .expect("a solve");
        assert_eq!(got.outcome, Outcome::Complete, "scope {scope:?}");
        let pattern = ScanPattern {
            member_of: if let Scope::Ctx(m) = scope {
                Some(m)
            } else {
                None
            },
            ..ScanPattern::default()
        };
        let want: BTreeSet<Id> = view
            .scan_all(&pattern)
            .unwrap()
            .iter()
            .map(|e| e.id)
            .collect();
        assert!(!want.is_empty(), "the scope {scope:?} has Elements");
        assert_eq!(ids(&got.answers), want, "the Elements of {scope:?}");
        assert!(got.steps_used > 0);
    }
}

// @tg: verifies:: [[openspec:reasoning#Steps used are reported#Steps used do not depend on slicing]] {level: integration}
#[test]
fn slice_size_changes_neither_answers_nor_outcome_nor_steps() {
    let f = fixture();
    let view = view_of(&f);
    let run = |slice: u64, steps: u64| {
        let reasoner = ElpiReasoner::new().unwrap().with_slice(slice);
        let budget = BudgetMeter::new(metastrudel_core::reason::Budget {
            steps,
            ..Default::default()
        });
        let s = reasoner
            .solve(
                &f.rb,
                &f.goal,
                Scope::All,
                &view,
                &budget,
                &CancelToken::new(),
            )
            .expect("a solve");
        (ids(&s.answers), s.outcome, s.steps_used)
    };
    let want = run(1_000_000, 1_000_000);
    assert_eq!(want.1, Outcome::Complete);
    for slice in [1u64, 7, 64, 1_000, 10_000] {
        assert_eq!(run(slice, 1_000_000), want, "slices of {slice}");
    }
    // a step limit that is not a multiple of the slice size: the same prefix of work either way
    let limit = want.2 / 2 + 1;
    let a = run(limit, limit);
    assert_eq!(a.1, Outcome::Exhausted, "half the steps are not enough");
    for slice in [1u64, 7, 64] {
        let b = run(slice, limit);
        assert_eq!(
            (b.1.clone(), b.2),
            (a.1.clone(), a.2),
            "limit {limit} in slices of {slice}"
        );
        assert_eq!(b.0, a.0, "the answers found within {limit} steps");
    }
}

// @tg: verifies:: [[openspec:reasoning#Host predicates for stored facts#Scan from lean-elpi equals a store scan]] {level: unit}
#[test]
fn metastrudel_get_answers_the_visible_version() {
    let f = fixture();
    let view = view_of(&f);
    let budget = BudgetMeter::default();
    let cancel = CancelToken::new();
    let ctx = HostCtx::new(&view, None, &budget, &cancel);
    let get = |id: Id| -> (u8, Vec<u8>) {
        let mut req = Vec::new();
        metastrudel_core::codec::enc_id(&mut req, id);
        let (mut out, mut n) = (std::ptr::null_mut(), 0usize);
        // SAFETY: `ctx` is live and the buffers are valid.
        let rc =
            unsafe { host_callback(ctx.address(), 1, req.as_ptr(), req.len(), &mut out, &mut n) };
        assert_eq!(rc, 0);
        let bytes = unsafe { std::slice::from_raw_parts(out, n) }.to_vec();
        (bytes[0], bytes[1..].to_vec())
    };
    let known = rd::TEAM42;
    let (status, body) = get(known);
    assert_eq!(status, 0);
    let Payload::Elements(es) = &wire::decode(&body).unwrap()[0] else {
        panic!("elements expected")
    };
    let want: Option<Element> = view.get(known).unwrap();
    assert_eq!(es.first(), want.as_ref(), "get returns the visible version");
    let (status, body) = get(Id(999_999_999));
    assert_eq!(status, 0);
    let Payload::Elements(es) = &wire::decode(&body).unwrap()[0] else {
        panic!("elements expected")
    };
    assert!(es.is_empty(), "an unknown id has no version");
}
