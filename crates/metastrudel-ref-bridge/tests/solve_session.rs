//! The lean-elpi solve session over the C ABI (add-reasoning 6.3): `start`, `slice` and
//! `drop` of `metastrudel_solve_*`, with byte payloads only. A rule base whose clause has a
//! cut (so it routes to lean-elpi) is stored through the codec and committed to a store; its
//! view goes to `start`; the slices of 1, 64 and 10,000 steps give the same answers and use the
//! same steps ([[openspec:reasoning#Steps used are reported]]).
//!
//! `cargo test -p metastrudel-ref-bridge --release --test solve_session`

use metastrudel_codec::wire::{self, Payload};
use metastrudel_codec::LeanCodec;
use metastrudel_core::query::{Clause, Term as QTerm};
use metastrudel_core::{Id, OpenStore, ReadView, ScanPattern, Store};
use metastrudel_lean_sys::{self as sys, EntryPoint, Lane};
use metastrudel_ref_bridge::reason_diff as rd;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;

fn call(f: EntryPoint, req: Vec<Payload>) -> Vec<Payload> {
    let pool = sys::pool().expect("the Lean pool starts");
    let bytes = wire::encode(&req);
    // SAFETY: `f` is a solve entry point of `metastrudel-lean-sys`.
    let (status, body) = pool
        .run(Lane::Offline, move || unsafe { sys::call_raw(f, &bytes) })
        .expect("the call runs");
    assert_eq!(status, 0, "the call answers status ok");
    wire::decode(&body).expect("the reply decodes")
}

fn ids(v: &[u128]) -> Payload {
    Payload::Ids(v.iter().map(|x| Id(*x)).collect())
}

// @tg: verifies:: [[openspec:reasoning#Steps used are reported#Steps used do not depend on slicing]] {level: integration}
// @tg: verifies:: [[openspec:reasoning#lean-elpi runs in-process through Elpi.Host#Stored rule set runs]] {level: integration}
#[test]
fn slices_of_any_size_answer_alike_and_use_the_same_steps() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    // data and schema from the generator's fixture, one rule with a cut in library L
    let case = rd::probe(
        &vec![0u32; 300],
        &codec,
        "p0 X :- el X _ _, !.",
        "p0",
        1,
        None,
    )
    .expect("a case");
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    let mut last = 0;
    for (d, t) in &case.commits {
        h.commit(d, *t).expect("the store accepts the commit");
        last = *t;
    }
    let at = vectors::resolve(h.store.last_commit(), &case.solves[0].as_of).expect("as-of");
    let view = h.store.view(at).expect("a view");
    let elements = view
        .scan_all(&ScanPattern::default())
        .expect("the view's Elements");
    assert!(!elements.is_empty());
    let pred = case.solves[0].pred;
    let goal = Clause {
        pred: Id(0),
        args: vec![QTerm::Var(0)],
        body: vec![],
    };

    let run = |n: u128| -> (Vec<Vec<Payload>>, u128) {
        let r = call(
            sys::metastrudel_solve_start,
            vec![
                ids(&[0, 0, pred.0, 100_000, last as u128]),
                Payload::Clauses(vec![goal.clone()]),
                Payload::Elements(elements.clone()),
                Payload::Text(String::new()),
            ],
        );
        let [Payload::Ids(ok), Payload::Id(handle), Payload::Text(msg)] = &r[..] else {
            panic!("start reply: {r:?}")
        };
        assert_eq!(ok, &vec![Id(1)], "start failed: {msg}");
        let (mut answers, mut used) = (Vec::new(), 0u128);
        loop {
            let r = call(sys::metastrudel_solve_slice, vec![ids(&[handle.0, n])]);
            let [Payload::Ids(st), Payload::Clauses(cl), Payload::Text(msg)] = &r[..] else {
                panic!("slice reply: {r:?}")
            };
            used += st[1].0;
            match st[0].0 {
                0 => answers.push(vec![Payload::Clauses(cl.clone())]),
                1 => {}
                2 => break,
                s => panic!("slice status {s}: {msg}"),
            }
        }
        let d = call(sys::metastrudel_solve_drop, vec![ids(&[handle.0])]);
        assert!(d.is_empty());
        (answers, used)
    };
    let (want, steps) = run(1_000_000);
    assert!(!want.is_empty(), "the goal has an answer");
    assert!(steps > 0);
    for n in [1u128, 64, 10_000] {
        let (got, used) = run(n);
        assert_eq!(got, want, "answers in slices of {n}");
        assert_eq!(used, steps, "steps used in slices of {n}");
    }
}

// @tg: verifies:: [[openspec:reasoning#LF solve session#Proof term with its leaves]] {level: integration}
#[test]
fn an_lf_solve_returns_a_proof_and_its_leaves_over_the_abi() {
    let lf = "#lf\nid : type.\na : id.\nb : id.\nc : id.\nlink : id -> id -> type.\nreach : id -> id -> type.\n\
              reach_step : reach X Y <- link X Y.\nreach_trans : reach X Z <- link X Y <- reach Y Z.\n";
    let r = call(
        sys::metastrudel_solve_start_lf,
        vec![
            Payload::Text(lf.into()),
            Payload::Text("link".into()),
            Payload::Text("link a b\nlink b c".into()),
        ],
    );
    let [Payload::Ids(ok), Payload::Id(handle), Payload::Text(msg)] = &r[..] else {
        panic!("start reply: {r:?}")
    };
    assert_eq!(ok, &vec![Id(1)], "start failed: {msg}");
    let r = call(
        sys::metastrudel_solve_lf,
        vec![ids(&[handle.0, 100_000]), Payload::Text("reach a c".into())],
    );
    let [Payload::Ids(st), Payload::Text(proof), Payload::Text(leaves), Payload::Text(_), Payload::Text(msg)] =
        &r[..]
    else {
        panic!("solve reply: {r:?}")
    };
    assert_eq!(st[0], Id(0), "an answer: {msg}");
    assert!(st[1].0 > 0, "fuel used");
    assert!(proof.contains("reach_trans"), "a proof term: {proof}");
    let mut ls: Vec<&str> = leaves.split('\0').collect();
    ls.sort();
    assert_eq!(ls, vec!["(lf.leaf link [a, b])", "(lf.leaf link [b, c])"]);
    let none = call(
        sys::metastrudel_solve_lf,
        vec![ids(&[handle.0, 100_000]), Payload::Text("reach c a".into())],
    );
    let [Payload::Ids(st), ..] = &none[..] else {
        panic!("{none:?}")
    };
    assert_eq!(st[0], Id(1), "no answer from c");
    let d = call(sys::metastrudel_solve_drop, vec![ids(&[handle.0, 1])]);
    assert!(d.is_empty());
}
