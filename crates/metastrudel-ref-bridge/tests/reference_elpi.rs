//! `metastrudel-ref serve` runs lean-elpi solves with the Lean host functions (add-reasoning 3.4,
//! [[openspec:reasoning#Reference host functions]]): a rule base whose `safe` routes to lean-elpi and
//! calls `reach` (datalog) and `person X` (the builtin `of`) is answered in Lean, with no Rust in
//! the loop, and the answers equal `RoutedReasoner`'s.
//!
//! `cargo test -p metastrudel-ref-bridge --features differential --release --test reference_elpi`
#![cfg(feature = "differential")]

use metastrudel_codec::LeanCodec;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::reason::{rule_base, BudgetMeter, CancelToken, Goal, Reasoner};
use metastrudel_core::{OpenStore, Scope, Store};
use metastrudel_engine::RoutedReasoner;
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_ref_bridge::reason_diff as rd;
use metastrudel_ref_bridge::RefProcess;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use std::sync::Arc;

const RULES: &str = "reach X Y :- depends_on X Y.\nreach X Z :- depends_on X Y, reach Y Z.\n\
                     safe X :- person X, pi y\\ (el X _ _, reach X _).\n";

// @tg: verifies:: [[openspec:reasoning#Reference host functions#Reference solves a mixed rule base]] {level: differential}
#[test]
fn the_reference_solves_a_mixed_rule_base_through_the_lean_host_functions() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let mut answered = 0;
    let mut reference = RefProcess::start();
    for seed in 0..12u32 {
        // the generator's data with different random links and types, the same rules, `safe X` in team42
        let ch: Vec<u32> = (0..300)
            .map(|i| {
                (i as u32)
                    .wrapping_mul(2_654_435_761)
                    .wrapping_add(seed * 7919)
            })
            .collect();
        let Ok(case) = rd::probe(&ch, &codec, RULES, "safe", 1, Some(rd::TEAM42)) else {
            continue;
        };
        let (_, _, replies) =
            rd::ask_reference(&case, &mut |r| reference.ask(r)).expect("the reference answers");
        let reply = &replies[0];
        if reply.get("error").is_some() {
            continue;
        }
        assert_ne!(
            reply["outcome"], "not-run",
            "the reference ran the lean-elpi SCC: {reply}"
        );
        // the same rule base and view on RoutedReasoner
        let hash = vectors::hash_named("blake3").unwrap();
        let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
        for (d, t) in &case.commits {
            h.commit(d, *t).expect("the store accepts the commit");
        }
        let at = vectors::resolve(h.store.last_commit(), &case.solves[0].as_of).unwrap();
        let view = h.store.view(at).unwrap();
        let goal = Goal {
            pred: case.solves[0].pred,
            args: vec![Slot::Var(0)],
        };
        let rb = rule_base(&view, &codec, goal.clause())
            .unwrap_or_else(|_| panic!("the rule base collects"));
        let routed = RoutedReasoner::new()
            .with_lean_elpi(Arc::new(ElpiReasoner::new().unwrap()))
            .solve(
                &rb,
                &goal,
                Scope::Ctx(rd::TEAM42),
                &view,
                &BudgetMeter::default(),
                &CancelToken::new(),
            )
            .expect("a routed solve");
        let want = rd::rust_reply(&Ok(routed));
        let got = rd::ref_reply(reply).expect("the reference ran it");
        assert_eq!(got["outcome"], want["outcome"], "seed {seed}");
        assert_eq!(
            got["answers"], want["answers"],
            "seed {seed}: the reference and the router answer alike"
        );
        if !got["answers"].as_array().unwrap().is_empty() {
            answered += 1;
        }
    }
    assert!(
        answered > 0,
        "some seed gives `safe` an answer, or the test shows nothing"
    );
}
