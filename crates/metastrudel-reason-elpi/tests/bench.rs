//! The benchmark of add-reasoning 6.6: slice sizes 1,000 / 10,000 / 100,000 and pool sizes 1 / 4 / 8
//! on a scan-heavy goal and a recursion-heavy goal, 16 solves at once.
//!
//! Ignored by default (it measures, it does not assert):
//! `cargo test -p metastrudel-reason-elpi --release --test bench -- --ignored --nocapture`

use metastrudel_codec::LeanCodec;
use metastrudel_core::kernel::Op;
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::reason::{
    rule_base, BudgetMeter, CancelToken, Goal, Outcome, Reasoner, RuleBase,
};
use metastrudel_core::{Id, OpenStore, ReadView, Scope, Store, Term};
use metastrudel_lean_sys::{Config, Pool};
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_ref_bridge::reason_diff as rd;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use std::thread;
use std::time::Instant;

const NODES: usize = 150;

struct World {
    h: Harness<MemStore>,
    rb: RuleBase,
    goal: Goal,
}

/// A chain `n0 -> n1 -> ... ` in team42 (acyclic), and the rules `text`.
fn world(text: &str, name: &str) -> World {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let schema = vec![
        rd::atom(rd::L, p::ROOT, metastrudel_core::vocab::Q_LIBRARY),
        rd::atom(rd::TEAM42, p::ROOT, p::CONTEXT),
        rd::atom(rd::DEP, p::ROOT, p::LINK_TYPE),
    ];
    let mut data: Vec<Op> = (0..NODES)
        .map(|i| rd::atom(rd::node(i), rd::TEAM42, p::NODE))
        .collect();
    for i in 0..NODES - 1 {
        data.push(rd::link(
            Id(70_000 + i as u128),
            rd::TEAM42,
            rd::DEP,
            rd::node(i),
            Term::Ref(rd::node(i + 1)),
        ));
    }
    let rules = rd::encode(&codec, rd::L, text, &rd::names(NODES, &[])).expect("the rules encode");
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    for (d, t) in [(schema, 100), (data, 200), (rules, 300)] {
        h.commit(&d, t).unwrap();
    }
    let pred = rd::pred_id(&codec, rd::L, name, 1).unwrap();
    let goal = Goal {
        pred,
        args: vec![Slot::Var(0)],
    };
    let view = h
        .store
        .view(
            vectors::resolve(
                h.store.last_commit(),
                &vectors::AsOfSpec {
                    tx: None,
                    valid: None,
                },
            )
            .unwrap(),
        )
        .unwrap();
    let rb = rule_base(&view, &codec, goal.clause())
        .unwrap_or_else(|_| panic!("the rule base collects"));
    drop(view);
    World { h, rb, goal }
}

fn timed(w: &World, pool: &'static Pool, slice: u64, solves: usize) -> (f64, u64) {
    let view =
        w.h.store
            .view(
                vectors::resolve(
                    w.h.store.last_commit(),
                    &vectors::AsOfSpec {
                        tx: None,
                        valid: None,
                    },
                )
                .unwrap(),
            )
            .unwrap();
    let view: &(dyn ReadView + Sync) = &view;
    let (rb, goal) = (&w.rb, &w.goal);
    let reasoner = ElpiReasoner::on(pool).with_slice(slice).forced();
    let t0 = Instant::now();
    let steps = thread::scope(|sc| {
        let hs: Vec<_> = (0..solves)
            .map(|_| {
                sc.spawn(|| {
                    let s = reasoner
                        .solve(
                            rb,
                            goal,
                            Scope::Ctx(rd::TEAM42),
                            view,
                            &BudgetMeter::default(),
                            &CancelToken::new(),
                        )
                        .expect("a solve");
                    assert_eq!(s.outcome, Outcome::Complete);
                    s.steps_used
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).sum::<u64>()
    });
    (t0.elapsed().as_secs_f64() * 1000.0, steps / solves as u64)
}

#[test]
#[ignore]
fn slice_and_pool_sizes() {
    // scan-heavy: a scan of `depends_on` (a row per link) for every Element, joined by `=`; recursion-heavy: the transitive closure along the chain
    let scan = world("p0 X :- pi y\\ (el X _ _, depends_on Y _, X = Y).", "p0");
    let rec = world("reach X Y :- pi z\\ (depends_on X Y).\nreach X Z :- pi z\\ (depends_on X Y, reach Y Z).\nq0 X :- pi z\\ reach n0 X.", "q0");
    println!("| pool | slice | goal | 16 solves (ms) | steps per solve |");
    println!("|---|---|---|---|---|");
    for workers in [1usize, 4, 8] {
        let pool: &'static Pool = Box::leak(Box::new(
            Pool::start(Config {
                workers,
                ..Config::default()
            })
            .unwrap(),
        ));
        for slice in [1_000u64, 10_000, 100_000] {
            for (name, w) in [("scan-heavy", &scan), ("recursion-heavy", &rec)] {
                let _ = timed(w, pool, slice, 2); // warm up
                let (ms, steps) = timed(w, pool, slice, 16);
                println!("| {workers} | {slice} | {name} | {ms:.0} | {steps} |");
            }
        }
    }
}
