//! Integration tests of add-certified-checking 8.4 that need no Ledger: the judging view's clipping
//! seen from a real checking predicate, and a store opened without the reasoner.

use metastrudel_codec::LeanCodec;
use metastrudel_core::check::{FrameView, Mode, Obligation};
use metastrudel_core::kernel::{commit_graph, view, Op, Present};
use metastrudel_core::query::engine::Slot;
use metastrudel_core::query::NameEntry;
use metastrudel_core::reason::{rule_base, BudgetMeter, CancelToken, Goal, Reasoner};
use metastrudel_core::{identity, prelude as p, vocab, AsOf, Id, NewElement, Store, Term};
use metastrudel_core::{ReadView, Scope};
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_ref_bridge::reason_diff::{encode, pred_id};
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::parse_request;
use metastrudel_store_mem::MemStore;
use metastrudel_tx::{TxChecker, Writer};
use serde_json::Value as J;
use std::path::Path;
use std::sync::Arc;

const LIB: Id = Id(78_100);
const TEAM42: Id = Id(78_101);
const TEAM7: Id = Id(78_102);
const PERSON: Id = Id(78_103);
const ALICE: Id = Id(78_104);
const BOB: Id = Id(78_105);

fn atom(id: Id, home: Id, ty: Id) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: None,
        valid: None,
    })
}

const RULES: &str = "persons X :- pi y\\ el X _ person.";

// @tg: verifies:: [[openspec:certified-checking#Checking predicates read only the judging view#Scope All is clipped]] {level: integration}
#[test]
fn a_checking_predicate_scanning_scope_all_sees_only_the_frame() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let ns = vec![NameEntry {
        symbol: "person".into(),
        target: PERSON,
        declared_type: p::TYPE,
    }];
    let mut g = vocab::base();
    let schema = vec![
        atom(LIB, p::ROOT, vocab::Q_LIBRARY),
        atom(PERSON, p::ROOT, p::TYPE),
        atom(TEAM42, p::ROOT, p::CONTEXT),
        atom(TEAM7, p::ROOT, p::CONTEXT),
        atom(ALICE, TEAM42, PERSON),
        atom(BOB, TEAM7, PERSON),
    ];
    g = commit_graph(identity::blake3, &g, &schema, 100)
        .expect("schema")
        .0;
    let rules = encode(&codec, LIB, RULES, &ns).expect("the rules encode");
    g = commit_graph(identity::blake3, &g, &rules, 200)
        .expect("rules")
        .0;
    let live = Present::new(view(&g, AsOf::Now));
    let o = Obligation {
        pred: pred_id(&codec, LIB, "persons", 1).expect("the predicate"),
        mode: Mode::Commit(10_000),
        ctx: TEAM42,
        carrier: ALICE,
        subject: Term::Ref(ALICE),
        refined: PERSON,
    };
    let frame = FrameView::build(&live, &codec, &o, AsOf::Tx(200)).expect("the frame");
    let goal = Goal {
        pred: o.pred,
        args: vec![Slot::Var(0)],
    };
    let rb = rule_base(&frame, &codec, goal.clause()).unwrap_or_else(|_| panic!("rules collect"));
    let persons = |scope: Scope| -> Vec<Id> {
        let s = ElpiReasoner::new()
            .unwrap()
            .solve(
                &rb,
                &goal,
                scope,
                &frame,
                &BudgetMeter::default(),
                &CancelToken::new(),
            )
            .expect("a solve");
        let mut ids: Vec<Id> = s
            .answers
            .iter()
            .map(|a| match &a[0] {
                Term::Ref(x) => *x,
                t => panic!("{t:?}"),
            })
            .collect();
        ids.sort();
        ids
    };
    // alice is a Member of team42, bob only of team7
    assert_eq!(
        persons(Scope::All),
        vec![ALICE],
        "scope All is clipped to the frame"
    );
    assert_eq!(persons(Scope::Ctx(TEAM42)), vec![ALICE]);
    assert_eq!(
        persons(Scope::Ctx(TEAM7)),
        Vec::<Id>::new(),
        "team7 is not in the frame"
    );
    // the store holds bob, and only the frame hides him
    assert!(live.find(BOB).is_some() && frame.get(BOB).unwrap().is_none());
}

fn vector(file: &str) -> J {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../testvectors/v1/certified-checking/missing-elpichecker-fails-closed")
        .join(file);
    serde_json::from_str(&std::fs::read_to_string(p).unwrap()).unwrap()
}

/// The vector's base graph in a store, and its commit rejected with no reasoner.
fn rejected_without_reasoner(file: &str) -> (usize, String, Id) {
    let j = vector(file);
    let serve = &j["request"];
    let h = Harness::new(&|clock| MemStore::new(clock));
    for (d, at) in &parse_request(&serve["request"]).unwrap().commits {
        let _ = h.commit(d, *at);
    }
    let last = h.store.last_commit();
    let tx = TxChecker::without_reasoner(Writer::Client, Arc::new(LeanCodec::new().unwrap()));
    let (d, at) = parse_request(&serve["then"]).unwrap().commits.remove(0);
    let before = Present::new(view_all(&h));
    let vs = match h.commit_with(&d, at, &tx) {
        Err(vs) => vs,
        Ok(r) => panic!("the commit succeeded at {}", r.tx),
    };
    assert_eq!(h.store.last_commit(), last, "nothing is written");
    assert_eq!(Present::new(view_all(&h)).elems, before.elems);
    (vs.len(), vs[0].rule.name().to_string(), vs[0].elements[0])
}

fn view_all(h: &Harness<MemStore>) -> Vec<metastrudel_core::Element> {
    use metastrudel_core::{ReadView, ScanPattern};
    h.store
        .view(AsOf::Now)
        .unwrap()
        .scan_all(&ScanPattern::default())
        .unwrap()
}

// @tg: verifies:: [[openspec:certified-checking#Missing ElpiChecker fails closed#No reasoner]] {level: integration}
#[test]
fn a_commit_mode_obligation_without_a_reasoner_is_one_external_unavailable() {
    let (n, rule, first) = rejected_without_reasoner("no-reasoner.json");
    assert_eq!((n, rule.as_str()), (1, "external-unavailable"));
    // the violation names the Value Link that raised the obligation
    assert_eq!(first, Id(0x12502));
}

// @tg: verifies:: [[openspec:certified-checking#Missing ElpiChecker fails closed#No reasoner to load a checking predicate]] {level: integration}
#[test]
fn an_external_link_without_a_reasoner_is_one_external_unavailable() {
    let (n, rule, _) = rejected_without_reasoner("no-reasoner-to-load-a-checking-predicate.json");
    assert_eq!((n, rule.as_str()), (1, "external-unavailable"));
}

// @tg: verifies:: [[openspec:certified-checking#Checking vocabulary#Fresh store has the vocabulary]] {level: unit}
#[test]
fn a_fresh_store_has_the_checking_vocabulary() {
    use metastrudel_core::vocab::*;
    let store = MemStore::new(metastrudel_store_conformance::suite::ScriptedClock::new(0));
    let v = store.view(AsOf::Now).unwrap();
    let el = |id: Id| {
        v.get(id)
            .unwrap()
            .unwrap_or_else(|| panic!("{id:?} is missing"))
    };
    let ledger = el(CHK_LEDGER);
    assert_eq!((ledger.ty, ledger.home), (p::CONTEXT, p::ROOT));
    assert_eq!(el(CHK_VERDICT).ty, p::TYPE);
    for id in 40962..=40966u128 {
        assert_eq!(el(Id(id)).ty, p::LINK_TYPE, "{id}");
    }
    // the whole range [40960, 41024) is reserved, and what is stored is homed in Root
    for id in 40960..=CHK_LF_SOURCE.0 {
        assert_eq!(el(Id(id)).home, p::ROOT, "{id}");
    }
}
