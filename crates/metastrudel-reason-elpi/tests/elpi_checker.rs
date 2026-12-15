//! The ElpiChecker (add-certified-checking 6.2, design D2): one test per scenario of the requirements
//! it implements, asserting the violation set, the outcome and the steps used. The checking
//! predicates are rule texts encoded by the Lean codec into a store committed through the kernel.

use metastrudel_codec::LeanCodec;
use metastrudel_core::check::{CheckError, Mode, Obligation, Outcome, MAX_COMMIT_STEPS};
use metastrudel_core::kernel::{commit_graph, view, Op, Present, Rule, Source, TxRuleId};
use metastrudel_core::reason::{Outcome as SolveOutcome, ReasonError, Solutions};
use metastrudel_core::{identity, prelude as p, vocab, AsOf, Id, NewElement, Term, Value};
use metastrudel_reason_elpi::checker::{map_result, ElpiChecker};
use metastrudel_ref_bridge::reason_diff::{encode, pred_id};

const LIB: Id = Id(77_100);
const TEAM42: Id = Id(77_101);
const ALICE: Id = Id(77_102);
const PERSON: Id = Id(77_103);
const EMAIL: Id = Id(77_104);

const RULES: &str = "valid M \"a@b.c\".\nvalid M \"d@e.f\".\nloop_p M X :- loop_p M X.\nbad_p M X :- nosuch M X.\n\
    three \"a\" \"b\" \"c\".\nmember_here M X :- el X _ _.\nclassified M X :- val X V.";

fn atom(id: Id, home: Id, ty: Id) -> Op {
    Op::Assert(NewElement { id, home, ty, link: None, valid: None })
}

struct Fixture {
    live: Present,
    codec: LeanCodec,
}

impl Fixture {
    fn new() -> Fixture {
        let codec = LeanCodec::new().expect("the Lean pool starts");
        let mut g = vocab::base();
        let schema = vec![
            atom(LIB, p::ROOT, vocab::Q_LIBRARY),
            atom(PERSON, p::ROOT, p::TYPE),
            atom(EMAIL, p::ROOT, p::TYPE),
            atom(TEAM42, p::ROOT, p::CONTEXT),
            atom(ALICE, TEAM42, PERSON),
        ];
        g = commit_graph(identity::blake3, &g, &schema, 100).expect("schema").0;
        let rules = encode(&codec, LIB, RULES, &[]).expect("the rules encode");
        g = commit_graph(identity::blake3, &g, &rules, 200).expect("rules").0;
        Fixture { live: Present::new(view(&g, AsOf::Now)), codec }
    }

    fn pred(&self, name: &str, arity: usize) -> Id {
        pred_id(&self.codec, LIB, name, arity).expect("the predicate")
    }

    fn checker(&self) -> ElpiChecker {
        ElpiChecker::new(Box::new(self.codec)).expect("the checker").with_workers(3)
    }

    fn ob(&self, name: &str, arity: usize, mode: Mode, subject: Term) -> Obligation {
        Obligation {
            pred: self.pred(name, arity),
            mode,
            ctx: TEAM42,
            carrier: match subject {
                Term::Ref(x) => x,
                Term::Val(_) => Id(77_200 + subject_tag(&subject)),
            },
            subject,
            refined: EMAIL,
        }
    }
}

fn subject_tag(t: &Term) -> u128 {
    match t {
        Term::Val(Value::Str(s)) => s.len() as u128,
        _ => 0,
    }
}

fn s(x: &str) -> Term {
    Term::Val(Value::str(x))
}

fn names(r: &metastrudel_core::check::CheckReport) -> Vec<&'static str> {
    r.violations.iter().map(|v| v.rule.name()).collect()
}

// @tg: verifies:: [[openspec:certified-checking#Commit-mode judgment#Checking predicate holds]] {level: unit}
#[test]
fn a_predicate_that_holds_gives_no_violation() {
    let f = Fixture::new();
    let o = f.ob("valid", 2, Mode::Commit(1000), s("a@b.c"));
    let r = f.checker().judge_live(&f.live, AsOf::Tx(200), &[o.clone()]).unwrap();
    assert!(r.violations.is_empty());
    assert_eq!(r.judged.len(), 1);
    assert_eq!((r.judged[0].outcome, r.judged[0].obligation.clone()), (Outcome::Holds, o));
    assert!(r.judged[0].steps >= 1 && r.judged[0].steps <= 1000);
}

// @tg: verifies:: [[openspec:certified-checking#Commit-mode judgment#Checking predicate fails]] {level: unit}
// @tg: verifies:: [[openspec:certified-checking#Checking rule ids#Source and rule of a failed obligation]] {level: unit}
#[test]
fn a_predicate_that_fails_is_one_external_fails_from_the_elpi_checker() {
    let f = Fixture::new();
    let o = f.ob("valid", 2, Mode::Commit(1000), s("nope"));
    let r = f.checker().judge_live(&f.live, AsOf::Tx(200), &[o.clone()]).unwrap();
    assert_eq!(r.violations.len(), 1);
    let v = &r.violations[0];
    assert_eq!(v.rule, Rule::Tx(TxRuleId::ExternalFails));
    assert_eq!(v.source, Source::Checker("elpi".into()));
    let mut related = [o.refined, o.pred];
    related.sort();
    assert_eq!(v.elements, vec![o.carrier, related[0], related[1]]);
    assert_eq!(v.context, Some(TEAM42));
    assert_eq!(r.judged[0].outcome, Outcome::Fails);
}

// @tg: verifies:: [[openspec:certified-checking#Checking violation granularity#One violation per obligation]] {level: unit}
#[test]
fn one_violation_per_failing_obligation() {
    let f = Fixture::new();
    let a = f.ob("valid", 2, Mode::Commit(1000), s("nope"));
    let b = f.ob("valid", 2, Mode::Commit(1000), s("never"));
    let c = f.ob("valid", 2, Mode::Commit(1000), s("a@b.c"));
    let r = f.checker().judge_live(&f.live, AsOf::Tx(200), &[a.clone(), b.clone(), c]).unwrap();
    assert_eq!(names(&r), vec!["external-fails", "external-fails"]);
    let carriers: Vec<Id> = r.violations.iter().map(|v| v.elements[0]).collect();
    assert!(carriers.contains(&a.carrier) && carriers.contains(&b.carrier) && a.carrier != b.carrier);
}

// @tg: verifies:: [[openspec:certified-checking#Budget exhaustion rejects the commit#Looping checking predicate]] {level: unit}
// @tg: verifies:: [[openspec:certified-checking#Fuel is counted per obligation#Limit not a multiple of the slice]] {level: unit}
#[test]
fn a_looping_predicate_is_external_budget_after_exactly_n_steps_whatever_the_slice() {
    let f = Fixture::new();
    for slice in [1u64, 7, 1000, 10_000] {
        let o = f.ob("loop_p", 2, Mode::Commit(1500), Term::Ref(ALICE));
        let r = f.checker().with_slice(slice).judge_live(&f.live, AsOf::Tx(200), &[o]).unwrap();
        assert_eq!(names(&r), vec!["external-budget"], "slice {slice}");
        assert_eq!((r.judged[0].outcome, r.judged[0].steps), (Outcome::Budget, 1500), "slice {slice}");
    }
}

// @tg: verifies:: [[openspec:certified-checking#Fuel is counted per obligation#Slice size does not matter]] {level: unit}
#[test]
fn slice_size_changes_neither_outcome_nor_steps() {
    let f = Fixture::new();
    let o = f.ob("member_here", 2, Mode::Commit(100_000), Term::Ref(ALICE));
    let base = f.checker().with_slice(1000).judge_live(&f.live, AsOf::Tx(200), &[o.clone()]).unwrap();
    let small = f.checker().with_slice(1).judge_live(&f.live, AsOf::Tx(200), &[o]).unwrap();
    assert_eq!(base.judged[0].outcome, Outcome::Holds);
    assert_eq!((small.judged[0].outcome, small.judged[0].steps), (base.judged[0].outcome, base.judged[0].steps));
}

// @tg: verifies:: [[openspec:certified-checking#Fuel is counted per obligation#Two obligations, two budgets]] {level: unit}
#[test]
fn each_obligation_has_its_own_budget() {
    let f = Fixture::new();
    // each needs a few steps of its own and fits its budget; the budgets are not shared
    let a = f.ob("valid", 2, Mode::Commit(40), s("a@b.c"));
    let b = f.ob("valid", 2, Mode::Commit(40), s("d@e.f"));
    let r = f.checker().judge_live(&f.live, AsOf::Tx(200), &[a, b]).unwrap();
    assert!(r.violations.is_empty());
    assert_eq!(r.judged.len(), 2);
    assert!(r.judged.iter().all(|j| j.outcome == Outcome::Holds && j.steps <= 40));
}

// @tg: verifies:: [[openspec:certified-checking#Budget exhaustion rejects the commit#Reasoning error]] {level: unit}
// @tg: verifies:: [[openspec:certified-checking#Judgment outcomes#LF predicate in commit mode]] {level: unit}
#[test]
fn a_reasoning_error_is_external_error() {
    let f = Fixture::new();
    // a predicate that Calls an undefined one, one with the wrong arity, one that is not defined at all
    for (name, arity) in [("bad_p", 2), ("three", 3), ("valid", 3)] {
        let o = Obligation { pred: f.pred(name, arity), ..f.ob("valid", 2, Mode::Commit(1000), s("a@b.c")) };
        let r = f.checker().judge_live(&f.live, AsOf::Tx(200), &[o]).unwrap();
        assert_eq!(names(&r), vec!["external-error"], "{name}/{arity}");
        assert_eq!(r.judged[0].outcome, Outcome::Error);
    }
}

// @tg: verifies:: [[openspec:certified-checking#Budget exhaustion rejects the commit#Mode written without metastrudel-tx]] {level: unit}
#[test]
fn commit_zero_is_external_budget_without_solving() {
    let f = Fixture::new();
    let o = f.ob("valid", 2, Mode::Commit(0), s("a@b.c"));
    let r = f.checker().judge_live(&f.live, AsOf::Tx(200), &[o]).unwrap();
    assert_eq!(names(&r), vec!["external-budget"]);
    assert_eq!((r.judged[0].outcome, r.judged[0].steps), (Outcome::Budget, 0));
}

// @tg: verifies:: [[openspec:certified-checking#Aggregate commit budget#Too many obligations in one commit]] {level: unit}
#[test]
fn past_the_aggregate_cap_none_is_judged_and_each_is_external_budget() {
    let f = Fixture::new();
    // 50,001 obligations of mode `commit 1000`: no checking predicate is run
    let many: Vec<Obligation> = (0..50_001u128)
        .map(|i| Obligation { carrier: Id(80_000 + i), subject: Term::Ref(Id(80_000 + i)), ..f.ob("valid", 2, Mode::Commit(1000), s("a@b.c")) })
        .collect();
    let r = f.checker().judge_live(&f.live, AsOf::Tx(200), &many).unwrap();
    assert_eq!(r.violations.len(), 50_001);
    assert!(r.violations.iter().all(|v| v.rule == Rule::Tx(TxRuleId::ExternalBudget)));
    assert!(r.judged.is_empty(), "nothing was judged");
    // at the cap exactly, every obligation is judged: 5 × 10,000,000 = 50,000,000
    let five: Vec<Obligation> = (0..5u128)
        .map(|i| Obligation { carrier: Id(81_000 + i), subject: s(&format!("a@b.c")), ..f.ob("valid", 2, Mode::Commit(10_000_000), s("a@b.c")) })
        .map(|o| Obligation { ctx: TEAM42, ..o })
        .collect();
    assert_eq!(five.iter().map(|o| o.budget()).sum::<u128>(), MAX_COMMIT_STEPS);
    let r = f.checker().judge_live(&f.live, AsOf::Tx(200), &five).unwrap();
    assert!(r.violations.is_empty() && r.judged.len() == 5);
    // one more budget unit past it, none is judged and all are `external-budget`
    let mut six = five.clone();
    six.push(Obligation { carrier: Id(81_100), ..five[0].clone() });
    let r = f.checker().judge_live(&f.live, AsOf::Tx(200), &six).unwrap();
    assert_eq!(r.violations.len(), 6);
    assert!(r.judged.is_empty());
}

#[test]
fn the_report_does_not_depend_on_the_order_of_the_obligations_or_on_duplicates() {
    let f = Fixture::new();
    let obs = vec![
        f.ob("valid", 2, Mode::Commit(1000), s("nope")),
        f.ob("loop_p", 2, Mode::Commit(300), Term::Ref(ALICE)),
        f.ob("bad_p", 2, Mode::Commit(1000), Term::Ref(ALICE)),
        f.ob("valid", 2, Mode::Commit(1000), s("a@b.c")),
    ];
    let a = f.checker().judge_live(&f.live, AsOf::Tx(200), &obs).unwrap();
    let mut shuffled = obs.clone();
    shuffled.reverse();
    shuffled.push(obs[0].clone());
    let b = f.checker().with_workers(1).judge_live(&f.live, AsOf::Tx(200), &shuffled).unwrap();
    assert_eq!(a, b);
    assert_eq!(names(&a), {
        let mut n = vec!["external-fails", "external-budget", "external-error"];
        n.sort_by_key(|x| Rule::from_name(x).unwrap().index());
        n
    });
}

// @tg: verifies:: [[openspec:certified-checking#Offline obligations do not block commit#Offline predicate is deferred]] {level: unit}
#[test]
fn offline_obligations_pass_through() {
    let f = Fixture::new();
    let o = f.ob("valid", 2, Mode::Offline(1_000_000), s("nope"));
    let r = f.checker().judge_live(&f.live, AsOf::Tx(200), &[o]).unwrap();
    assert!(r.violations.is_empty() && r.judged.is_empty());
}

// @tg: verifies:: [[openspec:certified-checking#Infrastructure faults are not outcomes#Store fault during a commit-mode judgment]] {level: unit}
#[test]
fn the_outcome_table_is_total_and_faults_are_errors_not_outcomes() {
    let sol = |answers: usize, outcome: SolveOutcome| -> Result<Solutions, ReasonError> {
        Ok(Solutions { answers: vec![vec![]; answers], outcome, steps_used: 0, notes: vec![], routes: vec![] })
    };
    // an answer is `holds`, whatever the outcome (an answer before a fault is an answer)
    for o in [SolveOutcome::Complete, SolveOutcome::Truncated, SolveOutcome::Exhausted, SolveOutcome::Cancelled] {
        assert_eq!(map_result(sol(1, o)), Ok(Outcome::Holds));
    }
    assert_eq!(map_result(sol(0, SolveOutcome::Complete)), Ok(Outcome::Fails));
    assert_eq!(map_result(sol(0, SolveOutcome::Exhausted)), Ok(Outcome::Budget));
    assert!(matches!(map_result(sol(0, SolveOutcome::Truncated)), Err(CheckError::Internal(_))));
    assert!(matches!(map_result(sol(0, SolveOutcome::Cancelled)), Err(CheckError::Internal(_))));
    let store = metastrudel_core::StoreError::Poisoned;
    assert_eq!(map_result(sol(0, SolveOutcome::Failed(store.clone()))), Err(CheckError::Store(store)));
    // the deterministic errors are the outcome `error`
    for e in [
        ReasonError::UnknownPredicate(Id(1)),
        ReasonError::Arity { pred: Id(1), expected: 2, got: 3 },
        ReasonError::NonGroundAnswer(Id(1)),
        ReasonError::ScopeUnbound(Id(1)),
        ReasonError::Engine("x".into()),
    ] {
        assert_eq!(map_result(Err(e)), Ok(Outcome::Error));
    }
    // a host or runtime error is a fault of the infrastructure
    for e in [ReasonError::Host("h".into()), ReasonError::Runtime("r".into())] {
        assert!(matches!(map_result(Err(e)), Err(CheckError::Internal(_))));
    }
}
