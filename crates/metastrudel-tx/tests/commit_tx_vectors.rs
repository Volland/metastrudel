//! The commit-path vectors of `testvectors/v1/certified-checking/` (add-certified-checking 7.1): for
//! every `commit-tx` vector, and every `history` vector whose steps are all commits, the Rust
//! `TxChecker` on the in-memory store accepts or rejects exactly as the Lean reference does, with the
//! same violations (source, rule, elements, Context). The base graph is committed through the kernel
//! only, as the reference does (a commit the kernel rejects leaves the graph).

mod common;
use common::{normalised, Config, Runner};
use metastrudel_codec::LeanCodec;
use metastrudel_core::check::Mode;
use metastrudel_core::check::Obligation;
use metastrudel_core::kernel::Delta;
use metastrudel_core::kernel::{view, Present};
use metastrudel_core::{identity, AsOf, Violation};
use metastrudel_core::{CommitResult, Timestamp};
use metastrudel_core::{Store, WriteTx};
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::{id_j, parse_request, term_j, violation_j};
use metastrudel_store_mem::MemStore;
use metastrudel_tx::obligations::live_obligations;
use metastrudel_tx::{TxChecker, Writer};
use serde_json::{json, Value as J};
use std::path::Path;
use std::sync::Arc;

fn corpus() -> Vec<(String, J)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1/certified-checking");
    let mut out = Vec::new();
    let mut stack = vec![dir];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(d).unwrap().flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "json") {
                let j: J = serde_json::from_str(&std::fs::read_to_string(&p).unwrap()).unwrap();
                out.push((p.display().to_string(), j));
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// A store holding the commits of a serve request, written through the kernel only.
fn base(serve: &J) -> Harness<MemStore> {
    let h = Harness::new(&|clock| MemStore::new(clock));
    let r = parse_request(serve).expect("the base request");
    for (d, clock) in &r.commits {
        // a rejected commit leaves the graph
        let _ = h.commit(d, *clock);
    }
    h
}

fn one_commit(j: &J) -> (Delta, Timestamp) {
    let r = parse_request(j).expect("the commit request");
    assert_eq!(r.commits.len(), 1, "a commit step has one commit");
    r.commits.into_iter().next().unwrap()
}

fn reply(r: Result<CommitResult, Vec<Violation>>) -> J {
    match r {
        Ok(res) => json!({ "ok": true, "lastTx": res.tx }),
        Err(vs) => {
            json!({ "ok": false, "violations": vs.iter().map(violation_j).collect::<Vec<_>>() })
        }
    }
}

fn checker(codec: &LeanCodec, reasoner: bool) -> TxChecker {
    let c = Arc::new(*codec);
    if reasoner {
        TxChecker::new(Writer::Client, c).expect("the reasoner starts")
    } else {
        TxChecker::without_reasoner(Writer::Client, c)
    }
}

// @tg: verifies:: [[openspec:certified-checking#Checker composition]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Missing ElpiChecker fails closed]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Checking predicates load]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#External predicate mode]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#The Ledger is written only by the offline checker]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Commit-mode guarantee is a store invariant]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#External predicate mode#Missing mode]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Element refinements#Decidable form on an atom type]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Commit-mode guarantee is a store invariant#Clause change re-judges unaffected Contexts]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Checking predicates load#Wrong arity]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Checking predicates load#LF predicate with negation]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#The Ledger is written only by the offline checker#Forged Verdict]] {level: differential}
#[test]
fn commit_tx_vectors_agree_with_the_reference() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let mut compared = 0;
    let mut failures = Vec::new();
    for (name, j) in corpus() {
        let serve = &j["request"];
        let (want, got) = match serve["kind"].as_str() {
            Some("commit-tx") => {
                let h = base(&serve["request"]);
                let tx = checker(&codec, serve["reasoner"] != json!(false));
                let (d, clock) = one_commit(&serve["then"]);
                (j["expected"].clone(), reply(h.commit_with(&d, clock, &tx)))
            }
            _ => continue,
        };
        compared += 1;
        if want != got {
            failures.push(format!("{name}\n  want {want}\n  got  {got}"));
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {compared} differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert!(
        compared >= 20,
        "the commit vectors were not found ({compared})"
    );
    let _ = (identity::blake3, AsOf::Now);
}

fn mode_s(o: &Obligation) -> String {
    match o.mode {
        Mode::Commit(n) => format!("commit {n}"),
        Mode::Offline(n) => format!("offline {n}"),
    }
}

fn ob_j(o: &Obligation) -> J {
    json!({ "pred": id_j(o.pred), "mode": mode_s(o), "ctx": id_j(o.ctx), "carrier": id_j(o.carrier),
            "subject": term_j(&o.subject), "refined": id_j(o.refined) })
}

fn sorted(mut v: Vec<J>) -> Vec<String> {
    let mut s: Vec<String> = v.drain(..).map(|j| j.to_string()).collect();
    s.sort();
    s
}

// @tg: verifies:: [[openspec:certified-checking#Element obligations]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#External obligations]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Obligation identity]] {level: differential}
/// The live obligations the Rust FastChecker side lists, with the Element case of typing, are the
/// ones the reference lists (`liveObligations`); with no Verdict in the graph, the offline ones are
/// pending.
// @tg: verifies:: [[openspec:certified-checking#External obligations#Open context raises no obligation]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Obligation identity#Refined range raises an obligation]] {level: differential}
#[test]
fn live_obligations_agree_with_the_reference() {
    let mut compared = 0;
    for (name, j) in corpus() {
        let serve = &j["request"];
        if serve["kind"] != "obligations" {
            continue;
        }
        let h = base(&serve["request"]);
        let live = Present::new(view(
            &h.store.write().unwrap().snapshot().unwrap(),
            AsOf::Now,
        ));
        let obs = live_obligations(&live);
        let want: Vec<J> = j["expected"]["obligations"].as_array().unwrap().clone();
        assert_eq!(
            sorted(obs.iter().map(ob_j).collect()),
            sorted(want),
            "{name}: obligations"
        );
        let off: Vec<J> = obs.iter().filter(|o| !o.is_commit()).map(ob_j).collect();
        assert_eq!(
            sorted(off),
            sorted(j["expected"]["pending"].as_array().unwrap().clone()),
            "{name}: pending"
        );
        compared += 1;
    }
    assert!(
        compared >= 3,
        "the obligation vectors were not found ({compared})"
    );
}

/* ---------- composition: the parts after the first non-empty one do not run ---------- */

use metastrudel_core::query::{
    Clause, Codec, CodecFailure, Hints, Local, NameEntry, Program, QueryGraph,
};
use metastrudel_core::{prelude as p, vocab, Element, Id, NewElement, Op, Term};
use std::sync::atomic::{AtomicUsize, Ordering};

/// The Lean codec, counting the rule-base reads (`clauses_of`) the checkers make: the ElpiChecker's
/// part and the Frame comparison are the only readers, so a count of zero shows neither ran.
struct Counting(LeanCodec, Arc<AtomicUsize>);

impl Codec for Counting {
    fn parse(
        &self,
        t: &str,
        n: &[NameEntry],
        h: Id,
    ) -> Result<(Program, Vec<Local>, Hints), CodecFailure> {
        self.0.parse(t, n, h)
    }
    fn print(
        &self,
        a: &Program,
        n: &[NameEntry],
        h: Id,
        l: &[Local],
        hs: &[Option<String>],
    ) -> Result<String, CodecFailure> {
        self.0.print(a, n, h, l, hs)
    }
    fn encode(&self, h: Id, a: &Program, l: &[Local]) -> Result<Vec<NewElement>, CodecFailure> {
        self.0.encode(h, a, l)
    }
    fn decode(&self, q: &QueryGraph) -> Result<(Program, Vec<Local>), CodecFailure> {
        self.0.decode(q)
    }
    fn clauses_of(&self, h: Id, a: Id, e: &[Element]) -> Result<Vec<Clause>, CodecFailure> {
        self.1.fetch_add(1, Ordering::SeqCst);
        self.0.clauses_of(h, a, e)
    }
    fn clause_heads(&self, h: Id, e: &[Element]) -> Result<Vec<(Id, Id)>, CodecFailure> {
        self.0.clause_heads(h, e)
    }
    fn retract_program(&self, h: Id, r: Id, e: &[Element]) -> Result<Delta, CodecFailure> {
        self.0.retract_program(h, r, e)
    }
}

fn vector(dir: &str, file: &str) -> J {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../testvectors/v1/certified-checking")
        .join(dir)
        .join(file);
    serde_json::from_str(&std::fs::read_to_string(p).unwrap()).unwrap()
}

/// Replay the `commit-tx` vector under a counting TxChecker: the reply and the rule-base reads.
fn counted(j: &J, codec: LeanCodec) -> (J, usize) {
    let n = Arc::new(AtomicUsize::new(0));
    let c: Arc<dyn Codec + Send + Sync> = Arc::new(Counting(codec, n.clone()));
    let tx = TxChecker::new(Writer::Client, c).expect("the reasoner starts");
    let serve = &j["request"];
    let h = base(&serve["request"]);
    let (d, clock) = one_commit(&serve["then"]);
    let r = reply(h.commit_with(&d, clock, &tx));
    (r, n.load(Ordering::SeqCst))
}

// @tg: verifies:: [[openspec:certified-checking#Checker composition#FastChecker violation short-circuits]] {level: unit}
// @tg: verifies:: [[openspec:certified-checking#Composition stays in the Checker step#Kernel violation skips the composition]] {level: unit}
#[test]
fn a_fastchecker_violation_stops_before_the_elpi_checker_reads_a_rule_base() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let short = vector(
        "checker-composition",
        "fastchecker-violation-short-circuits.json",
    );
    let (got, reads) = counted(&short, codec);
    assert_eq!(got, short["expected"], "the FastChecker's violation alone");
    assert_eq!(
        reads, 0,
        "no rule base was read after the FastChecker's violation"
    );
    // the control: a commit the FastChecker accepts does reach the ElpiChecker
    let ok = vector("commit-mode-judgment", "checking-predicate-holds.json");
    let (got, reads) = counted(&ok, codec);
    assert_eq!(got["ok"], json!(true));
    assert!(
        reads > 0,
        "a clean commit reads the rule base of its obligation"
    );
}

// @tg: verifies:: [[openspec:certified-checking#Checking predicates load#Loading is checked alongside a FastChecker violation]] {level: unit}
#[test]
fn a_guard_violation_stops_before_the_fastchecker_and_the_elpi_checker() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let j = vector(
        "checking-predicates-load",
        "loading-is-checked-alongside-a-fastchecker-violation.json",
    );
    let (got, reads) = counted(&j, codec);
    assert_eq!(got, j["expected"]);
    assert_eq!(
        got["violations"].as_array().unwrap().len(),
        1,
        "the guard's violation alone"
    );
    assert_eq!(reads, 0);
}

fn atom(id: u128, home: Id, ty: Id) -> Op {
    Op::Assert(NewElement {
        id: Id(id),
        home,
        ty,
        link: None,
        valid: None,
    })
}

// @tg: verifies:: [[openspec:certified-checking#The Ledger is written only by the offline checker]] {level: unit}
#[test]
fn a_ledger_commit_may_only_write_the_ledger() {
    let codec = Arc::new(LeanCodec::new().expect("the Lean pool starts"));
    let h = Harness::new(&|clock| MemStore::new(clock));
    let ledger = TxChecker::without_reasoner(Writer::Ledger, codec.clone());
    let client = TxChecker::without_reasoner(Writer::Client, codec);
    // a Ledger commit that asserts an Element outside chk:Ledger
    let outside = vec![atom(90_001, p::ROOT, p::TYPE)];
    let Err(vs) = h.commit_with(&outside, 10, &ledger) else {
        panic!("rejected")
    };
    assert_eq!(
        vs.iter().map(|v| v.rule.name()).collect::<Vec<_>>(),
        vec!["ledger-scope"]
    );
    assert_eq!(vs[0].elements, vec![Id(90_001)]);
    // a client commit that asserts an Element homed in chk:Ledger
    let inside = vec![atom(90_002, vocab::CHK_LEDGER, vocab::CHK_VERDICT)];
    let Err(vs) = h.commit_with(&inside, 20, &client) else {
        panic!("rejected")
    };
    assert_eq!(
        vs.iter().map(|v| v.rule.name()).collect::<Vec<_>>(),
        vec!["ledger-write"]
    );
    // the same Element is a legal Ledger commit
    assert!(
        h.commit_with(&inside, 30, &ledger).is_ok(),
        "the offline checker writes the Ledger"
    );
}

// @tg: verifies:: [[openspec:certified-checking#Ledger commits keep Verdicts current#A Ledger commit cannot reach into another Context]] {level: unit}
#[test]
fn a_ledger_commit_cannot_reach_into_another_context() {
    let codec = Arc::new(LeanCodec::new().expect("the Lean pool starts"));
    let h = Harness::new(&|clock| MemStore::new(clock));
    let ledger = TxChecker::without_reasoner(Writer::Ledger, codec.clone());
    let client = TxChecker::without_reasoner(Writer::Client, codec);
    let (rel, team42, alice) = (90_010, 90_011, 90_012);
    let setup = vec![
        atom(rel, p::ROOT, p::LINK_TYPE),
        atom(team42, p::ROOT, p::CONTEXT),
        atom(alice, p::ROOT, p::NODE),
    ];
    assert!(h.commit_with(&setup, 10, &client).is_ok());
    let link = |id: u128, ty: Id, s: u128, o: Term| {
        Op::Assert(NewElement {
            id: Id(id),
            home: vocab::CHK_LEDGER,
            ty,
            link: Some((Id(s), o)),
            valid: None,
        })
    };
    // each is homed in chk:Ledger, passes the kernel, and would change a judging view of team42
    let cases = [
        ("a Type", atom(90_020, vocab::CHK_LEDGER, p::TYPE)),
        (
            "a Link on team42",
            link(90_020, Id(rel), team42, Term::Ref(Id(alice))),
        ),
        (
            "a Membership in team42",
            link(90_020, p::MEMBERSHIP, team42, Term::Ref(Id(alice))),
        ),
        (
            "a Verdict Link on team42",
            link(90_020, vocab::CHK_CONTEXT, team42, Term::Ref(Id(team42))),
        ),
    ];
    for (i, (what, op)) in cases.into_iter().enumerate() {
        let Err(vs) = h.commit_with(&vec![op], 20 + i as i64, &ledger) else {
            panic!("{what} was accepted")
        };
        assert_eq!(
            vs.iter().map(|v| v.rule.name()).collect::<Vec<_>>(),
            vec!["ledger-scope"],
            "{what}"
        );
        assert_eq!(vs[0].elements, vec![Id(90_020)], "{what}");
    }
    // a Verdict and its own Link, asserted together, are a legal Ledger commit
    let verdict = vec![
        atom(90_030, vocab::CHK_LEDGER, vocab::CHK_VERDICT),
        link(90_031, vocab::CHK_CONTEXT, 90_030, Term::Ref(Id(team42))),
    ];
    assert!(h.commit_with(&verdict, 40, &ledger).is_ok());
}

/* ---------- the Ledger: history vectors with drain, pending and verdicts ---------- */

use metastrudel_reason_elpi::checker::ElpiChecker;
use metastrudel_store_conformance::vectors::op_j;
use metastrudel_tx::ledger::{drain, list_verdicts, pending, Judgement, VOutcome, VerdictFilter};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn live_now(h: &Harness<MemStore>) -> (Present, i64) {
    let g = h.store.write().unwrap().snapshot().unwrap();
    (Present::new(view(&g, AsOf::Now)), h.store.last_commit())
}

/// One `history` vector on a store: the result of each step, as the reference writes it. The judge
/// records no steps used, as the reference does (the steps of a Verdict are checked separately).
fn history(codec: &LeanCodec, j: &J) -> J {
    history_store(codec, j).1
}

fn history_store(codec: &LeanCodec, j: &J) -> (Harness<MemStore>, J) {
    let r = Runner::new(*codec, &j["request"]["request"], Config::default());
    let results: Vec<J> = j["request"]["steps"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| r.exec(s))
        .collect();
    (r.h, J::Array(results))
}

// @tg: verifies:: [[openspec:certified-checking#Verdict records]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Verdict currency]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Ledger commits keep Verdicts current]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Offline checker drains to quiescence]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Pending obligations are recomputed]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#The Ledger is written only by the offline checker]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Verdict records#Verdict on a Value]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Verdict values#Outcome and time of a failure]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Verdict currency#Unrelated commit keeps a Verdict current]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Verdict currency#Member change makes a Verdict stale]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Verdict currency#Schema change makes every Verdict stale]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Verdict currency#New clause makes a Verdict stale]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Ledger commits keep Verdicts current#Recording a Verdict does not re-trigger it]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#The Ledger is written only by the offline checker#Client Link to a Verdict]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#The Ledger is written only by the offline checker#Retracting a judged element]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Offline judgment#Raising the offline limit re-judges]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Offline checker drains to quiescence#Orphan Verdict is retracted]] {level: differential}
#[test]
fn history_vectors_agree_with_the_reference() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let mut compared = 0;
    let mut failures = Vec::new();
    for (name, j) in corpus() {
        if j["request"]["kind"] != "history" {
            continue;
        }
        let want: Vec<J> = j["expected"]["steps"]
            .as_array()
            .unwrap()
            .iter()
            .map(normalised)
            .collect();
        let got: Vec<J> = history(&codec, &j)
            .as_array()
            .unwrap()
            .iter()
            .map(normalised)
            .collect();
        compared += 1;
        if want != got {
            failures.push(format!(
                "{name}\n  want {}\n  got  {}",
                J::Array(want),
                J::Array(got)
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {compared} differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert!(
        compared >= 17,
        "the history vectors were not found ({compared})"
    );
}

/* ---------- Verdict queries and monitoring ---------- */

use metastrudel_tx::ledger::{live_verdicts, pending_with_age};

fn judged_store(codec: &LeanCodec, dir: &str, file: &str) -> (Harness<MemStore>, J) {
    let j = vector(dir, file);
    let (h, r) = history_store(codec, &j);
    (h, r)
}

// @tg: verifies:: [[openspec:certified-checking#Verdict queries#List failing Verdicts]] {level: integration}
#[test]
fn failing_verdicts_are_listed_with_their_currency_steps_and_limit() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let (h, _) = judged_store(&codec, "verdict-queries", "list-failing-verdicts.json");
    let (live, last) = live_now(&h);
    let list = |f: VerdictFilter| list_verdicts(&live, &codec, AsOf::Tx(last), &f).unwrap();
    let all = list(VerdictFilter::default());
    assert_eq!(all.len(), 2);
    let failing = list(VerdictFilter {
        failing: true,
        ..Default::default()
    });
    assert_eq!(failing.len(), 2, "both Verdicts of the vector fail");
    assert!(failing
        .iter()
        .all(|r| r.current && r.verdict.limit > 0 && r.verdict.outcome == VOutcome::Fails));
    assert!(list(VerdictFilter {
        outcome: Some(VOutcome::Holds),
        ..Default::default()
    })
    .is_empty());
    let one = &all[0].verdict.ob;
    let by_carrier = list(VerdictFilter {
        carrier: Some(one.carrier),
        ..Default::default()
    });
    assert_eq!(
        by_carrier.len(),
        1,
        "a filter on the carrier keeps one Verdict"
    );
    assert_eq!(
        list(VerdictFilter {
            ctx: Some(one.ctx),
            pred: Some(one.pred),
            ..Default::default()
        })
        .len(),
        2
    );
}

// @tg: verifies:: [[openspec:certified-checking#Verdict queries#Verdicts by ordinary query]] {level: integration}
#[test]
fn verdicts_are_data_in_the_scope_chk_ledger() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let (h, _) = judged_store(&codec, "verdict-queries", "list-failing-verdicts.json");
    let (live, _) = live_now(&h);
    let atoms = live
        .elems
        .iter()
        .filter(|e| e.ty == vocab::CHK_VERDICT && e.home == vocab::CHK_LEDGER)
        .count();
    assert_eq!(
        atoms,
        live_verdicts(&live).len(),
        "every visible Verdict atom is a Verdict"
    );
    assert!(atoms > 0);
}

// @tg: verifies:: [[openspec:certified-checking#Check monitoring#Pending age]] {level: integration}
#[test]
fn a_pending_obligation_is_listed_with_its_age() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    // a Verdict judged at 700 that a later commit made stale, and a new carrier with no Verdict
    let (h, _) = judged_store(
        &codec,
        "verdict-currency",
        "member-change-makes-a-verdict-stale.json",
    );
    let (live, last) = live_now(&h);
    let rows = pending_with_age(&live, &codec, AsOf::Tx(last), last).unwrap();
    assert_eq!(rows.len(), 2);
    for r in &rows {
        let v = live_verdicts(&live)
            .into_iter()
            .filter(|v| v.ob == r.obligation)
            .map(|v| v.judged_at)
            .max();
        let since = v.unwrap_or_else(|| live.find(r.obligation.carrier).unwrap().tx.start);
        assert_eq!(
            r.age,
            last as i128 - since as i128,
            "{:?}",
            r.obligation.carrier
        );
    }
    assert!(
        rows.iter()
            .any(|r| live_verdicts(&live).iter().any(|v| v.ob == r.obligation)),
        "one has a stale Verdict"
    );
    assert!(
        rows.iter()
            .any(|r| !live_verdicts(&live).iter().any(|v| v.ob == r.obligation)),
        "one has none"
    );
}

// @tg: verifies:: [[openspec:certified-checking#Check monitoring#Steps of a passing commit-mode obligation]] {level: integration}
#[test]
fn a_passing_commit_mode_obligation_reports_its_steps() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let j = vector("commit-mode-judgment", "checking-predicate-holds.json");
    let tx = TxChecker::new(Writer::Client, Arc::new(codec)).expect("the reasoner starts");
    let serve = &j["request"];
    let h = base(&serve["request"]);
    let (d, clock) = one_commit(&serve["then"]);
    h.commit_with(&d, clock, &tx).expect("the commit holds");
    let judged = tx.last_judged();
    assert_eq!(judged.len(), 1);
    assert_eq!(judged[0].outcome, metastrudel_core::check::Outcome::Holds);
    assert!(
        judged[0].steps > 0,
        "the steps a holding obligation used are reported"
    );
}
