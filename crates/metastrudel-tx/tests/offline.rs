//! The offline checker (add-certified-checking 7.3) on the in-memory store and on a durable redb
//! store: judging outside the write transaction, results recorded as Verdicts in Ledger commits,
//! stale results kept, restart mid-drain, faults and failing Verdicts that undo nothing.

use metastrudel_codec::LeanCodec;
use metastrudel_core::check::{Mode, Obligation, Outcome};
use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{self, view, Delta, Op, Present};
use metastrudel_core::store::durable::OpenOptions;
use metastrudel_core::store::{CheckError, Checker, Clock, Store, WriteTx};
use metastrudel_core::{prelude as p, vocab, AsOf, Id, NewElement, ReadView, ScanPattern, Term};
use metastrudel_reason_elpi::checker::ElpiChecker;
use metastrudel_store_conformance::suite::ScriptedClock;
use metastrudel_store_conformance::vectors::parse_request;
use metastrudel_store_mem::MemStore;
use metastrudel_store_redb::RedbStore;
use metastrudel_tx::ledger::{list_verdicts, live_verdicts, pending, VerdictFilter};
use metastrudel_tx::{OfflineChecker, TxChecker, Writer};
use serde_json::Value as J;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// The Lean search path for the Certificate checks, which import `Metastrudel.Cert.Base` in a fresh
/// environment (a deployment must provide it too): `lake env` of the `lean/` project.
fn ensure_lean_path() {
    if std::env::var_os("LEAN_PATH").is_some() {
        return;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let out = std::process::Command::new("lake")
        .args(["env", "printenv", "LEAN_PATH"])
        .current_dir(dir)
        .output()
        .expect("lake runs");
    std::env::set_var("LEAN_PATH", String::from_utf8(out.stdout).unwrap().trim());
}

const REPORT_TYPE: u128 = 75_100;

fn vector(dir: &str, file: &str) -> J {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../testvectors/v1/certified-checking")
        .join(dir)
        .join(file);
    serde_json::from_str(&std::fs::read_to_string(p).unwrap()).unwrap()
}

fn commit<S: Store>(store: &S, clock: &ScriptedClock, d: &Delta, at: i64, checker: &dyn Checker) {
    clock.set(at);
    let mut tx = store.write().expect("writer free");
    for o in d {
        match o {
            Op::Assert(n) => tx.put(n.clone()),
            Op::Retract(i) => tx.retract(*i),
        }
    }
    kernel::commit(tx, checker).unwrap_or_else(|e| panic!("commit at {at}: {e}"));
}

/// The graph of the `list-failing-verdicts` vector with `extra` more Members of its Context, each of
/// an Audited type: `2 + extra` pending offline obligations. Written through the kernel only.
fn load<S: Store>(store: &S, clock: &ScriptedClock, extra: usize) -> Id {
    let j = vector("verdict-queries", "list-failing-verdicts.json");
    let r = parse_request(&j["request"]["request"]).expect("the base request");
    for (d, at) in &r.commits {
        commit(store, clock, d, *at, &metastrudel_core::store::NoopChecker);
    }
    let ctx = metastrudel_store_conformance::vectors::parse_id(
        &j["expected"]["steps"][1]["verdicts"][0]["obligation"]["ctx"],
    )
    .unwrap();
    let client = TxChecker::without_reasoner(Writer::Client, Arc::new(LeanCodec::new().unwrap()));
    for i in 0..extra as u128 {
        let atom = NewElement {
            id: Id(75_300 + 2 * i),
            home: p::ROOT,
            ty: Id(REPORT_TYPE),
            link: None,
            valid: None,
        };
        let member = NewElement {
            id: Id(75_301 + 2 * i),
            home: ctx,
            ty: Id(11),
            link: Some((ctx, Term::Ref(atom.id))),
            valid: None,
        };
        commit(
            store,
            clock,
            &vec![Op::Assert(atom), Op::Assert(member)],
            500 + i as i64,
            &client,
        );
    }
    ctx
}

fn live<S: Store>(store: &S) -> Present {
    let v = store.view(AsOf::Now).unwrap();
    Present::new(v.scan_all(&ScanPattern::default()).unwrap())
}

fn elpi(codec: LeanCodec) -> ElpiChecker {
    ElpiChecker::new(Box::new(codec)).expect("the reasoner starts")
}

fn checker<S: Store + 'static>(store: &Arc<S>, batch: usize) -> OfflineChecker<S> {
    let codec = LeanCodec::new().unwrap();
    OfflineChecker::new(store.clone(), Arc::new(codec), elpi(codec)).with_batch(batch)
}

/// The Ledger of a store, as (obligation, outcome, current), sorted.
fn ledger<S: Store>(store: &S) -> Vec<(String, String, bool)> {
    let codec = LeanCodec::new().unwrap();
    let l = live(store);
    let mut v: Vec<_> = list_verdicts(
        &l,
        &codec,
        AsOf::Tx(store.last_commit()),
        &VerdictFilter::default(),
    )
    .unwrap()
    .into_iter()
    .map(|r| {
        (
            format!("{:?}", r.verdict.ob),
            r.verdict.outcome.name().to_string(),
            r.current,
        )
    })
    .collect();
    v.sort();
    v
}

fn pending_count<S: Store>(store: &S) -> usize {
    let codec = LeanCodec::new().unwrap();
    pending(&live(store), &codec, AsOf::Tx(store.last_commit()))
        .unwrap()
        .len()
}

fn mem() -> (Arc<MemStore>, Arc<ScriptedClock>) {
    let clock = ScriptedClock::new(0);
    (Arc::new(MemStore::new(clock.clone())), clock)
}

// @tg: verifies:: [[openspec:certified-checking#Offline judgment#Stale Verdict is replaced]] {level: integration}
// @tg: verifies:: [[openspec:certified-checking#Offline checker drains to quiescence]] {level: integration}
#[test]
fn a_pass_leaves_one_current_verdict_for_every_offline_obligation() {
    let (store, clock) = mem();
    load(&*store, &clock, 3);
    assert_eq!(pending_count(&*store), 5);
    clock.set(10_000);
    let rep = checker(&store, 2).pass().unwrap();
    assert_eq!(
        (rep.recorded, rep.commits),
        (5, 3),
        "five Verdicts, two at a time: {rep:?}"
    );
    assert_eq!(pending_count(&*store), 0, "nothing is pending");
    let l = ledger(&*store);
    assert_eq!(l.len(), 5);
    assert!(l.iter().all(|(_, _, current)| *current));
    // a second pass has nothing to judge
    let again = checker(&store, 2).pass().unwrap();
    assert_eq!((again.judged, again.commits), (0, 0));
}

/// A current Verdict with two Links of one kind does not settle its obligation: one pass replaces it.
// @tg: verifies:: [[openspec:certified-checking#Offline checker drains to quiescence]] {level: integration}
// @tg: verifies:: [[openspec:certified-checking#Verdict currency#A current but incomplete Verdict settles nothing]] {level: integration}
#[test]
fn a_current_but_incomplete_verdict_is_judged_again_in_one_pass() {
    let (store, clock) = mem();
    load(&*store, &clock, 3);
    clock.set(10_000);
    checker(&store, 16).pass().unwrap();
    assert_eq!(pending_count(&*store), 0);
    let v = live_verdicts(&live(&*store)).remove(0);
    let second = Op::Assert(NewElement {
        id: Id(95_555),
        home: vocab::CHK_LEDGER,
        ty: vocab::CHK_STEPS,
        link: Some((v.id, Term::Val(Value::Int(0)))),
        valid: None,
    });
    let guard = TxChecker::without_reasoner(Writer::Ledger, Arc::new(LeanCodec::new().unwrap()));
    commit(&*store, &clock, &vec![second], 11_000, &guard);
    assert_eq!(
        pending_count(&*store),
        1,
        "the doubled Verdict settles nothing"
    );
    clock.set(12_000);
    let rep = checker(&store, 16).pass().unwrap();
    assert_eq!((rep.recorded, rep.commits), (1, 1), "{rep:?}");
    assert_eq!(pending_count(&*store), 0, "one pass is enough");
    assert_eq!(ledger(&*store).len(), 5);
}

// @tg: verifies:: [[openspec:certified-checking#Pending obligations are recomputed#Restart mid-drain]] {level: integration}
fn restart_mid_drain<S: Store + 'static, W: Store + 'static>(
    first: Arc<S>,
    clock: &Arc<ScriptedClock>,
    reopen: impl FnOnce(Arc<S>) -> Arc<S>,
    whole: Arc<W>,
    whole_clock: &Arc<ScriptedClock>,
) {
    load(&*first, clock, 3);
    load(&*whole, whole_clock, 3);
    clock.set(10_000);
    whole_clock.set(10_000);
    let part = checker(&first, 2).pass_for(1).unwrap();
    assert_eq!(
        part.recorded, 2,
        "two Verdicts were recorded before the process stopped"
    );
    let second = reopen(first);
    let rest = checker(&second, 2).pass().unwrap();
    assert_eq!(rest.judged, 3, "exactly the other three are judged");
    let full = checker(&whole, 2).pass().unwrap();
    assert_eq!(full.judged, 5);
    assert_eq!(
        ledger(&*second),
        ledger(&*whole),
        "the Ledger equals that of an uninterrupted run"
    );
}

#[test]
fn restart_mid_drain_on_the_memory_store() {
    let (a, ca) = mem();
    let (b, cb) = mem();
    restart_mid_drain(a, &ca, |s| s, b, &cb);
}

#[test]
fn restart_mid_drain_on_a_durable_store() {
    let dir = tempfile::tempdir().unwrap();
    let open = |path: &Path, clock: Arc<ScriptedClock>| {
        let c: Arc<dyn Clock> = clock;
        Arc::new(
            RedbStore::open_with_hook(path, c, blake3, OpenOptions::default(), None)
                .unwrap()
                .0,
        )
    };
    let clock = ScriptedClock::new(0);
    let path = dir.path().join("a.redb");
    let first = open(&path, clock.clone());
    let (whole, cw) = mem();
    let p2 = path.clone();
    let c2 = clock.clone();
    restart_mid_drain(
        first,
        &clock,
        move |s| {
            drop(s);
            open(&p2, c2)
        },
        whole,
        &cw,
    );
}

// @tg: verifies:: [[openspec:certified-checking#Stale results are recorded#Stale on arrival is recorded]] {level: integration}
#[test]
fn a_result_stale_on_arrival_is_recorded_and_judged_again() {
    let (store, clock) = mem();
    let ctx = load(&*store, &clock, 0);
    clock.set(10_000);
    // a client commit adds a Member of the Context while the first batch is being judged
    let hit = Arc::new(AtomicUsize::new(0));
    let (s2, c2, h2) = (store.clone(), clock.clone(), hit.clone());
    let client = TxChecker::without_reasoner(Writer::Client, Arc::new(LeanCodec::new().unwrap()));
    let codec = LeanCodec::new().unwrap();
    let oc = OfflineChecker::new(store.clone(), Arc::new(codec), elpi(codec))
        .with_batch(8)
        .before_record(Arc::new(move || {
            if h2.fetch_add(1, Ordering::SeqCst) == 0 {
                let a = NewElement {
                    id: Id(75_400),
                    home: p::ROOT,
                    ty: Id(REPORT_TYPE),
                    link: None,
                    valid: None,
                };
                let m = NewElement {
                    id: Id(75_401),
                    home: ctx,
                    ty: Id(11),
                    link: Some((ctx, Term::Ref(a.id))),
                    valid: None,
                };
                commit(
                    &*s2,
                    &c2,
                    &vec![Op::Assert(a), Op::Assert(m)],
                    10_500,
                    &client,
                );
            }
        }));
    let rep = oc.pass().unwrap();
    assert!(
        rep.recorded > 3,
        "the stale results were recorded, then the three obligations judged again: {rep:?}"
    );
    assert_eq!(pending_count(&*store), 0);
    let l = ledger(&*store);
    assert_eq!(
        l.len(),
        3,
        "the stale Verdicts were retracted by the next drain"
    );
    assert!(l.iter().all(|(_, _, c)| *c));
}

// @tg: verifies:: [[openspec:certified-checking#Offline failure never undoes a commit#Failing Verdict leaves the data]] {level: integration}
#[test]
fn a_failing_verdict_leaves_the_data_and_blocks_no_commit() {
    let (store, clock) = mem();
    let ctx = load(&*store, &clock, 0);
    clock.set(10_000);
    checker(&store, 8).pass().unwrap();
    let before: Vec<_> = live(&*store)
        .elems
        .iter()
        .filter(|e| e.home != metastrudel_core::vocab::CHK_LEDGER)
        .cloned()
        .collect();
    assert!(ledger(&*store).iter().all(|(_, o, _)| o == "fails"));
    let client = TxChecker::without_reasoner(Writer::Client, Arc::new(LeanCodec::new().unwrap()));
    let a = NewElement {
        id: Id(75_410),
        home: p::ROOT,
        ty: Id(REPORT_TYPE),
        link: None,
        valid: None,
    };
    let m = NewElement {
        id: Id(75_411),
        home: ctx,
        ty: Id(11),
        link: Some((ctx, Term::Ref(a.id))),
        valid: None,
    };
    commit(
        &*store,
        &clock,
        &vec![Op::Assert(a), Op::Assert(m)],
        10_100,
        &client,
    );
    let after = live(&*store);
    assert!(
        before.iter().all(|e| after.find(e.id).is_some()),
        "every committed Element is unchanged"
    );
}

// @tg: verifies:: [[openspec:certified-checking#Pending obligations are recomputed]] {level: integration}
#[test]
fn an_infrastructure_fault_records_no_verdict_and_leaves_the_obligation_pending() {
    let (store, clock) = mem();
    load(&*store, &clock, 0);
    clock.set(10_000);
    let codec = LeanCodec::new().unwrap();
    let real = elpi(codec);
    let bad: Arc<Mutex<Option<Id>>> = Arc::new(Mutex::new(None));
    let b2 = bad.clone();
    let oc = OfflineChecker::with_judge(
        store.clone(),
        Arc::new(codec),
        Box::new(move |live, as_of, o: &Obligation| {
            let mut g = b2.lock().unwrap();
            match *g {
                None => {
                    *g = Some(o.carrier);
                    Err(CheckError::Internal("injected".into()))
                }
                Some(c) if c == o.carrier => Err(CheckError::Internal("injected".into())),
                _ => real.judge_one(live, as_of, o),
            }
        }),
    );
    let rep = oc.pass().unwrap();
    assert_eq!((rep.faults, rep.recorded), (1, 1), "{rep:?}");
    assert_eq!(
        pending_count(&*store),
        1,
        "the faulted obligation stays pending"
    );
    assert_eq!(live_verdicts(&live(&*store)).len(), 1);
}

/// A Checker that runs the real composition, then fails with the given infrastructure fault.
struct Faulty {
    inner: TxChecker,
    fault: CheckError,
}

impl Checker for Faulty {
    fn name(&self) -> &str {
        "faulty"
    }
    fn check_delta(
        &self,
        _view: &metastrudel_core::store::PostDeltaView<'_>,
        _delta: &Delta,
    ) -> Vec<metastrudel_core::Violation> {
        unreachable!("kernel::commit calls the fallible form")
    }
    fn check(
        &self,
        view: &metastrudel_core::store::PostDeltaView<'_>,
        delta: &Delta,
    ) -> Result<Vec<metastrudel_core::Violation>, CheckError> {
        self.inner.check(view, delta)?;
        Err(self.fault.clone())
    }
}

fn faults() -> Vec<(&'static str, CheckError)> {
    vec![
        (
            "storage fault",
            CheckError::Store(metastrudel_core::StoreError::WriteBusy),
        ),
        (
            "host panic",
            CheckError::Internal("a host predicate panicked: boom".into()),
        ),
        (
            "missing compiled object",
            CheckError::Internal("the Lean object is missing".into()),
        ),
    ]
}

// @tg: verifies:: [[openspec:certified-checking#Infrastructure faults are not outcomes#Store fault during a commit-mode judgment]] {level: integration}
#[test]
fn a_fault_at_commit_is_a_non_violation_error_and_writes_nothing() {
    for (what, fault) in faults() {
        let (store, clock) = mem();
        load(&*store, &clock, 0);
        let (last, before) = (store.last_commit(), live(&*store).elems.clone());
        let c = Faulty {
            inner: TxChecker::without_reasoner(Writer::Client, Arc::new(LeanCodec::new().unwrap())),
            fault: fault.clone(),
        };
        clock.set(2_000);
        let mut tx = store.write().expect("writer free");
        tx.put(NewElement {
            id: Id(76_001),
            home: p::ROOT,
            ty: Id(REPORT_TYPE),
            link: None,
            valid: None,
        });
        match kernel::commit(tx, &c) {
            Err(metastrudel_core::store::CommitError::Check(e)) => assert_eq!(e, fault, "{what}"),
            other => panic!("{what}: expected a check error, got {other:?}"),
        }
        assert_eq!(store.last_commit(), last, "{what}: no commit");
        assert_eq!(live(&*store).elems, before, "{what}: nothing is written");
    }
}

// @tg: verifies:: [[openspec:certified-checking#Infrastructure faults are not outcomes#Store fault during an offline judgment]] {level: integration}
#[test]
fn a_fault_offline_records_no_verdict_and_leaves_every_obligation_pending() {
    for (what, fault) in faults() {
        let (store, clock) = mem();
        load(&*store, &clock, 0);
        clock.set(10_000);
        let f = fault.clone();
        let oc = OfflineChecker::with_judge(
            store.clone(),
            Arc::new(LeanCodec::new().unwrap()),
            Box::new(move |_, _, _: &Obligation| Err(f.clone())),
        );
        let rep = oc.pass().unwrap();
        assert_eq!((rep.faults, rep.recorded), (2, 0), "{what}: {rep:?}");
        assert_eq!(pending_count(&*store), 2, "{what}: both stay pending");
        assert!(
            live_verdicts(&live(&*store)).is_empty(),
            "{what}: no Verdict"
        );
        assert!(ledger(&*store).is_empty(), "{what}");
    }
}

#[test]
fn an_ordinary_scan_finds_every_verdict_in_the_ledger_scope() {
    let (store, clock) = mem();
    load(&*store, &clock, 1);
    clock.set(10_000);
    let rep = checker(&store, 16).pass().unwrap();
    assert_eq!(rep.recorded, 3);
    let v = store.view(AsOf::Now).unwrap();
    let found: Vec<_> = v
        .scan(&ScanPattern {
            ty: Some(metastrudel_core::TyFilter::Exact(
                metastrudel_core::vocab::CHK_VERDICT,
            )),
            ..ScanPattern::default()
        })
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(found.len(), 3, "every Verdict is visible to a plain scan");
    assert!(found
        .iter()
        .all(|e| e.home == metastrudel_core::vocab::CHK_LEDGER));
    assert_eq!(live_verdicts(&live(&*store)).len(), found.len());
}

// @tg: verifies:: [[openspec:certified-checking#Verdict valid intervals#Verdict on an element valid in the past]] {level: integration}
#[test]
fn a_verdict_on_an_element_valid_in_the_past_carries_its_interval() {
    use metastrudel_core::Interval;
    let (store, clock) = mem();
    let ctx = load(&*store, &clock, 0);
    let past = Interval {
        start: 5_000,
        end: Some(20_000),
    };
    let client = TxChecker::without_reasoner(Writer::Client, Arc::new(LeanCodec::new().unwrap()));
    let atom = NewElement {
        id: Id(75_900),
        home: p::ROOT,
        ty: Id(REPORT_TYPE),
        link: None,
        valid: Some(past),
    };
    let member = NewElement {
        id: Id(75_901),
        home: ctx,
        ty: Id(11),
        link: Some((ctx, Term::Ref(atom.id))),
        valid: Some(past),
    };
    commit(
        &*store,
        &clock,
        &vec![Op::Assert(atom), Op::Assert(member)],
        600,
        &client,
    );
    clock.set(10_000);
    // every Ledger commit passes the kernel's rules: a rejected one would be a fault
    let rep = checker(&store, 16).pass().unwrap();
    assert_eq!((rep.faults, rep.dropped), (0, 0), "{rep:?}");
    let carrier = live(&*store)
        .elems
        .iter()
        .find(|e| {
            e.ty == metastrudel_core::vocab::CHK_CARRIER
                && e.link
                    .as_ref()
                    .is_some_and(|(_, o)| *o == Term::Ref(Id(75_900)))
        })
        .cloned()
        .expect("a chk:carrier Link to the past element");
    assert_eq!(carrier.valid, past);
}

// @tg: verifies:: [[openspec:certified-checking#Verdict currency#Compaction does not make a stale Verdict current]] {level: integration}
#[test]
fn compaction_does_not_make_a_stale_verdict_current() {
    let (store, clock) = mem();
    let ctx = load(&*store, &clock, 1);
    clock.set(10_000);
    checker(&store, 16).pass().unwrap();
    assert_eq!(pending_count(&*store), 0);
    // a commit retracts a Member of the Context: the Verdicts of the Context go stale
    let client = TxChecker::without_reasoner(Writer::Client, Arc::new(LeanCodec::new().unwrap()));
    let member = live(&*store)
        .elems
        .iter()
        .find(|e| e.home == ctx && e.id == Id(75_301))
        .map(|e| e.id)
        .expect("the added Member");
    commit(&*store, &clock, &vec![Op::Retract(member)], 20_000, &client);
    let stale = pending_count(&*store);
    assert!(stale > 0, "the retraction makes an obligation pending");
    let before = ledger(&*store);
    assert!(before.iter().any(|(_, _, current)| !*current));
    store.compact(20_000).expect("compacts");
    assert_eq!(
        pending_count(&*store),
        stale,
        "still pending after compaction"
    );
    assert_eq!(ledger(&*store), before, "no Verdict became current");
}

// @tg: verifies:: [[openspec:certified-checking#Offline judgment]] {level: integration}
#[test]
fn writers_are_not_blocked_while_a_judgment_runs() {
    let (store, clock) = mem();
    let ctx = load(&*store, &clock, 0);
    clock.set(10_000);
    let (enter_tx, enter_rx) = std::sync::mpsc::channel::<()>();
    let (go_tx, go_rx) = std::sync::mpsc::channel::<()>();
    let go_rx = Mutex::new(go_rx);
    let enter_tx = Mutex::new(enter_tx);
    let codec = LeanCodec::new().unwrap();
    let real = elpi(codec);
    let first = std::sync::atomic::AtomicBool::new(true);
    let oc = Arc::new(OfflineChecker::with_judge(
        store.clone(),
        Arc::new(codec),
        Box::new(move |live, as_of, o: &Obligation| {
            if first.swap(false, Ordering::SeqCst) {
                enter_tx.lock().unwrap().send(()).unwrap();
                go_rx.lock().unwrap().recv().unwrap();
            }
            real.judge_one(live, as_of, o)
        }),
    ));
    let o2 = oc.clone();
    let t = std::thread::spawn(move || o2.pass().unwrap());
    enter_rx.recv().unwrap(); // a judgment is running
    let client = TxChecker::without_reasoner(Writer::Client, Arc::new(LeanCodec::new().unwrap()));
    let a = NewElement {
        id: Id(75_420),
        home: p::ROOT,
        ty: Id(REPORT_TYPE),
        link: None,
        valid: None,
    };
    let m = NewElement {
        id: Id(75_421),
        home: ctx,
        ty: Id(11),
        link: Some((ctx, Term::Ref(a.id))),
        valid: None,
    };
    commit(
        &*store,
        &clock,
        &vec![Op::Assert(a), Op::Assert(m)],
        10_100,
        &client,
    );
    go_tx.send(()).unwrap();
    let rep = t.join().unwrap();
    assert!(rep.recorded >= 3);
    assert_eq!(pending_count(&*store), 0);
}

// @tg: verifies:: [[openspec:certified-checking#Offline checker drains to quiescence]] {level: integration}
#[test]
fn the_thread_drains_on_start_and_after_a_commit() {
    let (store, clock) = mem();
    let ctx = load(&*store, &clock, 0);
    clock.set(10_000);
    let h = Arc::new(checker(&store, 4)).spawn();
    let until = |what: &str, f: &dyn Fn() -> bool| {
        for _ in 0..600 {
            if f() {
                return;
            }
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        panic!("timed out waiting for {what}");
    };
    until("the first drain", &|| {
        ledger(&*store).len() == 2 && pending_count(&*store) == 0
    });
    let client = TxChecker::without_reasoner(Writer::Client, Arc::new(LeanCodec::new().unwrap()))
        .on_commit(h.waker());
    let a = NewElement {
        id: Id(75_430),
        home: p::ROOT,
        ty: Id(REPORT_TYPE),
        link: None,
        valid: None,
    };
    let m = NewElement {
        id: Id(75_431),
        home: ctx,
        ty: Id(11),
        link: Some((ctx, Term::Ref(a.id))),
        valid: None,
    };
    clock.set(10_100);
    commit(
        &*store,
        &clock,
        &vec![Op::Assert(a), Op::Assert(m)],
        10_100,
        &client,
    );
    until("the drain after a commit", &|| {
        ledger(&*store).len() == 3 && pending_count(&*store) == 0
    });
    h.shutdown();
    let _ = (Mode::Offline(1), Outcome::Holds, view(&[], AsOf::Now));
}

/// The benchmark behind `DEFAULT_BATCH` (run with `--ignored --nocapture`): the time of one pass over
/// 42 pending obligations of the vector corpus for several batch sizes.
#[test]
#[ignore]
fn ledger_batch_size_benchmark() {
    for batch in [1usize, 2, 4, 8, 16, 32, 64] {
        let (store, clock) = mem();
        load(&*store, &clock, 40);
        clock.set(100_000);
        let oc = checker(&store, batch);
        let t = std::time::Instant::now();
        let rep = oc.pass().unwrap();
        println!(
            "batch {batch:>2}: {:>8.1} ms, {} commits, {} Verdicts",
            t.elapsed().as_secs_f64() * 1e3,
            rep.commits,
            rep.recorded
        );
    }
}

/* ---------- Certificates ---------- */

use metastrudel_core::vocab::CHK_LF_SOURCE;
use metastrudel_core::Value;
use metastrudel_reason_elpi::checker::{CertBuild, CertCheck};
use metastrudel_tx::ledger::VOutcome;
use metastrudel_tx::offline::{CertFns, MAX_CERTIFICATE_BYTES};

/// The `list-failing-verdicts` graph with the checking predicate declared as an LF signature that
/// holds for every Element of the Audited type: its LF source is on the predicate's Atom.
fn load_lf<S: Store>(
    store: &S,
    clock: &ScriptedClock,
) -> (Id, metastrudel_store_conformance::vectors::Request) {
    load(store, clock, 0);
    let j = vector("verdict-queries", "list-failing-verdicts.json");
    let pred = metastrudel_store_conformance::vectors::parse_id(
        &j["expected"]["steps"][1]["verdicts"][0]["obligation"]["pred"],
    )
    .unwrap();
    let rules = format!(
        "holds_{p} : id -> term -> type.\nholds_ok : holds_{p} M (tref S) <- edb (f_el S (mkid 1) (mkid {t})).\n",
        p = pred.0,
        t = REPORT_TYPE
    );
    // the Link is homed with the predicate, so the Frame (which holds the Members of its home) has it
    let home = live(store).find(pred).expect("the predicate's Atom").home;
    let link = NewElement {
        id: Id(75_500),
        home,
        ty: CHK_LF_SOURCE,
        link: Some((pred, Term::Val(Value::str(&rules)))),
        valid: None,
    };
    let mut req = parse_request(&j["request"]["request"]).expect("the base request");
    req.commits.push((vec![Op::Assert(link.clone())], 450));
    req.steps.clear(); // every commit, in order
    commit(
        store,
        clock,
        &vec![Op::Assert(link)],
        450,
        &metastrudel_core::store::NoopChecker,
    );
    (pred, req)
}

fn real_fns(codec: LeanCodec) -> (Arc<ElpiChecker>, CertFns) {
    let e = Arc::new(elpi(codec).offline());
    (e.clone(), CertFns::of(e))
}

// @tg: verifies:: [[openspec:certified-checking#Certified outcome#Passing check is recorded]] {level: integration}
// @tg: verifies:: [[openspec:certified-checking#Certificate frame]] {level: integration}
#[test]
fn a_passing_certificate_is_recorded_as_a_certified_verdict() {
    ensure_lean_path();
    let (store, clock) = mem();
    load_lf(&*store, &clock);
    clock.set(10_000);
    let codec = LeanCodec::new().unwrap();
    let rep = checker(&store, 8).pass().unwrap();
    assert_eq!(rep.recorded, 2, "{rep:?}");
    let vs = live_verdicts(&live(&*store));
    assert!(
        vs.iter()
            .all(|v| v.outcome == VOutcome::Certified && v.cert.is_some() && v.note.is_none()),
        "{vs:?}"
    );
    assert_eq!(pending_count(&*store), 0);
    // the stored bytes check again, in the Frame they were judged in
    let oc = checker(&store, 8);
    assert_eq!(oc.recheck(&vs[0]).unwrap(), Some(CertCheck::Passed));
    let _ = codec;
}

/// A request to the Lean side carries the obligation's Frame, so Elements outside every judging view
/// add nothing to it, at judgment and when a stored Certificate, then stale, is checked again.
// @tg: verifies:: [[openspec:certified-checking#Certificate frame]] {level: integration}
#[test]
fn certificate_requests_do_not_grow_with_the_store() {
    ensure_lean_path();
    let (store, clock) = mem();
    load_lf(&*store, &clock);
    let outside: Delta = (0..500u128)
        .map(|i| {
            Op::Assert(NewElement {
                id: Id(80_000 + i),
                home: p::ROOT,
                ty: Id(REPORT_TYPE),
                link: None,
                valid: None,
            })
        })
        .collect();
    commit(&*store, &clock, &outside, 460, &metastrudel_core::store::NoopChecker);
    clock.set(10_000);
    let sent = Arc::new(Mutex::new(Vec::new()));
    let measured = || {
        let (_, real) = real_fns(LeanCodec::new().unwrap());
        let (b, c) = (sent.clone(), sent.clone());
        CertFns {
            build: Box::new(move |live, o, t, rules, steps| {
                b.lock().unwrap().push(live.elems.len());
                (real.build)(live, o, t, rules, steps)
            }),
            check: Box::new(move |vs, h, cert| {
                c.lock().unwrap().push(vs.len());
                (real.check)(vs, h, cert)
            }),
        }
    };
    checker(&store, 8).with_cert_fns(measured()).pass().unwrap();
    let vs = live_verdicts(&live(&*store));
    assert!(!vs.is_empty() && vs.iter().all(|v| v.outcome == VOutcome::Certified), "{vs:?}");
    // a new Member makes the Verdict stale: the check needs the old Frame as well
    let member = NewElement {
        id: Id(81_000),
        home: vs[0].ob.ctx,
        ty: Id(11),
        link: Some((vs[0].ob.ctx, Term::Ref(Id(80_000)))),
        valid: None,
    };
    commit(&*store, &clock, &vec![Op::Assert(member)], 11_000, &metastrudel_core::store::NoopChecker);
    let again = checker(&store, 8).with_cert_fns(measured()).recheck(&vs[0]).unwrap();
    assert_eq!(again, Some(CertCheck::Passed));
    let total = live(&*store).elems.len();
    let sent = sent.lock().unwrap();
    assert!(sent.len() >= 3 && sent.iter().all(|n| n + 450 < total), "{sent:?} of {total}");
}

// @tg: verifies:: [[openspec:certified-checking#Certified outcome#Failing check is recorded]] {level: integration}
#[test]
fn a_certificate_the_kernel_rejects_is_recorded_as_cert_rejected_with_the_step() {
    ensure_lean_path();
    let (store, clock) = mem();
    load_lf(&*store, &clock);
    clock.set(10_000);
    let codec = LeanCodec::new().unwrap();
    let (_, real) = real_fns(codec);
    let tamper = CertFns {
        build: Box::new(move |live, o, t, rules, steps| {
            match (real.build)(live, o, t, rules, steps)? {
                CertBuild::Built(mut b) => {
                    let n = b.len();
                    b[n - 1] ^= 0xff;
                    Ok(CertBuild::Built(b))
                }
                other => Ok(other),
            }
        }),
        check: real.check,
    };
    let oc = checker(&store, 8).with_cert_fns(tamper);
    let rep = oc.pass().unwrap();
    assert!(rep.faults == 0, "{:?}", rep.fault_messages);
    let vs = live_verdicts(&live(&*store));
    assert_eq!(vs.len(), 2);
    for v in &vs {
        assert_eq!(v.outcome, VOutcome::CertRejected);
        assert!(v.cert.is_none());
        let note = v.note.clone().expect("the failing step is named");
        assert!(
            note.starts_with("proof"),
            "the note names the proof step: {note}"
        );
    }
}

// @tg: verifies:: [[openspec:certified-checking#Certificate size bound#Oversized Certificate]] {level: unit}
#[test]
fn an_oversized_certificate_is_not_stored() {
    ensure_lean_path();
    let (store, clock) = mem();
    load_lf(&*store, &clock);
    clock.set(10_000);
    let big = CertFns {
        build: Box::new(|_, _, _, _, _| Ok(CertBuild::Built(vec![0u8; MAX_CERTIFICATE_BYTES + 1]))),
        check: Box::new(|_, _, _| panic!("an oversized Certificate is not checked")),
    };
    checker(&store, 8).with_cert_fns(big).pass().unwrap();
    for v in live_verdicts(&live(&*store)) {
        assert_eq!(v.outcome, VOutcome::Holds);
        assert!(v.cert.is_none(), "no chk:certificate Link");
        assert_eq!(v.note.as_deref(), Some("certificate-too-large"));
    }
}

/* ---------- Certificates end to end through the store (task 8.3) ---------- */

use metastrudel_store_conformance::vectors::{request_j, Request};

/// `metastrudel-ref cert-check` on `cert` against the graph of `graph`'s commits: the exit code and
/// the line it prints.
fn ref_cert_check(cert: &[u8], graph: &Request, horizon: i64) -> (i32, String) {
    let dir = tempfile::tempdir().unwrap();
    let (cf, gf) = (dir.path().join("cert.hex"), dir.path().join("graph.json"));
    std::fs::write(
        &cf,
        cert.iter().map(|b| format!("{b:02x}")).collect::<String>(),
    )
    .unwrap();
    std::fs::write(
        &gf,
        serde_json::to_string(&serde_json::json!({ "request": request_j(graph) })).unwrap(),
    )
    .unwrap();
    let out = std::process::Command::new(metastrudel_ref_bridge::ref_binary())
        .arg("cert-check")
        .arg(&cf)
        .args(["--graph"])
        .arg(&gf)
        .args(["--horizon", &horizon.to_string()])
        .output()
        .expect("metastrudel-ref runs");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).trim().to_string(),
    )
}

fn certified_verdict<S: Store>(store: &S) -> metastrudel_tx::ledger::Verdict {
    let vs = live_verdicts(&live(store));
    let v = vs
        .into_iter()
        .find(|v| v.outcome == VOutcome::Certified)
        .expect("a certified Verdict");
    assert!(v.cert.is_some());
    v
}

fn tampered(cert: &[u8]) -> Vec<u8> {
    let mut b = cert.to_vec();
    let n = b.len();
    b[n - 1] ^= 0xff;
    b
}

// @tg: verifies:: [[openspec:certified-checking#Certificates are checked by the Lean kernel#Certificate round trip]] {level: integration}
// @tg: verifies:: [[openspec:certified-checking#Certificates are checked by the Lean kernel#Tampered proof term]] {level: integration}
#[test]
fn a_stored_certificate_round_trips_through_a_durable_store_and_the_reference() {
    ensure_lean_path();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("cert.redb");
    let open = |clock: Arc<ScriptedClock>| {
        let c: Arc<dyn Clock> = clock;
        Arc::new(
            RedbStore::open_with_hook(&path, c, blake3, OpenOptions::default(), None)
                .unwrap()
                .0,
        )
    };
    let clock = ScriptedClock::new(0);
    let store = open(clock.clone());
    let (_, graph) = load_lf(&*store, &clock);
    clock.set(10_000);
    checker(&store, 8).pass().unwrap();
    drop(store);
    // read the Certificate back from the reopened store
    let store = open(clock.clone());
    let v = certified_verdict(&*store);
    let cert = v.cert.clone().unwrap();
    // in process, in the Frame it was judged in
    assert_eq!(
        checker(&store, 8).recheck(&v).unwrap(),
        Some(CertCheck::Passed)
    );
    if std::env::var_os("CHK_TRACE").is_some() {
        let ask = metastrudel_ref_bridge::ask(
            &serde_json::json!({ "kind": "judge", "request": request_j(&graph),
            "obligations": [crate::ob_json(&v.ob)] }),
        );
        eprintln!(
            "ref digest {} ; stored {}",
            ask["judged"][0]["frameDigest"],
            v.frame_digest
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>()
        );
    }
    // with metastrudel-ref cert-check, against the same graph
    assert_eq!(ref_cert_check(&cert, &graph, 0), (0, "passed".to_string()));
    // a changed byte of the proof is rejected by both, naming the proof step
    let bad = metastrudel_tx::ledger::Verdict {
        cert: Some(tampered(&cert)),
        ..v.clone()
    };
    match checker(&store, 8).recheck(&bad).unwrap() {
        Some(CertCheck::Failed(m)) => assert!(m.starts_with("proof"), "{m}"),
        other => panic!("{other:?}"),
    }
    let (code, line) = ref_cert_check(&tampered(&cert), &graph, 0);
    assert_eq!(code, 1);
    assert!(line.starts_with("failed at proof"), "{line}");
}

// @tg: verifies:: [[openspec:certified-checking#Certificates add no axioms#Certificate using sorry]] {level: integration}
// @tg: verifies:: [[openspec:certified-checking#Certificate frame#Certificate below the horizon]] {level: integration}
// @tg: verifies:: [[openspec:certified-checking#Certificate statement#Fact outside the judging view]] {level: integration}
// @tg: verifies:: [[openspec:certified-checking#Certificates are checked by the Lean kernel#Swapped signature]] {level: integration}
// @tg: verifies:: [[openspec:certified-checking#Certificate frame]] {level: integration}
#[test]
fn the_certificate_corpus_checks_the_same_through_a_store() {
    ensure_lean_path();
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1/certified-checking");
    let mut seen = 0;
    let mut stack = vec![dir];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(d).unwrap().flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
                continue;
            }
            if p.extension().is_none_or(|x| x != "json") {
                continue;
            }
            let j: J = serde_json::from_str(&std::fs::read_to_string(&p).unwrap()).unwrap();
            let r = &j["request"];
            if r["kind"] != "cert" || r["op"] != "check" {
                continue;
            }
            let (store, clock) = mem();
            let req = parse_request(&r["request"]).unwrap();
            for (d, at) in &req.commits {
                commit(
                    &*store,
                    &clock,
                    d,
                    *at,
                    &metastrudel_core::store::NoopChecker,
                );
            }
            let horizon = r["horizon"].as_i64().unwrap();
            if horizon > 0 {
                store.compact(horizon).expect("a compaction");
            }
            let hex = r["certificate"].as_str().unwrap();
            let cert: Vec<u8> = (0..hex.len() / 2)
                .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
                .collect();
            let v = metastrudel_tx::ledger::Verdict {
                id: Id(1),
                ob: Obligation {
                    pred: Id(1),
                    mode: Mode::Offline(1),
                    ctx: Id(1),
                    carrier: Id(1),
                    subject: Term::Ref(Id(1)),
                    refined: Id(1),
                },
                judged_at: 100,
                frame_digest: vec![],
                outcome: VOutcome::Certified,
                steps: 0,
                limit: 1,
                engine: "lean-elpi".into(),
                cert: Some(cert),
                note: None,
            };
            let got = match checker(&store, 8).recheck(&v).unwrap().unwrap() {
                CertCheck::Passed => "passed".to_string(),
                CertCheck::Failed(m) => format!("failed at {m}"),
                CertCheck::Unverifiable(m) => format!("unverifiable: {m}"),
                CertCheck::Malformed(m) => format!("malformed: {m}"),
            };
            assert_eq!(
                got,
                j["expected"]["result"].as_str().unwrap(),
                "{}",
                p.display()
            );
            seen += 1;
        }
    }
    assert_eq!(seen, 7, "the seven check vectors of the corpus");
}

fn ob_json(o: &Obligation) -> J {
    use metastrudel_store_conformance::vectors::{id_j, term_j};
    let mode = match o.mode {
        Mode::Commit(n) => format!("commit {n}"),
        Mode::Offline(n) => format!("offline {n}"),
    };
    serde_json::json!({ "pred": id_j(o.pred), "mode": mode, "ctx": id_j(o.ctx), "carrier": id_j(o.carrier),
        "subject": term_j(&o.subject), "refined": id_j(o.refined) })
}
