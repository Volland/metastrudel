//! The offline checker (add-certified-checking 7.3) on the in-memory store and on a durable redb
//! store: judging outside the write transaction, results recorded as Verdicts in Ledger commits,
//! stale results kept, restart mid-drain, faults and failing Verdicts that undo nothing.

use metastrudel_codec::LeanCodec;
use metastrudel_core::check::{Mode, Obligation, Outcome};
use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{self, view, Delta, Op, Present};
use metastrudel_core::store::durable::OpenOptions;
use metastrudel_core::store::{CheckError, Checker, Clock, Store, WriteTx};
use metastrudel_core::{prelude as p, AsOf, Id, NewElement, ReadView, ScanPattern, Term};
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
