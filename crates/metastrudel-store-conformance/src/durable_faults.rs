//! The fault-injection tests of task 6.4 (design D8, ADR 0085), driven
//! through the fixture's `FaultPlan`. On a store built without its fault
//! layer (`FaultPlan::enabled` is false) each test skips with a message.
//!
//! The crash tests compare the reopened state with the state after a prefix
//! of a scripted sequence. The reference states come from a fault-free run of
//! the same sequence on the same store, which itself replays every
//! `metastrudel-ref` vector.
use crate::child::commit_ops;
use crate::durable::{open, DurableFixture, DurableTest, FaultKind, Scratch};
use crate::suite::{atom, link, ScriptedClock, ALICE, ALICE_NAME, BOB, NAME, PERSON};
use metastrudel_core::identity::blake3;
use metastrudel_core::prelude as p;
use metastrudel_core::store::durable::OpenDurable;
use metastrudel_core::*;
use std::path::Path;

const CAROL: Id = Id(70_030);
const DAVE: Id = Id(70_031);

pub fn tests<F: DurableFixture>() -> Vec<(&'static str, DurableTest<F>)> {
    vec![
        ("faulty_read_is_reported", faulty_read_is_reported::<F>),
        ("corrupt_version_is_reported", corrupt_version_is_reported::<F>),
        ("flipped_bit_that_still_decodes_is_reported", flipped_bit_is_reported::<F>),
        ("fault_in_the_middle_of_a_stream", fault_in_the_middle_of_a_stream::<F>),
        ("failed_sync_poisons_the_store", failed_sync_poisons_the_store::<F>),
        ("views_after_a_fault_answer_as_before", views_after_a_fault_answer_as_before::<F>),
        ("disk_full_before_the_sync_does_not_poison", disk_full_before_the_sync::<F>),
        ("disk_full_during_compaction_does_not_poison", disk_full_during_compaction::<F>),
        ("checker_error_writes_nothing", checker_error_writes_nothing::<F>),
        ("acknowledged_commit_survives_power_loss", acknowledged_commit_survives_power_loss::<F>),
        ("crash_in_the_middle_of_a_commit", crash_in_the_middle_of_a_commit::<F>),
        ("reader_during_a_slow_sync", reader_during_a_slow_sync::<F>),
        ("fault_at_every_write", fault_at_every_write::<F>),
        ("subset_persistence_and_a_torn_write", subset_persistence_and_a_torn_write::<F>),
    ]
}

/* ---------- helpers ---------- */

fn faults_on<F: DurableFixture>(f: &F, test: &str) -> bool {
    let on = f.files() && f.faults().enabled();
    if !on {
        eprintln!("conformance (durable): SKIPPED {test}: the store has no fault layer (build it with `fault-injection`)");
    }
    on
}

fn ok<S: Store>(s: &S, clock: &ScriptedClock, d: &[Op], at: Timestamp) -> Timestamp {
    commit_ops(s, clock, d, at).unwrap_or_else(|e| panic!("commit at {at}: {e:?}")).tx
}

fn schema() -> Vec<Op> {
    vec![atom(PERSON, p::ROOT, p::TYPE), atom(NAME, p::ROOT, p::ATTRIBUTE)]
}

fn name_link() -> Op {
    link(ALICE_NAME, NAME, ALICE, Term::Val(Value::str("Alice")), None)
}

fn scan_all<S: Store>(s: &S, at: AsOf) -> Vec<Element> {
    let mut v = s.view(at).unwrap().scan_all(&ScanPattern::default()).unwrap();
    v.sort_by_key(|e| (e.id, e.tx.start));
    v
}

fn applied(r: &Result<CommitResult, CommitError>) -> Option<Applied> {
    match r {
        Err(CommitError::Storage(StoreError::Storage { applied, .. })) => Some(*applied),
        _ => None,
    }
}

/// What a reopened database must equal: every version as of the last
/// commit, the horizon and the last commit time.
type State = (Vec<Element>, Timestamp, Timestamp);

fn state<S: Store>(s: &S) -> State {
    (scan_all(s, AsOf::Tx(s.last_commit())), s.horizon(), s.last_commit())
}

/// The scripted sequence: commits and one compaction.
#[derive(Clone)]
enum Step {
    Commit(Vec<Op>, Timestamp),
    Compact(Timestamp),
}

fn sequence() -> Vec<Step> {
    vec![
        Step::Commit(schema(), 10),
        Step::Commit(vec![atom(ALICE, p::ROOT, PERSON), atom(BOB, p::ROOT, PERSON)], 20),
        Step::Commit(vec![name_link()], 30),
        Step::Commit(vec![Op::Retract(ALICE)], 40),
        Step::Commit(vec![atom(CAROL, p::ROOT, PERSON)], 50),
        Step::Compact(45),
        Step::Commit(vec![atom(DAVE, p::ROOT, PERSON), Op::Retract(BOB)], 60),
    ]
}

/// Run `steps` until one fails; returns how many succeeded.
fn run<S: Store>(s: &S, clock: &ScriptedClock, steps: &[Step]) -> usize {
    for (i, st) in steps.iter().enumerate() {
        let r = match st {
            Step::Commit(d, t) => commit_ops(s, clock, d, *t).map(|_| ()).map_err(|e| format!("{e:?}")),
            Step::Compact(h) => s.compact(*h).map(|_| ()).map_err(|e| format!("{e:?}")),
        };
        if r.is_err() {
            return i;
        }
    }
    steps.len()
}

/// The state after each prefix of the sequence, from a fault-free run.
fn reference<F: DurableFixture>(f: &F, scratch: &Scratch, steps: &[Step]) -> Vec<State> {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let mut out = vec![state(&s)];
    for st in steps {
        assert_eq!(run(&s, &clock, std::slice::from_ref(st)), 1, "the reference run has no fault");
        out.push(state(&s));
    }
    s.close().unwrap();
    out
}

/// Reopen `dir` and require the state after a prefix of at least `done` steps.
fn check_prefix<F: DurableFixture>(f: &F, dir: &Path, refs: &[State], done: usize, what: &str) {
    let (s, _) = f.open(dir, ScriptedClock::new(0), blake3).unwrap_or_else(|e| panic!("{what}: reopen: {e}"));
    let got = state(&s);
    s.close().unwrap();
    assert!(
        refs[done..].contains(&got),
        "{what}: {done} steps were acknowledged, and the reopened state is after no prefix that includes them"
    );
}

/// A database holding the schema, alice with her name Link, and bob.
fn with_alice<F: DurableFixture>(f: &F, dir: &Path) -> (F::S, std::sync::Arc<ScriptedClock>) {
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, dir, &clock);
    ok(&s, &clock, &schema(), 10);
    ok(&s, &clock, &[atom(ALICE, p::ROOT, PERSON), atom(BOB, p::ROOT, PERSON), name_link()], 20);
    (s, clock)
}

/* ---------- Reads report storage faults ---------- */

// @tg: verifies:: [[openspec:store#Reads report storage faults#Faulty read is reported]] {level: integration}
pub fn faulty_read_is_reported<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "faulty_read_is_reported") {
        return;
    }
    let dir = scratch.dir();
    let (s, _) = with_alice(f, &dir);
    s.close().unwrap();
    let (s, _) = open(f, &dir, &ScriptedClock::new(0));
    let v = s.view(AsOf::Now).unwrap();
    f.faults().fail_read(1);
    let r = v.scan_all(&ScanPattern::default());
    assert!(matches!(r, Err(StoreError::Storage { .. })), "the scan reports the faulty read: {r:?}");
    f.faults().clear();
    drop(v);
    let v = s.view(AsOf::Now).unwrap();
    assert!(v.scan_all(&ScanPattern::default()).is_ok(), "the same scan succeeds once the fault is cleared");
    drop(v);
    s.close().unwrap();
}

fn alice_record<F: DurableFixture>(f: &F, dir: &Path, id: Id) -> (Timestamp, Vec<u8>) {
    let (_, start, raw) = f.primary_records(dir).into_iter().find(|r| r.0 == id).expect("the record");
    (start, raw)
}

// @tg: verifies:: [[openspec:store#Reads report storage faults#Corrupt version is reported]] {level: integration}
pub fn corrupt_version_is_reported<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "corrupt_version_is_reported") {
        return;
    }
    let dir = scratch.dir();
    with_alice(f, &dir).0.close().unwrap();
    let (start, _) = alice_record(f, &dir, ALICE);
    let mut raw = vec![0xFF, 0x00, 0x13];
    raw.extend_from_slice(&codec::crc32c(&raw.clone()).to_be_bytes());
    f.set_record(&dir, ALICE, start, &raw);
    let (s, _) = open(f, &dir, &ScriptedClock::new(0));
    match s.view(AsOf::Now).unwrap().get(ALICE) {
        Err(StoreError::Corrupt { id, tx_start }) => assert_eq!((id, tx_start), (ALICE, start)),
        r => panic!("expected a corrupt-version error, got {r:?}"),
    }
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:store#Reads report storage faults#Flipped bit that still decodes is reported]] {level: integration}
pub fn flipped_bit_is_reported<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "flipped_bit_that_still_decodes_is_reported") {
        return;
    }
    let dir = scratch.dir();
    with_alice(f, &dir).0.close().unwrap();
    let (start, mut raw) = alice_record(f, &dir, ALICE_NAME);
    let body = raw.len() - 4;
    let at = (0..body).rev().find(|&i| raw[i] == b'A').expect("the value's first letter");
    raw[at] ^= 0x02; // "Alice" -> "Clice": still decodes
    assert!(codec::decode(&raw[..body]).is_ok(), "the flipped bytes still decode");
    f.set_record(&dir, ALICE_NAME, start, &raw);
    let (s, _) = open(f, &dir, &ScriptedClock::new(0));
    match s.view(AsOf::Now).unwrap().get(ALICE_NAME) {
        Err(StoreError::Corrupt { id, tx_start }) => assert_eq!((id, tx_start), (ALICE_NAME, start)),
        r => panic!("expected a corrupt-version error, got {r:?}"),
    }
    s.close().unwrap();
}

/* ---------- Scans end at the first fault ---------- */

// @tg: verifies:: [[openspec:store#Scans end at the first fault#Fault in the middle of a stream]] {level: integration}
pub fn fault_in_the_middle_of_a_stream<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "fault_in_the_middle_of_a_stream") {
        return;
    }
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    ok(&s, &clock, &schema(), 10);
    let n = 5_000u64;
    ok(&s, &clock, &(0..n).map(|i| atom(Id(3_000_000 + i as u128), p::ROOT, PERSON)).collect::<Vec<_>>(), 20);
    s.close().unwrap();
    let (s, _) = open(f, &dir, &clock);
    let v = s.view(AsOf::Now).unwrap();
    let mut it = v.scan(&ScanPattern { ty: Some(TyFilter::Exact(PERSON)), ..Default::default() });
    for _ in 0..3 {
        assert!(it.next().expect("a Person").is_ok());
    }
    f.faults().fail_read(1);
    let mut yielded = 3u64;
    let mut errors = 0;
    for r in it.by_ref() {
        match r {
            Ok(_) => {
                assert_eq!(errors, 0, "nothing follows the error");
                yielded += 1;
            }
            Err(StoreError::Storage { .. }) => errors += 1,
            Err(e) => panic!("{e:?}"),
        }
    }
    f.faults().clear();
    assert_eq!(errors, 1, "the stream ends in one storage error");
    assert!(yielded < n, "the caller can tell the scan did not complete ({yielded} of {n})");
    assert!(it.next().is_none());
    drop(it);
    drop(v);
    s.close().unwrap();
}

/* ---------- Storage faults stop writes ---------- */

// @tg: verifies:: [[openspec:store#Storage faults stop writes#Failed sync poisons the store]] {level: integration}
pub fn failed_sync_poisons_the_store<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "failed_sync_poisons_the_store") {
        return;
    }
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    ok(&s, &clock, &schema(), 10);
    f.faults().fail_sync(1);
    let r = commit_ops(&s, &clock, &[atom(ALICE, p::ROOT, PERSON)], 20);
    f.faults().clear();
    assert_eq!(applied(&r), Some(Applied::Unknown), "{r:?}");
    assert!(matches!(s.write(), Err(StoreError::Poisoned)));
    assert!(matches!(s.compact(10), Err(StoreError::Poisoned)));
    assert!(s.view(AsOf::Now).is_ok(), "a view as of now still opens");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:store#Storage faults stop writes#Views after a fault answer as before]] {level: integration}
pub fn views_after_a_fault_answer_as_before<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "views_after_a_fault_answer_as_before") {
        return;
    }
    let dir = scratch.dir();
    let (s, clock) = with_alice(f, &dir);
    ok(&s, &clock, &[Op::Retract(BOB)], 30);
    let (old, now) = (s.view(AsOf::Tx(20)).unwrap(), s.view(AsOf::Now).unwrap());
    let all = |v: &<F::S as Store>::View<'_>| {
        let mut r = v.scan_all(&ScanPattern::default()).unwrap();
        r.sort_by_key(|e| (e.id, e.tx.start));
        r
    };
    let before = (all(&old), all(&now));
    f.faults().fail_sync(1);
    let r = commit_ops(&s, &clock, &[atom(CAROL, p::ROOT, PERSON)], 40);
    f.faults().clear();
    assert!(r.is_err());
    assert_eq!((all(&old), all(&now)), before, "open views answer as before");
    drop((old, now));
    let (old, now) = (s.view(AsOf::Tx(20)).unwrap(), s.view(AsOf::Now).unwrap());
    assert_eq!((all(&old), all(&now)), before, "new views answer as before");
    drop((old, now));
    s.close().unwrap();
}

/* ---------- Faults before the sync do not poison ---------- */

// @tg: verifies:: [[openspec:store#Faults before the sync do not poison#Disk full before the sync does not poison]] {level: integration}
pub fn disk_full_before_the_sync<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "disk_full_before_the_sync_does_not_poison") {
        return;
    }
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    ok(&s, &clock, &schema(), 10);
    f.faults().fail_write(1, FaultKind::DiskFull);
    let r = commit_ops(&s, &clock, &[atom(ALICE, p::ROOT, PERSON)], 20);
    f.faults().clear();
    assert_eq!(applied(&r), Some(Applied::No), "{r:?}");
    ok(&s, &clock, &[atom(ALICE, p::ROOT, PERSON)], 20);
    assert!(s.view(AsOf::Now).unwrap().get(ALICE).unwrap().is_some());
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:store#Faults before the sync do not poison#Disk full during compaction does not poison]] {level: integration}
pub fn disk_full_during_compaction<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "disk_full_during_compaction_does_not_poison") {
        return;
    }
    let dir = scratch.dir();
    let (s, clock) = with_alice(f, &dir);
    ok(&s, &clock, &[Op::Retract(ALICE)], 30);
    let t3 = ok(&s, &clock, &[atom(CAROL, p::ROOT, PERSON)], 40);
    let h0 = s.horizon();
    f.faults().fail_write(1, FaultKind::DiskFull);
    let r = s.compact(t3);
    f.faults().clear();
    assert!(matches!(r, Err(StoreError::Storage { applied: Applied::No, .. })), "{r:?}");
    assert_eq!(s.horizon(), h0, "the horizon is unchanged");
    assert_eq!(s.compact(t3).unwrap().horizon, t3);
    s.close().unwrap();
}

/* ---------- Checker errors abort the commit ---------- */

struct FailingChecker;

impl Checker for FailingChecker {
    fn name(&self) -> &str {
        "failing"
    }
    fn check_delta(&self, _: &PostDeltaView<'_>, _: &Delta) -> Vec<Violation> {
        Vec::new()
    }
    fn check(&self, _: &PostDeltaView<'_>, _: &Delta) -> Result<Vec<Violation>, CheckError> {
        Err(CheckError::Internal("the test checker fails".into()))
    }
}

/// Needs no fault layer: it runs on every durable store.
// @tg: verifies:: [[openspec:store#Checker errors abort the commit#Checker error writes nothing]] {level: integration}
pub fn checker_error_writes_nothing<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    ok(&s, &clock, &schema(), 10);
    clock.set(20);
    let mut tx = s.write().unwrap();
    if let Op::Assert(n) = atom(ALICE, p::ROOT, PERSON) {
        tx.put(n);
    }
    let r = kernel::commit(tx, &FailingChecker);
    assert!(matches!(r, Err(CommitError::Check(CheckError::Internal(_)))), "{r:?}");
    assert!(s.view(AsOf::Now).unwrap().get(ALICE).unwrap().is_none(), "alice is not readable");
    ok(&s, &clock, &[atom(ALICE, p::ROOT, PERSON)], 20);
    s.close().unwrap();
}

/* ---------- Durability under crashes ---------- */

// @tg: verifies:: [[openspec:persistence#Durable commit#Acknowledged commit survives power loss]] {level: integration}
pub fn acknowledged_commit_survives_power_loss<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "acknowledged_commit_survives_power_loss") {
        return;
    }
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    ok(&s, &clock, &schema(), 10);
    ok(&s, &clock, &[atom(ALICE, p::ROOT, PERSON)], 20);
    f.faults().drop_unsynced();
    drop(s);
    let (s, _) = open(f, &dir, &clock);
    assert!(s.view(AsOf::Now).unwrap().get(ALICE).unwrap().is_some(), "the reopened database shows alice");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#No partial commit after a crash#Crash in the middle of a commit]] {level: integration}
pub fn crash_in_the_middle_of_a_commit<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "crash_in_the_middle_of_a_commit") {
        return;
    }
    for n in 1.. {
        let dir = scratch.dir();
        let (s, clock) = with_alice(f, &dir);
        f.faults().clear();
        f.faults().fail_write(n, FaultKind::Io);
        let r = commit_ops(&s, &clock, &[Op::Retract(ALICE)], 30);
        f.faults().drop_unsynced();
        f.faults().clear();
        drop(s);
        let (s, _) = open(f, &dir, &clock);
        let v = s.view(AsOf::Now).unwrap();
        let (a, l) = (v.get(ALICE).unwrap().is_some(), v.get(ALICE_NAME).unwrap().is_some());
        assert_eq!(a, l, "write {n}: alice and her name Link are both live or both retracted");
        if r.is_ok() {
            assert!(!a, "write {n}: an acknowledged retract survives");
            drop(v);
            s.close().unwrap();
            assert!(n > 1, "the commit wrote something");
            return;
        }
        drop(v);
        s.close().unwrap();
    }
}

// @tg: verifies:: [[openspec:persistence#Commits are visible only once durable#Reader during a slow sync]] {level: integration}
pub fn reader_during_a_slow_sync<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "reader_during_a_slow_sync") {
        return;
    }
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    ok(&s, &clock, &schema(), 10);
    f.faults().clear();
    let gate = f.faults().hold_sync();
    std::thread::scope(|sc| {
        let h = sc.spawn(|| ok(&s, &clock, &[atom(ALICE, p::ROOT, PERSON)], 20));
        while f.faults().writes() == 0 {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
        assert!(s.view(AsOf::Now).unwrap().get(ALICE).unwrap().is_none(), "the view does not show alice before the sync");
        gate.release();
        h.join().unwrap();
    });
    assert!(s.view(AsOf::Now).unwrap().get(ALICE).unwrap().is_some());
    s.close().unwrap();
}

/// Run the sequence with a fault planned by `plan(k)`, crash with `crash`,
/// reopen and compare, for k = 1, 2, ... until the sequence completes.
fn every_fault<F: DurableFixture>(
    f: &F,
    scratch: &Scratch,
    what: &str,
    plan: impl Fn(&F, u64),
    crash: impl Fn(&F, u64),
) {
    let steps = sequence();
    let refs = reference(f, scratch, &steps);
    for k in 1.. {
        let dir = scratch.dir();
        let clock = ScriptedClock::new(0);
        let (s, _) = open(f, &dir, &clock);
        f.faults().clear();
        plan(f, k);
        let done = run(&s, &clock, &steps);
        crash(f, k);
        f.faults().clear();
        drop(s);
        check_prefix(f, &dir, &refs, done, &format!("{what} {k}"));
        if done == steps.len() {
            return;
        }
    }
}

// @tg: verifies:: [[openspec:persistence#Fault-injection testing#Fault at every write]] {level: integration}
pub fn fault_at_every_write<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "fault_at_every_write") {
        return;
    }
    for kind in [FaultKind::Io, FaultKind::DiskFull] {
        every_fault(f, scratch, &format!("{kind:?} fault at write"), |f, k| f.faults().fail_write(k, kind), |f, _| f.faults().drop_unsynced());
    }
    every_fault(f, scratch, "fault at sync", |f, k| f.faults().fail_sync(k), |f, _| f.faults().drop_unsynced());
}

// @tg: verifies:: [[openspec:persistence#Fault-injection testing#Subset persistence and a torn write]] {level: integration}
pub fn subset_persistence_and_a_torn_write<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !faults_on(f, "subset_persistence_and_a_torn_write") {
        return;
    }
    let seed: u64 = std::env::var("METASTRUDEL_FAULT_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5eed);
    eprintln!("conformance (durable): subset_persistence_and_a_torn_write seed {seed} (METASTRUDEL_FAULT_SEED replays it)");
    every_fault(
        f,
        scratch,
        &format!("seed {seed}: crash at sync"),
        |f, k| f.faults().fail_sync(k),
        |f, k| {
            if k % 2 == 0 {
                f.faults().keep_unsynced_subset(seed ^ k);
            } else {
                f.faults().tear_last_unsynced(512);
            }
        },
    );
}
