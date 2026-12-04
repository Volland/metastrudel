//! The retention-policy tests of task 6.6 (design D11, ADR 0087). The store
//! clock is a scripted clock and the check interval a scripted `Timer`;
//! tests wait on the run counter of the retention status. To keep runs that
//! commits trigger out of a scenario's set-up, each test builds its history
//! under the default policy, closes the store, and reopens it with the
//! policy under test.
use crate::child::{commit_ops, Child};
use crate::durable::{open, DurableFixture, DurableTest, Scratch};
use crate::suite::{atom, ScriptedClock, ALICE, BOB, PERSON};
use metastrudel_core::identity::blake3;
use metastrudel_core::prelude as p;
use metastrudel_core::store::durable::*;
use metastrudel_core::*;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const CAROL: Id = Id(70_030);
const DAVE: Id = Id(70_031);
const EVE: Id = Id(70_032);

pub fn tests<F: DurableFixture>() -> Vec<(&'static str, DurableTest<F>)> {
    vec![
        ("default_policy_never_compacts", default_policy_never_compacts::<F>),
        ("invalid_policy_is_refused", invalid_policy_is_refused::<F>),
        ("duration_rule", duration_rule::<F>),
        ("commit_count_rule", commit_count_rule::<F>),
        ("both_rules_keep_the_longer_history", both_rules::<F>),
        ("target_never_passes_the_last_commit", target_never_passes_the_last_commit::<F>),
        ("clock_jump_does_not_move_the_duration_target", clock_jump::<F>),
        ("clock_far_ahead_skips_the_run", clock_far_ahead_skips_the_run::<F>),
        ("commit_triggers_a_run", commit_triggers_a_run::<F>),
        ("interval_retries_a_skipped_run_without_commits", interval_retries::<F>),
        ("store_clock_does_not_drive_the_interval", store_clock_does_not_drive_the_interval::<F>),
        ("explicit_compaction_beside_a_policy", explicit_compaction_beside_a_policy::<F>),
        ("open_writer_defers_the_run", open_writer_defers_the_run::<F>),
        ("writer_waits_for_a_running_policy_compaction", writer_waits_for_a_running_policy::<F>),
        ("open_view_holds_the_policy_back", open_view_holds_the_policy_back::<F>),
        ("writer_waits_for_one_batch_only", writer_waits_for_one_batch_only::<F>),
        ("repeated_run_removes_nothing", repeated_run_removes_nothing::<F>),
        ("crash_during_a_policy_run", crash_during_a_policy_run::<F>),
        ("storage_fault_stops_the_policy", storage_fault_stops_the_policy::<F>),
        ("disk_full_stops_one_run_only", disk_full_stops_one_run_only::<F>),
    ]
}

/* ---------- helpers ---------- */

/// A `Timer` the test advances.
pub struct ScriptedTimer {
    base: Instant,
    off: Mutex<Duration>,
}

impl ScriptedTimer {
    pub fn new() -> Arc<ScriptedTimer> {
        Arc::new(ScriptedTimer { base: Instant::now(), off: Mutex::new(Duration::ZERO) })
    }
    pub fn advance(&self, d: Duration) {
        *self.off.lock().unwrap() += d;
    }
}

impl Timer for ScriptedTimer {
    fn now(&self) -> Instant {
        self.base + *self.off.lock().unwrap()
    }
}

fn sec(n: i64) -> Timestamp {
    n * 1_000_000
}

fn secs(n: u64) -> Duration {
    Duration::from_secs(n)
}

fn ok<S: Store>(s: &S, clock: &ScriptedClock, d: &[Op], at: Timestamp) -> Timestamp {
    commit_ops(s, clock, d, at).unwrap_or_else(|e| panic!("commit at {at}: {e:?}")).tx
}

fn person(i: Id) -> Op {
    atom(i, p::ROOT, PERSON)
}

fn schema() -> Vec<Op> {
    vec![atom(PERSON, p::ROOT, p::TYPE)]
}

fn keep_for(s: u64) -> RetentionPolicy {
    RetentionPolicy { keep_for: Some(secs(s)), ..RetentionPolicy::default() }
}

fn keep_commits(n: u32) -> RetentionPolicy {
    RetentionPolicy { keep_commits: Some(n), ..RetentionPolicy::default() }
}

/// Build a history under the default policy, then reopen with `policy`.
fn build<F: DurableFixture>(
    f: &F,
    dir: &Path,
    history: &[(Vec<Op>, Timestamp)],
    policy: RetentionPolicy,
    timer: &Arc<ScriptedTimer>,
) -> (F::S, Arc<ScriptedClock>) {
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, dir, &clock);
    for (d, t) in history {
        ok(&s, &clock, d, *t);
    }
    s.close().unwrap();
    let opts = OpenOptions { retention: policy, timer: timer.clone(), ..OpenOptions::default() };
    let (s, _) = f.open_with(dir, clock.clone(), blake3, opts).unwrap_or_else(|e| panic!("reopen with a policy: {e}"));
    (s, clock)
}

/// Wait until the store has finished `n` policy runs.
fn wait_runs<S: OpenDurable>(s: &S, n: u64) -> RetentionStatus {
    let start = Instant::now();
    loop {
        let st = s.retention_status();
        if st.runs >= n {
            return st;
        }
        assert!(start.elapsed() < secs(60), "the policy ran {} times, expected {n}", st.runs);
        std::thread::sleep(Duration::from_millis(2));
    }
}

fn visible<S: Store>(s: &S, at: AsOf, id: Id) -> bool {
    s.view(at).unwrap().get(id).unwrap().is_some()
}

fn fault_layer<F: DurableFixture>(f: &F, test: &str) -> bool {
    let on = f.files() && f.faults().enabled();
    if !on {
        eprintln!("conformance (durable): SKIPPED {test}: the store has no fault layer (build it with `fault-injection`)");
    }
    on
}

/* ---------- Retention policy ---------- */

// @tg: verifies:: [[openspec:persistence#Retention policy#Default policy never compacts]] {level: integration}
pub fn default_policy_never_compacts<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let (s, clock) = build(f, &scratch.dir(), &[], RetentionPolicy::default(), &timer);
    let t1 = ok(&s, &clock, &[schema(), vec![person(ALICE)]].concat(), 10);
    ok(&s, &clock, &[Op::Retract(ALICE)], 20);
    for i in 0..100 {
        ok(&s, &clock, &[person(Id(5_000_000 + i))], 30 + i as Timestamp);
        if i % 25 == 0 {
            timer.advance(secs(120));
        }
    }
    assert_eq!(s.horizon(), MIN_TIMESTAMP);
    assert!(visible(&s, AsOf::Tx(t1), ALICE), "a view as of t1 shows alice");
    assert_eq!(s.retention_status().runs, 0, "the default policy never runs");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Retention policy#Invalid policy is refused]] {level: integration}
pub fn invalid_policy_is_refused<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let opts = OpenOptions { retention: keep_commits(0), ..OpenOptions::default() };
    match f.open_with(&dir, ScriptedClock::new(0), blake3, opts) {
        Err(OpenError::InvalidRetention { field }) => assert!(field.contains("commit"), "{field}"),
        Err(e) => panic!("expected an invalid-retention error, got {e}"),
        Ok(_) => panic!("a policy keeping 0 commits must be refused"),
    }
    if f.files() {
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "no file is created");
    }
}

/* ---------- Retention target (differential against the `retain` vectors) ---------- */

/// Run the policy once at `now`.
fn run_at<S: OpenDurable>(s: &S, clock: &ScriptedClock, now: Timestamp) -> RetentionRun {
    clock.set(now);
    s.apply_retention().unwrap()
}

// @tg: verifies:: [[openspec:persistence#Retention target#Duration rule]] {level: differential}
pub fn duration_rule<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let h = [
        ([schema(), vec![person(ALICE)]].concat(), sec(10)),
        (vec![Op::Retract(ALICE), person(BOB)], sec(50)),
        (vec![Op::Retract(BOB)], sec(100)),
    ];
    let (s, clock) = build(f, &scratch.dir(), &h, keep_for(30), &timer);
    let r = run_at(&s, &clock, sec(105));
    assert_eq!((r.horizon, r.removed, r.outcome.clone()), (sec(70), 1, RetentionOutcome::Compacted));
    assert!(visible(&s, AsOf::Tx(sec(70)), BOB), "bob's version is retained");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Retention target#Commit-count rule]] {level: differential}
pub fn commit_count_rule<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let h = [
        ([schema(), vec![person(ALICE)]].concat(), 1),
        (vec![person(BOB)], 2),
        (vec![Op::Retract(ALICE)], 3),
        (vec![person(CAROL)], 4),
        (vec![person(DAVE)], 5),
    ];
    let (s, clock) = build(f, &scratch.dir(), &h, keep_commits(2), &timer);
    let r = run_at(&s, &clock, 6);
    assert_eq!((r.horizon, r.removed), (4, 1), "alice's version is removed");
    assert!(s.view(AsOf::Tx(4)).is_ok(), "a view as of t4 opens");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Retention target#Both rules keep the longer history]] {level: differential}
pub fn both_rules<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let h = [([schema(), vec![person(ALICE)]].concat(), sec(10)), (vec![person(BOB)], sec(50)), (vec![person(CAROL)], sec(100))];
    let policy = RetentionPolicy { keep_for: Some(secs(30)), keep_commits: Some(2), ..RetentionPolicy::default() };
    let (s, clock) = build(f, &scratch.dir(), &h, policy, &timer);
    assert_eq!(run_at(&s, &clock, sec(105)).horizon, sec(50));
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Retention target#Target never passes the last commit]] {level: differential}
pub fn target_never_passes_the_last_commit<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let h = [([schema(), vec![person(ALICE)]].concat(), sec(10)), (vec![person(BOB)], sec(100))];
    let (s, clock) = build(f, &scratch.dir(), &h, keep_commits(1), &timer);
    let r = run_at(&s, &clock, sec(500));
    assert_eq!((r.horizon, r.outcome), (sec(100), RetentionOutcome::Compacted));
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Retention target#Clock jump does not move the duration target]] {level: differential}
pub fn clock_jump<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let h = [
        ([schema(), vec![person(ALICE)]].concat(), sec(10)),
        (vec![Op::Retract(ALICE)], sec(80)),
        (vec![person(BOB)], sec(100)),
    ];
    let (s, clock) = build(f, &scratch.dir(), &h, keep_for(30), &timer);
    run_at(&s, &clock, sec(105));
    let r = run_at(&s, &clock, sec(1_000));
    assert_eq!(r.horizon, sec(70));
    assert!(visible(&s, AsOf::Tx(sec(70)), ALICE), "alice's version is retained");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Clock far ahead skips the run#Clock far ahead skips the run]] {level: integration}
pub fn clock_far_ahead_skips_the_run<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let h = [
        ([schema(), vec![person(ALICE)]].concat(), sec(10)),
        (vec![Op::Retract(ALICE)], sec(50)),
        (vec![person(BOB)], sec(100)),
    ];
    let (s, clock) = build(f, &scratch.dir(), &h, keep_for(30), &timer);
    let r = run_at(&s, &clock, sec(100) + sec(7_200));
    assert_eq!((r.outcome, r.removed, s.horizon()), (RetentionOutcome::ClockAhead, 0, MIN_TIMESTAMP));
    s.close().unwrap();
}

/* ---------- Policy compaction runs in the background ---------- */

// @tg: verifies:: [[openspec:persistence#Policy compaction runs in the background#Commit triggers a run]] {level: integration}
pub fn commit_triggers_a_run<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let h = [([schema(), vec![person(ALICE)]].concat(), 1), (vec![Op::Retract(ALICE)], 2)];
    let (s, clock) = build(f, &scratch.dir(), &h, keep_commits(1), &timer);
    let before = s.retention_status().runs;
    let t3 = ok(&s, &clock, &[person(BOB)], 3);
    let st = wait_runs(&s, before + 1);
    assert_eq!(st.horizon, t3);
    assert!(st.last_run.unwrap().removed >= 1, "alice's version is removed");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Policy compaction runs in the background#Interval retries a skipped run without commits]] {level: integration}
pub fn interval_retries<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let h = [
        ([schema(), vec![person(ALICE)]].concat(), sec(10)),
        (vec![Op::Retract(ALICE)], sec(50)),
        (vec![person(BOB)], sec(100)),
    ];
    let (s, clock) = build(f, &scratch.dir(), &h, keep_for(30), &timer);
    clock.set(sec(100));
    let tx = s.write().unwrap();
    timer.advance(secs(61));
    let st = wait_runs(&s, 1);
    assert_eq!(st.last_run.unwrap().outcome, RetentionOutcome::SkippedWriterOpen);
    drop(tx);
    timer.advance(secs(61));
    let st = wait_runs(&s, 2);
    assert_eq!(st.horizon, sec(70));
    assert_eq!(st.last_run.unwrap().removed, 1, "alice's version is removed");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Policy compaction runs in the background#Store clock does not drive the interval]] {level: integration}
pub fn store_clock_does_not_drive_the_interval<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let h = [([schema(), vec![person(ALICE)]].concat(), sec(10))];
    let (s, clock) = build(f, &scratch.dir(), &h, keep_for(30), &timer);
    clock.set(sec(10) + sec(3_600));
    // an absence: give the policy thread real time in which it must not run
    std::thread::sleep(Duration::from_millis(300));
    assert_eq!(s.retention_status().runs, 0, "the store clock starts no run");
    timer.advance(secs(60));
    wait_runs(&s, 1);
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Policy compaction runs in the background#Explicit compaction beside a policy]] {level: integration}
pub fn explicit_compaction_beside_a_policy<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let h: Vec<(Vec<Op>, Timestamp)> =
        vec![([schema(), vec![person(ALICE)]].concat(), 1), (vec![person(BOB)], 2), (vec![person(CAROL)], 3), (vec![person(DAVE)], 4), (vec![person(EVE)], 5)];
    let (s, clock) = build(f, &scratch.dir(), &h, keep_commits(100), &timer);
    assert_eq!(s.compact(3).unwrap().horizon, 3);
    assert_eq!(run_at(&s, &clock, 6).horizon, 3, "the horizon never decreases");
    assert_eq!(s.horizon(), 3);
    s.close().unwrap();
}

/* ---------- Policy compaction yields to the writer ---------- */

fn five_commits() -> Vec<(Vec<Op>, Timestamp)> {
    vec![
        ([schema(), vec![person(ALICE)]].concat(), 1),
        (vec![Op::Retract(ALICE)], 2),
        (vec![person(BOB)], 3),
        (vec![person(CAROL)], 4),
        (vec![person(DAVE)], 5),
    ]
}

// @tg: verifies:: [[openspec:persistence#Policy compaction yields to the writer#Open writer defers the run]] {level: integration}
// @tg: verifies:: [[openspec:persistence#Retention is reported#Skipped run is reported]] {level: integration}
pub fn open_writer_defers_the_run<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let (s, clock) = build(f, &scratch.dir(), &five_commits(), keep_commits(2), &timer);
    clock.set(5);
    let mut tx = s.write().unwrap();
    timer.advance(secs(61));
    let st = wait_runs(&s, 1);
    let run = st.last_run.unwrap();
    assert_eq!((run.outcome, run.removed), (RetentionOutcome::SkippedWriterOpen, 0));
    assert_eq!(s.horizon(), MIN_TIMESTAMP, "the horizon does not change");
    if let Op::Assert(n) = person(EVE) {
        tx.put(n);
    }
    clock.set(6);
    kernel::commit(tx, &store::NoopChecker).expect("the write transaction commits normally");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Policy compaction yields to the writer#Writer waits for a running policy compaction]] {level: integration}
pub fn writer_waits_for_a_running_policy<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !fault_layer(f, "writer_waits_for_a_running_policy_compaction") {
        return;
    }
    let timer = ScriptedTimer::new();
    let (s, clock) = build(f, &scratch.dir(), &five_commits(), keep_commits(2), &timer);
    clock.set(5);
    f.faults().clear();
    let gate = f.faults().hold_sync();
    timer.advance(secs(61));
    while f.faults().writes() == 0 {
        std::thread::sleep(Duration::from_millis(1));
    }
    std::thread::scope(|sc| {
        let w = sc.spawn(|| s.write().map(drop).map_err(|e| format!("{e:?}")));
        std::thread::sleep(Duration::from_millis(50));
        assert!(!w.is_finished(), "the request waits for the run's batch");
        gate.release();
        assert_eq!(w.join().unwrap(), Ok(()), "no write-busy error");
    });
    let st = wait_runs(&s, 1);
    assert_eq!(st.horizon, 4);
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Policy compaction yields to the writer#Open view holds the policy back]] {level: integration}
// @tg: verifies:: [[openspec:persistence#Retention is reported#Held-back run is reported]] {level: integration}
pub fn open_view_holds_the_policy_back<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let (s, clock) = build(f, &scratch.dir(), &five_commits(), keep_commits(1), &timer);
    let v = s.view(AsOf::Tx(2)).unwrap();
    let before = v.scan_all(&ScanPattern::default()).unwrap();
    let r = run_at(&s, &clock, 5);
    assert_eq!((r.target, r.horizon, r.outcome.clone()), (5, 2, RetentionOutcome::HeldBackByView));
    assert_eq!(v.scan_all(&ScanPattern::default()).unwrap(), before, "the open view returns what it returned before");
    let st = s.retention_status();
    assert_eq!(st.last_run.map(|r| (r.target, r.horizon, r.outcome)), Some((5, 2, RetentionOutcome::HeldBackByView)));
    drop(v);
    s.close().unwrap();
}

/* ---------- Policy runs are batched ---------- */

// @tg: verifies:: [[openspec:persistence#Policy runs are batched#Writer waits for one batch only]] {level: integration}
pub fn writer_waits_for_one_batch_only<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !fault_layer(f, "writer_waits_for_one_batch_only") {
        return;
    }
    let timer = ScriptedTimer::new();
    // 25,000 versions closed one commit apart in groups, so batches can split them
    let mut h: Vec<(Vec<Op>, Timestamp)> = vec![(schema(), 1)];
    let id = |i: u64| Id(6_000_000 + i as u128);
    let mut t = 1;
    for c in 0..5u64 {
        t += 1;
        h.push(((0..5_000).map(|i| person(id(c * 5_000 + i))).collect(), t));
    }
    for c in 0..5u64 {
        t += 1;
        h.push(((0..5_000).map(|i| Op::Retract(id(c * 5_000 + i))).collect(), t));
    }
    t += 1;
    h.push((vec![person(ALICE)], t));
    let (s, clock) = build(f, &scratch.dir(), &h, keep_commits(1), &timer);
    clock.set(t);
    f.faults().clear();
    let gate = f.faults().hold_sync();
    timer.advance(secs(61));
    while f.faults().writes() == 0 {
        std::thread::sleep(Duration::from_millis(1));
    }
    let seen = std::thread::scope(|sc| {
        let w = sc.spawn(|| {
            let tx = s.write().expect("no write-busy error");
            let at = s.horizon();
            drop(tx);
            at
        });
        std::thread::sleep(Duration::from_millis(50));
        gate.release();
        w.join().unwrap()
    });
    assert!(seen > MIN_TIMESTAMP && seen < t, "the writer opened after the first batch ({seen}), before the last");
    let st = wait_runs(&s, 1);
    assert_eq!(st.horizon, t, "once the run completes the horizon is its target");
    assert_eq!(st.last_run.unwrap().removed, 25_000);
    s.close().unwrap();
}

/* ---------- Idempotence, crashes, faults ---------- */

// @tg: verifies:: [[openspec:persistence#Policy runs are idempotent and survive crashes#Repeated run removes nothing]] {level: integration}
pub fn repeated_run_removes_nothing<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let timer = ScriptedTimer::new();
    let (s, clock) = build(f, &scratch.dir(), &five_commits(), keep_commits(2), &timer);
    assert_eq!(run_at(&s, &clock, 5).horizon, 4);
    let r = run_at(&s, &clock, 5);
    assert_eq!((r.horizon, r.removed), (4, 0));
    s.close().unwrap();
}

/// The history the child's policy run compacts: 2,000 Atoms closed at t3.
pub fn policy_crash_history() -> Vec<(Vec<Op>, Timestamp)> {
    let id = |i: u64| Id(7_000_000 + i as u128);
    vec![
        (schema(), 1),
        ((0..2_000).map(|i| person(id(i))).collect(), 2),
        ((0..2_000).map(|i| Op::Retract(id(i))).collect(), 3),
    ]
}

/// The policy the child runs with: keep the last commit.
pub fn policy_crash_policy() -> RetentionPolicy {
    keep_commits(1)
}

// @tg: verifies:: [[openspec:persistence#Policy runs are idempotent and survive crashes#Crash during a policy run]] {level: integration}
pub fn crash_during_a_policy_run<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !f.files() || cfg!(not(unix)) {
        return eprintln!("conformance (durable): SKIPPED crash_during_a_policy_run: kill tests need files and Unix");
    }
    let mut rng = crate::crash::Rng::new(std::env::var("METASTRUDEL_CRASH_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(7));
    for _ in 0..5 {
        let dir = scratch.dir();
        let clock = ScriptedClock::new(0);
        let (s, _) = open(f, &dir, &clock);
        for (d, t) in policy_crash_history() {
            ok(&s, &clock, &d, t);
        }
        s.close().unwrap();
        let Some(child) = Child::spawn("retain", &dir) else {
            return eprintln!("conformance (durable): SKIPPED crash_during_a_policy_run: no named test");
        };
        child.wait_for("open");
        std::thread::sleep(Duration::from_micros(rng.below(20_000)));
        child.kill();
        let timer = ScriptedTimer::new();
        let opts = OpenOptions { retention: policy_crash_policy(), timer, ..OpenOptions::default() };
        let (s, _) = f.open_with(&dir, clock.clone(), blake3, opts).unwrap();
        assert!([MIN_TIMESTAMP, 3].contains(&s.horizon()), "the horizon is t3 or the old one, not {}", s.horizon());
        assert_eq!(run_at(&s, &clock, 3).horizon, 3, "the next run reaches t3");
        s.close().unwrap();
    }
}

// @tg: verifies:: [[openspec:persistence#Policy runs are idempotent and survive crashes#Storage fault stops the policy]] {level: integration}
pub fn storage_fault_stops_the_policy<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !fault_layer(f, "storage_fault_stops_the_policy") {
        return;
    }
    let timer = ScriptedTimer::new();
    let (s, clock) = build(f, &scratch.dir(), &five_commits(), keep_commits(2), &timer);
    clock.set(5);
    f.faults().clear();
    f.faults().fail_sync(1);
    timer.advance(secs(61));
    let st = wait_runs(&s, 1);
    f.faults().clear();
    match st.last_run.unwrap().outcome {
        RetentionOutcome::Failed(StoreError::Storage { applied: Applied::Unknown, .. }) => {}
        o => panic!("expected a failed run with applied state unknown, got {o:?}"),
    }
    timer.advance(secs(61));
    std::thread::sleep(Duration::from_millis(200));
    assert_eq!(s.retention_status().runs, 1, "no later run starts");
    assert!(matches!(s.write(), Err(StoreError::Poisoned)));
    drop(s);
}

// @tg: verifies:: [[openspec:persistence#Policy runs are idempotent and survive crashes#Disk full stops one run only]] {level: integration}
pub fn disk_full_stops_one_run_only<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !fault_layer(f, "disk_full_stops_one_run_only") {
        return;
    }
    let timer = ScriptedTimer::new();
    let (s, clock) = build(f, &scratch.dir(), &five_commits(), keep_commits(2), &timer);
    clock.set(5);
    f.faults().clear();
    f.faults().fail_write(1, crate::FaultKind::DiskFull);
    timer.advance(secs(61));
    let st = wait_runs(&s, 1);
    f.faults().clear();
    assert!(
        matches!(st.last_run.unwrap().outcome, RetentionOutcome::Failed(StoreError::Storage { applied: Applied::No, .. })),
        "the run fails with applied state no"
    );
    timer.advance(secs(61));
    let st = wait_runs(&s, 2);
    assert_eq!(st.horizon, 4, "the next run reaches the target");
    assert!(s.write().is_ok(), "the store is not poisoned");
    s.close().unwrap();
}
