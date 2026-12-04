//! The kill-and-reopen harness of task 6.5 (design D8). A child process runs
//! a scripted sequence of commits and compactions and acknowledges each step;
//! the parent kills it (SIGKILL on Unix) after a seeded number of
//! acknowledgements plus a seeded delay, reopens the database, and requires
//! the state after a prefix of the sequence that includes every
//! acknowledged step. Every run prints its seed; `METASTRUDEL_CRASH_SEED`
//! replays it. The reference states come from a run without kills on the
//! same store, which itself replays every `metastrudel-ref` vector.
use crate::child::{commit_ops, Child};
use crate::durable::{open, DurableFixture, DurableTest, Scratch};
use crate::suite::{atom, ScriptedClock, PERSON};
use metastrudel_core::identity::blake3;
use metastrudel_core::prelude as p;
use metastrudel_core::store::durable::OpenDurable;
use metastrudel_core::*;
use std::path::Path;
use std::time::Duration;

pub fn tests<F: DurableFixture>() -> Vec<(&'static str, DurableTest<F>)> {
    vec![
        ("acknowledged_commit_survives_a_kill", acknowledged_commit_survives_a_kill::<F>),
        ("crash_during_compaction", crash_during_compaction::<F>),
        ("kill_at_a_random_moment", kill_at_a_random_moment::<F>),
    ]
}

/// One step of a scripted sequence.
#[derive(Clone, Debug)]
pub enum Step {
    Commit(Vec<Op>, Timestamp),
    Compact(Timestamp),
}

fn x(i: u64) -> Id {
    Id(4_000_000 + i as u128)
}

/// 50 commits and 2 compactions: each commit asserts ten Atoms and retracts
/// the Atoms of the commit three before it.
pub fn script() -> Vec<Step> {
    let mut v = vec![Step::Commit(vec![atom(PERSON, p::ROOT, p::TYPE)], 10)];
    for c in 1..50u64 {
        let mut d: Vec<Op> = (0..10).map(|i| atom(x(c * 10 + i), p::ROOT, PERSON)).collect();
        if c > 3 {
            d.extend((0..10).map(|i| Op::Retract(x((c - 3) * 10 + i))));
        }
        v.push(Step::Commit(d, 10 + 10 * c as Timestamp));
        if c == 20 || c == 40 {
            v.push(Step::Compact(10 + 10 * (c as Timestamp - 2)));
        }
    }
    v
}

/// A large compaction for Crash during compaction: 2,000 Atoms asserted and
/// retracted, then compaction past them.
pub fn compaction_script() -> Vec<Step> {
    let ids: Vec<Id> = (0..2_000).map(x).collect();
    vec![
        Step::Commit(vec![atom(PERSON, p::ROOT, p::TYPE)], 10),
        Step::Commit(ids.iter().map(|i| atom(*i, p::ROOT, PERSON)).collect(), 20),
        Step::Commit(ids.iter().map(|i| Op::Retract(*i)).collect(), 30),
        Step::Commit(vec![atom(x(9_999), p::ROOT, PERSON)], 40),
        Step::Compact(40),
    ]
}

/// Run one step.
pub fn step<S: Store>(s: &S, clock: &ScriptedClock, st: &Step) -> Result<(), String> {
    match st {
        Step::Commit(d, t) => commit_ops(s, clock, d, *t).map(|_| ()).map_err(|e| format!("{e:?}")),
        Step::Compact(h) => s.compact(*h).map(|_| ()).map_err(|e| format!("{e:?}")),
    }
}

/// What a reopened database must equal.
pub type State = (Vec<Element>, Timestamp, Timestamp);

pub fn state<S: Store>(s: &S) -> State {
    let mut v = s.view(AsOf::Tx(s.last_commit())).unwrap().scan_all(&ScanPattern::default()).unwrap();
    v.sort_by_key(|e| (e.id, e.tx.start));
    (v, s.horizon(), s.last_commit())
}

/// The state after each prefix of `steps`, from a run without kills.
pub fn reference<F: DurableFixture>(f: &F, scratch: &Scratch, steps: &[Step]) -> Vec<State> {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let mut out = vec![state(&s)];
    for st in steps {
        step(&s, &clock, st).unwrap_or_else(|e| panic!("the reference run fails: {e}"));
        out.push(state(&s));
    }
    s.close().unwrap();
    out
}

/// The harness's judgement: `got` must be the state after a prefix of at
/// least `acked` steps. A failure names the seed that replays it.
// @tg: implements:: [[openspec:persistence#Crash-recovery testing]]
pub fn check_kill(refs: &[State], acked: usize, got: &State, seed: u64) {
    if !refs[acked.min(refs.len())..].contains(got) {
        let prefix = refs.iter().position(|r| r == got);
        panic!(
            "kill with seed {seed} (METASTRUDEL_CRASH_SEED={seed} replays it): {acked} steps were acknowledged, \
             and the reopened state is {}",
            match prefix {
                Some(k) => format!("the state after only {k} steps"),
                None => "after no prefix of the sequence".into(),
            }
        );
    }
}

/// The child side: run a script, acknowledging each step.
pub fn child_script<S: Store>(s: &S, clock: &ScriptedClock, steps: &[Step], say: impl Fn(&str)) {
    for (i, st) in steps.iter().enumerate() {
        step(s, clock, st).unwrap_or_else(|e| panic!("child step {i}: {e}"));
        say(&format!("step {}", i + 1));
    }
    say("done");
}

/// A small seeded generator (SplitMix64).
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next_u64() % n.max(1)
    }
}

/// One kill: start the child on `job`, wait for `after` acknowledgements,
/// sleep `delay`, kill it, reopen and check. Returns false when the suite
/// cannot spawn children.
fn one_kill<F: DurableFixture>(f: &F, dir: &Path, job: &str, refs: &[State], after: u64, delay: Duration, seed: u64) -> bool {
    let Some(child) = Child::spawn(job, dir) else { return false };
    child.wait_for("open");
    let mut acked = 0usize;
    let mut finished = false;
    while (acked as u64) < after {
        let m = child.next();
        if m == "done" {
            finished = true;
            break;
        }
        acked += 1;
    }
    if !finished {
        std::thread::sleep(delay);
    }
    for m in child.kill() {
        if m.starts_with("step") {
            acked += 1;
        }
    }
    let (s, _) = f.open(dir, ScriptedClock::new(0), blake3).unwrap_or_else(|e| panic!("seed {seed}: reopen: {e}"));
    let got = state(&s);
    s.close().unwrap();
    check_kill(refs, acked, &got, seed);
    true
}

fn kills_on<F: DurableFixture>(f: &F, test: &str) -> bool {
    if !f.files() || cfg!(not(unix)) {
        eprintln!("conformance (durable): SKIPPED {test}: kill tests need files and Unix");
        return false;
    }
    true
}

fn seed_for(test: &str) -> u64 {
    let seed = std::env::var("METASTRUDEL_CRASH_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or_else(|| {
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos() as u64).unwrap_or(1)
    });
    eprintln!("conformance (durable): {test} seed {seed}");
    seed
}

// @tg: verifies:: [[openspec:persistence#Durable commit#Acknowledged commit survives a kill]] {level: integration}
pub fn acknowledged_commit_survives_a_kill<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !kills_on(f, "acknowledged_commit_survives_a_kill") {
        return;
    }
    let dir = scratch.dir();
    let Some(child) = Child::spawn("commits", &dir) else {
        return eprintln!("conformance (durable): SKIPPED acknowledged_commit_survives_a_kill: no named test");
    };
    child.wait_for("schema");
    child.wait_for("0");
    child.kill();
    let (s, _) = f.open(&dir, ScriptedClock::new(0), blake3).unwrap();
    assert!(s.view(AsOf::Now).unwrap().get(crate::child::child_atom(0)).unwrap().is_some(), "the acknowledged commit is visible");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Durable compaction#Crash during compaction]] {level: integration}
pub fn crash_during_compaction<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !kills_on(f, "crash_during_compaction") {
        return;
    }
    let steps = compaction_script();
    let refs = reference(f, scratch, &steps);
    let seed = seed_for("crash_during_compaction");
    let mut rng = Rng::new(seed);
    for _ in 0..10 {
        // every commit acknowledged, then a kill at a random moment of the compaction
        if !one_kill(f, &scratch.dir(), "compaction", &refs, (steps.len() - 1) as u64, Duration::from_micros(rng.below(20_000)), seed) {
            return eprintln!("conformance (durable): SKIPPED crash_during_compaction: no named test");
        }
    }
}

// @tg: verifies:: [[openspec:persistence#Crash-recovery testing#Kill at a random moment]] {level: integration}
pub fn kill_at_a_random_moment<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !kills_on(f, "kill_at_a_random_moment") {
        return;
    }
    let steps = script();
    let refs = reference(f, scratch, &steps);
    let kills: u64 = std::env::var("METASTRUDEL_KILLS").ok().and_then(|s| s.parse().ok()).unwrap_or(200);
    let seed = seed_for("kill_at_a_random_moment");
    let mut rng = Rng::new(seed);
    for _ in 0..kills {
        let after = rng.below(steps.len() as u64 + 1);
        let delay = Duration::from_micros(rng.below(5_000));
        if !one_kill(f, &scratch.dir(), "script", &refs, after, delay, seed) {
            return eprintln!("conformance (durable): SKIPPED kill_at_a_random_moment: no named test");
        }
    }
}
