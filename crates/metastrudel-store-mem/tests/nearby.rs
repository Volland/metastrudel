//! A commit that reads only what its delta reaches gives the outcome of one
//! that reads the whole store: the same generated histories, with the store's
//! indexes and with them hidden, under the no-op Checker and the FastChecker.

use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{self, live_set, CheckedDelta, Delta};
use metastrudel_core::store::{VersionIndex, VersionsBy};
use metastrudel_core::prelude as p;
use metastrudel_core::*;
use metastrudel_ref_bridge::gen::{action, Choices, World};
use metastrudel_store_conformance::suite::ScriptedClock;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use metastrudel_types::fixture::*;
use metastrudel_types::FastChecker;
use std::cell::Cell;
use std::sync::Arc;

/// A write transaction that hides the store's indexes, or counts what is read
/// through them and whether the snapshot was needed.
struct Watched<'a, T> {
    tx: T,
    hide: bool,
    whole: &'a Cell<u32>,
    read: &'a Cell<usize>,
}

impl<T: WriteTx + VersionIndex> WriteTx for Watched<'_, T> {
    fn put(&mut self, e: NewElement) {
        self.tx.put(e)
    }
    fn retract(&mut self, id: Id) {
        self.tx.retract(id)
    }
    fn delta(&self) -> &Delta {
        self.tx.delta()
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        self.tx.get(id)
    }
    fn snapshot(&self) -> Result<Vec<Element>, StoreError> {
        self.whole.set(self.whole.get() + 1);
        self.tx.snapshot()
    }
    fn clock_now(&self) -> Timestamp {
        self.tx.clock_now()
    }
    fn hash(&self) -> HashFn {
        self.tx.hash()
    }
    fn store_id(&self) -> StoreId {
        self.tx.store_id()
    }
    fn last_checker(&self) -> Option<String> {
        self.tx.last_checker()
    }
    fn apply(self, d: CheckedDelta) -> Result<(), StoreError> {
        self.tx.apply(d)
    }
    fn index(&self) -> Option<&dyn VersionIndex> {
        (!self.hide).then_some(self)
    }
}

impl<T: VersionIndex> VersionIndex for Watched<'_, T> {
    fn versions_by(&self, key: VersionsBy, limit: usize) -> Result<Vec<Element>, StoreError> {
        let v = self.tx.versions_by(key, limit)?;
        self.read.set(self.read.get() + v.len());
        Ok(v)
    }
    fn count(&self) -> u64 {
        self.tx.count()
    }
    fn last_tx(&self) -> Timestamp {
        self.tx.last_tx()
    }
}

/// A store with its clock and Checker, and what its last commit read.
struct Side {
    store: MemStore,
    clock: Arc<ScriptedClock>,
    checker: Box<dyn Checker>,
    hide: bool,
    whole: Cell<u32>,
    read: Cell<usize>,
}

impl Side {
    fn new(hash: HashFn, checker: Box<dyn Checker>, hide: bool) -> Side {
        let clock = ScriptedClock::new(0);
        Side { store: MemStore::open(clock.clone(), hash), clock, checker, hide, whole: Cell::new(0), read: Cell::new(0) }
    }
    fn commit(&self, d: &[Op], at: Timestamp) -> Result<CommitResult, CommitError> {
        self.clock.set(at);
        self.read.set(0);
        let mut tx = self.store.write().unwrap();
        for o in d {
            match o {
                Op::Assert(n) => tx.put(n.clone()),
                Op::Retract(x) => tx.retract(*x),
            }
        }
        kernel::commit(Watched { tx, hide: self.hide, whole: &self.whole, read: &self.read }, self.checker.as_ref())
    }
    /// The same store under another Checker.
    fn under(self, checker: Box<dyn Checker>) -> Side {
        Side { checker, ..self }
    }
    fn graph(&self) -> Vec<Element> {
        let mut g = self.store.write().unwrap().snapshot().unwrap();
        g.sort_by_key(|e| (e.id, e.tx.start));
        g
    }
}

/// Commit `d` on both sides and compare; whether it was accepted.
fn same(near: &Side, whole: &Side, d: &[Op], at: Timestamp) -> bool {
    let (a, b) = (near.commit(d, at), whole.commit(d, at));
    assert_eq!(format!("{a:?}"), format!("{b:?}"), "delta {d:?}");
    assert_eq!(near.graph(), whole.graph(), "delta {d:?}");
    a.is_ok()
}

/// A stream of pseudo-random choices (splitmix64).
fn choices(seed: u64, n: usize) -> Vec<u32> {
    let mut x = seed;
    let next = |_| {
        x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = x;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (z ^ (z >> 31)) as u32
    };
    (0..n).map(next).collect()
}

// @tg: verifies:: [[openspec:store#Commits read what their delta reaches#Same outcome as on the whole store]] {level: differential}
#[test]
fn kernel_outcomes_equal_those_on_the_whole_store() {
    let (mut accepted, mut commits, mut near_only) = (0, 0, 0);
    for seed in 0..150 {
        let ch = choices(seed, 600);
        let mut c = Choices { ch: &ch, i: 0 };
        let hash = if c.chance(20) { vectors::hash_named("weak8").unwrap() } else { blake3 };
        let (near, whole) = (Side::new(hash, Box::new(NoopChecker), false), Side::new(hash, Box::new(NoopChecker), true));
        let mut w = World { g: metastrudel_core::vocab::base(), hash, next: 1_000_000, clock: 0 };
        for _ in 0..12 {
            w.clock += 100;
            let fault = c.chance(25);
            let mut d: Vec<Op> = (0..1 + c.next(3)).flat_map(|k| action(&mut w, &mut c, fault && k == 0)).collect();
            if c.chance(35) {
                let ids: Vec<Id> = live_set(&w.g).iter().map(|e| e.id).filter(|x| !x.is_reserved()).collect();
                d.extend(c.pick(&ids).map(Op::Retract));
            }
            let before = near.whole.get();
            commits += 1;
            if same(&near, &whole, &d, w.clock) {
                accepted += 1;
                w.g = near.graph();
            }
            near_only += (near.whole.get() == before) as u32;
        }
    }
    println!("{commits} commits, {accepted} accepted, {near_only} without the snapshot");
    assert!(accepted * 4 > commits && near_only * 4 > commits, "{commits} commits, {accepted} accepted, {near_only} near");
}

// @tg: verifies:: [[openspec:store#Commits read what their delta reaches#Same outcome as on the whole store]] {level: differential}
#[test]
fn fast_checker_outcomes_equal_those_on_the_whole_store() {
    // the step deltas of the typing vectors over the scenario fixture
    let mut steps: Vec<Delta> = Vec::new();
    for path in vectors::vector_paths(&vectors::corpus_v2_dir().join("typing")) {
        let cs = vectors::read_vector(&path).unwrap().request.commits;
        if cs.first().map(|(d, _)| d.len()) == Some(fixture().len()) {
            steps.extend(cs[1..].iter().map(|(d, _)| d.clone()).filter(|d| !d.is_empty()));
        }
    }
    assert!(steps.len() > 100, "typing vector library not found");
    let (mut accepted, mut commits, mut near_only) = (0, 0, 0);
    for seed in 0..150 {
        let ch = choices(1_000 + seed, 600);
        let mut c = Choices { ch: &ch, i: 0 };
        let mut near = Side::new(blake3, Box::new(FastChecker::new()), false);
        let mut whole = Side::new(blake3, Box::new(FastChecker::new()), true);
        assert!(same(&near, &whole, &fixture(), 10));
        let mut next = 5_000_000;
        for k in 0..12 {
            let mut fresh = || {
                next += 1;
                next
            };
            let ctx = c.pick(&[TEAM42, TEAM7]).unwrap();
            let d: Delta = match c.next(8) {
                0 => vec![atom(fresh(), ctx, c.pick(&[PERSON, OWNS, ROBOT, EMPLOYEE]).unwrap())],
                1 | 2 => {
                    let (s, o) = (c.pick(&[OWNS7, ALICE]).unwrap(), c.pick(&[ALICE, BOB, R2D2]).unwrap());
                    vec![link(fresh(), ctx, c.pick(&[OWNER, CO_OWNER]).unwrap(), s, r(o))]
                }
                3 => vec![link(fresh(), HR, c.pick(&[TEAM_PERSON, 11]).unwrap(), ctx, r(c.pick(&[R2D2, ALICE, BOB]).unwrap()))],
                4 => vec![if c.chance(50) { conf42() } else { conf7() }],
                5 => {
                    let ids: Vec<Id> = near.graph().iter().filter(|e| e.live() && !e.id.is_reserved()).map(|e| e.id).collect();
                    vec![Op::Retract(c.pick(&ids).unwrap())]
                }
                _ => c.pick(&steps).unwrap(),
            };
            let before = near.whole.get();
            commits += 1;
            accepted += same(&near, &whole, &d, 100 * (k + 1)) as u32;
            near_only += (near.whole.get() == before) as u32;
            if c.chance(12) {
                // a commit no typing rule judged: the next one checks everything
                (near, whole) = (near.under(Box::new(NoopChecker)), whole.under(Box::new(NoopChecker)));
                same(&near, &whole, &c.pick(&steps).unwrap(), 100 * (k + 1) + 50);
                (near, whole) = (near.under(Box::new(FastChecker::new())), whole.under(Box::new(FastChecker::new())));
            }
        }
    }
    println!("{commits} commits, {accepted} accepted, {near_only} without the snapshot");
    assert!(accepted * 4 > commits && near_only * 4 > commits, "{commits} commits, {accepted} accepted, {near_only} near");
}

// @tg: verifies:: [[openspec:store#Commits read what their delta reaches#Same outcome as on the whole store]] {level: integration}
#[test]
fn a_closed_context_is_judged_with_what_lies_outside_it() {
    let near = Side::new(blake3, Box::new(FastChecker::new()), false);
    let whole = Side::new(blake3, Box::new(FastChecker::new()), true);
    let steps: [Delta; 3] = [
        fixture(),
        // Team wants two Persons or more; bob is a Member of team42 by a Membership Link alone,
        // and so is a third Person homed in HR
        vec![
            link(80_001, TEAM, p::CARD.0, TEAM_PERSON, str("2..*")),
            atom(80_002, HR, PERSON),
            link(80_003, HR, 11, TEAM42, r(80_002)),
            link(80_004, HR, 11, TEAM42, r(BOB)),
            // the owner's type is a Parameter, bound by a Link homed in HR
            atom(AGENT, TEAM, p::PARAMETER.0),
            link(80_005, TEAM, p::RANGE.0, OWNER, r(AGENT)),
        ],
        vec![conf42(), link(80_006, HR, AGENT, 72000, r(PERSON))],
    ];
    for (k, d) in steps.iter().enumerate() {
        assert!(same(&near, &whole, d, 10 * (k as i64 + 1)), "step {k}");
    }
    let before = near.whole.get();
    assert!(same(&near, &whole, &[atom(80_007, TEAM42, PERSON)], 100));
    // below two Persons only if the two Members from outside are missed
    assert!(!same(&near, &whole, &[atom(80_008, TEAM42, ROBOT)], 110), "Team allows no Robot");
    assert_eq!(near.whole.get(), before, "the snapshot was read");
}

// @tg: verifies:: [[openspec:store#Commits read what their delta reaches#Commit cost does not follow the store]] {level: integration}
#[test]
fn a_data_commit_reads_as_much_on_a_larger_store() {
    // in the closed Context team42, with ever more people in the open HR
    let near = Side::new(blake3, Box::new(FastChecker::new()), false);
    near.commit(&fixture(), 10).unwrap();
    near.commit(&[conf42()], 20).unwrap();
    let mut reads = Vec::new();
    for (k, n) in [100u128, 20_000].into_iter().enumerate() {
        let base = 6_000_000 + k as u128 * 1_000_000;
        near.commit(&(0..n).map(|i| atom(base + i, HR, PERSON)).collect::<Vec<_>>(), 100 * (k as i64 + 1)).unwrap();
        let before = near.whole.get();
        near.commit(&[atom(base + 900_000, TEAM42, PERSON)], 100 * (k as i64 + 1) + 50).unwrap();
        assert_eq!(near.whole.get(), before, "the snapshot was read");
        reads.push(near.read.get());
    }
    println!("versions read: {reads:?}");
    assert!(reads[1] <= reads[0] + 5, "versions read: {reads:?}");
}
