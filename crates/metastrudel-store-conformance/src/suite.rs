//! One function per store requirement and scenario, generic over the store.

use crate::vectors::{self, Target};
use metastrudel_core::identity::{self, HashFn};
use metastrudel_core::kernel;
use metastrudel_core::prelude as p;
use metastrudel_core::*;
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::sync::Arc;

/// A clock the test sets before each commit.
pub struct ScriptedClock(pub AtomicI64);

impl ScriptedClock {
    pub fn new(t: Timestamp) -> Arc<ScriptedClock> {
        Arc::new(ScriptedClock(AtomicI64::new(t)))
    }
    pub fn set(&self, t: Timestamp) {
        self.0.store(t, Ordering::SeqCst)
    }
}

impl Clock for ScriptedClock {
    fn now(&self) -> Timestamp {
        self.0.load(Ordering::SeqCst)
    }
}

/// A store under test with its scripted clock, and the named Checkers a
/// vector may ask for besides `none` (the store suite registers none: it
/// cannot depend on the FastChecker).
pub struct Harness<S> {
    pub store: S,
    pub clock: Arc<ScriptedClock>,
    pub checkers: Vec<Box<dyn Checker>>,
}

impl<S: Store> Harness<S> {
    pub fn new(make: &dyn Fn(Arc<dyn Clock>) -> S) -> Self {
        let clock = ScriptedClock::new(0);
        Harness {
            store: make(clock.clone()),
            clock,
            checkers: Vec::new(),
        }
    }

    /// Register a Checker that vectors can name.
    pub fn with_checker(mut self, c: Box<dyn Checker>) -> Self {
        self.checkers.push(c);
        self
    }

    /// Commit with the Checker named `name`: `none` is the no-op Checker.
    pub fn commit_named(
        &self,
        d: &[Op],
        at: Timestamp,
        name: &str,
    ) -> Result<CommitResult, Vec<Violation>> {
        if name == NONE_CHECKER {
            return self.commit_with(d, at, &NoopChecker);
        }
        let c = self
            .checkers
            .iter()
            .find(|c| c.name() == name)
            .unwrap_or_else(|| panic!("checker {name} is not registered with this harness"));
        self.commit_with(d, at, c.as_ref())
    }

    pub fn commit_with(
        &self,
        d: &[Op],
        at: Timestamp,
        checker: &dyn Checker,
    ) -> Result<CommitResult, Vec<Violation>> {
        self.clock.set(at);
        let mut tx = self.store.write().expect("writer free");
        for o in d {
            match o {
                Op::Assert(n) => tx.put(n.clone()),
                Op::Retract(i) => tx.retract(*i),
            }
        }
        kernel::commit(tx, checker).map_err(|e| match e {
            CommitError::Violations(v) => v,
            e => panic!("commit failed: {e}"),
        })
    }

    pub fn commit(&self, d: &[Op], at: Timestamp) -> Result<CommitResult, Vec<Violation>> {
        self.commit_with(d, at, &NoopChecker)
    }

    pub fn get(&self, at: AsOf, id: Id) -> Option<Element> {
        self.store.view(at).unwrap().get(id).unwrap()
    }

    pub fn scan(&self, at: AsOf, p: &ScanPattern) -> Vec<Element> {
        let mut v = self.store.view(at).unwrap().scan_all(p).unwrap();
        v.sort_by_key(|e| (e.id, e.tx.start));
        v
    }
}

impl<S: Store> Target for Harness<S> {
    fn commit(
        &mut self,
        d: &Delta,
        clock: Timestamp,
        checker: &str,
    ) -> Result<CommitResult, Vec<Violation>> {
        Harness::commit_named(self, d, clock, checker)
    }
    fn last(&self) -> Timestamp {
        self.store.last_commit()
    }
    fn scan(&self, at: AsOf, p: &ScanPattern) -> Option<Vec<Element>> {
        self.store.view(at).ok().map(|v| v.scan_all(p).unwrap())
    }
    fn lookup(&self, at: AsOf, id: Id) -> Option<Option<Element>> {
        self.store.view(at).ok().map(|v| v.get(id).unwrap())
    }
    fn history(&self, lo: Timestamp, hi: Timestamp, p: &HistoryPattern, opts: HistoryOptions)
        -> Option<Result<crate::vectors::HistoryPage, StoreError>> {
        Some(vectors::drain_history(self.store.history(lo, hi, p, opts)))
    }
    fn horizon(&self) -> Timestamp {
        self.store.horizon()
    }
    fn compact(&mut self, h: Timestamp) -> Option<Result<Compaction, StoreError>> {
        Some(self.store.compact(h))
    }
    /// A policy run through the store's own compaction, its commit times read
    /// from the history scan of everything at or after the horizon.
    fn retain(&mut self, p: &vectors::RetainSpec) -> Option<Result<Option<Compaction>, StoreError>> {
        let times = match store_commit_times(&self.store) {
            Ok(t) => t,
            Err(e) => return Some(Err(e)),
        };
        vectors::retain_by_compaction(self, p, &times)
    }
}

/// The distinct event times at or after the horizon, newest first: the commit
/// times a store still knows (`commitTimes` in Lean).
pub fn store_commit_times<S: Store>(s: &S) -> Result<Vec<Timestamp>, StoreError> {
    let all = HistoryPattern::of_scan(&ScanPattern::default()).expect("the empty pattern");
    let (evs, _) = vectors::drain_history(s.history(s.horizon(), s.last_commit().saturating_add(1), &all, HistoryOptions { limit: u32::MAX, after: None }))?;
    let mut ts: Vec<Timestamp> = evs.iter().map(|e| e.at).collect();
    ts.sort_unstable_by(|a, b| b.cmp(a));
    ts.dedup();
    Ok(ts)
}

/* ---------- vocabulary ---------- */

pub const PERSON: Id = Id(70000);
pub const ALICE: Id = Id(70001);
pub const BOB: Id = Id(70002);
pub const NAME: Id = Id(70003);
pub const ALICE_NAME: Id = Id(70010);
pub const OWNER: Id = Id(70023);

pub fn atom(id: Id, home: Id, ty: Id) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: None,
        valid: None,
    })
}
pub fn link(id: Id, ty: Id, s: Id, o: Term, valid: Option<Interval>) -> Op {
    Op::Assert(NewElement {
        id,
        home: p::ROOT,
        ty,
        link: Some((s, o)),
        valid,
    })
}
/// Person : Type, name : Attribute, alice : Person with a name Link.
pub fn base() -> Delta {
    vec![
        atom(PERSON, p::ROOT, p::TYPE),
        atom(NAME, p::ROOT, p::ATTRIBUTE),
        atom(ALICE, p::ROOT, PERSON),
        link(
            ALICE_NAME,
            NAME,
            ALICE,
            Term::Val(Value::str("Alice")),
            None,
        ),
    ]
}

fn ids(v: &[Element]) -> Vec<Id> {
    v.iter().map(|e| e.id).collect()
}

pub type Make<'a, S> = &'a dyn Fn(Arc<dyn Clock>) -> S;
/// One conformance test over a store constructor.
pub type Test<S> = for<'a> fn(Make<'a, S>);

/* ---------- requirements ---------- */

// @tg: verifies:: [[openspec:store#Transaction time#Clock steps back]] {level: integration}
pub fn transaction_time_clock_steps_back<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    assert_eq!(h.commit(&base(), 100).unwrap().tx, 100);
    assert_eq!(h.commit(&[atom(BOB, p::ROOT, PERSON)], 50).unwrap().tx, 101);
}

// @tg: verifies:: [[openspec:store#Asserted elements carry no transaction interval#Default valid interval]] {level: integration}
pub fn default_valid_interval<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    assert_eq!(
        h.get(AsOf::Tx(100), ALICE).unwrap().valid,
        Interval::from(100)
    );
}

// @tg: verifies:: [[openspec:store#Read views as of a time#As-of transaction time]] {level: integration}
pub fn as_of_transaction_time<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    h.commit(&[atom(BOB, p::ROOT, PERSON)], 200).unwrap();
    h.commit(&[Op::Retract(ALICE)], 300).unwrap();
    h.commit(&[atom(Id(71500), p::ROOT, PERSON)], 400).unwrap();
    assert!(h.get(AsOf::Tx(250), ALICE).is_some());
    assert!(h.get(AsOf::Tx(400), ALICE).is_none());
}

// @tg: verifies:: [[openspec:store#Read views as of a time#Bitemporal view]] {level: integration}
pub fn bitemporal_view<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    h.commit(
        &[link(
            Id(71501),
            NAME,
            ALICE,
            Term::Val(Value::str("A")),
            Some(Interval::from(1_000)),
        )],
        200,
    )
    .unwrap();
    assert!(h
        .get(
            AsOf::Bitemporal {
                valid: 500,
                tx: 200
            },
            Id(71501)
        )
        .is_none());
    assert!(h
        .get(
            AsOf::Bitemporal {
                valid: 1_500,
                tx: 200
            },
            Id(71501)
        )
        .is_some());
}

// @tg: verifies:: [[openspec:store#Read views as of a time#Transaction-time view shows every valid time]] {level: integration}
pub fn tx_view_shows_every_valid_time<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    h.commit(
        &[link(
            Id(71501),
            NAME,
            ALICE,
            Term::Val(Value::str("A")),
            Some(Interval::from(10_000)),
        )],
        200,
    )
    .unwrap();
    h.clock.set(300);
    assert!(h.get(AsOf::Tx(200), Id(71501)).is_some());
    assert!(h.get(AsOf::Now, Id(71501)).is_none());
}

// @tg: verifies:: [[openspec:store#View as of now#Now follows the clock between commits]] {level: integration}
pub fn now_follows_the_clock<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let monday = 1_000_000;
    let tuesday = monday + 86_400_000_000;
    h.commit(&base(), monday - 1).unwrap();
    h.commit(
        &[link(
            Id(71502),
            NAME,
            ALICE,
            Term::Val(Value::str("A")),
            Some(Interval::from(tuesday)),
        )],
        monday,
    )
    .unwrap();
    h.clock.set(monday + 4 * 86_400_000_000);
    assert!(h.get(AsOf::Now, Id(71502)).is_some());
    assert_eq!(
        h.store.view(AsOf::Now).unwrap().as_of(),
        AsOf::Bitemporal {
            valid: monday + 4 * 86_400_000_000,
            tx: monday
        }
    );
}

// @tg: verifies:: [[openspec:store#Views are bounded by the last commit#Future view is refused]] {level: integration}
pub fn future_view_is_refused<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    assert!(matches!(
        h.store.view(AsOf::Tx(101)),
        Err(StoreError::FutureView { .. })
    ));
    assert!(matches!(
        h.store.view(AsOf::Bitemporal { valid: 0, tx: 101 }),
        Err(StoreError::FutureView { .. })
    ));
}

// @tg: verifies:: [[openspec:store#Point lookup#Unknown id]] {level: integration}
pub fn point_lookup_unknown<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    assert!(h.get(AsOf::Tx(100), Id(99_999)).is_none());
}

// @tg: verifies:: [[openspec:store#Point lookup#Re-asserted id]] {level: integration}
pub fn point_lookup_reasserted<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    h.commit(&[Op::Retract(ALICE)], 200).unwrap();
    h.commit(&[atom(ALICE, p::ROOT, PERSON)], 300).unwrap();
    assert_eq!(
        h.get(AsOf::Tx(150), ALICE).unwrap().tx,
        Interval::new(100, Some(200))
    );
    assert_eq!(h.get(AsOf::Tx(300), ALICE).unwrap().tx, Interval::from(300));
}

// @tg: verifies:: [[openspec:store#Pattern scans#Outgoing links]] {level: integration}
pub fn scan_outgoing_links<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let owns7 = Id(70025);
    let mut d = base();
    d.extend([
        atom(Id(70024), p::ROOT, p::TYPE),
        atom(OWNER, p::ROOT, p::ROLE),
        atom(owns7, p::ROOT, Id(70024)),
        link(Id(71400), OWNER, owns7, Term::Ref(ALICE), None),
    ]);
    h.commit(&d, 100).unwrap();
    assert_eq!(
        ids(&h.scan(
            AsOf::Tx(100),
            &ScanPattern {
                subject: Some(owns7),
                ..Default::default()
            }
        )),
        vec![Id(71400)]
    );
}

// @tg: verifies:: [[openspec:store#Pattern scans#Value lookup]] {level: integration}
pub fn scan_value_lookup<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    h.commit(
        &[
            atom(BOB, p::ROOT, PERSON),
            link(Id(71600), NAME, BOB, Term::Val(Value::str("Alice")), None),
            link(Id(71602), NAME, BOB, Term::Val(Value::Int(1)), None),
        ],
        200,
    )
    .unwrap();
    let pat = ScanPattern {
        ty: Some(TyFilter::Exact(NAME)),
        object: Some(Term::Val(Value::str("Alice"))),
        ..Default::default()
    };
    assert_eq!(
        ids(&h.scan(AsOf::Tx(200), &pat)),
        vec![ALICE_NAME, Id(71600)]
    );
}

// @tg: verifies:: [[openspec:store#Pattern scans#Member-scoped scan]] {level: integration}
pub fn scan_member_scoped<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let team42 = Id(70004);
    h.commit(
        &[
            atom(PERSON, p::ROOT, p::TYPE),
            atom(team42, p::ROOT, p::CONTEXT),
            atom(ALICE, team42, PERSON),
            atom(BOB, p::ROOT, PERSON),
        ],
        100,
    )
    .unwrap();
    h.commit(
        &[link(Id(71603), p::MEMBERSHIP, team42, Term::Ref(BOB), None)],
        200,
    )
    .unwrap();
    let pat = ScanPattern {
        shape: Some(Shape::Atom),
        member_of: Some(team42),
        ..Default::default()
    };
    assert_eq!(ids(&h.scan(AsOf::Tx(200), &pat)), vec![ALICE, BOB]);
}

/// A Membership subtype and a Link of it made in one commit, the Link's id
/// below the `sub_of` Link's: the member index must hold the Link all the same.
// @tg: verifies:: [[openspec:store#Pattern scans#Membership subtype made in the same commit]] {level: integration}
pub fn scan_member_of_a_type_made_in_the_same_commit<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let (team42, staff) = (Id(70004), Id(70030));
    h.commit(
        &[
            atom(PERSON, p::ROOT, p::TYPE),
            atom(team42, p::ROOT, p::CONTEXT),
            atom(BOB, p::ROOT, PERSON),
        ],
        100,
    )
    .unwrap();
    h.commit(
        &[
            atom(staff, p::ROOT, p::LINK_TYPE),
            link(Id(71610), staff, team42, Term::Ref(BOB), None),
            link(Id(71620), p::SUB_OF, staff, Term::Ref(p::MEMBERSHIP), None),
        ],
        200,
    )
    .unwrap();
    // through the member index, and as a filter on the type index
    for ty in [None, Some(TyFilter::Exact(PERSON))] {
        let pat = ScanPattern {
            ty,
            shape: Some(Shape::Atom),
            member_of: Some(team42),
            ..Default::default()
        };
        assert_eq!(ids(&h.scan(AsOf::Tx(200), &pat)), vec![BOB], "{pat:?}");
    }
}

/// A member-of filter on candidates another index gives reads the
/// candidates' own membership, not every member of the Context.
// @tg: verifies:: [[openspec:store#Member filters read the candidate's membership#Member filter on another index]] {level: integration}
pub fn member_filter_reads_only_its_candidates<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let (team42, rare) = (Id(70004), Id(70030));
    let mut d = vec![
        atom(PERSON, p::ROOT, p::TYPE),
        atom(rare, p::ROOT, p::TYPE),
        atom(team42, p::ROOT, p::CONTEXT),
    ];
    for i in 0..2_000u128 {
        let x = Id(1_000_000 + i);
        d.push(atom(x, p::ROOT, if i % 200 == 0 { rare } else { PERSON }));
        // half of the rare Elements are no members
        if i % 400 != 0 {
            d.push(link(Id(2_000_000 + i), p::MEMBERSHIP, team42, Term::Ref(x), None));
        }
    }
    h.commit(&d, 100).unwrap();
    let pat = ScanPattern {
        ty: Some(TyFilter::Exact(rare)),
        member_of: Some(team42),
        ..Default::default()
    };
    let (n, read) = touched(&h, || h.scan(AsOf::Tx(100), &pat).len());
    assert_eq!(n, 5);
    assert!(read <= 84, "read {read} versions");
}

// @tg: verifies:: [[openspec:store#Pattern scans#Subtype closure]] {level: integration}
pub fn scan_subtype_closure<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let employee = Id(70027);
    h.commit(
        &[
            atom(PERSON, p::ROOT, p::TYPE),
            atom(employee, p::ROOT, p::TYPE),
            link(Id(71604), p::SUB_OF, employee, Term::Ref(PERSON), None),
            atom(ALICE, p::ROOT, PERSON),
            atom(BOB, p::ROOT, employee),
        ],
        100,
    )
    .unwrap();
    let pat = ScanPattern {
        ty: Some(TyFilter::WithSubtypes(PERSON)),
        ..Default::default()
    };
    assert_eq!(ids(&h.scan(AsOf::Tx(100), &pat)), vec![ALICE, BOB]);
}

fn touched<S: Store>(h: &Harness<S>, f: impl FnOnce() -> usize) -> (usize, u64) {
    let before = h.store.counters().versions_touched;
    let n = f();
    (n, h.store.counters().versions_touched - before)
}

// @tg: verifies:: [[openspec:store#Logical indexes#Reverse adjacency]] {level: integration}
pub fn index_reverse_adjacency<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    let knows = Id(70019);
    h.commit(&[atom(knows, p::ROOT, p::LINK_TYPE)], 150)
        .unwrap();
    // 100,000 elements, 10 of them Links whose object is alice.
    let mut t = 200;
    let mut next = 1_000_000u128;
    for chunk in 0..10 {
        let mut d = Vec::new();
        for i in 0..10_000 {
            let id = Id(next);
            next += 1;
            if chunk == 0 && i < 10 {
                d.push(link(id, knows, ALICE, Term::Ref(ALICE), None));
            } else {
                d.push(atom(id, p::ROOT, PERSON));
            }
        }
        h.commit(&d, t).unwrap();
        t += 100;
    }
    let at = AsOf::Tx(h.store.last_commit());
    let (n, read) = touched(&h, || {
        h.store
            .view(at)
            .unwrap()
            .scan_all(&ScanPattern {
                object: Some(Term::Ref(ALICE)),
                ..Default::default()
            })
            .unwrap()
            .len()
    });
    assert_eq!(n, 10);
    assert!(read <= 84, "read {read} versions");
}

// @tg: verifies:: [[openspec:store#Logical indexes#History counts toward the bound]] {level: integration}
pub fn index_history_counts<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    let mut t = 200;
    for _ in 0..1_000 {
        h.commit(&[Op::Retract(ALICE_NAME)], t).unwrap();
        h.commit(
            &[link(
                ALICE_NAME,
                NAME,
                ALICE,
                Term::Val(Value::str("Alice")),
                None,
            )],
            t + 1,
        )
        .unwrap();
        t += 10;
    }
    h.clock.set(t);
    let pat = ScanPattern {
        subject: Some(ALICE),
        ty: Some(TyFilter::Exact(NAME)),
        ..Default::default()
    };
    let (n, read) = touched(&h, || h.store.view(AsOf::Now).unwrap().scan_all(&pat).unwrap().len());
    assert_eq!(n, 1);
    assert!(read <= 2_066, "read {read} versions");
}

// @tg: verifies:: [[openspec:store#Atomic commit#Failed commit leaves no trace]] {level: integration}
pub fn failed_commit_leaves_no_trace<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    let r = h.commit(
        &[
            atom(BOB, p::ROOT, PERSON),
            atom(Id(71700), p::ROOT, PERSON),
            link(
                Id(71701),
                NAME,
                BOB,
                Term::Val(Value::str("B")),
                Some(Interval::from(50)),
            ),
        ],
        200,
    );
    assert!(r.unwrap_err().iter().any(|v| v.rule == "containment"));
    for id in [BOB, Id(71700), Id(71701)] {
        assert!(h.get(AsOf::Tx(100), id).is_none());
    }
    assert_eq!(h.store.last_commit(), 100);
}

// @tg: verifies:: [[openspec:store#Atomic commit#Reader during a commit]] {level: integration}
pub fn reader_during_commit<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    let done = AtomicBool::new(false);
    std::thread::scope(|s| {
        s.spawn(|| {
            while !done.load(Ordering::SeqCst) {
                let v = h.store.view(AsOf::Tx(h.store.last_commit())).unwrap();
                let (a, b) = (v.get(BOB).unwrap().is_some(), v.get(Id(71800)).unwrap().is_some());
                assert_eq!(a, b, "a view saw half a commit");
            }
        });
        for i in 0..20 {
            h.commit(
                &[atom(BOB, p::ROOT, PERSON), atom(Id(71800), p::ROOT, PERSON)],
                200 + 20 * i,
            )
            .unwrap();
            h.commit(&[Op::Retract(BOB), Op::Retract(Id(71800))], 210 + 20 * i)
                .unwrap();
        }
        done.store(true, Ordering::SeqCst);
    });
}

// @tg: verifies:: [[openspec:store#Durability is declared#Durability is declared]] {level: unit}
pub fn durability_is_declared<S: Store>(make: Make<S>) {
    let (a, b) = (Harness::new(make), Harness::new(make));
    assert_eq!(a.store.durable(), b.store.durable());
}

// @tg: verifies:: [[openspec:store#Isolation#Second writer is refused]] {level: integration}
pub fn second_writer_is_refused<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let _w = h.store.write().unwrap();
    assert!(matches!(h.store.write(), Err(StoreError::WriteBusy)));
}

// @tg: verifies:: [[openspec:store#Isolation#Pending writes are not read]] {level: integration}
pub fn pending_writes_are_not_read<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base()[..2], 100).unwrap();
    let mut w = h.store.write().unwrap();
    w.put(NewElement {
        id: ALICE,
        home: p::ROOT,
        ty: PERSON,
        link: None,
        valid: None,
    });
    assert!(w.get(ALICE).unwrap().is_none());
}

// @tg: verifies:: [[openspec:store#Abandoned write transaction#Dropped writer releases the store]] {level: integration}
pub fn dropped_writer_releases<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base()[..2], 100).unwrap();
    {
        let mut w = h.store.write().unwrap();
        w.put(NewElement {
            id: ALICE,
            home: p::ROOT,
            ty: PERSON,
            link: None,
            valid: None,
        });
    }
    assert!(h.store.write().is_ok());
    assert!(h.get(AsOf::Tx(100), ALICE).is_none());
}

// @tg: verifies:: [[openspec:store#Commit result#Cascade is reported]] {level: integration}
pub fn cascade_is_reported<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    let r = h.commit(&[Op::Retract(ALICE)], 200).unwrap();
    assert_eq!(r.retracted, vec![ALICE, ALICE_NAME]);
}

fn rules(vs: &[Violation]) -> Vec<(String, Vec<Id>)> {
    vs.iter()
        .map(|v| (v.rule.name().to_string(), v.elements.clone()))
        .collect()
}

// @tg: verifies:: [[openspec:store#Invariant violations are reported precisely#Type-in-use violation]] {level: integration}
pub fn violation_type_in_use<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    let vs = h.commit(&[Op::Retract(PERSON)], 200).unwrap_err();
    assert_eq!(
        rules(&vs),
        vec![("type-in-use".to_string(), vec![PERSON, ALICE])]
    );
    assert_eq!(vs[0].source, Source::Kernel);
}

// @tg: verifies:: [[openspec:store#Invariant violations are reported precisely#One violation per retracted type]] {level: integration}
pub fn violation_one_per_type<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let mut d = base();
    d.push(atom(BOB, p::ROOT, PERSON));
    h.commit(&d, 100).unwrap();
    let vs = h.commit(&[Op::Retract(PERSON)], 200).unwrap_err();
    assert_eq!(
        rules(&vs),
        vec![("type-in-use".to_string(), vec![PERSON, ALICE, BOB])]
    );
}

// @tg: verifies:: [[openspec:store#Invariant violations are reported precisely#Two violations]] {level: integration}
pub fn violation_two<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    let vs = h
        .commit(&[Op::Retract(PERSON), Op::Retract(Id(99_999))], 200)
        .unwrap_err();
    let mut r: Vec<String> = vs.iter().map(|v| v.rule.name().to_string()).collect();
    r.sort();
    assert_eq!(r, vec!["type-in-use", "unknown-id"]);
}

/// Rejects any Link of type `owner` (reported as an `allowed-type`
/// violation); records whether it ran.
pub struct OwnerVeto(pub AtomicBool);

impl Checker for OwnerVeto {
    fn name(&self) -> &str {
        "owner-veto"
    }
    fn check_delta(&self, _view: &PostDeltaView<'_>, delta: &Delta) -> Vec<Violation> {
        self.0.store(true, Ordering::SeqCst);
        delta
            .iter()
            .filter_map(|o| match o {
                Op::Assert(n) if n.ty == OWNER => Some(Violation {
                    source: Source::Checker(self.name().into()),
                    rule: Rule::Typing(TypingRuleId::AllowedType),
                    elements: vec![n.id],
                    context: None,
                }),
                _ => None,
            })
            .collect()
    }
}

// @tg: verifies:: [[openspec:store#Commit order is fixed by the kernel#Checker veto]] {level: integration}
pub fn checker_veto<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let mut d = base();
    d.extend([
        atom(Id(70024), p::ROOT, p::TYPE),
        atom(OWNER, p::ROOT, p::ROLE),
        atom(Id(70025), p::ROOT, Id(70024)),
    ]);
    h.commit(&d, 100).unwrap();
    let veto = OwnerVeto(AtomicBool::new(false));
    let vs = h
        .commit_with(
            &[link(Id(71900), OWNER, Id(70025), Term::Ref(ALICE), None)],
            200,
            &veto,
        )
        .unwrap_err();
    assert!(
        !vs.is_empty()
            && vs
                .iter()
                .all(|v| v.source == Source::Checker("owner-veto".into()))
    );
    assert!(h.get(AsOf::Tx(100), Id(71900)).is_none());
    assert_eq!(h.store.last_commit(), 100);
}

// @tg: verifies:: [[openspec:store#Commit order is fixed by the kernel#Checker is not run on a kernel violation]] {level: integration}
pub fn checker_not_run_on_kernel_violation<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    let veto = OwnerVeto(AtomicBool::new(false));
    assert!(h.commit_with(&[Op::Retract(PERSON)], 200, &veto).is_err());
    assert!(!veto.0.load(Ordering::SeqCst));
}

/// Records the delta the checker receives.
struct Recorder(std::sync::Mutex<Delta>);
impl Checker for Recorder {
    fn name(&self) -> &str {
        "recorder"
    }
    fn check_delta(&self, _: &PostDeltaView<'_>, delta: &Delta) -> Vec<Violation> {
        *self.0.lock().unwrap() = delta.clone();
        Vec::new()
    }
}

// @tg: verifies:: [[openspec:kernel#Cascading retract#Cascade is visible to checks]] {level: integration}
pub fn cascade_visible_to_checker<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let mut d = base();
    d.extend([
        atom(Id(70024), p::ROOT, p::TYPE),
        atom(OWNER, p::ROOT, p::ROLE),
        atom(Id(70025), p::ROOT, Id(70024)),
    ]);
    d.push(link(Id(71400), OWNER, Id(70025), Term::Ref(ALICE), None));
    h.commit(&d, 100).unwrap();
    let rec = Recorder(std::sync::Mutex::new(Vec::new()));
    h.commit_with(&[Op::Retract(ALICE)], 200, &rec).unwrap();
    assert!(rec.0.lock().unwrap().contains(&Op::Retract(Id(71400))));
}

// @tg: verifies:: [[openspec:store#Retraction never deletes#Retracted element in history]] {level: integration}
pub fn retraction_never_deletes<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&base(), 100).unwrap();
    h.commit(&[Op::Retract(ALICE)], 200).unwrap();
    assert!(h.get(AsOf::Tx(150), ALICE).is_some());
    let before = h.store.counters().versions;
    h.commit(&[atom(ALICE, p::ROOT, PERSON)], 300).unwrap();
    assert_eq!(h.store.counters().versions, before + 1);
}

// @tg: verifies:: [[openspec:kernel#Prelude#Fresh store has the prelude]] {level: unit}
pub fn fresh_store_has_the_prelude<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    for e in p::prelude() {
        assert_eq!(h.get(AsOf::Tx(0), e.id), Some(e));
    }
    assert_eq!(h.get(AsOf::Tx(0), p::ROOT).unwrap().home, p::ROOT);
}

// @tg: verifies:: [[openspec:kernel#Prelude#Fresh store has the shipped vocabularies]] {level: unit}
// @tg: verifies:: [[openspec:query-codec#Shipped q: vocabulary#Fresh store has the q: vocabulary]] {level: unit}
pub fn fresh_store_has_the_shipped_vocabularies<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    for e in vocab::vocab() {
        assert_eq!(h.get(AsOf::Tx(0), e.id), Some(e));
    }
    let program = h.get(AsOf::Tx(0), vocab::Q_PROGRAM).unwrap();
    assert_eq!((program.ty, program.home), (p::TYPE, p::ROOT));
    // the `chk:` vocabulary (add-certified-checking): `chk:Ledger` is an Atom of declared type Context
    for e in vocab::chk_vocab() {
        assert_eq!(h.get(AsOf::Tx(0), e.id), Some(e));
    }
    let ledger = h.get(AsOf::Tx(0), vocab::CHK_LEDGER).unwrap();
    assert_eq!((ledger.id.0, ledger.ty, ledger.home), (40960, p::CONTEXT, p::ROOT));
    assert!(ledger.is_atom());
}

/// How a vector went on a store.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Replay {
    Same,
    Differs,
    /// A checker-named vector, left to its checker.
    Skipped,
}

/// Replay one vector on a fresh store, unless a commit names a checker other
/// than `none` (`openspec:store#Lean reference and test vectors`).
// @tg: implements:: [[openspec:store#Lean reference and test vectors]]
pub fn replay_vector<S: Store>(make: Make<S>, v: &vectors::VectorFile) -> Replay {
    if !vectors::replayable(v) {
        return Replay::Skipped;
    }
    let mut h = Harness::new(make);
    let got = vectors::normalise(vectors::run_request(&mut h, &v.request));
    if got == vectors::normalise(v.expected.clone()) {
        Replay::Same
    } else {
        Replay::Differs
    }
}

/// Replay every vector of the three corpora with its transaction times: every
/// format 1 vector, and the format 2 and 3 vectors whose checkers are all `none`.
// @tg: verifies:: [[openspec:store#Lean reference and test vectors#Vector replay]] {level: differential}
// @tg: verifies:: [[openspec:store#Lean reference and test vectors]] {level: differential}
// @tg: verifies:: [[openspec:store#Lean reference and test vectors#Format 1 vectors still replay]] {level: differential}
pub fn vector_replay<S: Store>(make: Make<S>) {
    let v1 = vectors::vector_paths(&vectors::corpus_dir());
    assert!(v1.len() > 100, "vector corpus not found");
    let mut failures = Vec::new();
    for p in v1
        .iter()
        .chain(&vectors::vector_paths(&vectors::corpus_v2_dir()))
        .chain(&vectors::vector_paths(&vectors::corpus_v3_dir()))
    {
        let v = vectors::read_vector(p).unwrap_or_else(|e| panic!("{e}"));
        if v.request.hash != "blake3" {
            continue;
        }
        if p.starts_with(vectors::corpus_dir()) {
            assert!(
                v.request.format == 1 && vectors::replayable(&v),
                "{}: the format 1 corpus replays with the checker none",
                p.display()
            );
        }
        if replay_vector(make, &v) == Replay::Differs {
            failures.push(v.name.clone());
        }
    }
    assert!(
        failures.is_empty(),
        "{} vectors differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// The format 2 vectors that name the FastChecker are read but not replayed;
/// a format 1 vector rewritten to name `fast` is not replayed either.
// @tg: verifies:: [[openspec:store#Lean reference and test vectors#Checker-named vectors are left to their checker]] {level: differential}
pub fn checker_named_vectors_are_left<S: Store>(make: Make<S>) {
    let v2 = vectors::vector_paths(&vectors::corpus_v2_dir());
    for p in &v2 {
        let v = vectors::read_vector(p).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(v.request.format, 2, "{}", p.display());
        if !vectors::replayable(&v) {
            assert_eq!(replay_vector(make, &v), Replay::Skipped, "{}", v.name);
        }
    }
    let mut v =
        vectors::read_vector(&vectors::corpus_dir().join("kernel/home/first-user-context.json"))
            .unwrap();
    assert_eq!(replay_vector(make, &v), Replay::Same);
    v.request.format = 2;
    v.request.checker = "fast".into();
    v.expected = serde_json::json!(null);
    assert_eq!(replay_vector(make, &v), Replay::Skipped);
    v.request.checker = "none".into();
    v.request.queries = vec![vectors::CommitQ {
        checker: Some("fast".into()),
        ..Default::default()
    }];
    assert_eq!(replay_vector(make, &v), Replay::Skipped);
}

/* ---------- the checker's view of commits (ADR 0080) ---------- */

/// What a [`Recording`] checker saw in one `check_delta`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Seen {
    pub store: StoreId,
    pub last_commit: Option<Timestamp>,
    pub last_checker: Option<String>,
    pub tx: Timestamp,
}

/// A checker that records its views and notices, and rejects any delta that
/// asserts `reject`.
pub struct Recording {
    pub name: String,
    pub reject: Option<Id>,
    pub seen: std::sync::Mutex<Vec<Seen>>,
    pub notices: std::sync::Mutex<Vec<CommitNotice>>,
}

impl Recording {
    pub fn new(name: &str) -> Recording {
        Recording {
            name: name.into(),
            reject: None,
            seen: Default::default(),
            notices: Default::default(),
        }
    }
    pub fn seen(&self) -> Vec<Seen> {
        self.seen.lock().unwrap().clone()
    }
    pub fn notices(&self) -> Vec<CommitNotice> {
        self.notices.lock().unwrap().clone()
    }
}

impl Checker for Recording {
    fn name(&self) -> &str {
        &self.name
    }
    fn check_delta(&self, view: &PostDeltaView<'_>, delta: &Delta) -> Vec<Violation> {
        self.seen.lock().unwrap().push(Seen {
            store: view.store_id(),
            last_commit: view.last_commit(),
            last_checker: view.last_checker().map(str::to_string),
            tx: view.tx(),
        });
        delta
            .iter()
            .filter_map(|o| match o {
                Op::Assert(n) if Some(n.id) == self.reject => Some(Violation {
                    source: Source::Checker(self.name.clone()),
                    rule: Rule::Typing(TypingRuleId::AllowedType),
                    elements: vec![n.id],
                    context: None,
                }),
                _ => None,
            })
            .collect()
    }
    fn committed(&self, notice: &CommitNotice) {
        self.notices.lock().unwrap().push(notice.clone());
    }
}

/// A content-addressed Money atom with its key link (amount 1), for a store hashing with `h`.
pub(crate) fn money(h: HashFn) -> (Delta, Delta) {
    const MONEY: Id = Id(70007);
    const AMOUNT: Id = Id(70008);
    let schema = vec![
        atom(MONEY, p::ROOT, p::TYPE),
        atom(AMOUNT, p::ROOT, p::ATTRIBUTE),
        link(Id(70100), p::KEY, MONEY, Term::Ref(AMOUNT), None),
    ];
    let e = identity::KeyEntry {
        ty: AMOUNT,
        object: Term::Val(Value::dec(1, 0)),
        subs: vec![],
    };
    let id = identity::content_id(h, p::ROOT, MONEY, std::slice::from_ref(&e));
    let kl = identity::key_link_id(h, id, &e);
    let m = vec![
        atom(id, p::ROOT, MONEY),
        link(kl, AMOUNT, id, e.object.clone(), None),
    ];
    (schema, m)
}

pub(crate) fn store_hash<S: Store>(h: &Harness<S>) -> HashFn {
    h.store.write().expect("writer free").hash()
}

// @tg: verifies:: [[openspec:store#Checker sees the commits it builds on#Checker is notified of applied commits only]] {level: integration}
// @tg: verifies:: [[openspec:store#Checker sees the commits it builds on]] {level: integration}
pub fn checker_notified_of_applied_commits_only<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let (schema, m) = money(store_hash(&h));
    h.commit(&schema, 50).unwrap();
    h.commit(&m, 60).unwrap();
    let mut rec = Recording::new("recorder");
    rec.reject = Some(BOB);
    let accepted = h.commit_with(&base(), 100, &rec).unwrap();
    assert!(h
        .commit_with(&[atom(BOB, p::ROOT, PERSON)], 200, &rec)
        .is_err());
    let unchanged = h.commit_with(&m, 300, &rec).unwrap();
    assert!(unchanged.asserted.is_empty() && unchanged.retracted.is_empty());
    assert_eq!(unchanged.noops.len(), 2);
    let seen = rec.seen();
    assert_eq!(seen.len(), 3, "the checker judged all three commits");
    assert_eq!(
        rec.notices(),
        vec![CommitNotice {
            store: seen[0].store,
            base: Some(60),
            result: accepted,
        }]
    );
}

// @tg: verifies:: [[openspec:store#Checker sees the commits it builds on#Post-delta view names its base]] {level: integration}
pub fn post_delta_view_names_its_base<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let rec = Recording::new("recorder");
    let t1 = h.commit_with(&base(), 100, &rec).unwrap().tx;
    h.commit_with(&[atom(BOB, p::ROOT, PERSON)], 200, &rec)
        .unwrap();
    let seen = rec.seen();
    assert_eq!(
        seen[0].last_commit, None,
        "a fresh store has no last commit"
    );
    assert_eq!(seen[1].last_commit, Some(t1));
    assert_eq!(seen[1].tx, 200);
    assert_eq!(seen[0].store, seen[1].store);
    let n = rec.notices();
    assert_eq!(n[1].store, seen[1].store);
    assert_eq!(n[1].base, Some(t1));
}

// @tg: verifies:: [[openspec:store#Checker sees the commits it builds on#Two stores have different identities]] {level: integration}
pub fn two_stores_have_different_identities<S: Store>(make: Make<S>) {
    let (a, b) = (Harness::new(make), Harness::new(make));
    let (ra, rb) = (Recording::new("recorder"), Recording::new("recorder"));
    for (d, t) in [(base(), 100), (vec![atom(BOB, p::ROOT, PERSON)], 200)] {
        a.commit_with(&d, t, &ra).unwrap();
        b.commit_with(&d, t, &rb).unwrap();
    }
    let (sa, sb) = (ra.seen(), rb.seen());
    assert_eq!(sa[1].last_commit, sb[1].last_commit);
    assert_eq!(sa[1].last_commit, Some(100));
    assert_ne!(sa[1].store, sb[1].store);
}

// @tg: verifies:: [[openspec:store#Commits record their checker#Last checker is reported]] {level: integration}
// @tg: verifies:: [[openspec:store#Commits record their checker]] {level: integration}
pub fn last_checker_is_reported<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let fast = Recording::new("fast");
    assert_eq!(h.commit(&base(), 100).unwrap().checker, "none");
    let r = h
        .commit_with(&[atom(BOB, p::ROOT, PERSON)], 200, &fast)
        .unwrap();
    assert_eq!(r.checker, "fast");
    h.commit_with(&[atom(Id(71600), p::ROOT, PERSON)], 300, &fast)
        .unwrap();
    let seen = fast.seen();
    assert_eq!(seen[0].last_checker.as_deref(), Some("none"));
    assert_eq!(seen[1].last_checker.as_deref(), Some("fast"));
}

// @tg: verifies:: [[openspec:store#Commits record their checker#Fresh store has no last checker]] {level: integration}
pub fn fresh_store_has_no_last_checker<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let rec = Recording::new("recorder");
    h.commit_with(&base(), 100, &rec).unwrap();
    assert_eq!(rec.seen()[0].last_checker, None);
}

/// The hash a store under test uses for content ids.
pub fn default_hash() -> HashFn {
    metastrudel_core::identity::blake3
}

/// Run every conformance test against the store `make` builds.
// @tg: implements:: [[openspec:store#Store conformance suite]]
/// Fails, naming `run_all_durable`, when the store declares durability: a
/// durable store is tested through the fixture entry point, which also
/// reopens databases and injects faults (design D8).
// @tg: implements:: [[openspec:store#Store conformance suite]]
pub fn run_all<S: Store>(make: impl Fn(Arc<dyn Clock>) -> S) {
    let probe = make(ScriptedClock::new(0));
    assert!(
        !probe.durable(),
        "run_all: this store declares durability; test it with run_all_durable(fixture), \
         which also reopens databases and injects faults"
    );
    drop(probe);
    run_store_tests(&make);
}

/// Every test of the store contract, on stores `make` builds; returns their names.
pub fn run_store_tests<S: Store>(make: Make<S>) -> Vec<&'static str> {
    let tests: Vec<(&'static str, Test<S>)> = vec![
        (
            "transaction_time_clock_steps_back",
            transaction_time_clock_steps_back::<S>,
        ),
        ("default_valid_interval", default_valid_interval::<S>),
        ("as_of_transaction_time", as_of_transaction_time::<S>),
        ("bitemporal_view", bitemporal_view::<S>),
        (
            "tx_view_shows_every_valid_time",
            tx_view_shows_every_valid_time::<S>,
        ),
        ("now_follows_the_clock", now_follows_the_clock::<S>),
        ("future_view_is_refused", future_view_is_refused::<S>),
        ("point_lookup_unknown", point_lookup_unknown::<S>),
        ("point_lookup_reasserted", point_lookup_reasserted::<S>),
        ("scan_outgoing_links", scan_outgoing_links::<S>),
        ("scan_value_lookup", scan_value_lookup::<S>),
        ("scan_member_scoped", scan_member_scoped::<S>),
        (
            "scan_member_of_a_type_made_in_the_same_commit",
            scan_member_of_a_type_made_in_the_same_commit::<S>,
        ),
        (
            "member_filter_reads_only_its_candidates",
            member_filter_reads_only_its_candidates::<S>,
        ),
        ("scan_subtype_closure", scan_subtype_closure::<S>),
        ("index_reverse_adjacency", index_reverse_adjacency::<S>),
        ("index_history_counts", index_history_counts::<S>),
        (
            "failed_commit_leaves_no_trace",
            failed_commit_leaves_no_trace::<S>,
        ),
        ("durability_is_declared", durability_is_declared::<S>),
        ("second_writer_is_refused", second_writer_is_refused::<S>),
        (
            "pending_writes_are_not_read",
            pending_writes_are_not_read::<S>,
        ),
        ("dropped_writer_releases", dropped_writer_releases::<S>),
        ("cascade_is_reported", cascade_is_reported::<S>),
        ("violation_type_in_use", violation_type_in_use::<S>),
        ("violation_one_per_type", violation_one_per_type::<S>),
        ("violation_two", violation_two::<S>),
        ("checker_veto", checker_veto::<S>),
        (
            "checker_not_run_on_kernel_violation",
            checker_not_run_on_kernel_violation::<S>,
        ),
        (
            "cascade_visible_to_checker",
            cascade_visible_to_checker::<S>,
        ),
        ("retraction_never_deletes", retraction_never_deletes::<S>),
        (
            "fresh_store_has_the_prelude",
            fresh_store_has_the_prelude::<S>,
        ),
        (
            "fresh_store_has_the_shipped_vocabularies",
            fresh_store_has_the_shipped_vocabularies::<S>,
        ),
        ("reader_during_commit", reader_during_commit::<S>),
        ("vector_replay", vector_replay::<S>),
        (
            "checker_named_vectors_are_left",
            checker_named_vectors_are_left::<S>,
        ),
        (
            "checker_notified_of_applied_commits_only",
            checker_notified_of_applied_commits_only::<S>,
        ),
        (
            "post_delta_view_names_its_base",
            post_delta_view_names_its_base::<S>,
        ),
        (
            "two_stores_have_different_identities",
            two_stores_have_different_identities::<S>,
        ),
        ("last_checker_is_reported", last_checker_is_reported::<S>),
        (
            "fresh_store_has_no_last_checker",
            fresh_store_has_no_last_checker::<S>,
        ),
    ];
    let tests = tests
        .into_iter()
        .chain(crate::query_store::tests::<S>())
        .chain(crate::compaction::tests::<S>());
    let mut names = Vec::new();
    for (name, t) in tests {
        eprintln!("conformance: {name}");
        t(make);
        names.push(name);
    }
    crate::scenarios::run_scenarios(make);
    names.push("scenarios");
    names
}

/// Replay one named vector (path relative to the corpus) on a fresh store.
pub fn replay_named<S: Store>(make: Make<S>, rel: &str) {
    let v =
        vectors::read_vector(&vectors::corpus_dir().join(rel)).unwrap_or_else(|e| panic!("{e}"));
    let mut h = Harness::new(make);
    let got = vectors::normalise(vectors::run_request(&mut h, &v.request));
    assert_eq!(
        got,
        vectors::normalise(v.expected),
        "vector {} differs",
        v.name
    );
}
