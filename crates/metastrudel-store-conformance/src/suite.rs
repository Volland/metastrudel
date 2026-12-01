//! One function per store requirement and scenario, generic over the store.

use crate::vectors::{self, Target};
use metastrudel_core::identity::HashFn;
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

/// A store under test with its scripted clock.
pub struct Harness<S> {
    pub store: S,
    pub clock: Arc<ScriptedClock>,
}

impl<S: Store> Harness<S> {
    pub fn new(make: &dyn Fn(Arc<dyn Clock>) -> S) -> Self {
        let clock = ScriptedClock::new(0);
        Harness {
            store: make(clock.clone()),
            clock,
        }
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
        kernel::commit(tx, checker).map_err(|CommitError::Violations(v)| v)
    }

    pub fn commit(&self, d: &[Op], at: Timestamp) -> Result<CommitResult, Vec<Violation>> {
        self.commit_with(d, at, &NoopChecker)
    }

    pub fn get(&self, at: AsOf, id: Id) -> Option<Element> {
        self.store.view(at).unwrap().get(id)
    }

    pub fn scan(&self, at: AsOf, p: &ScanPattern) -> Vec<Element> {
        let mut v = self.store.view(at).unwrap().scan(p);
        v.sort_by_key(|e| (e.id, e.tx.start));
        v
    }
}

impl<S: Store> Target for Harness<S> {
    fn commit(&mut self, d: &Delta, clock: Timestamp) -> Result<CommitResult, Vec<Violation>> {
        Harness::commit(self, d, clock)
    }
    fn last(&self) -> Timestamp {
        self.store.last_commit()
    }
    fn scan(&self, at: AsOf, p: &ScanPattern) -> Option<Vec<Element>> {
        self.store.view(at).ok().map(|v| v.scan(p))
    }
    fn lookup(&self, at: AsOf, id: Id) -> Option<Option<Element>> {
        self.store.view(at).ok().map(|v| v.get(id))
    }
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
    let before = h.store.stats().versions_touched;
    let n = f();
    (n, h.store.stats().versions_touched - before)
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
            .scan(&ScanPattern {
                object: Some(Term::Ref(ALICE)),
                ..Default::default()
            })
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
    let (n, read) = touched(&h, || h.store.view(AsOf::Now).unwrap().scan(&pat).len());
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
                let (a, b) = (v.get(BOB).is_some(), v.get(Id(71800)).is_some());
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
    assert!(w.get(ALICE).is_none());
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
        .map(|v| (v.rule.clone(), v.elements.clone()))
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
    let mut r: Vec<String> = vs.iter().map(|v| v.rule.clone()).collect();
    r.sort();
    assert_eq!(r, vec!["type-in-use", "unknown-id"]);
}

/// Rejects any Link of type `owner`; records whether it ran.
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
                    rule: "no-owner".into(),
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
    let before = h.store.stats().versions;
    h.commit(&[atom(ALICE, p::ROOT, PERSON)], 300).unwrap();
    assert_eq!(h.store.stats().versions, before + 1);
}

// @tg: verifies:: [[openspec:kernel#Prelude#Fresh store has the prelude]] {level: unit}
pub fn fresh_store_has_the_prelude<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    for e in p::prelude() {
        assert_eq!(h.get(AsOf::Tx(0), e.id), Some(e));
    }
    assert_eq!(h.get(AsOf::Tx(0), p::ROOT).unwrap().home, p::ROOT);
}

/// Replay every vector of the corpus with its transaction times.
// @tg: verifies:: [[openspec:store#Lean reference and test vectors#Vector replay]] {level: differential}
pub fn vector_replay<S: Store>(make: Make<S>) {
    let paths = vectors::vector_paths(&vectors::corpus_dir());
    assert!(paths.len() > 100, "vector corpus not found");
    let mut failures = Vec::new();
    for p in &paths {
        let v = vectors::read_vector(p).unwrap_or_else(|e| panic!("{e}"));
        if v.request.hash != "blake3" {
            continue;
        }
        let mut h = Harness::new(make);
        let got = vectors::normalise(vectors::run_request(&mut h, &v.request));
        if got != vectors::normalise(v.expected.clone()) {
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

/// The hash a store under test uses for content ids.
pub fn default_hash() -> HashFn {
    metastrudel_core::identity::blake3
}

/// Run every conformance test against the store `make` builds.
// @tg: implements:: [[openspec:store#Store conformance suite]]
pub fn run_all<S: Store>(make: impl Fn(Arc<dyn Clock>) -> S) {
    let make: Make<S> = &make;
    let tests: Vec<(&str, fn(Make<S>))> = vec![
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
        ("reader_during_commit", reader_during_commit::<S>),
        ("vector_replay", vector_replay::<S>),
    ];
    for (name, t) in tests {
        eprintln!("conformance: {name}");
        t(make);
    }
    crate::scenarios::run_scenarios(make);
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
