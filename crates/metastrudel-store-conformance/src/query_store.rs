//! The store contract of the query engine (add-query-engine task 7.1), as
//! conformance tests over any [`Store`]: streaming scans and their read bounds,
//! fallible reads (through [`FaultyView`]), history scans and their
//! transaction-time index, and the planner statistics.
//!
//! Read bounds are taken from `Counters::versions_touched`; a store that does
//! not count (it reports 0) meets them trivially. The compaction scenarios
//! (History scans below the horizon, History scans hold their range) are in
//! [`crate::compaction`].
use crate::suite::{atom, link, Harness, Make, ALICE, BOB, PERSON};
use metastrudel_core::kernel;
use metastrudel_core::prelude as p;
use metastrudel_core::*;
use std::cell::Cell;

/* ---------- the fault-injecting wrapper view ---------- */

/// The fault a [`FaultyView`] injects: a read failure before any sync.
pub fn injected() -> StoreError {
    StoreError::Storage { op: "read", cause: "injected".into(), applied: Applied::No }
}

/// A view whose scans fail with a store fault after `after` results, and
/// whose lookups fail once `after` is 0. It counts the elements its scans
/// yielded, so a test can see that nothing follows the fault.
pub struct FaultyView<V> {
    pub inner: V,
    pub after: usize,
    pub yielded: Cell<usize>,
}

impl<V: ReadView> FaultyView<V> {
    pub fn new(inner: V, after: usize) -> Self {
        FaultyView { inner, after, yielded: Cell::new(0) }
    }
}

impl<V: ReadView> Stats for FaultyView<V> {
    fn versions(&self) -> u64 {
        self.inner.versions()
    }
    fn estimate(&self, p: &ScanPattern) -> u64 {
        self.inner.estimate(p)
    }
    fn distinct(&self, key: IndexKey) -> u64 {
        self.inner.distinct(key)
    }
}

impl<V: ReadView> ReadView for FaultyView<V> {
    fn as_of(&self) -> AsOf {
        self.inner.as_of()
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        if self.after == 0 {
            return Err(injected());
        }
        self.inner.get(id)
    }
    fn scan<'a>(&'a self, p: &ScanPattern) -> Scan<'a> {
        let mut inner = self.inner.scan(p);
        let mut n = 0;
        let mut failed = false;
        Box::new(std::iter::from_fn(move || {
            if failed {
                return None;
            }
            if n == self.after {
                failed = true;
                return Some(Err(injected()));
            }
            let r = inner.next()?;
            if r.is_ok() {
                n += 1;
                self.yielded.set(self.yielded.get() + 1);
            }
            Some(r)
        }))
    }
}

/* ---------- helpers ---------- */

fn touched<S: Store, T>(h: &Harness<S>, f: impl FnOnce() -> T) -> (T, u64) {
    let before = h.store.counters().versions_touched;
    let r = f();
    (r, h.store.counters().versions_touched - before)
}

/// Commit `n` Elements made by `mk(i)`, 10,000 per commit, from clock `t`.
fn fill<S: Store>(h: &Harness<S>, n: usize, mut t: Timestamp, mk: impl Fn(usize) -> Op) {
    let mut i = 0;
    while i < n {
        let d: Vec<Op> = (i..(i + 10_000).min(n)).map(&mk).collect();
        i += d.len();
        h.commit(&d, t).unwrap();
        t += 100;
    }
}

fn id(i: usize) -> Id {
    Id(1_000_000 + i as u128)
}

fn persons() -> ScanPattern {
    ScanPattern { ty: Some(TyFilter::Exact(PERSON)), ..Default::default() }
}

fn last<S: Store>(h: &Harness<S>) -> AsOf {
    AsOf::Tx(h.store.last_commit())
}

fn valid_from(i: usize, t: Timestamp) -> Op {
    let mut o = atom(id(i), p::ROOT, PERSON);
    if let Op::Assert(n) = &mut o {
        n.valid = Some(Interval::from(t));
    }
    o
}

fn history<S: Store>(h: &Harness<S>, lo: Timestamp, hi: Timestamp, p: &HistoryPattern, opts: HistoryOptions)
    -> (Vec<Event>, Option<HistoryCursor>) {
    crate::vectors::drain_history(h.store.history(lo, hi, p, opts)).unwrap()
}

fn kinds(evs: &[Event]) -> Vec<(Timestamp, EventKind, Id)> {
    evs.iter().map(|e| (e.at, e.kind, e.element.id)).collect()
}

/* ---------- streaming scans ---------- */

// @tg: verifies:: [[openspec:store#Streaming scans#First results of a large scan]] {level: integration}
pub fn first_results_of_a_large_scan<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 50).unwrap();
    fill(&h, 100_000, 100, |i| atom(id(i), p::ROOT, PERSON));
    let v = h.store.view(last(&h)).unwrap();
    let (first, read) = touched(&h, || v.scan(&persons()).take(10).map(Result::unwrap).count());
    assert_eq!(first, 10);
    assert!(read <= 84, "read {read} versions");
}

/// Small graphs, a set of patterns, and every commit time.
pub(crate) fn patterns() -> Vec<ScanPattern> {
    let team = Id(70_004);
    vec![
        ScanPattern::default(),
        persons(),
        ScanPattern { ty: Some(TyFilter::WithSubtypes(PERSON)), ..Default::default() },
        ScanPattern { shape: Some(Shape::Link), ..Default::default() },
        ScanPattern { home: Some(team), ..Default::default() },
        ScanPattern { home: Some(team), ..persons() },
        ScanPattern { subject: Some(ALICE), ..Default::default() },
        ScanPattern { object: Some(Term::Ref(BOB)), ..Default::default() },
        ScanPattern { member_of: Some(team), ..Default::default() },
        ScanPattern { member_of: Some(team), shape: Some(Shape::Atom), ..Default::default() },
    ]
}

/// Five commits over teams, subtypes, memberships and a retract.
pub(crate) fn small_history<S: Store>(h: &Harness<S>) -> Vec<Timestamp> {
    let team = Id(70_004);
    let employee = Id(70_007);
    let knows = Id(70_019);
    let steps: Vec<Vec<Op>> = vec![
        vec![
            atom(PERSON, p::ROOT, p::TYPE),
            atom(employee, p::ROOT, p::TYPE),
            link(Id(70_030), p::SUB_OF, employee, Term::Ref(PERSON), None),
            atom(knows, p::ROOT, p::LINK_TYPE),
            atom(team, p::ROOT, p::CONTEXT),
        ],
        vec![atom(ALICE, team, PERSON), atom(BOB, p::ROOT, employee)],
        vec![link(Id(70_031), knows, ALICE, Term::Ref(BOB), None)],
        vec![link(Id(70_032), p::MEMBERSHIP, team, Term::Ref(BOB), None)],
        vec![Op::Retract(Id(70_031)), atom(Id(70_033), team, employee)],
    ];
    steps.iter().enumerate().map(|(i, d)| h.commit(d, 100 * (i as Timestamp + 1)).unwrap().tx).collect()
}

// @tg: verifies:: [[openspec:store#Streaming scans#A drained stream equals the scan]] {level: integration}
pub fn drained_stream_equals_the_scan<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let ts = small_history(&h);
    let g = h.store.write().unwrap().snapshot().unwrap();
    for t in ts {
        let v = h.store.view(AsOf::Tx(t)).unwrap();
        for p in patterns() {
            let mut got: Vec<Element> = v.scan(&p).map(Result::unwrap).collect();
            got.sort_by_key(|e| (e.id, e.tx.start));
            let mut want = kernel::scan_list(&g, AsOf::Tx(t), &p);
            want.sort_by_key(|e| (e.id, e.tx.start));
            assert_eq!(got, want, "{p:?} as of {t}");
        }
    }
}

// @tg: verifies:: [[openspec:store#Drained scans are bounded#Two constraints, neither selective alone]] {level: integration}
pub fn drained_scan_with_two_constraints<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let team7 = Id(70_007);
    let thing = Id(70_008);
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE), atom(thing, p::ROOT, p::TYPE), atom(team7, p::ROOT, p::CONTEXT)], 50)
        .unwrap();
    fill(&h, 100_900, 100, |i| match i {
        0..100 => atom(id(i), team7, PERSON),
        100..100_000 => atom(id(i), p::ROOT, PERSON),
        _ => atom(id(i), team7, thing),
    });
    let v = h.store.view(last(&h)).unwrap();
    let pat = ScanPattern { home: Some(team7), ..persons() };
    let (n, read) = touched(&h, || v.scan_all(&pat).unwrap().len());
    assert_eq!(n, 100);
    assert!(read <= 2_064, "read {read} versions");
}

// @tg: verifies:: [[openspec:store#Drained scans are bounded#Versions outside the valid time are not visible]] {level: integration}
pub fn drained_scan_outside_the_valid_time<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 50).unwrap();
    fill(&h, 1_010, 100, |i| if i < 1_000 { valid_from(i, 3_000) } else { valid_from(i, 1_000) });
    let v = h.store.view(AsOf::Bitemporal { tx: h.store.last_commit(), valid: 2_000 }).unwrap();
    let (got, read) = touched(&h, || v.scan_all(&persons()).unwrap());
    let mut ids: Vec<Id> = got.iter().map(|e| e.id).collect();
    ids.sort();
    assert_eq!(ids, (1_000..1_010).map(id).collect::<Vec<_>>());
    assert!(read <= 2_084, "read {read} versions");
}

/* ---------- reads are fallible ---------- */

// @tg: verifies:: [[openspec:store#Reads are fallible#Error ends a stream]] {level: integration}
pub fn error_ends_a_stream<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 50).unwrap();
    fill(&h, 100, 100, |i| atom(id(i), p::ROOT, PERSON));
    let v = h.store.view(last(&h)).unwrap();
    // the store itself never fails
    assert_eq!(v.scan(&persons()).filter(Result::is_err).count(), 0);
    let f = FaultyView::new(v, 20);
    let out: Vec<Result<Element, StoreError>> = f.scan(&persons()).collect();
    assert_eq!(out.len(), 21);
    assert!(out[..20].iter().all(|r| r.as_ref().is_ok_and(|e| e.ty == PERSON)));
    assert!(matches!(out[20], Err(StoreError::Storage { applied: Applied::No, .. })));
    assert_eq!(f.yielded.get(), 20);
    let mut s = f.scan(&persons());
    for _ in 0..21 {
        s.next();
    }
    assert!(s.next().is_none(), "nothing follows the error");
    assert!(FaultyView::new(h.store.view(last(&h)).unwrap(), 0).get(ALICE).is_err());
}

/* ---------- history scans ---------- */

// @tg: verifies:: [[openspec:store#History scans#Assert and retract in range]] {level: integration}
pub fn history_assert_and_retract_in_range<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 50).unwrap();
    let t1 = h.commit(&[atom(ALICE, p::ROOT, PERSON)], 100).unwrap().tx;
    let t2 = h.commit(&[atom(BOB, p::ROOT, PERSON)], 200).unwrap().tx;
    let t3 = h.commit(&[Op::Retract(ALICE)], 300).unwrap().tx;
    let atoms = HistoryPattern { shape: Some(Shape::Atom), ..Default::default() };
    let (evs, _) = history(&h, t1, t3 + 1, &atoms, HistoryOptions::default());
    use EventKind::*;
    assert_eq!(kinds(&evs), vec![(t1, Assert, ALICE), (t2, Assert, BOB), (t3, Retract, ALICE)]);
}

// @tg: verifies:: [[openspec:store#History scans#Valid-time correction in one commit]] {level: integration}
pub fn history_valid_time_correction<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE), atom(ALICE, p::ROOT, PERSON)], 100).unwrap();
    let mut again = atom(ALICE, p::ROOT, PERSON);
    if let Op::Assert(n) = &mut again {
        n.valid = Some(Interval::from(50));
    }
    let t = h.commit(&[Op::Retract(ALICE), again], 200).unwrap().tx;
    let (evs, _) = history(&h, t, t + 1, &HistoryPattern::default(), HistoryOptions::default());
    use EventKind::*;
    assert_eq!(kinds(&evs), vec![(t, Retract, ALICE), (t, Assert, ALICE)]);
    assert_ne!(evs[0].element.tx.start, evs[1].element.tx.start);
}

/// 1,000 commits of 100 asserts, the last also retracting 10.
fn long_history<S: Store>(h: &Harness<S>) -> Timestamp {
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 50).unwrap();
    let mut t = 100;
    let mut last = 0;
    for c in 0..1_000 {
        let mut d: Vec<Op> = (0..100).map(|i| atom(id(c * 100 + i), p::ROOT, PERSON)).collect();
        if c == 999 {
            d.extend((0..10).map(|i| Op::Retract(id(i))));
        }
        last = h.commit(&d, t).unwrap().tx;
        t += 10;
    }
    last
}

// @tg: verifies:: [[openspec:store#Transaction-time index#Recent changes in a long history]] {level: integration}
// @tg: verifies:: [[openspec:store#History scans are streamed#Resuming a limited history scan]] {level: integration}
pub fn history_of_the_last_commit<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let t = long_history(&h);
    let all = HistoryPattern::default();
    let ((evs, _), read) = touched(&h, || history(&h, t, t + 1, &all, HistoryOptions::default()));
    assert_eq!(evs.len(), 110);
    assert!(read <= 284, "read {read} versions");
    let mut pages = Vec::new();
    let mut after = None;
    loop {
        let (page, c) = history(&h, t, t + 1, &all, HistoryOptions { limit: 50, after: after.clone() });
        if page.is_empty() {
            break;
        }
        pages.push(page);
        after = c;
    }
    assert_eq!(pages.iter().map(Vec::len).collect::<Vec<_>>(), vec![50, 50, 10]);
    assert_eq!(pages.concat(), evs);
}

// @tg: verifies:: [[openspec:store#History scan limits#Range past the last commit]] {level: integration}
pub fn history_range_past_the_last_commit<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let t = h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 100).unwrap().tx;
    let p = HistoryPattern::default();
    assert!(h.store.history(t, t + 1, &p, HistoryOptions::default()).is_ok());
    let r = h.store.history(t, t + 2, &p, HistoryOptions::default()).map(|_| ());
    assert_eq!(r, Err(StoreError::FutureView { asked: t + 2, last: t }));
}

// @tg: verifies:: [[openspec:store#History scan limits#Member-scoped history is refused]] {level: integration}
pub fn history_member_scoped_is_refused<S: Store>(_make: Make<S>) {
    let scoped = ScanPattern { member_of: Some(p::ROOT), ..Default::default() };
    assert!(matches!(HistoryPattern::of_scan(&scoped), Err(StoreError::UnsupportedPattern(_))));
    let closure = ScanPattern { ty: Some(TyFilter::WithSubtypes(PERSON)), ..Default::default() };
    assert!(matches!(HistoryPattern::of_scan(&closure), Err(StoreError::UnsupportedPattern(_))));
}

/* ---------- planner statistics ---------- */

// @tg: verifies:: [[openspec:store#Planner statistics#Estimates read nothing]] {level: integration}
pub fn estimates_read_nothing<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 50).unwrap();
    fill(&h, 100_000, 100, |i| atom(id(i), p::ROOT, PERSON));
    let v = h.store.view(last(&h)).unwrap();
    let pats: Vec<ScanPattern> = patterns().into_iter().filter(|p| !matches!(p.ty, Some(TyFilter::WithSubtypes(_)))).collect();
    let (_, read) = touched(&h, || {
        for i in 0..1_000 {
            v.estimate(&pats[i % pats.len()]);
        }
        for k in [IndexKey::Id, IndexKey::Subject, IndexKey::Object, IndexKey::Home, IndexKey::Type, IndexKey::Member] {
            assert!(v.distinct(k) >= 1);
        }
    });
    assert_eq!(read, 0);
}

// @tg: verifies:: [[openspec:store#Closure estimates are bounded#Closure estimate reads only the closure]] {level: integration}
pub fn closure_estimate_reads_only_the_closure<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let subs = [Id(70_100), Id(70_101), Id(70_102)];
    let mut d = vec![atom(PERSON, p::ROOT, p::TYPE)];
    for (k, s) in subs.iter().enumerate() {
        d.push(atom(*s, p::ROOT, p::TYPE));
        d.push(link(Id(70_200 + k as u128), p::SUB_OF, *s, Term::Ref(PERSON), None));
    }
    h.commit(&d, 50).unwrap();
    fill(&h, 100_000, 100, |i| atom(id(i), p::ROOT, subs[i % 3]));
    let v = h.store.view(last(&h)).unwrap();
    let pat = ScanPattern { ty: Some(TyFilter::WithSubtypes(PERSON)), ..Default::default() };
    let (est, read) = touched(&h, || v.estimate(&pat));
    assert!(read <= 70, "read {read} versions");
    assert!(est >= 100_000, "the estimate {est} bounds the scan");
}

// @tg: verifies:: [[openspec:store#Estimates bound scans#Estimate bounds the scan]] {level: integration}
pub fn estimate_bounds_the_scan<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    for t in small_history(&h) {
        let v = h.store.view(AsOf::Tx(t)).unwrap();
        for p in patterns() {
            let n = v.scan_all(&p).unwrap().len() as u64;
            let e = v.estimate(&p);
            assert!(n <= e, "{p:?} as of {t}: {n} results, estimate {e}");
        }
    }
}

// @tg: verifies:: [[openspec:store#Estimates bound scans#Single-key estimate is tight]] {level: integration}
pub fn single_key_estimate_is_tight<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let knows = Id(70_019);
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE), atom(ALICE, p::ROOT, PERSON), atom(knows, p::ROOT, p::LINK_TYPE)], 50)
        .unwrap();
    fill(&h, 100_000, 100, |i| if i < 10 { link(id(i), knows, ALICE, Term::Ref(ALICE), None) } else { atom(id(i), p::ROOT, PERSON) });
    let v = h.store.view(last(&h)).unwrap();
    let pat = ScanPattern { object: Some(Term::Ref(ALICE)), ..Default::default() };
    let est = v.estimate(&pat);
    assert!((10..=84).contains(&est), "estimate {est}");
    assert_eq!(v.scan_all(&pat).unwrap().len(), 10);
}

/* ---------- format 2 vectors ---------- */

// @tg: verifies:: [[openspec:store#Format 2 vectors#History entry replay]] {level: differential}
pub fn history_entry_replay<S: Store>(make: Make<S>) {
    use crate::vectors::*;
    let dir = corpus_v2_dir().join("store");
    let paths = vector_paths(&dir);
    assert!(!paths.is_empty(), "no store vectors in {}", dir.display());
    let mut failures = Vec::new();
    for p in &paths {
        let v = read_vector(p).unwrap_or_else(|e| panic!("{e}"));
        assert!(v.request.queries.iter().any(|q| !q.history.is_empty()), "{}: no history entry", v.name);
        let mut t = Harness::new(make);
        if normalise(run_request(&mut t, &v.request)) != normalise(v.expected.clone()) {
            failures.push(v.name.clone());
        }
    }
    assert!(failures.is_empty(), "history replies differ:\n{}", failures.join("\n"));
}

/// The tests of this module, for [`crate::suite::run_all`].
pub fn tests<S: Store>() -> Vec<(&'static str, crate::suite::Test<S>)> {
    vec![
        ("first_results_of_a_large_scan", first_results_of_a_large_scan::<S>),
        ("drained_stream_equals_the_scan", drained_stream_equals_the_scan::<S>),
        ("drained_scan_with_two_constraints", drained_scan_with_two_constraints::<S>),
        ("drained_scan_outside_the_valid_time", drained_scan_outside_the_valid_time::<S>),
        ("error_ends_a_stream", error_ends_a_stream::<S>),
        ("history_assert_and_retract_in_range", history_assert_and_retract_in_range::<S>),
        ("history_valid_time_correction", history_valid_time_correction::<S>),
        ("history_of_the_last_commit", history_of_the_last_commit::<S>),
        ("history_range_past_the_last_commit", history_range_past_the_last_commit::<S>),
        ("history_member_scoped_is_refused", history_member_scoped_is_refused::<S>),
        ("estimates_read_nothing", estimates_read_nothing::<S>),
        ("closure_estimate_reads_only_the_closure", closure_estimate_reads_only_the_closure::<S>),
        ("estimate_bounds_the_scan", estimate_bounds_the_scan::<S>),
        ("single_key_estimate_is_tight", single_key_estimate_is_tight::<S>),
        ("history_entry_replay", history_entry_replay::<S>),
    ]
}
