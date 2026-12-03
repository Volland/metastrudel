//! The store contract of the query engine on the in-memory store (add-query-engine
//! tasks 6.1–6.3): history scans and their transaction-time index, streaming
//! scans and their read bounds, and the planner statistics. Bounds are read
//! from the versions-touched counter.
use metastrudel_core::prelude as p;
use metastrudel_core::*;
use metastrudel_store_conformance::suite::{atom, link, Harness, ALICE, BOB, PERSON};
use metastrudel_store_mem::MemStore;

fn store() -> Harness<MemStore> {
    Harness::new(&|clock| MemStore::open(clock, metastrudel_core::identity::blake3))
}

/// Versions the store reads while `f` runs, with `f`'s result.
fn touched<T>(h: &Harness<MemStore>, f: impl FnOnce() -> T) -> (T, u64) {
    let before = h.store.counters().versions_touched;
    let r = f();
    (r, h.store.counters().versions_touched - before)
}

/// Commit `n` Elements made by `mk(i)`, in commits of 10,000, from time `t`;
/// returns the time after the last commit.
fn fill(h: &Harness<MemStore>, n: usize, mut t: Timestamp, mk: impl Fn(usize) -> Op) -> Timestamp {
    let mut i = 0;
    while i < n {
        let d: Vec<Op> = (i..(i + 10_000).min(n)).map(&mk).collect();
        i += d.len();
        h.commit(&d, t).unwrap();
        t += 100;
    }
    t
}

fn id(i: usize) -> Id {
    Id(1_000_000 + i as u128)
}

fn history(h: &Harness<MemStore>, lo: Timestamp, hi: Timestamp, p: &HistoryPattern, opts: HistoryOptions) -> (Vec<Event>, Option<HistoryCursor>) {
    let mut s = h.store.history(lo, hi, p, opts).unwrap();
    let evs: Vec<Event> = s.by_ref().map(Result::unwrap).collect();
    (evs, s.cursor())
}

fn kinds(evs: &[Event]) -> Vec<(Timestamp, EventKind, Id)> {
    evs.iter().map(|e| (e.at, e.kind, e.element.id)).collect()
}

/* ---------- history scans (task 6.1) ---------- */

// @tg: verifies:: [[openspec:store#History scans#Assert and retract in range]] {level: integration}
#[test]
fn history_assert_and_retract_in_range() {
    let h = store();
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
#[test]
fn history_valid_time_correction() {
    let h = store();
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE), atom(ALICE, p::ROOT, PERSON)], 100).unwrap();
    let mut again = atom(ALICE, p::ROOT, PERSON);
    if let Op::Assert(n) = &mut again {
        n.valid = Some(Interval::from(50));
    }
    let t = h.commit(&[Op::Retract(ALICE), again], 200).unwrap().tx;
    let (evs, _) = history(&h, t, t + 1, &HistoryPattern::default(), HistoryOptions::default());
    use EventKind::*;
    assert_eq!(kinds(&evs), vec![(t, Retract, ALICE), (t, Assert, ALICE)]);
    assert_ne!(evs[0].element.tx.start, evs[1].element.tx.start, "each event has its own version");
    assert_eq!(evs[1].element.valid, Interval::from(50));
}

/// 1,000 commits of 100 Person asserts each, the last also retracting 10 of
/// the Persons asserted first. Returns the last commit's time.
fn long_history(h: &Harness<MemStore>) -> Timestamp {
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
#[test]
fn history_of_the_last_commit_in_a_long_history() {
    let h = store();
    let t = long_history(&h);
    let all = HistoryPattern::default();
    let ((evs, _), read) = touched(&h, || history(&h, t, t + 1, &all, HistoryOptions::default()));
    assert_eq!(evs.len(), 110);
    assert!(read <= 284, "read {read} versions");

    // Resumed in pages of 50 from each returned cursor.
    let mut pages = Vec::new();
    let mut after = None;
    loop {
        let (page, cursor) = history(&h, t, t + 1, &all, HistoryOptions { limit: 50, after: after.clone() });
        if page.is_empty() {
            break;
        }
        pages.push(page);
        after = cursor;
    }
    assert_eq!(pages.iter().map(Vec::len).collect::<Vec<_>>(), vec![50, 50, 10]);
    assert_eq!(pages.concat(), evs);
}

// @tg: verifies:: [[openspec:store#History scan limits#Range past the last commit]] {level: integration}
#[test]
fn history_range_past_the_last_commit() {
    let h = store();
    let t = h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 100).unwrap().tx;
    let p = HistoryPattern::default();
    assert!(h.store.history(t, t + 1, &p, HistoryOptions::default()).is_ok());
    let r = h.store.history(t, t + 2, &p, HistoryOptions::default()).map(|_| ());
    match r {
        Err(StoreError::FutureView { asked, last }) => assert_eq!((asked, last), (t + 2, t)),
        other => panic!("expected the future-view error, got {other:?}"),
    }
}

// @tg: verifies:: [[openspec:store#History scan limits#Member-scoped history is refused]] {level: integration}
#[test]
fn history_member_scoped_is_refused() {
    let scoped = ScanPattern { member_of: Some(p::ROOT), ..Default::default() };
    assert!(matches!(HistoryPattern::of_scan(&scoped), Err(StoreError::UnsupportedPattern(_))));
    let closure = ScanPattern { ty: Some(TyFilter::WithSubtypes(PERSON)), ..Default::default() };
    assert!(matches!(HistoryPattern::of_scan(&closure), Err(StoreError::UnsupportedPattern(_))));
}

/* ---------- streaming scans (task 6.2) ---------- */

fn persons() -> ScanPattern {
    ScanPattern { ty: Some(TyFilter::Exact(PERSON)), ..Default::default() }
}

// @tg: verifies:: [[openspec:store#Streaming scans#First results of a large scan]] {level: integration}
#[test]
fn first_results_of_a_large_scan() {
    let h = store();
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 50).unwrap();
    fill(&h, 100_000, 100, |i| atom(id(i), p::ROOT, PERSON));
    let v = h.store.view(AsOf::Tx(h.store.last_commit())).unwrap();
    let (first, read) = touched(&h, || v.scan(&persons()).take(10).map(Result::unwrap).count());
    assert_eq!(first, 10);
    assert!(read <= 84, "read {read} versions");
}

// @tg: verifies:: [[openspec:store#Drained scans are bounded#Two constraints, neither selective alone]] {level: integration}
#[test]
fn drained_scan_with_two_constraints() {
    let h = store();
    let team7 = Id(70_007);
    let thing = Id(70_008);
    h.commit(
        &[atom(PERSON, p::ROOT, p::TYPE), atom(thing, p::ROOT, p::TYPE), atom(team7, p::ROOT, p::CONTEXT)],
        50,
    )
    .unwrap();
    // 100,000 Persons, 100 of them in team7; 900 other Elements in team7.
    fill(&h, 100_900, 100, |i| match i {
        0..100 => atom(id(i), team7, PERSON),
        100..100_000 => atom(id(i), p::ROOT, PERSON),
        _ => atom(id(i), team7, thing),
    });
    let v = h.store.view(AsOf::Tx(h.store.last_commit())).unwrap();
    let pat = ScanPattern { home: Some(team7), ..persons() };
    let (n, read) = touched(&h, || v.scan_all(&pat).unwrap().len());
    assert_eq!(n, 100);
    assert!(read <= 2_064, "read {read} versions");
}

// @tg: verifies:: [[openspec:store#Drained scans are bounded#Versions outside the valid time are not visible]] {level: integration}
#[test]
fn drained_scan_outside_the_valid_time() {
    const JANUARY: Timestamp = 1_000;
    const FEBRUARY: Timestamp = 2_000;
    const MARCH: Timestamp = 3_000;
    let h = store();
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 50).unwrap();
    let valid_from = |i: usize, t: Timestamp| {
        let mut o = atom(id(i), p::ROOT, PERSON);
        if let Op::Assert(n) = &mut o {
            n.valid = Some(Interval::from(t));
        }
        o
    };
    fill(&h, 1_010, 100, |i| if i < 1_000 { valid_from(i, MARCH) } else { valid_from(i, JANUARY) });
    let v = h
        .store
        .view(AsOf::Bitemporal { tx: h.store.last_commit(), valid: FEBRUARY })
        .unwrap();
    let (got, read) = touched(&h, || v.scan_all(&persons()).unwrap());
    let mut ids: Vec<Id> = got.iter().map(|e| e.id).collect();
    ids.sort();
    assert_eq!(ids, (1_000..1_010).map(id).collect::<Vec<_>>());
    assert!(read <= 2_084, "read {read} versions");
}

/* ---------- planner statistics (task 6.3) ---------- */

// @tg: verifies:: [[openspec:store#Planner statistics#Estimates read nothing]] {level: integration}
#[test]
fn estimates_read_nothing() {
    let h = store();
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 50).unwrap();
    fill(&h, 100_000, 100, |i| atom(id(i), p::ROOT, PERSON));
    let v = h.store.view(AsOf::Tx(h.store.last_commit())).unwrap();
    let pats = [
        persons(),
        ScanPattern { home: Some(p::ROOT), ..Default::default() },
        ScanPattern { subject: Some(ALICE), ..Default::default() },
        ScanPattern { object: Some(Term::Ref(ALICE)), ..Default::default() },
        ScanPattern { member_of: Some(p::ROOT), ..Default::default() },
        ScanPattern { shape: Some(Shape::Link), ..Default::default() },
    ];
    let (_, read) = touched(&h, || {
        for i in 0..1_000 {
            v.estimate(&pats[i % pats.len()]);
        }
        for k in [IndexKey::Id, IndexKey::Subject, IndexKey::Object, IndexKey::Home, IndexKey::Type, IndexKey::Member] {
            assert!(v.distinct(k) >= 1);
        }
    });
    assert_eq!(read, 0);
    assert!(v.versions() >= 100_000);
}

// @tg: verifies:: [[openspec:store#Closure estimates are bounded#Closure estimate reads only the closure]] {level: integration}
#[test]
fn closure_estimate_reads_only_the_closure() {
    let h = store();
    let subs = [Id(70_100), Id(70_101), Id(70_102)];
    let mut d = vec![atom(PERSON, p::ROOT, p::TYPE)];
    for (k, s) in subs.iter().enumerate() {
        d.push(atom(*s, p::ROOT, p::TYPE));
        d.push(link(Id(70_200 + k as u128), p::SUB_OF, *s, Term::Ref(PERSON), None));
    }
    h.commit(&d, 50).unwrap();
    fill(&h, 100_000, 100, |i| atom(id(i), p::ROOT, subs[i % 3]));
    let v = h.store.view(AsOf::Tx(h.store.last_commit())).unwrap();
    let pat = ScanPattern { ty: Some(TyFilter::WithSubtypes(PERSON)), ..Default::default() };
    let (est, read) = touched(&h, || v.estimate(&pat));
    assert!(read <= 70, "read {read} versions");
    assert!(est >= 100_000, "the estimate {est} bounds the scan");
}

// @tg: verifies:: [[openspec:store#Estimates bound scans#Single-key estimate is tight]] {level: integration}
#[test]
fn single_key_estimate_is_tight() {
    let h = store();
    let knows = Id(70_019);
    h.commit(
        &[atom(PERSON, p::ROOT, p::TYPE), atom(ALICE, p::ROOT, PERSON), atom(knows, p::ROOT, p::LINK_TYPE)],
        50,
    )
    .unwrap();
    fill(&h, 100_000, 100, |i| {
        if i < 10 {
            link(id(i), knows, ALICE, Term::Ref(ALICE), None)
        } else {
            atom(id(i), p::ROOT, PERSON)
        }
    });
    let v = h.store.view(AsOf::Tx(h.store.last_commit())).unwrap();
    let pat = ScanPattern { shape: Some(Shape::Link), object: Some(Term::Ref(ALICE)), ..Default::default() };
    let est = v.estimate(&pat);
    assert!((10..=84).contains(&est), "estimate {est}");
    assert_eq!(v.scan_all(&pat).unwrap().len(), 10);
}
