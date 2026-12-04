//! The compaction requirements of `add-persistent-stores` (design D1–D3), as
//! conformance tests over any [`Store`]: the horizon, what compaction removes,
//! views bounded by the horizon, views preserved above it, idempotence, the
//! clamp by open views and history scans, and commits after compaction.
use crate::query_store::{patterns, small_history};
use crate::suite::{atom, link, Harness, Make, ALICE, ALICE_NAME, BOB, NAME, PERSON};
use metastrudel_core::identity::{content_id, key_link_id, KeyEntry};
use metastrudel_core::prelude as p;
use metastrudel_core::*;

const CAROL: Id = Id(70_005);
const DAVE: Id = Id(70_006);

/// t1: Person, alice and bob; t2: carol; t3: alice retracted; t4: dave; t5: a Type.
fn five<S: Store>(h: &Harness<S>) -> [Timestamp; 5] {
    let t1 = h.commit(&[atom(PERSON, p::ROOT, p::TYPE), atom(ALICE, p::ROOT, PERSON), atom(BOB, p::ROOT, PERSON)], 10);
    let t2 = h.commit(&[atom(CAROL, p::ROOT, PERSON)], 20);
    let t3 = h.commit(&[Op::Retract(ALICE)], 30);
    let t4 = h.commit(&[atom(DAVE, p::ROOT, PERSON)], 40);
    let t5 = h.commit(&[atom(Id(70_008), p::ROOT, p::TYPE)], 50);
    [t1, t2, t3, t4, t5].map(|r| r.unwrap().tx)
}

fn versions<S: Store>(h: &Harness<S>) -> u64 {
    h.store.counters().versions
}

/// Every scan pattern's result and a lookup of each test id, as of `t`.
fn reads<S: Store>(h: &Harness<S>, at: AsOf) -> Vec<String> {
    let mut out: Vec<String> = patterns().iter().map(|p| format!("{:?}", h.scan(at, p))).collect();
    for id in [PERSON, ALICE, BOB, CAROL, DAVE, Id(70_031), Id(70_032), Id(70_033)] {
        out.push(format!("{:?}", h.get(at, id)));
    }
    out
}

/* ---------- Compaction horizon ---------- */

// @tg: verifies:: [[openspec:store#Compaction horizon#Future horizon is refused]] {level: integration}
pub fn future_horizon_is_refused<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [.., t5] = five(&h);
    assert_eq!(h.store.horizon(), MIN_TIMESTAMP);
    assert_eq!(h.store.compact(t5 + 1), Err(StoreError::FutureHorizon { asked: t5 + 1, last: t5 }));
    assert_eq!(h.store.horizon(), MIN_TIMESTAMP);
}

// @tg: verifies:: [[openspec:store#Compaction horizon#Horizon never decreases]] {level: integration}
pub fn horizon_never_decreases<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, t2, _, t4, _] = five(&h);
    h.store.compact(t4).unwrap();
    assert_eq!(h.store.compact(t2), Ok(Compaction { horizon: t4, removed: 0 }));
    assert_eq!(h.store.horizon(), t4);
}

/* ---------- Compaction removes closed history ---------- */

// @tg: verifies:: [[openspec:store#Compaction removes closed history#Retracted history below the horizon is removed]] {level: integration}
pub fn retracted_history_below_the_horizon_is_removed<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, _, _, t4, t5] = five(&h);
    let n = versions(&h);
    assert_eq!(h.store.compact(t4), Ok(Compaction { horizon: t4, removed: 1 }));
    assert_eq!(versions(&h), n - 1);
    assert_eq!(h.store.last_commit(), t5, "compaction takes no transaction time");
}

// @tg: verifies:: [[openspec:store#Compaction removes closed history#Versions closed after the horizon are kept]] {level: integration}
pub fn versions_closed_after_the_horizon_are_kept<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [t1, _, t3, ..] = five(&h);
    assert_eq!(h.store.compact(t3), Ok(Compaction { horizon: t3, removed: 0 }));
    assert_eq!(h.get(AsOf::Tx(t3), ALICE), None);
    assert!(h.store.view(AsOf::Tx(t1)).is_err());
}

// @tg: verifies:: [[openspec:store#Compaction removes closed history#Live versions are never removed]] {level: integration}
pub fn live_versions_are_never_removed<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [.., t5] = five(&h);
    h.store.compact(t5).unwrap();
    assert_eq!(h.get(AsOf::Now, BOB).map(|e| e.id), Some(BOB));
}

// @tg: verifies:: [[openspec:store#Compaction removes closed history#Compaction keeps the last commit time]] {level: integration}
pub fn compaction_keeps_the_last_commit_time<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let (schema, money) = crate::suite::money(crate::suite::store_hash(&h));
    h.commit(&[atom(PERSON, p::ROOT, p::TYPE), atom(ALICE, p::ROOT, PERSON), atom(BOB, p::ROOT, PERSON)], 10).unwrap();
    let t2 = h.commit(&schema, 20).unwrap().tx;
    h.commit(&money, 30).unwrap();
    let t5 = h.commit(&[Op::Retract(ALICE)], 50).unwrap().tx;
    assert_eq!(h.store.compact(t5).unwrap().horizon, t5);
    assert_eq!(h.store.last_commit(), t5);
    // every assert of a content-addressed Element already stored is a no-op
    let noop = h.commit(&money, 60).unwrap();
    assert_eq!(noop.tx, t5);
    assert!(noop.asserted.is_empty() && !noop.noops.is_empty());
    assert_eq!(h.commit(&[atom(Id(70_009), p::ROOT, PERSON)], t2).unwrap().tx, t5 + 1);
}

// @tg: verifies:: [[openspec:store#Retraction never deletes#Retracted element survives until compaction passes it]] {level: integration}
pub fn retracted_element_survives_until_compaction_passes_it<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, t2, ..] = five(&h);
    assert_eq!(h.store.compact(t2), Ok(Compaction { horizon: t2, removed: 0 }));
    assert_eq!(h.get(AsOf::Tx(t2), ALICE).map(|e| e.id), Some(ALICE));
}

/* ---------- Views are bounded by the compaction horizon ---------- */

// @tg: verifies:: [[openspec:store#Views are bounded by the compaction horizon#Transaction-time view below the horizon is refused]] {level: integration}
pub fn tx_view_below_the_horizon_is_refused<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, t2, t3, ..] = five(&h);
    h.store.compact(t3).unwrap();
    let r = h.store.view(AsOf::Tx(t2)).map(|_| ());
    assert_eq!(r, Err(StoreError::CompactedView { asked: t2, horizon: t3 }));
}

// @tg: verifies:: [[openspec:store#Views are bounded by the compaction horizon#Bitemporal view below the horizon is refused]] {level: integration}
pub fn bitemporal_view_below_the_horizon_is_refused<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, t2, t3, ..] = five(&h);
    h.store.compact(t3).unwrap();
    for valid in [MIN_TIMESTAMP, 0, t2, t3 + 1_000] {
        let r = h.store.view(AsOf::Bitemporal { valid, tx: t2 }).map(|_| ());
        assert_eq!(r, Err(StoreError::CompactedView { asked: t2, horizon: t3 }));
    }
}

// @tg: verifies:: [[openspec:store#Views are bounded by the compaction horizon#View at the horizon opens]] {level: integration}
pub fn view_at_the_horizon_opens<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, _, t3, ..] = five(&h);
    h.store.compact(t3).unwrap();
    let v = h.store.view(AsOf::Tx(t3)).unwrap();
    assert_eq!(v.get(BOB).unwrap().map(|e| e.id), Some(BOB));
    assert_eq!(v.get(ALICE).unwrap(), None);
    assert!(h.store.view(AsOf::Now).is_ok());
}

/* ---------- Compaction preserves views at or above the horizon ---------- */

/// [`small_history`], then alice retracted at t6 and carol asserted at t7.
fn seven<S: Store>(h: &Harness<S>) -> Vec<Timestamp> {
    let mut ts = small_history(h);
    let last = *ts.last().unwrap();
    ts.push(h.commit(&[Op::Retract(ALICE)], last + 100).unwrap().tx);
    ts.push(h.commit(&[atom(CAROL, p::ROOT, PERSON)], last + 200).unwrap().tx);
    ts
}

// @tg: verifies:: [[openspec:store#Compaction preserves views at or above the horizon#Views after the horizon are unchanged]] {level: integration}
pub fn views_after_the_horizon_are_unchanged<S: Store>(make: Make<S>) {
    for k in [2, 5, 6] {
        let h = Harness::new(make);
        let ts = seven(&h);
        let hz = ts[k];
        let before: Vec<_> = ts.iter().filter(|&&t| t >= hz).map(|&t| reads(&h, AsOf::Tx(t))).collect();
        let c = h.store.compact(hz).unwrap();
        assert_eq!(c.horizon, hz);
        let after: Vec<_> = ts.iter().filter(|&&t| t >= hz).map(|&t| reads(&h, AsOf::Tx(t))).collect();
        assert_eq!(before, after, "compacted to t{}", k + 1);
    }
}

/* ---------- Compaction is idempotent ---------- */

// @tg: verifies:: [[openspec:store#Compaction is idempotent#Second compaction removes nothing]] {level: integration}
pub fn second_compaction_removes_nothing<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let ts = seven(&h);
    let t = ts[5];
    let first = h.store.compact(t).unwrap();
    assert_eq!(first.horizon, t);
    let before: Vec<_> = ts.iter().filter(|&&x| x >= t).map(|&x| reads(&h, AsOf::Tx(x))).collect();
    let n = versions(&h);
    assert_eq!(h.store.compact(t), Ok(Compaction { horizon: t, removed: 0 }));
    assert_eq!(versions(&h), n);
    let after: Vec<_> = ts.iter().filter(|&&x| x >= t).map(|&x| reads(&h, AsOf::Tx(x))).collect();
    assert_eq!(before, after);
}

/* ---------- Compaction is clamped by open views ---------- */

// @tg: verifies:: [[openspec:store#Compaction is clamped by open views#Open historical view holds the horizon back]] {level: integration}
// @tg: verifies:: [[openspec:store#Compaction is clamped by open views#Closing the view releases the horizon]] {level: integration}
pub fn open_view_holds_the_horizon_back<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, t2, _, t4, _] = five(&h);
    let v = h.store.view(AsOf::Tx(t2)).unwrap();
    let before = v.scan_all(&ScanPattern::default()).unwrap();
    let alice = v.get(ALICE).unwrap();
    assert!(alice.is_some());
    assert_eq!(h.store.compact(t4).unwrap().horizon, t2);
    assert_eq!(v.scan_all(&ScanPattern::default()).unwrap(), before);
    assert_eq!(v.get(ALICE).unwrap(), alice);
    drop(v);
    assert_eq!(h.store.compact(t4), Ok(Compaction { horizon: t4, removed: 1 }));
}

// @tg: verifies:: [[openspec:store#Compaction is clamped by open views#Running history scan holds the horizon back]] {level: integration}
pub fn running_history_scan_holds_the_horizon_back<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, t2, _, t4, t5] = five(&h);
    let all = HistoryPattern::default();
    let (want, _) = crate::vectors::drain_history(h.store.history(t2, t5, &all, HistoryOptions::default())).unwrap();
    assert!(want.len() >= 3);
    let mut scan = h.store.history(t2, t5, &all, HistoryOptions::default()).unwrap();
    let mut got = vec![scan.next().unwrap().unwrap()];
    assert_eq!(h.store.compact(t4).unwrap().horizon, t2);
    got.extend(scan.map(Result::unwrap));
    assert_eq!(got, want);
}

/* ---------- History scans and the horizon (add-query-engine) ---------- */

// @tg: verifies:: [[openspec:store#History scans below the horizon#Range below the horizon]] {level: integration}
pub fn history_range_below_the_horizon<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, t2, t3, _, t5] = five(&h);
    let all = HistoryPattern::default();
    assert!(h.store.history(t2, t5, &all, HistoryOptions::default()).is_ok(), "a store never compacted");
    h.store.compact(t3).unwrap();
    let r = h.store.history(t2, t5, &all, HistoryOptions::default()).map(|_| ());
    assert_eq!(r, Err(StoreError::CompactedView { asked: t2, horizon: t3 }));
    assert!(h.store.history(t3, t5, &all, HistoryOptions::default()).is_ok());
}

// @tg: verifies:: [[openspec:store#History scans hold their range#Held history scan clamps compaction]] {level: integration}
pub fn held_history_scan_clamps_compaction<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, t2, _, t4, t5] = five(&h);
    let all = HistoryPattern::default();
    let (want, _) = crate::vectors::drain_history(h.store.history(t2, t5, &all, HistoryOptions::default())).unwrap();
    let (page, cursor) =
        crate::vectors::drain_history(h.store.history(t2, t5, &all, HistoryOptions { limit: 1, after: None })).unwrap();
    assert_eq!(page.len(), 1);
    let cursor = cursor.expect("a cursor");
    assert!(h.store.compact(t4).unwrap().horizon <= t2);
    let (rest, _) =
        crate::vectors::drain_history(h.store.history(t2, t5, &all, HistoryOptions { limit: HISTORY_LIMIT, after: Some(cursor) }))
            .unwrap();
    assert_eq!([page, rest].concat(), want);
}

/* ---------- Compaction is atomic ---------- */

// @tg: verifies:: [[openspec:store#Compaction is atomic#Compaction waits for no writer]] {level: integration}
pub fn compaction_waits_for_no_writer<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [.., t4, _] = five(&h);
    let n = versions(&h);
    let tx = h.store.write().unwrap();
    assert_eq!(h.store.compact(t4), Err(StoreError::WriteBusy));
    drop(tx);
    assert_eq!(versions(&h), n);
    assert_eq!(h.store.horizon(), MIN_TIMESTAMP);
}

// @tg: verifies:: [[openspec:store#Compaction is atomic#Readers during compaction]] {level: integration}
pub fn readers_during_compaction<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, t2, t3, t4, _] = five(&h);
    let before = (reads(&h, AsOf::Now), reads(&h, AsOf::Tx(t4)));
    let done = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|s| {
        s.spawn(|| {
            for t in [t2, t3, t4] {
                h.store.compact(t).unwrap();
            }
            done.store(true, std::sync::atomic::Ordering::SeqCst);
        });
        let mut rounds = 0;
        while !done.load(std::sync::atomic::Ordering::SeqCst) || rounds < 3 {
            assert_eq!((reads(&h, AsOf::Now), reads(&h, AsOf::Tx(t4))), before, "a view saw a mix");
            rounds += 1;
        }
    });
    assert_eq!(h.store.horizon(), t4);
}

// @tg: verifies:: [[openspec:store#Compaction is atomic#Writer during an explicit compaction]] {level: integration}
pub fn writer_during_an_explicit_compaction<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [.., t4, _] = five(&h);
    let done = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|s| {
        s.spawn(|| {
            for _ in 0..200 {
                match h.store.compact(t4) {
                    Ok(c) => assert_eq!(c.horizon, t4),
                    Err(e) => assert_eq!(e, StoreError::WriteBusy, "only the writer can refuse compaction"),
                }
            }
            done.store(true, std::sync::atomic::Ordering::SeqCst);
        });
        while !done.load(std::sync::atomic::Ordering::SeqCst) {
            match h.store.write() {
                Ok(tx) => drop(tx),
                Err(e) => assert_eq!(e, StoreError::WriteBusy, "a writer during compaction is refused, not blocked"),
            }
        }
    });
    assert!(h.store.write().is_ok(), "once compaction returns a write transaction opens");
}

/* ---------- Opening a view does not race with compaction ---------- */

// @tg: verifies:: [[openspec:store#Opening a view does not race with compaction#View above the pending horizon does not wait]] {level: integration}
pub fn view_above_the_pending_horizon_does_not_wait<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let [_, _, t3, t4, _] = five(&h);
    let bob = h.get(AsOf::Tx(t4), BOB);
    assert!(bob.is_some());
    let done = std::sync::atomic::AtomicBool::new(false);
    let mut slowest = std::time::Duration::ZERO;
    std::thread::scope(|s| {
        s.spawn(|| {
            for _ in 0..200 {
                let _ = h.store.compact(t3);
            }
            done.store(true, std::sync::atomic::Ordering::SeqCst);
        });
        while !done.load(std::sync::atomic::Ordering::SeqCst) {
            let start = std::time::Instant::now();
            let v = h.store.view(AsOf::Tx(t4)).expect("a view above the pending horizon opens");
            slowest = slowest.max(start.elapsed());
            assert_eq!(v.get(BOB).unwrap(), bob);
        }
    });
    assert!(slowest < std::time::Duration::from_secs(1), "a view above the pending horizon waited {slowest:?}");
}

/* ---------- Compaction keeps the graph well-formed ---------- */

/// t1: Person, name and alice; t2: alice's name Link; t4: alice retracted (the
/// cascade retracts the Link); t5, when `later`: bob.
fn named_alice<S: Store>(h: &Harness<S>, later: bool) -> Vec<Timestamp> {
    let mut ts = vec![
        h.commit(&[atom(PERSON, p::ROOT, p::TYPE), atom(NAME, p::ROOT, p::ATTRIBUTE), atom(ALICE, p::ROOT, PERSON)], 10),
        h.commit(&[link(ALICE_NAME, NAME, ALICE, Term::Val(Value::str("Alice")), None)], 20),
        h.commit(&[Op::Retract(ALICE)], 40),
    ];
    if later {
        ts.push(h.commit(&[atom(BOB, p::ROOT, PERSON)], 50));
    }
    ts.into_iter().map(|r| r.unwrap().tx).collect()
}

// @tg: verifies:: [[openspec:store#Compaction keeps the graph well-formed#Retained links keep their endpoints]] {level: integration}
pub fn retained_links_keep_their_endpoints<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let ts = named_alice(&h, false);
    let t3 = ts[1] + 1;
    assert!(t3 < ts[2]);
    assert_eq!(h.store.compact(t3), Ok(Compaction { horizon: t3, removed: 0 }));
    let name = h.get(AsOf::Tx(t3), ALICE_NAME).expect("the name Link is retained");
    assert_eq!(name.link.map(|(s, _)| s), Some(ALICE));
    assert!(h.get(AsOf::Tx(t3), ALICE).is_some(), "its subject is retained");
}

// @tg: verifies:: [[openspec:store#Compaction keeps the graph well-formed#Removal follows the cascade]] {level: integration}
pub fn removal_follows_the_cascade<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let ts = named_alice(&h, true);
    let t5 = ts[3];
    let n = versions(&h);
    assert_eq!(h.store.compact(t5), Ok(Compaction { horizon: t5, removed: 2 }));
    assert_eq!(versions(&h), n - 2);
    let all = HistoryPattern::default();
    let (events, _) = crate::vectors::drain_history(h.store.history(t5, t5 + 1, &all, HistoryOptions::default())).unwrap();
    assert!(events.iter().all(|ev| ev.element.id != ALICE && ev.element.id != ALICE_NAME), "{events:?}");
}

/* ---------- Commits after compaction ---------- */

// @tg: verifies:: [[openspec:store#Commits after compaction#Accepted delta is accepted after compaction]] {level: integration}
pub fn accepted_delta_is_accepted_after_compaction<S: Store>(make: Make<S>) {
    let (a, b) = (Harness::new(make), Harness::new(make));
    let ts = seven(&a);
    assert_eq!(seven(&b), ts);
    let last = *ts.last().unwrap();
    b.store.compact(last).unwrap();
    let d = vec![
        Op::Retract(BOB),
        atom(Id(70_040), Id(70_004), PERSON),
        link(Id(70_041), p::MEMBERSHIP, Id(70_004), Term::Ref(CAROL), None),
    ];
    let ra = a.commit(&d, last + 50).unwrap();
    let rb = b.commit(&d, last + 50).unwrap();
    assert_eq!(ra, rb);
}

// @tg: verifies:: [[openspec:store#Commits after compaction#Removed id is forgotten]] {level: integration}
pub fn removed_id_is_forgotten<S: Store>(make: Make<S>) {
    let (team42, team43, x) = (Id(70_042), Id(70_043), Id(70_044));
    let history = |h: &Harness<S>| -> Timestamp {
        h.commit(&[atom(PERSON, p::ROOT, p::TYPE), atom(team42, p::ROOT, p::CONTEXT), atom(team43, p::ROOT, p::CONTEXT), atom(x, team42, PERSON)], 10)
            .unwrap();
        h.commit(&[Op::Retract(x)], 20).unwrap();
        h.commit(&[atom(BOB, p::ROOT, PERSON)], 30).unwrap().tx
    };
    let again = [atom(x, team43, PERSON)];
    let before = Harness::new(make);
    history(&before);
    let vs = before.commit(&again, 40).unwrap_err();
    assert!(vs.iter().any(|v| v.rule == "no-update"), "{vs:?}");
    let after = Harness::new(make);
    let t3 = history(&after);
    after.store.compact(t3).unwrap();
    after.commit(&again, 40).unwrap();
    assert_eq!(after.get(AsOf::Now, x).map(|e| e.home), Some(team43));
}

// @tg: verifies:: [[openspec:store#Commits after compaction#Key marks unfreeze when every instance is removed]] {level: integration}
pub fn key_marks_unfreeze_when_every_instance_is_removed<S: Store>(make: Make<S>) {
    let (money, amount, shop, mark) = (Id(70_050), Id(70_051), Id(70_052), Id(70_053));
    let history = |h: &Harness<S>| -> Timestamp {
        let hash = h.store.write().unwrap().hash();
        let e = KeyEntry { ty: amount, object: Term::Val(Value::dec(5, 0)), subs: vec![] };
        let m = content_id(hash, shop, money, std::slice::from_ref(&e));
        let kl = key_link_id(hash, m, &e);
        h.commit(
            &[
                atom(money, p::ROOT, p::TYPE),
                atom(amount, p::ROOT, p::ATTRIBUTE),
                atom(shop, p::ROOT, p::CONTEXT),
                link(mark, p::KEY, money, Term::Ref(amount), None),
            ],
            10,
        )
        .unwrap();
        h.commit(
            &[
                Op::Assert(NewElement { id: m, home: shop, ty: money, link: None, valid: None }),
                Op::Assert(NewElement { id: kl, home: shop, ty: amount, link: Some((m, e.object.clone())), valid: None }),
            ],
            15,
        )
        .unwrap();
        h.commit(&[Op::Retract(m)], 20).unwrap();
        h.commit(&[atom(PERSON, p::ROOT, p::TYPE)], 30).unwrap().tx
    };
    let before = Harness::new(make);
    history(&before);
    let vs = before.commit(&[Op::Retract(mark)], 40).unwrap_err();
    assert!(vs.iter().any(|v| v.rule == "key-mark"), "{vs:?}");
    let after = Harness::new(make);
    let t3 = history(&after);
    after.store.compact(t3).unwrap();
    after.commit(&[Op::Retract(mark)], 40).unwrap();
}

/// The tests of this module, for [`crate::suite::run_all`].
pub fn tests<S: Store>() -> Vec<(&'static str, crate::suite::Test<S>)> {
    vec![
        ("future_horizon_is_refused", future_horizon_is_refused::<S>),
        ("horizon_never_decreases", horizon_never_decreases::<S>),
        ("retracted_history_below_the_horizon_is_removed", retracted_history_below_the_horizon_is_removed::<S>),
        ("versions_closed_after_the_horizon_are_kept", versions_closed_after_the_horizon_are_kept::<S>),
        ("live_versions_are_never_removed", live_versions_are_never_removed::<S>),
        ("compaction_keeps_the_last_commit_time", compaction_keeps_the_last_commit_time::<S>),
        ("retracted_element_survives_until_compaction_passes_it", retracted_element_survives_until_compaction_passes_it::<S>),
        ("tx_view_below_the_horizon_is_refused", tx_view_below_the_horizon_is_refused::<S>),
        ("bitemporal_view_below_the_horizon_is_refused", bitemporal_view_below_the_horizon_is_refused::<S>),
        ("view_at_the_horizon_opens", view_at_the_horizon_opens::<S>),
        ("views_after_the_horizon_are_unchanged", views_after_the_horizon_are_unchanged::<S>),
        ("second_compaction_removes_nothing", second_compaction_removes_nothing::<S>),
        ("open_view_holds_the_horizon_back", open_view_holds_the_horizon_back::<S>),
        ("running_history_scan_holds_the_horizon_back", running_history_scan_holds_the_horizon_back::<S>),
        ("history_range_below_the_horizon", history_range_below_the_horizon::<S>),
        ("held_history_scan_clamps_compaction", held_history_scan_clamps_compaction::<S>),
        ("compaction_waits_for_no_writer", compaction_waits_for_no_writer::<S>),
        ("readers_during_compaction", readers_during_compaction::<S>),
        ("writer_during_an_explicit_compaction", writer_during_an_explicit_compaction::<S>),
        ("view_above_the_pending_horizon_does_not_wait", view_above_the_pending_horizon_does_not_wait::<S>),
        ("retained_links_keep_their_endpoints", retained_links_keep_their_endpoints::<S>),
        ("removal_follows_the_cascade", removal_follows_the_cascade::<S>),
        ("accepted_delta_is_accepted_after_compaction", accepted_delta_is_accepted_after_compaction::<S>),
        ("removed_id_is_forgotten", removed_id_is_forgotten::<S>),
        ("key_marks_unfreeze_when_every_instance_is_removed", key_marks_unfreeze_when_every_instance_is_removed::<S>),
    ]
}
