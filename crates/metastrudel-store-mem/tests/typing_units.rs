//! Unit checks of `metastrudel-types` that no vector reaches (add-typing task
//! 10.5): the sort keys of External Obligations against Lean's `termK` and
//! `Obligation.key`, the rule-table cache's handling of a commit notice that
//! does not match its pending check, the uncached FastChecker, and the
//! fixture clock.

use metastrudel_core::identity::blake3;
use metastrudel_core::store::{CommitNotice, CommitResult, StoreId};
use metastrudel_core::*;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_mem::MemStore;
use metastrudel_types::fast::{obligation_key, term_k, KInt};
use metastrudel_types::fixture::*;
use metastrudel_types::{ExtMode, FastChecker, Obligation, RuleCache};

fn n(x: u128) -> KInt {
    KInt::Nat(x)
}

/// `termK` of `Graph.lean`: `[0, id]` for a Ref, `1 :: valueK v` for a Value,
/// with `bytesK` length-prefixed and integers compared as integers.
#[test]
fn term_keys_follow_lean() {
    assert_eq!(term_k(&r(7)), vec![n(0), n(7)]);
    assert_eq!(term_k(&int(0)), vec![n(1), n(1), n(0)]);
    assert_eq!(term_k(&int(3)), vec![n(1), n(1), n(3)]);
    assert_eq!(term_k(&int(-3)), vec![n(1), n(1), KInt::Neg(-3)]);
    assert_eq!(
        term_k(&str("ab")),
        vec![n(1), n(3), n(2), n(b'a' as u128), n(b'b' as u128)]
    );
    assert_eq!(
        term_k(&Term::Val(Value::Bool(true))),
        vec![n(1), n(0), n(1)]
    );
    // Integers order numerically: -3 < 0 < 3, and a Ref before any Value.
    let mut ks = vec![
        term_k(&int(3)),
        term_k(&int(-3)),
        term_k(&int(0)),
        term_k(&r(99)),
    ];
    ks.sort();
    assert_eq!(
        ks,
        vec![
            term_k(&r(99)),
            term_k(&int(-3)),
            term_k(&int(0)),
            term_k(&int(3))
        ]
    );
}

#[test]
fn obligation_keys_follow_lean() {
    let o = Obligation {
        pred: Id(34),
        mode: ExtMode::Offline(5),
        ctx: Id(71042),
        carrier: Id(71050),
        subject: int(-1),
        refined: Id(72900),
    };
    assert_eq!(
        obligation_key(&o),
        vec![
            n(34),
            n(1),
            n(5),
            n(71042),
            n(71050),
            n(72900),
            n(1),
            n(1),
            KInt::Neg(-1)
        ]
    );
    let c = Obligation {
        mode: ExtMode::Commit(9),
        ..o.clone()
    };
    assert_eq!(obligation_key(&c)[1..3], [n(0), n(9)]);
}

#[test]
fn cache_tag_is_set_by_begin() {
    let mut c = RuleCache::default();
    assert_eq!(c.tag(), None);
    c.begin(StoreId::from_raw(7), Some(300));
    assert_eq!(c.tag(), Some((StoreId::from_raw(7), Some(300))));
}

/// A notice that does not match the pending check (another store, same base
/// and tag) clears the cache instead of evicting only the affected entries.
#[test]
fn foreign_notice_clears_the_cache() {
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, blake3));
    let chk = FastChecker::new();
    let f = |_: &Harness<MemStore>| chk.cache_info().expect("cached checker");
    h.commit_with(&fixture(), clock(0), &chk).unwrap();
    h.commit_with(&[conf42(), card11()], clock(1), &chk)
        .unwrap();
    // A rejected check: the cache now holds Team's view and type order, pending on this store.
    let bad = [
        link(73001, TEAM42, OWNER, OWNS7, r(ALICE)),
        link(73002, TEAM42, OWNER, OWNS7, r(BOB)),
    ];
    assert!(h.commit_with(&bad, clock(2), &chk).is_err());
    let before = f(&h);
    assert!(!before.sigs.is_empty() && before.order > 0, "{before:?}");
    let base = before.tag.unwrap().1;
    let other = StoreId::from_raw(u64::MAX);
    assert_ne!(Some(other), before.tag.map(|t| t.0));
    chk.committed(&CommitNotice {
        store: other,
        base,
        result: CommitResult {
            tx: 900,
            asserted: vec![],
            retracted: vec![],
            noops: vec![],
            checker: "fast".into(),
        },
    });
    let after = f(&h);
    assert_eq!(after.clears, before.clears + 1, "{after:?}");
    assert_eq!(after.evictions, before.evictions);
    assert!(after.tables.is_empty() && after.sigs.is_empty() && after.order == 0);
    assert_eq!(after.tag, Some((other, Some(900))));
}

#[test]
fn uncached_checker_has_no_cache() {
    assert!(FastChecker::without_cache().cache_info().is_none());
    assert!(FastChecker::new().cache_info().is_some());
}

#[test]
fn fixture_clock_is_hundreds() {
    assert_eq!((clock(0), clock(1), clock(4)), (100, 200, 500));
}

/// `parseMode` reads `commit N` and `offline N` with N a decimal natural.
#[test]
fn modes_parse_naturals_only() {
    use metastrudel_types::typed::parse_mode;
    let m = |s: &str| parse_mode(&Value::str(s));
    assert_eq!(m("commit 5"), Some(ExtMode::Commit(5)));
    assert_eq!(m("offline 12"), Some(ExtMode::Offline(12)));
    assert_eq!(m("commit "), None);
    assert_eq!(m("commit x"), None);
    assert_eq!(m("commit 5x"), None);
    assert_eq!(m("offline -1"), None);
    assert_eq!(m("later 5"), None);
}

/// `modeOf` reads the one `chk:mode` Link: no other Link counts, whatever its text and place, and
/// none or two of them give `commit 0`.
// @tg: verifies:: [[openspec:certified-checking#The mode Link alone states the mode]] {level: unit}
#[test]
fn only_the_chk_mode_link_states_the_mode() {
    use metastrudel_core::kernel::Present;
    use metastrudel_core::vocab::{CHK_MODE, CHK_NOTE};
    use metastrudel_types::sig::Ps;
    use metastrudel_types::typed::mode_of;
    let ext = Id(90_001);
    let on = |id: u128, ty: Id, text: &str| Element {
        id: Id(id),
        home: Id(1),
        ty,
        link: Some((ext, str(text))),
        valid: Interval::ALWAYS,
        tx: metastrudel_core::prelude::PRELUDE_TX,
    };
    let mode = |els: Vec<Element>| mode_of(&Ps::new(&Present::new(els)), ext);
    let real = on(90_002, CHK_MODE, "offline 100");
    let note = on(90_003, CHK_NOTE, "commit 1000");
    let second = on(90_004, CHK_MODE, "commit 5");
    assert_eq!(
        mode(vec![real.clone(), note.clone()]),
        ExtMode::Offline(100)
    );
    assert_eq!(
        mode(vec![note.clone(), real.clone()]),
        ExtMode::Offline(100)
    );
    assert_eq!(mode(vec![note]), ExtMode::Commit(0));
    assert_eq!(mode(vec![real, second]), ExtMode::Commit(0));
    assert_eq!(mode(vec![on(90_002, CHK_MODE, "fast")]), ExtMode::Commit(0));
}
