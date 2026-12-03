//! The FastChecker on the in-memory store (add-typing tasks 9.2 and 9.3):
//! a store alternating the no-op Checker and the FastChecker (ADR 0080), and
//! the rule-table cache across commits it was not told about and across
//! stores (design D9). Verdicts are compared with a fresh FastChecker's.

use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{self, Delta, Op};
use metastrudel_core::*;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_mem::MemStore;
use metastrudel_types::fixture::*;
use metastrudel_types::{affected, Cv, FastChecker};
use std::cell::RefCell;

type H = Harness<MemStore>;

fn store() -> H {
    Harness::new(&|clock| <MemStore as OpenStore>::open(clock, blake3))
}

type V = (String, Vec<u128>, Option<u128>);

fn vs(r: Result<CommitResult, Vec<Violation>>) -> Vec<V> {
    match r {
        Ok(_) => vec![],
        Err(v) => v
            .iter()
            .map(|x| {
                (
                    x.rule.name().to_string(),
                    x.elements.iter().map(|i| i.0).collect(),
                    x.context.map(|c| c.0),
                )
            })
            .collect(),
    }
}

fn v(r: &str, es: &[u128], ctx: Option<u128>) -> V {
    (r.to_string(), es.to_vec(), ctx)
}

/// Commit `steps` in order at `clock(i)`, each with its Checker; every commit must succeed.
fn given(h: &H, steps: &[(Delta, &dyn Checker)]) {
    for (i, (d, c)) in steps.iter().enumerate() {
        h.commit_with(d, clock(i), *c)
            .unwrap_or_else(|e| panic!("given commit {i} failed: {e:?}"));
    }
}

/// The verdict of a fresh FastChecker on `d`, which must not be accepted
/// (a rejected commit writes nothing, so the store is unchanged).
fn fresh_rejects(h: &H, d: &[Op], at: Timestamp) -> Vec<V> {
    let r = vs(h.commit_with(d, at, &FastChecker::new()));
    assert!(!r.is_empty(), "the fresh FastChecker accepted {d:?}");
    r
}

/// Records, for each check, the last checker the view reports and the affected set.
struct Spy<'a> {
    inner: &'a FastChecker,
    seen: RefCell<Vec<(Option<String>, Vec<Id>)>>,
}

impl Checker for Spy<'_> {
    fn name(&self) -> &str {
        self.inner.name()
    }
    fn check_delta(&self, view: &PostDeltaView<'_>, delta: &Delta) -> Vec<Violation> {
        self.seen.borrow_mut().push((
            view.last_checker().map(str::to_string),
            affected(&Cv::of(view.candidate())),
        ));
        self.inner.check_delta(view, delta)
    }
    fn committed(&self, notice: &CommitNotice) {
        self.inner.committed(notice)
    }
}

fn two_owner_links(ctx: u128) -> Delta {
    vec![
        link(73360, ctx, OWNER, OWNS7, r(ALICE)),
        link(73361, ctx, OWNER, OWNS7, r(BOB)),
    ]
}

/* ---------- FastChecker in Rust ---------- */

// @tg: verifies:: [[openspec:typing#FastChecker in Rust#Plugged into commit]] {level: integration}
#[test]
fn plugged_into_commit() {
    let h = store();
    let fc = FastChecker::new();
    given(&h, &[(fixture(), &fc), (vec![card11(), conf42()], &fc)]);
    let r = h.commit_with(&two_owner_links(TEAM42), clock(2), &fc);
    let Err(vs) = r else { panic!("accepted") };
    assert_eq!(vs.len(), 1);
    assert_eq!(vs[0].source, Source::Checker("fast".into()));
    assert_eq!(vs[0].rule, Rule::Typing(TypingRuleId::Card));
    assert_eq!(vs[0].elements, vec![Id(OWNS7), Id(72002)]);
    assert_eq!(vs[0].context, Some(Id(TEAM42)));
    assert!(h.get(AsOf::Now, Id(73360)).is_none() && h.get(AsOf::Now, Id(73361)).is_none());
}

/* ---------- Full check after another checker's commit (task 9.3) ---------- */

/// `noopRun` of FastCheck.lean on a store: the fixture and Team's `owner card
/// 1..1` with team42 conforming, by the FastChecker; two owner Links from
/// owns#7 in team42 by the no-op Checker.
fn noop_run(h: &H, fc: &dyn Checker) {
    given(
        h,
        &[
            (fixture(), fc),
            (vec![card11(), conf42()], fc),
            (two_owner_links(TEAM42), &NoopChecker),
        ],
    );
}

// @tg: verifies:: [[openspec:typing#Full check after another checker's commit#Violations left by a no-op commit are found]] {level: integration}
#[test]
fn violations_left_by_a_noop_commit_are_found() {
    let h = store();
    let fc = FastChecker::new();
    noop_run(&h, &fc);
    let carol = [atom(73362, TEAM7, PERSON)];
    let expected = vec![v("card", &[OWNS7, 72002], Some(TEAM42))];
    assert_eq!(vs(h.commit_with(&carol, clock(3), &fc)), expected);
    assert_eq!(fresh_rejects(&h, &carol, clock(3)), expected);
    // The same delta judged only on its affected set (team7) would pass.
    let c = kernel::mk_cand(blake3, &h.store_versions(), &carol, clock(3));
    assert_eq!(affected(&Cv::of(&c)), vec![Id(TEAM7)]);
}

// @tg: verifies:: [[openspec:typing#Full check after another checker's commit#Back to incremental checking]] {level: integration}
#[test]
fn back_to_incremental_checking() {
    let h = store();
    let fc = FastChecker::new();
    let spy = Spy {
        inner: &fc,
        seen: RefCell::new(vec![]),
    };
    noop_run(&h, &spy);
    // The repair: a FastChecker commit after the no-op commit runs a full check.
    h.commit_with(&[retract(73361)], clock(3), &spy)
        .expect("repair accepted");
    assert_eq!(spy.seen.borrow().last().unwrap().0.as_deref(), Some("none"));
    // dave in team7: incremental again, on the affected set only.
    h.commit_with(&[atom(73363, TEAM7, PERSON)], clock(4), &spy)
        .expect("dave accepted");
    let seen = spy.seen.borrow();
    let (last, aff) = seen.last().unwrap();
    assert_eq!(last.as_deref(), Some("fast"));
    assert_eq!(aff, &vec![Id(TEAM7)]);
    // The no-op Checker again, then the FastChecker checks the whole graph once more.
    drop(seen);
    h.commit_with(
        &[link(73364, TEAM42, OWNER, OWNS7, r(BOB))],
        clock(5),
        &NoopChecker,
    )
    .expect("no-op commit");
    let r = vs(h.commit_with(&[atom(73365, TEAM7, PERSON)], clock(6), &spy));
    assert_eq!(r, vec![v("card", &[OWNS7, 72002], Some(TEAM42))]);
    assert_eq!(spy.seen.borrow().last().unwrap().0.as_deref(), Some("none"));
}

/* ---------- Rule table cache (task 9.2) ---------- */

/// The fixture, team42 conforming to Team and a Person in team42, each by
/// `fc`: Team's signature view is then cached at the last commit.
fn cached_team(h: &H, fc: &FastChecker) {
    given(
        h,
        &[
            (fixture(), fc),
            (vec![conf42()], fc),
            (vec![atom(73400, TEAM42, PERSON)], fc),
        ],
    );
    let info = fc.cache_info().unwrap();
    assert!(
        info.sigs.contains(&Id(TEAM)),
        "Team's view is cached: {info:?}"
    );
    assert_eq!(info.tag.map(|t| t.1), Some(Some(clock(2))));
}

/// `owner card 0..1` in Team.
fn card01() -> Op {
    link(73401, TEAM, 16, OWNER, str("0..1"))
}

// @tg: verifies:: [[openspec:typing#Rule table cache#Commit the cache did not see]] {level: integration}
#[test]
fn commit_the_cache_did_not_see() {
    for foreign in ["none", "other fast"] {
        let h = store();
        let fc = FastChecker::new();
        cached_team(&h, &fc);
        let clears = fc.cache_info().unwrap().clears;
        // t2: Team's rules change in a commit this FastChecker is not told about.
        let other = FastChecker::new();
        let chk: &dyn Checker = if foreign == "none" {
            &NoopChecker
        } else {
            &other
        };
        h.commit_with(&[card01()], clock(3), chk)
            .expect("rule change");
        let d = two_owner_links(TEAM42);
        let expected = vec![v("card", &[OWNS7, 73401], Some(TEAM42))];
        assert_eq!(fresh_rejects(&h, &d, clock(4)), expected, "{foreign}");
        assert_eq!(vs(h.commit_with(&d, clock(4), &fc)), expected, "{foreign}");
        let info = fc.cache_info().unwrap();
        assert!(
            info.clears > clears,
            "{foreign}: the cache was rebuilt: {info:?}"
        );
        assert_eq!(info.tag.map(|t| t.1), Some(Some(clock(3))), "{foreign}");
    }
}

// @tg: verifies:: [[openspec:typing#Rule table cache#One checker shared by two stores]] {level: integration}
#[test]
fn one_checker_shared_by_two_stores() {
    let a = store();
    let fc = FastChecker::new();
    cached_team(&a, &fc);
    // Store B, created separately: its last commit is also at clock(2), and its Team has `owner card 0..1`.
    let b = store();
    let other = FastChecker::new();
    given(
        &b,
        &[
            (fixture(), &other),
            (vec![conf42(), card01()], &other),
            (vec![atom(73400, TEAM42, PERSON)], &other),
        ],
    );
    assert_eq!(a.store.last_commit(), b.store.last_commit());
    let clears = fc.cache_info().unwrap().clears;
    let d = two_owner_links(TEAM42);
    let expected = vec![v("card", &[OWNS7, 73401], Some(TEAM42))];
    assert_eq!(fresh_rejects(&b, &d, clock(3)), expected);
    assert_eq!(vs(b.commit_with(&d, clock(3), &fc)), expected);
    let info = fc.cache_info().unwrap();
    assert!(info.clears > clears, "the cache was cleared: {info:?}");
    let a_id = a.store.write().expect("writer free").store_id();
    let b_id = b.store.write().expect("writer free").store_id();
    assert_ne!(a_id, b_id);
    assert_eq!(info.tag.map(|t| t.0), Some(b_id));
    // Back on store A, the same delta is accepted (Team has no rule there).
    assert_eq!(vs(a.commit_with(&d, clock(3), &fc)), vec![]);
}

// @tg: verifies:: [[openspec:typing#Rule table cache#Rule change invalidates the cached table]] {level: integration}
#[test]
fn rule_change_invalidates_the_cached_table() {
    let h = store();
    let fc = FastChecker::new();
    cached_team(&h, &fc);
    h.commit_with(&[card01()], clock(3), &fc)
        .expect("rule change");
    let info = fc.cache_info().unwrap();
    assert!(
        !info.sigs.contains(&Id(TEAM)),
        "Team's view was evicted: {info:?}"
    );
    assert!(info.evictions > 0);
    let d = two_owner_links(TEAM42);
    assert_eq!(
        vs(h.commit_with(&d, clock(4), &fc)),
        vec![v("card", &[OWNS7, 73401], Some(TEAM42))]
    );
}

/// Every version of a harness's store, as the kernel reads them.
trait Versions {
    fn store_versions(&self) -> Vec<Element>;
}

impl Versions for H {
    fn store_versions(&self) -> Vec<Element> {
        let tx = self.store.write().expect("writer free");
        tx.snapshot().unwrap()
    }
}
