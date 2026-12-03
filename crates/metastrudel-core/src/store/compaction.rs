//! The retention target (design D11): the Rust twin of `Retention.target` in
//! `lean/Metastrudel/Compaction.lean`. A retention policy is store
//! configuration, not a kernel rule, so it lives here and not in `kernel`.

use super::durable::RetentionPolicy;
use crate::kernel::retained;
use crate::types::{Element, Timestamp, MIN_TIMESTAMP};
use std::time::Duration;

/// A duration in microseconds, saturating.
pub fn micros(d: Duration) -> Timestamp {
    i64::try_from(d.as_micros()).unwrap_or(i64::MAX)
}

/// The distinct transaction starts and ends at or after `h`, newest first: the
/// commit times a store still knows (`commitTimes`).
pub fn commit_times(h: Timestamp, g: &[Element]) -> Vec<Timestamp> {
    let mut ts: Vec<Timestamp> = g
        .iter()
        .filter(|e| retained(h, e))
        .flat_map(|e| std::iter::once(e.tx.start).chain(e.tx.end))
        .filter(|&t| t >= h)
        .collect();
    ts.sort_unstable_by(|a, b| b.cmp(a));
    ts.dedup();
    ts
}

/// The target of a policy run (`Retention.target`): the duration rule's
/// `max(MIN, min(now, last) − keep_for)` (a saturating subtraction), the commit-count rule's N-th newest
/// commit time (`MIN` when there are fewer), the lesser of the two when both
/// are set, `MIN` when neither is; then never after `last`. `commit_times` are
/// the store's commit times at or after its horizon, newest first.
// @tg: implements:: [[openspec:persistence#Retention target]]
pub fn retention_target(p: &RetentionPolicy, now: Timestamp, last: Timestamp, commit_times: &[Timestamp]) -> Timestamp {
    let by_time = p.keep_for.map(|d| now.min(last).saturating_sub(micros(d)));
    let by_count = p
        .keep_commits
        .map(|n| commit_times.get((n as usize).saturating_sub(1)).copied().unwrap_or(MIN_TIMESTAMP));
    let t = match (by_time, by_count) {
        (None, None) => MIN_TIMESTAMP,
        (Some(a), None) => a,
        (None, Some(b)) => b,
        (Some(a), Some(b)) => a.min(b),
    };
    t.min(last)
}

/// Whether a run at clock `now` is skipped as `ClockAhead`: the reading is
/// after the last commit by more than the policy's maximum skew (`Db.retain`).
// @tg: implements:: [[openspec:persistence#Clock far ahead skips the run]]
pub fn clock_ahead(p: &RetentionPolicy, now: Timestamp, last: Timestamp) -> bool {
    now.saturating_sub(last) > micros(p.max_clock_skew)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prelude as pr;
    use crate::types::{Id, Interval};

    const S: Timestamp = 1_000_000;

    fn node(n: u128, start: Timestamp, end: Option<Timestamp>) -> Element {
        Element { id: Id(n), home: pr::ROOT, ty: pr::NODE, link: None, valid: Interval::ALWAYS, tx: Interval::new(start, end) }
    }
    fn keep_for(s: u64) -> RetentionPolicy {
        RetentionPolicy { keep_for: Some(Duration::from_secs(s)), ..Default::default() }
    }
    fn keep_commits(n: u32) -> RetentionPolicy {
        RetentionPolicy { keep_commits: Some(n), ..Default::default() }
    }
    fn run(p: &RetentionPolicy, now: Timestamp, g: &[Element]) -> (Timestamp, Vec<Element>) {
        let last = crate::kernel::last_tx(g);
        let h = retention_target(p, now, last, &commit_times(MIN_TIMESTAMP, g));
        (h, g.iter().filter(|e| retained(h, e)).cloned().collect())
    }

    // @tg: verifies:: [[openspec:persistence#Retention target#Duration rule]] {level: unit}
    #[test]
    fn duration_rule() {
        let alice = node(1, 10 * S, Some(50 * S));
        let bob = node(2, 50 * S, Some(100 * S));
        let (h, kept) = run(&keep_for(30), 105 * S, &[alice.clone(), bob.clone()]);
        assert_eq!(h, 70 * S);
        assert!(!kept.contains(&alice) && kept.contains(&bob));
    }

    // @tg: verifies:: [[openspec:persistence#Retention target#Commit-count rule]] {level: unit}
    #[test]
    fn commit_count_rule() {
        let alice = node(1, 1, Some(3));
        let g = vec![alice.clone(), node(2, 2, None), node(3, 4, None), node(4, 5, None)];
        let (h, kept) = run(&keep_commits(2), 6, &g);
        assert_eq!(h, 4);
        assert!(!kept.contains(&alice));
        // a view as of t4 still sees what it saw
        assert_eq!(crate::kernel::view(&kept, crate::types::AsOf::Tx(4)), crate::kernel::view(&g, crate::types::AsOf::Tx(4)));
    }

    // @tg: verifies:: [[openspec:persistence#Retention target#Both rules keep the longer history]] {level: unit}
    #[test]
    fn both_rules_keep_the_longer_history() {
        let g = vec![node(1, 10 * S, None), node(2, 50 * S, None), node(3, 100 * S, None)];
        let p = RetentionPolicy { keep_for: Some(Duration::from_secs(30)), keep_commits: Some(2), ..Default::default() };
        assert_eq!(run(&p, 105 * S, &g).0, 50 * S);
    }

    // @tg: verifies:: [[openspec:persistence#Retention target#Target never passes the last commit]] {level: unit}
    #[test]
    fn target_never_passes_the_last_commit() {
        let g = vec![node(1, 10 * S, Some(100 * S))];
        let (h, _) = run(&keep_commits(1), 500 * S, &g);
        assert_eq!(h, 100 * S);
        assert!(h <= crate::kernel::last_tx(&g), "no future horizon");
    }

    // @tg: verifies:: [[openspec:persistence#Retention target#Clock jump does not move the duration target]] {level: unit}
    #[test]
    fn clock_jump_does_not_move_the_duration_target() {
        let alice = node(1, 10 * S, Some(80 * S));
        let g = vec![alice.clone(), node(2, 100 * S, None)];
        assert_eq!(run(&keep_for(30), 105 * S, &g).0, 70 * S);
        let (h, kept) = run(&keep_for(30), 1_000 * S, &g);
        assert_eq!(h, 70 * S);
        assert!(kept.contains(&alice));
    }

    // @tg: verifies:: [[openspec:persistence#Clock far ahead skips the run#Clock far ahead skips the run]] {level: unit}
    #[test]
    fn clock_far_ahead_skips_the_run() {
        let p = keep_for(30);
        assert!(clock_ahead(&p, 100 * S + 7_200 * S, 100 * S));
        assert!(!clock_ahead(&p, 100 * S + 3_600 * S, 100 * S), "exactly the skew still runs");
    }

    #[test]
    fn keep_all_targets_the_minimum() {
        assert_eq!(retention_target(&RetentionPolicy::default(), 5, 5, &[5, 1]), MIN_TIMESTAMP);
        assert_eq!(retention_target(&keep_for(1), MIN_TIMESTAMP + 3, MIN_TIMESTAMP + 3, &[]), MIN_TIMESTAMP);
    }

    #[test]
    fn invalid_policies_are_refused() {
        use super::super::durable::OpenError;
        assert_eq!(keep_commits(0).validate(), Err(OpenError::InvalidRetention { field: "keep_commits" }));
        assert_eq!(keep_for(0).validate(), Err(OpenError::InvalidRetention { field: "keep_for" }));
        assert_eq!(RetentionPolicy::default().validate(), Ok(()));
    }
}
