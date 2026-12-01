---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Compaction removes history below a horizon, and views below it are refused

Compaction removes exactly the versions whose transaction interval ended before a horizon, and a store refuses views at transaction times below that horizon.

When compaction runs, and to which horizon, is decided by the retention policy of [ADR 0087](0087-retention-policy.md), which was split out of this record on 2026-12-01 and calls the same `compact(horizon)`.

## Context and Problem Statement

Retraction only closes transaction intervals ([ADR 0008](0008-immutable-elements.md), [ADR 0024](0024-retraction-policy.md)), so a store grows with every retract and re-assert, and the index bound counts that history.

The M0 store contract left physical removal "to a separate compaction process, outside this contract". Durable stores (M5) need that process, and it must not break the promise that past as-of reads are stable ([ADR 0023](0023-bitemporal-time-model.md)): a read that returns a different answer because history was removed is worse than a read that is refused.

## Considered Options

The options weighed, each with the reason it won or lost. They answer what compaction removes; what triggers it is [ADR 0087](0087-retention-policy.md).

<option id="horizon-refuses-views" outcome="chosen">

A store has a compaction horizon, a transaction time that starts at the minimum timestamp and never decreases. Compacting to a horizon h (at most the last commit's transaction time) removes every version whose transaction interval is closed and ends before h, and nothing else; a version closed exactly at h stays, so every assert and retract at or after h stays recorded and the last commit's transaction time stays in the graph. Opening a view whose transaction time is below the horizon fails with a compacted-view error. A version visible at any transaction time t ≥ h has a transaction end after t, hence not before h, so every view the store still opens returns what it returned before compaction. The horizon is clamped to the earliest transaction time of any open view, so no open view loses a version it can see. Compaction takes the writer, is not a commit, takes no transaction time, and keeps the last commit's transaction time.

</option>

<option id="per-element-retention" outcome="rejected">

Remove individual retracted Elements chosen by age or by type. Views at any past time would then return partial results with no error, and whether a view is complete would depend on which Elements it touches.

</option>

<option id="valid-time-horizon" outcome="rejected">

Remove versions whose valid interval ended before a horizon. Valid time is the client's and need not relate to when anything was recorded, so a transaction-time view after the horizon could lose a version it shows.

</option>

<option id="archive-tier" outcome="rejected">

Move history to a cold archive instead of removing it, and keep serving old views from there. It keeps every view, but it needs a second storage format, and M5 has no requirement for it. It stays possible later: an archive can be written before compaction runs.

</option>


## Decision Outcome

Chosen option: "horizon-refuses-views". A view is either answered exactly as before compaction or refused; there is no third outcome.

The horizon is store state and is recorded atomically with the removal it permits.

**Amendment (2026-12-01).** Opening a view and compacting must not race. Compaction, under the writer, first publishes a pending horizon (the requested one), then reads the view registry, narrows the pending horizon to h' by the open views, removes, and only then publishes h' as the horizon and clears the pending one. A view (and a history scan, by its range start) registers its transaction time first, then re-checks: below the horizon it deregisters and is refused; below a pending horizon it waits until the compaction ends and checks again. Either compaction's registry read sees the view and clamps to it, or the view sees the pending horizon and waits, so the third outcome stays impossible. The retention policy that used to be part of this record is now [ADR 0087](0087-retention-policy.md).

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The law "views at or above the horizon are unchanged by compaction" is a filter lemma in Lean, provable in a few lines, and every store can be tested differentially against it.

</consequence>

<consequence kind="bad">

Compaction is all-or-nothing in time: history before the horizon is gone for every Element, including ones the client still cares about. A client that needs some history kept must copy it out first.

</consequence>

<consequence kind="risk">

A long-lived historical view holds the horizon back, so a forgotten view stops compaction from reclaiming anything. The compaction result reports the horizon actually reached, so callers can see it.

</consequence>


## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0024-retraction-policy]] {since: "2026-12-01", note: "only compaction removes versions"}
- amends:: [[tg.md/adr/0023-bitemporal-time-model]] {since: "2026-12-01", note: "views below the compaction horizon are refused, like views after the last commit"}
- amends:: [[tg.md/adr/0026-store-isolation]] {since: "2026-12-01", note: "compaction takes the writer and is clamped by open views; the policy run's waiting writer is ADR 0087"}
- motivated_by:: [[tg.md/adr/0008-immutable-elements]] {weight: primary}
- motivated_by:: [[concept-model#Concept model#Assert and retract]] {weight: secondary}
