---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Compaction removes history below a horizon, and views below it are refused

Compaction removes exactly the versions whose transaction interval ended before a horizon, and a store refuses views at transaction times below that horizon.

Compaction is policy-driven: a retention policy compacts a durable store in the background through the same explicit `compact(horizon)` call.

## Context and Problem Statement

Retraction only closes transaction intervals ([ADR 0008](0008-immutable-elements.md), [ADR 0024](0024-retraction-policy.md)), so a store grows with every retract and re-assert, and the index bound counts that history.

The M0 store contract left physical removal "to a separate compaction process, outside this contract". Durable stores (M5) need that process, and it must not break the promise that past as-of reads are stable ([ADR 0023](0023-bitemporal-time-model.md)): a read that returns a different answer because history was removed is worse than a read that is refused.

## Considered Options

The options weighed, each with the reason it won or lost. The first four answer what compaction removes; the last two answer what triggers it.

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

<option id="retention-policy" outcome="chosen">

Compaction is policy-driven. A durable store is opened with a retention policy: keep history for a duration, keep the last N commits, or both, checked at an interval; the default keeps everything, so nothing is removed unless a policy is configured. A background task runs the policy after each commit and at each interval: its target is the earlier of the clock reading minus the duration and the N-th newest commit time, never after the last commit, and it calls the same compaction as an explicit `compact(h)`, so the horizon never decreases and open views clamp it. It never starts while a write transaction is open, and a writer that asks while it runs waits instead of failing. Each run is one compaction, atomic and durable; `compact(h)` stays public.

</option>

<option id="manual-only" outcome="rejected">

Compact only when a caller invokes `compact(h)`. It is the smallest mechanism, but every deployment would need its own scheduler and its own rule for choosing h, and a database whose operator forgot one grows without bound. Kept as the primitive the policy calls.

</option>

## Decision Outcome

Chosen options: "horizon-refuses-views" for what compaction removes, and "retention-policy" for when it runs. A view is either answered exactly as before compaction or refused; there is no third outcome.

The horizon is store state and is recorded atomically with the removal it permits. The retention policy is configuration given at open, not database state.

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

<consequence kind="good">

A database stops growing without an operator scheduling anything: a store opened with a policy keeps only the history the policy names. Because a policy run is `compact` at a computed target, the compaction laws cover it, and the target itself is a pure function stated and proved in Lean (`retention_target_le_last`, `retention_keeps_window`).

</consequence>

<consequence kind="bad">

A store opened with a policy has a background thread, and a writer that asks for the writer while a run holds it waits until the run finishes, so a run that removes much history delays the next commit.

</consequence>

<consequence kind="risk">

The policy is not recorded in the database, so reopening with the default policy silently stops background compaction (the horizon already reached stays). Store statistics report the policy in force and the last run.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0023-bitemporal-time-model]] {since: "2026-12-01", note: "views below the compaction horizon are refused, like views after the last commit"}
- amends:: [[tg.md/adr/0026-store-isolation]] {since: "2026-12-01", note: "compaction takes the writer and is clamped by open views; a policy run makes a writer wait instead of failing"}
- motivated_by:: [[tg.md/adr/0008-immutable-elements]] {weight: primary}
- motivated_by:: [[concept-model#Concept model#Assert and retract]] {weight: secondary}
