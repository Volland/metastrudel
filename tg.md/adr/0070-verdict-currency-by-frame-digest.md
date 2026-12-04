---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Verdict currency is decided by a frame digest, never by reading a past view

Each Verdict and Certificate records the digest of its judging view. A Verdict is current when today's digest matches, so currency survives compaction.

## Context and Problem Statement

[ADR 0062](0062-external-rules-read-a-judging-view.md) defined a Verdict as current when its judging view as of its `chk:judgedAt` equals the judging view now. That reads a view at a past transaction time, and M5 refuses such a view once compaction has moved the horizon past it ([ADR 0055](0055-compaction-horizon.md)).

A currency check that clamps the old view to the horizon misses Versions that compaction removed. For example, take a Verdict judged at 10, a retract at 20 and a horizon of 30: the Verdict then reads as current although its view changed, and Lean and Rust disagree. Certificate checking (ADR 0063) reads the same past view, and "judgments are replayable" cannot hold after compaction either.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="frame-digest" outcome="chosen">

Each Verdict records `chk:frameDigest`: the identity hash of the canonical encoding of its obligation's Frame (the live Elements of the judging view, sorted by id, with their valid intervals) at judgment time. Each Certificate records the same digest. A Verdict is current exactly when the digest of its Frame at the last commit equals the stored one. Currency reads only the view at the last commit, so compaction cannot change it.

Certificate checking fixes the Frame the Certificate is about. It uses the current Frame when the digests match. Otherwise it uses the Frame as of `judgedAt` if that time is at or above the horizon, and requires its digest to match. Otherwise it reports `unverifiable` instead of guessing.

Replay is limited to stores that were never compacted. It compares the live Verdicts after a final drain, up to Verdict ids and `judgedAt`, under a deterministic clock.

</option>

<option id="stale-below-horizon" outcome="rejected">

Keep the view comparison, and declare every Verdict whose `judgedAt` is below the horizon stale. This is sound, but each compaction makes every older Verdict pending, so the offline checker re-judges the whole Ledger after each compaction, and the work grows with retention policy rather than with change.

</option>

<option id="version-index" outcome="rejected">

Decide currency from the transaction-time index ("has any Version in the judging view begun or ended after `judgedAt`?"). Compaction removes exactly the Versions this question needs, so the answer is wrong below the horizon, and the index would have to keep tombstones for ever.

</option>

## Decision Outcome

Chosen option: "frame-digest", because it is the only option that is correct after compaction without re-judging everything.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Currency has one definition that never reads the past, so Lean and Rust agree after any compaction, and a current Verdict's Certificate stays checkable for ever.

</consequence>

<consequence kind="bad">

Computing a digest hashes the whole Frame, including the Schema layer. A cache per Context and rule homes, pinned by the differential test, is needed to keep currency checks incremental. The Ledger grows by one Bytes Link per Verdict.

</consequence>

<consequence kind="risk">

Currency is sound only up to collisions of the identity hash, which joins the trust list of [ADR 0063](0063-certificates-state-derivability-from-listed-facts.md). A stale Certificate below the horizon can no longer be re-checked; it reports `unverifiable`, and a compacted store's history cannot be replayed.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0061-offline-verdicts-are-data]] {since: "2026-12-01", note: "Verdicts carry chk:frameDigest"}
- amends:: [[tg.md/adr/0062-external-rules-read-a-judging-view]] {since: "2026-12-01", note: "current means equal frame digests, not equal views as of judgedAt"}
- amends:: [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]] {since: "2026-12-01", note: "facts are checked against the Frame with the Certificate's digest; unverifiable below the horizon"}
- motivated_by:: [[tg.md/adr/0055-compaction-horizon]] {since: "2026-12-01", weight: primary, note: "views below the horizon are refused"}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {since: "2026-12-01", weight: secondary, note: "Lean and Rust must agree on currency"}
