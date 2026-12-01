---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A commit re-judges every commit-mode obligation whose judging view it changes

The commit-mode guarantee is a store invariant: a commit judges the obligations of its affected Contexts and every live commit-mode obligation whose Frame it changes.

## Context and Problem Statement

[ADR 0060](0060-commit-mode-fails-closed.md) says "a commit-mode refinement is a guarantee: data that commits satisfied it". But obligations came only from the FastChecker's affected Contexts.

Editing the clauses of a checking predicate, or Schema it reads, changes the judging view of Contexts the delta does not affect, and nothing re-judged them. So a graph could hold a live commit-mode obligation that fails, and `txCheck_sound` covered only the affected Contexts.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="rejudge-changed-frames" outcome="chosen">

A commit's commit-mode obligations are the obligations of its affected Contexts, together with every live commit-mode obligation whose Frame the delta changes. That includes a change to the clauses of the checking predicate (Members of its rule homes) and to the Meta or Schema layer. Theorem `txCheck_invariant`: every graph reachable through the composed Checker satisfies every live commit-mode obligation under the judge.

</option>

<option id="weaken-claim" outcome="rejected">

Keep the affected-Context obligations and weaken the claim to "satisfied at the commit that last changed its subject". Cheaper, but a schema or rule edit could silently break data that the guarantee was bought for, and `of` or a client could not rely on commit mode at all.

</option>

## Decision Outcome

Chosen option: "rejudge-changed-frames", because a guarantee that is not an invariant is not a guarantee.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Commit mode is a store invariant, proved by induction over reachable graphs, and the Ledger is never needed to know that commit-mode data is valid.

</consequence>

<consequence kind="bad">

A Schema edit, or an edit to a checking predicate's clauses, re-judges commit-mode obligations store-wide inside the commit, which needs a store-wide deferral scan. With the aggregate cap of 50,000,000 steps per commit from [ADR 0088](0088-lean-pool-ownership-and-priority.md), such a commit is rejected with `external-budget` on a store with many commit-mode obligations, and must be split or the refinement moved to `offline N`.

</consequence>

<consequence kind="risk">

The Rust computation of the changed-Frame set is an optimisation of Lean's `commitObligations` and may drift. The differential test generates Schema and clause edits and compares the two sets.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0060-commit-mode-fails-closed]] {since: "2026-12-01", note: "the guarantee covers obligations whose Frame the delta changes"}
- motivated_by:: [[tg.md/adr/0062-external-rules-read-a-judging-view]] {since: "2026-12-01", weight: primary, note: "the judging view bounds what can change an outcome"}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {since: "2026-12-01", weight: secondary, note: "the guarantee is stated as a Lean invariant"}
