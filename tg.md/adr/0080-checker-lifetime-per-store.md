---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# The store records each commit's checker, and the FastChecker runs a full check after a foreign one

Each commit records the name of the Checker that judged it. The FastChecker judges only the affected set after a commit of its own, and the whole graph otherwise.

## Context and Problem Statement

The caller picks the Checker on each commit ([ADR 0033](0033-violation-model-and-post-delta-view.md)). M1's `fastcheck_preserves_typedwf` assumes a typed-well-formed graph before the delta, which holds only if the FastChecker also judged the commit before.

The no-op Checker in M1's cache scenario is one such foreign commit.

After a commit that bypassed typing, the FastChecker judged only the affected Contexts. It then missed the violations that commit left and blamed later deltas for violations they did not cause. The M1 migration plan said "M5 owns that", but M5 never mentions typed-well-formedness (review round 3, TY-06).

The rule-table cache had a related gap: its tag was a transaction time only, so one FastChecker reused across two stores that replay the same transaction times kept a stale cache (TY-08).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="record-checker-full-check" outcome="chosen">

The store records the checker name of each commit: `CommitResult.checker`, and `PostDeltaView::last_checker()` returns the name of the last commit's Checker, or unknown (a fresh store, or a reopened store that did not persist it). When the last commit was made by a Checker other than `fast`, or the name is unknown, the FastChecker judges every closed Context, every Signature and every refinement (`fullCheck`, a full `TypedWF` check) instead of the affected set. M5 durable stores persist the last checker name.

The same change gives the `Checker` interface what the cache and the FastChecker need: `PostDeltaView::store_id()` and `PostDeltaView::last_commit()`, `PostDeltaView::candidate() -> &Cand` (the candidate the kernel judges: the live sets before and after the delta, the resolved asserts and the retract set with its cascade, from which the FastChecker computes the touched Elements and the affected set), and `Checker::committed(&CommitNotice)`, where a notice carries the store identity, the base transaction time and the commit result. A `StoreId` is fixed when a store is created and differs between any two stores a process opens; M5 records it in the header.

</option>

<option id="one-checker-per-store" outcome="rejected">

Fix one Checker for a store's lifetime, chosen at creation and refused on any commit that names another. It keeps the per-commit proof unchanged, but it removes the no-op Checker as a bulk-load path, and a store cannot turn typing on later without a migration tool.

</option>

<option id="per-commit-guarantee" outcome="rejected">

Keep the guarantee per commit and document that typed-well-formedness holds only for runs that use the FastChecker on every commit. Violations left by a foreign commit would then be reported against unrelated deltas, or never.

</option>

## Decision Outcome

Chosen option: "record-checker-full-check". M1's `commitChecked_typedwf` is restated over runs whose commits use any Checker: after every FastChecker commit the graph is typed-well-formed.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The typing guarantee is per store, not per commit: whatever Checkers earlier commits used, the graph after a FastChecker commit is typed-well-formed, and a store can switch typing on at any time.

</consequence>

<consequence kind="bad">

The first FastChecker commit after a foreign commit costs a check of the whole store, and a store that alternates Checkers pays it every time.

</consequence>

<consequence kind="risk">

A durable store that does not persist the last checker name reports it as unknown after every reopen, so the first commit after each reopen runs a full check. M5 must persist the name and the store identity to avoid it.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0033-violation-model-and-post-delta-view]] {since: "2026-12-01", note: "PostDeltaView gains store_id, last_commit, last_checker and candidate; Checker gains committed(CommitNotice); CommitResult names its checker"}
- amends:: [[tg.md/adr/0026-store-isolation]] {since: "2026-12-01", note: "the store records each commit's checker name and its own identity"}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary}
- motivated_by:: [[tg.md/adr/0035-typing-violations-and-rule-ids]] {weight: secondary}
