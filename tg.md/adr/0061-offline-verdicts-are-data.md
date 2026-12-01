---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Offline verdicts are ordinary data in a Ledger, and a failure never undoes a commit

The offline checker records each judgment as a Verdict, an ordinary Data atom in a shipped `chk:Ledger` context. A failing Verdict never retracts or blocks data.

## Context and Problem Statement

A refinement with `External(rule_id, offline)` is judged after its commit, so its result needs a home that outlives the commit.

The result must survive restarts, be queryable, keep history, and say whether it still describes the current data. Something must also happen when a rule fails for data that is already committed.

The results could live inside the graph, beside it in a store-specific log, or only in memory.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="ledger-in-graph" outcome="chosen">

A Verdict is an Atom of type `chk:Verdict` homed in the shipped Context `chk:Ledger`, with Links to its carrier, subject, Context, refined type and rule, and attribute Links for its outcome, transaction time judged at, fuel, engine versions and, when certified, its Certificate bytes. The `chk:` vocabulary is a shipped vocabulary with fixed ids in `[40960, 41024)`. The offline checker writes it through ordinary commits that touch only Ledger-homed elements, and replaces a stale Verdict by retracting it and asserting a new one. Clients cannot write the Ledger. The pending set is recomputed from the graph, so no queue has to be durable.

</option>

<option id="side-log" outcome="rejected">

A verdict log beside the graph, as a new store trait. Every store (memory, redb, sqlite) would implement a second persistence path, verdicts would not be queryable in the Metastrudel DSL, and they would have no bitemporal history.

</option>

<option id="memory-only" outcome="rejected">

Keep verdicts in memory and re-judge after each restart. Offline rules are the expensive ones, so a restart would repeat all of that work, and results could not be audited later.

</option>

<option id="quarantine" outcome="rejected">

On a failing Verdict, retract the data or block further commits to its Context. Retracting would rewrite accepted history through a side channel, and blocking would make an unrelated client's commit fail for data it did not write. Commits preserve the past, and the kernel owns what a commit may do.

</option>

## Decision Outcome

Chosen option: "ledger-in-graph", because it adds no storage path and keeps results in the one language.

Verdicts are Data, so the cascade retracts a Verdict's Links when the element they point to is retracted, and history stays readable as of any earlier time. A failing Verdict is information: the client fixes the data with ordinary writes, which makes the obligation pending again.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Verdicts are queryable, versioned and durable wherever the store is, with no new storage path. Certificates travel with the data.

</consequence>

<consequence kind="bad">

Each Verdict costs about twelve elements, and Ledger commits take the single writer and advance transaction time. Verdict Links to elements must copy those elements' valid intervals to pass `containment`.

</consequence>

<consequence kind="risk">

A data set may stay committed with a failing offline rule for as long as nobody reads the Ledger. Clients that need a guarantee at write time use mode `commit`.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0070](0070-verdict-currency-by-frame-digest.md): each Verdict also records `chk:frameDigest`, and currency compares digests. Amended by [ADR 0084](0084-check-errors-deterministic-vs-infrastructure.md): an infrastructure fault records no Verdict. Round 3 also records a result whose obligation became stale while it was judged (it is stale on arrival, so a Context under steady writes still shows its last attempt), takes the step limit from the mode `offline N` instead of a store setting (see [ADR 0064](0064-external-predicates-are-prelude-links.md)), and states the one-Link-of-each-kind invariant for every live Verdict after a drain.

- motivated_by:: [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]] {weight: primary, note: "shipped vocabularies with reserved ids"}
- motivated_by:: [[tg.md/adr/0008-immutable-elements]] {weight: secondary, note: "a later judgment never rewrites accepted data"}
- motivated_by:: [[tg.md/adr/0016-one-language-one-stored-form]] {weight: secondary, note: "results are queryable in the one language"}
