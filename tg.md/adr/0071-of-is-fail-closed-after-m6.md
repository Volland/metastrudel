---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Typing in queries stays fail-closed for External predicates after M6

Once M6 stores External predicates, `of` still judges each as not holding, and refuses negated use. Queries that need judgments read the Ledger.

## Context and Problem Statement

M4's typing predicate `of` judges External predicates with `holdsNone`, so it never claims a type that a checking predicate could refuse. Its argument assumed that no External predicate is stored.

M6 stores them, and said nothing about `of`.

Three problems follow. The Rust `Typer` copied M1's `typed`, which uses `holdsAll`, so it fails open while Lean's `of` fails closed, and no differential test has a view with an External predicate. A type such as `Audited` never holds in a query, even with a `holds` Verdict. And under `not`, a fail-closed `of` fails open: `not audited X` succeeds for every X.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="holds-none" outcome="chosen">

`of` keeps `holdsNone` for every External predicate, in every mode and whatever Verdicts exist, so a query never sees a type that needs an External predicate. The fail-closed guarantee is stated for positive occurrences only: the router refuses an SCC in which `not` reaches an `of` whose type has an External refinement, with the reasoning error `external-under-negation`. The Rust `Typer::typed` takes the External judgment explicitly: `of` passes `holdsNone`, and the FastChecker passes `holdsAll` and defers the obligation. To use judgments, a query reads the `chk:Ledger`.

</option>

<option id="commit-mode-holds" outcome="rejected">

Count commit-mode External predicates as holding, since every reachable graph satisfies them ([ADR 0083](0083-commit-mode-guarantee-covers-changed-frames.md)). This is sound only on views reachable through `metastrudel-tx`, and wrong on hand-built views, a store written without it, or a post-delta view; offline predicates would still need another rule.

</option>

<option id="current-verdict" outcome="rejected">

Count an External predicate as holding when a current `holds` or `certified` Verdict exists. A query's answers would then depend on how far the offline checker has drained, and currency needs two times inside one solve.

</option>

## Decision Outcome

Chosen option: "holds-none", because it keeps `of` a function of the view alone and agrees between Lean and Rust.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

`of` is the same function before and after M6, and a Rust test on a view with a stored External predicate pins the Rust `Typer` to Lean's `of`.

</consequence>

<consequence kind="bad">

Types that need an External predicate are invisible to queries through `of`. Users must join with the Ledger by hand, and a rule base that negates such a type is refused rather than evaluated.

</consequence>

<consequence kind="risk">

A later change that lets `of` read Verdicts must revisit the negation guard and the differential tests together.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0039-external-refinements-fail-closed]] {since: "2026-12-01", note: "fail-closed in `of` survives stored External predicates; positive occurrences only"}
- amends:: [[tg.md/adr/0060-commit-mode-fails-closed]] {since: "2026-12-01", note: "commit-mode guarantees are not visible to `of`"}
- motivated_by:: [[tg.md/adr/0010-negation-is-scoped-absence]] {since: "2026-12-01", weight: primary, note: "fail-closed under `not` fails open"}
- motivated_by:: [[tg.md/adr/0061-offline-verdicts-are-data]] {since: "2026-12-01", weight: secondary, note: "Verdicts are queryable as Data"}
