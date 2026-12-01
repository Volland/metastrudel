---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Run outcomes compose, and a store fault ends a run as failed

A store fault ends a run or solve with the outcome `failed(StoreError)`. Outcomes have one precedence, a run's outcome is the worst of its solves, and default limits bound every run.

## Context and Problem Statement

M3 defines four run outcomes (complete, truncated, exhausted, cancelled) and no outcome for a store fault, so a faulted run would read as complete.

[ADR 0058](0058-store-reads-are-fallible.md) makes reads fallible, but M3's `Scan` yields `Element`, not a result, and a lazy stream that has already yielded k results cannot honour "the answer or a store error, never a partial answer". M4 assumes fallible reads from M3, which M3 did not offer. The order of milestones is now M3, then M5, then M4, so M3 owns fallible reads.

Nothing said which outcome wins when several limits hit at once, what "a version received" counts, or how a run's limits combine with the solves of Calls inside it (M4). No limit applied by default, so the memory used to remove duplicate answers had no bound.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="failed-outcome" outcome="chosen">

Add the outcome `failed(StoreError)` to runs (M3) and solves (M4). When several outcomes apply, the first of failed, cancelled, exhausted, truncated, complete wins. Reads are fallible from M3 on: `get` returns a result, and `Scan` is `Iterator<Item = Result<Element, StoreError>>`. A stream yields results, then at most one error, and ends; a stream that ends in an error is not a complete scan. Answers returned before a failure are Answers of the query, and the run is not complete. A run is truncated as soon as it has returned as many Answers as its answer limit, whether or not more exist. A version is received when a lookup returns it or a stream yields it to the executor, for every Match step and every negation probe. By default the answer limit is none, the version limit is 10,000,000 and the deadline is none; a caller may lift each. With Calls (M4), the run outcome is the worst outcome of its solves; a Call under `not` needs a complete solve, otherwise the run ends with that solve's outcome and emits nothing that depends on it; a Call's budget is drawn from the run's budget; and there is one solve per (Call, scope), with unbound arguments, joined with the run.

</option>

<option id="all-or-nothing" outcome="rejected">

Keep "the answer or a store error, never a partial answer": buffer a run's answers and discard them on a fault. Streaming would end, since no answer could leave before the last read, and a long run would hold every answer until it finished.

</option>

<option id="panic-on-fault" outcome="rejected">

Keep `Scan` infallible and panic on a fault inside the stream. A panic inside lean-elpi host callbacks crosses the FFI boundary, and ADR 0058 already rejected it.

</option>

## Decision Outcome

Chosen option: "failed-outcome". A fault is visible in the outcome, so no faulted run is ever reported complete, and runs still stream.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Every caller learns from the outcome alone whether the answers it received are all the answers: only a complete run claims that. A Call under negation can no longer turn a budget or a fault into a success.

</consequence>

<consequence kind="bad">

Every `ReadView` caller handles a `Result` from M3 on, even over the in-memory store, which never fails. A caller that wants all-or-nothing must buffer answers itself.

</consequence>

<consequence kind="risk">

A run that hits its default version limit ends exhausted on a large but legitimate query. Callers that expect complete answers on large graphs must lift the limit explicitly.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0026-store-isolation]] {since: "2026-12-01", note: "store reads are fallible from M3"}
- amends:: [[tg.md/adr/0010-negation-is-scoped-absence]] {since: "2026-12-01", note: "absence over a Call needs a complete solve"}
- amends:: [[tg.md/adr/0045-query-answers-are-sets]] {since: "2026-12-01", note: "truncated when the limit is reached; outcome precedence; failed outcome"}
- amends:: [[tg.md/adr/0058-store-reads-are-fallible]] {since: "2026-12-01", note: "streams yield results then at most one error; fallible reads land in M3"}
- motivated_by:: [[tg.md/adr/0058-store-reads-are-fallible]] {weight: primary, since: "2026-12-01"}
- motivated_by:: [[tg.md/adr/0010-negation-is-scoped-absence]] {weight: secondary, since: "2026-12-01", note: "absence needs a complete inner solve"}
