---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Two reasoning engines: native Datalog and lean-elpi, routed per SCC

Datalog-fragment rules run bottom-up in a native engine and everything else on lean-elpi, routed per rule SCC.

## Context and Problem Statement

The forces that made a decision necessary.

[ADR 0014](0014-rely-on-lean-elpi.md) makes lean-elpi the logic-programming engine. lean-elpi solves top-down, which is slow, or does not terminate, for left-recursive rules and set-at-a-time recursion over large graphs (paths, transitive membership). The project wants Datalog as part of the product, not only as an optimisation.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="both-routed" outcome="chosen">

Keep `metastrudel-reason-datalog` (semi-naive, stratified) for the Datalog fragment, and use lean-elpi for everything else. Routing is static, per strongly connected component of the predicate dependency graph. lean-elpi may call Datalog predicates through a host predicate, but Datalog never calls lean-elpi.

</option>

<option id="elpi-only" outcome="rejected">

lean-elpi only, with native `sub_of*` / `member*` closures and tabling requested upstream. Rejected: Datalog is a wanted feature, and bottom-up evaluation is the right tool for recursion over large graphs today.

</option>

## Decision Outcome

Chosen option: "both-routed". `Datalog.lean` states the least-fixpoint semantics and a decidable stratification check, and provides a naive evaluator for `metastrudel-ref`.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Left-recursive and graph-scale recursive rules terminate and run set-at-a-time. Users write Datalog naturally.

</consequence>

<consequence kind="risk">

There are two semantics to keep aligned. The agreement law (same answer sets on the Datalog fragment wherever lean-elpi terminates) is tested differentially against `metastrudel-ref` and lean-elpi.

</consequence>

## More Information

Both engines sit below the single Metastrudel DSL and its stored `q:` metagraph. Datalog has no syntax of its own ([ADR 0016](0016-one-language-one-stored-form.md)).

Amended by [ADR 0079](0079-lean-elpi-program-encoding.md): a rule base reaches lean-elpi with the scope as an explicit first argument. [ADR 0074](0074-budgets-across-engines.md) defines one Budget across both engines, and [ADR 0076](0076-safety-is-order-free-and-equality-binds.md) makes `=` bind a variable in both.

- amends:: [[tg.md/adr/0014-rely-on-lean-elpi]] {since: "2026-12-01", note: "adds the Datalog engine beside lean-elpi"}
