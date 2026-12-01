---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Optional patterns compile to binding shapes; null never becomes a Value

An optional pattern compiles to an auxiliary predicate that reports whether it matched, so "unbound" and "null" exist only in front-end result rows. Only well-designed optional patterns are accepted.

## Context and Problem Statement

SPARQL `OPTIONAL` and Cypher `OPTIONAL MATCH` leave variables unbound (null) when the optional part has no match, and both languages evaluate filters over unbound variables with three-valued logic.

Metastrudel has no null Value ([ADR 0009](0009-closed-primitives.md)), a DSL answer binds every variable, and `not G` is scoped absence ([ADR 0010](0010-negation-is-scoped-absence.md)). A left join on variables that are themselves optional is not compositional, and its result depends on evaluation order.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="binding-shapes" outcome="chosen">

The answers of a translated query are rows of one entry predicate with two arguments per projected variable: a Bool that says whether the variable is bound, and its Term, or the filler `false` when it is not. The pair of Bools across a row is its binding shape. An optional part compiles to an auxiliary predicate with two clauses: one where the part matches (flag `true`), and one where it has no match, written as `not` of that part over the variables it shares with its left side (scoped absence) and binding the filler. A filter is translated by Kleene logic: each comparison is guarded by the bound flags of its variables, so it is unknown on an unbound variable, and a row is kept only when the filter is true. Optional patterns must be well-designed: a variable of an optional part that also occurs outside it must occur in the part it is optional to. Otherwise the query is rejected with `not-well-designed`.

</option>

<option id="null-value" outcome="rejected">

Add a null Value or reserved Atom and bind it as a real answer. It would be a ninth Primitive or a magic Element, equal to itself in joins, which neither SPARQL nor Cypher allows.

</option>

<option id="enumerate-shapes" outcome="rejected">

Emit one entry predicate per binding shape. The number of clauses doubles with each optional part, and a Cypher query returning ten properties would need over a thousand clauses.

</option>

<option id="any-optional" outcome="rejected">

Accept every optional pattern with the W3C or openCypher evaluation order. The translation would need a compatible-mapping join with unbound variables, which the DSL has no form for.

</option>

## Decision Outcome

Chosen option: "binding-shapes".

Cypher's form of the condition is that an `OPTIONAL MATCH` may not use a variable that only an earlier `OPTIONAL MATCH` binds. A Cypher property access `n.k` is an implicit optional part, so a missing property is null. The translation grows linearly with the number of optional parts, because shapes are carried at run time, not enumerated.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Every translation is in the non-recursive Datalog fragment with stratified negation, and no null Value is ever stored, compared or joined. Well-designed patterns have the same meaning in any evaluation order.

</consequence>

<consequence kind="bad">

Some valid SPARQL and Cypher queries are rejected, and W3C tests with non-well-designed patterns are classified as excluded.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0010-negation-is-scoped-absence]] {weight: primary}
- motivated_by:: [[tg.md/adr/0009-closed-primitives]] {weight: secondary, note: "no null Value"}
- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {weight: secondary}
