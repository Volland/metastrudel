---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Front-end literals and comparisons follow the closed primitives, with no promotion

Front-end literals become Values of the eight Primitives, comparisons use Metastrudel equality and order with no numeric promotion, and floating-point literals are rejected.

## Context and Problem Statement

SPARQL compares numbers across datatypes (`1 = 1.0` is true) and has `xsd:double`, language tags and many datatypes. Cypher promotes integers to floats and has float literals.

[ADR 0009](0009-closed-primitives.md) fixes eight Primitives with no cross-primitive equality, and the codec must never use `float` for Dec (`tg.md/constraints.md`, lean-elpi literal set).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="closed-primitives-no-promotion" outcome="chosen">

Each supported literal maps to exactly one Primitive: integer to Int, decimal to Dec (Cypher `1.5` too, parsed exactly, never through a float), string to Str, boolean to Bool, `xsd:dateTime` with a time zone to Time, `xsd:dayTimeDuration` to Duration, `xsd:base64Binary` to Bytes and `xsd:anyURI` to Iri. Exponent (double) literals, language-tagged strings and other datatypes are rejected. `=` and `!=` on two bound terms are Term equality (two-valued: Int 1 and Dec 1.0 are different). `<`, `<=`, `>`, `>=` hold only between two Values of the same Primitive, in that Primitive's order (the query engine's comparison rule), and are unknown otherwise.

</option>

<option id="emulate-promotion" outcome="rejected">

Rewrite a numeric comparison into a disjunction over Int and Dec. It works for a comparison with a constant but not between two variables, so the result would depend on how a query is written.

</option>

<option id="promotion-builtin" outcome="rejected">

Add numeric promotion to the comparison builtins. It contradicts ADR 0009 for the DSL as well, since the front-ends have no builtins of their own.

</option>

## Decision Outcome

Chosen option: "closed-primitives-no-promotion". Each front-end's reference semantics uses these value rules in place of the W3C and openCypher operator tables, and lists the differences as deviations.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A front-end query means the same as its DSL translation, value for value. The value lookup `?x = 1` uses the same index entries as in the DSL.

</consequence>

<consequence kind="bad">

`FILTER(?price = 5)` does not match a Dec 5.0, and `ORDER BY` places every Int before every Dec. W3C and TCK tests about promotion are expected deviations.

`!=` (Cypher `<>`) is two-valued on two bound terms: Int 1 `!=` Dec 1.0 is true where SPARQL says false, and two Values of different Primitives are never an error, where SPARQL raises a type error for some literal pairs. It is unknown only when a side is unbound. This is a recorded deviation (`ne-two-valued`).

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Cypher literal table (added 2026-12-01, review FE-13). A decimal integer is Int, and a hex or octal integer is rejected with `unsupported-literal`. A number with a fraction and no exponent is Dec. A string in single or double quotes is Str, and `true` / `false` are Bool. `datetime("…")` with one string literal argument that carries a time zone is Time. `duration("…")` with one string literal argument in day-time form is Duration. Bytes and Iri have no Cypher literal; a query that needs them uses SPARQL or the DSL. A `null` literal outside `IS NULL` / `IS NOT NULL` is rejected with `unsupported-literal`.

- motivated_by:: [[tg.md/adr/0009-closed-primitives]] {weight: primary}
- motivated_by:: [[constraints#Constraints#lean-elpi literal set]] {weight: secondary, note: "no float for Dec"}
