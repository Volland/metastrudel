## ADDED Requirements

### Requirement: Printing back
A text a front-end renders from a Compiled query, or from a decoded stored query, SHALL compile to the same Compiled query: the same program, so the same root id, the same result shape and the same request modifiers. An Element reference SHALL be printed by the symbol of a `q:Name` atom that targets it when there is one, and as its `urn:metastrudel:id:` IRI otherwise.
Verification: proof (`renderFor_compile`); unit (every accepted query of the corpora renders).

#### Scenario: Round trip through text
- **WHEN** `SELECT ?x WHERE { ?x a ms:Person ; ms:name ?n }` is compiled, rendered to SPARQL and compiled again
- **THEN** both compiles give the same root id

### Requirement: A query with no text found is refused
When a front-end finds no text that compiles to a Compiled query, although the query is a translation, rendering SHALL fail with kind `not-expressible` and no construct. It SHALL NOT return a text of another query.
Verification: proof (`renderFor_compile`); unit.

#### Scenario: Nested unions that do not read back
- **GIVEN** a SPARQL query with an `EXISTS` group of two unions, where the second uses a variable the first may leave unbound
- **WHEN** it is compiled and no reading of its program compiles to it again
- **THEN** rendering fails with kind `not-expressible` and names no construct
