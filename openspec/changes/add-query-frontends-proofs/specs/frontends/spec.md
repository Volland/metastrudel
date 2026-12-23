## ADDED Requirements

### Requirement: Printing back
Each front-end SHALL render a Compiled query, or a decoded stored query in the image of its translation, in its own language, printing an Element reference by the symbol of a `q:Name` atom that targets it when there is one and as a `urn:metastrudel:id:` IRI otherwise. Compiling the rendered text SHALL give the same Compiled query: the same program, so the same root id, the same result shape and the same request modifiers.
Verification: proof (`sparql_lift_translate`, `cypher_lift_translate`); unit (property test: print then parse gives a normalised AST back).

#### Scenario: Round trip through text
- **WHEN** `SELECT ?x WHERE { ?x a ms:Person ; ms:name ?n }` is compiled, rendered to SPARQL and compiled again
- **THEN** both compiles give the same root id
