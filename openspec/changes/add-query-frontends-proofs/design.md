# Design

The designs are those of `add-query-frontends`: D5 (optional parts and flags), D7 (semantic preservation), D8 (names) and D9 (lifting back). This file records only the order of work.

## Order

1. The coverage invariant for the SPARQL translator (task 1.1), because every later proof uses it. Proved so far: filters (`CoverFilter.lean`), environments and `finishFilter` (`CoverEnv.lean`), triples and paths (`CoverTriple.lean`), optional parts (`CoverOptional.lean`). Next: `unionCore`, then the induction over `trExpr`, `trElt` and `trElts`.
2. Non-recursion: a definition calls only earlier ones. Naming by hash needs a collision-freeness hypothesis, as `auxName_private` has.
3. The Cypher translator (task 2.1), with the same lemmas.
4. Semantic preservation (tasks 4.1 and 4.2), one lemma per algebra operator.
5. `lift` (tasks 3.1 and 3.2). It inverts the canonical output, so it is best written once the translators no longer change.

## Statements are tested before they are proved

A theorem about a translator is first run as a check over generated queries. For SPARQL the check compares the rows with `Sparql.Ref`, including named graphs. Checking only the shape of the output missed the wrong rows found on 2026-12-23.
