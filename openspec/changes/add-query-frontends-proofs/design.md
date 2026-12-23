# Design

The designs are those of `add-query-frontends`: D5 (optional parts and flags), D7 (semantic preservation), D8 (names) and D9 (lifting back). This file records only the order of work.

## Order

1. The coverage invariant for the SPARQL translator (task 1.1), because every later proof uses it. Done: filters (`CoverFilter.lean`), environments (`CoverEnv.lean`), triples and paths (`CoverTriple.lean`), optional parts (`CoverOptional.lean`), unions (`CoverUnion.lean`) and the induction (`CoverAll.lean`).
2. Non-recursion (task 1.2). Done, without a hypothesis on the hash. Renaming (1.3) is done too (`RenameAst.lean`, `RenameRun.lean`, `Rename.lean`). Guards (1.4) are done: `translate_guarded` (`GuardQuery.lean`), under well-designedness and the absence of a hash clash among the program's own definitions.
3. The Cypher translator (task 2.1), with the same lemmas. Done (`Cypher/CoverQuery.lean`, `Rename.lean`, `GuardQuery.lean`).
4. Semantic preservation (tasks 4.1 and 4.2), one lemma per algebra operator. It has two parts. Part A, done: the named program has a perfect model that satisfies the equation of each definition (`query_model`). Part B: any model of those equations gives the rows of `Sparql.Ref`.
5. `lift` (tasks 3.1 and 3.2). It inverts the canonical output, so it is best written once the translators no longer change.

## Statements are tested before they are proved

A theorem about a translator is first run as a check over generated queries. For SPARQL the check compares the rows with `Sparql.Ref`, including named graphs. Checking only the shape of the output missed the wrong rows found on 2026-12-23.
