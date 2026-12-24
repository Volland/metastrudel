# Notes

Decisions and findings made while working on this change.

## Wrong rows for `EXISTS` with a `UNION` inside `GRAPH` (2026-12-23)

Commit `0153fde`, which closed `add-query-frontends`, answers some accepted SPARQL queries wrongly. When an `EXISTS` group holds a `GRAPH` whose body has a `UNION`, and a branch of it leaves a shared variable unbound, `EXISTS` returned no rows where the reference returns them, and `NOT EXISTS` was wrong the other way. The translator decided whether the group must read the outer solution by looking for a `UNION` at the group's top level only.

`readsOuter` now asks whether some shared variable is not certain to be bound by the group. `DiffTests.lean` compares these queries with the reference. The induction step for `EXISTS` in the proof of 1.4 could not be closed with the old test, which is how the error was found; the earlier random queries did not nest deeply enough to reach it. A generator with deeper nesting finds it (3 of 144 queries).

## Fuel comes from the query (2026-12-23)

`fuelOf` was `4 * depth + 16`. It is now the number of nested calls the query needs, so the theorems do not need a case for running out of fuel.

## Hypotheses of `translate_guarded` (2026-12-23)

- `WellDesigned`: the checker rejects every other query (`wellDesigned_check_iff`).
- `NoClash`: no two different definitions of the translated program have the same hashed id. A hypothesis that the hash is injective would be false for every real hash, and the theorem would then say nothing. This one is decidable for a given program.

## Two naming errors in the Cypher translator (2026-12-23)

Both are in commit `0153fde`, both need a backtick-quoted name, and both were found while preparing `cypher_translate_rename`.

- `ORDER BY` looked for a column by the name it is shown under. ``RETURN a.age, `a.age` ORDER BY `a.age` `` sorted by the property and not by the variable. A sort key now names an alias, or the variable itself.
- A property value was kept under the variable's name, U+0001 and the property. A quoted name may hold U+0001, so ``MATCH (a)-[:knows]->(`a\u0001age`) RETURN a.age`` returned the node. The reference evaluator used the same key and was wrong in the same way, so the differential tests could not see it. A quoted name could also equal the key of an anonymous element (`_:line.column`), and `RETURN *` left such a variable out.

Variables, anonymous elements and property values now have keys that never meet (`varKey`, `anonName`, `propKey`; `propKey_inj` and `propKey_ne_varKey` prove it). Rejecting such names in the lexer was the other option; openCypher allows them, so they stay accepted. `TranslateTests` and `DiffTests` have the queries.

## Hypotheses of the Cypher `translate_guarded` (2026-12-23)

- `WellDesigned` for each part, and `NoClash`, as for SPARQL. Here both halves of `WellDesigned` are used: a later pattern never mentions a maybe-null variable.
- `AnonApart`: no two clauses share the key of an anonymous element. The key is the element's position, so parsed queries satisfy it, but an arbitrary AST may repeat a position.
- `SameWidth`: the parts of a `UNION` have equally many columns, which the parser enforces.

## Wrong rows for nested optional parts and for `EXISTS` (2026-12-23)

Commit `0153fde` and the commit that closed tasks 1.1-1.4 answer some accepted SPARQL queries wrongly. Working out the statement of `sparql_translate_sound` for `OPTIONAL` and `EXISTS` showed two errors:

- An optional part read the values of the outside while its own patterns were still being joined. When a `UNION` in it left such a variable unbound and a nested `OPTIONAL` used it, the nested part was tried with the outside value: `?x ms:knows ?w OPTIONAL { { ?w ms:age ?y } UNION { ?x ms:age ?u } OPTIONAL { ?w ms:knows ?t } }`. SPARQL evaluates the part alone and joins the result.
- An optional part inside `EXISTS` was dropped unless a filter used its variables. It also matters when a later pattern uses a variable the part may bind first: `EXISTS { { ?q ms:age ?b } UNION { ?q ms:knows ?y } OPTIONAL { ?y ms:knows ?q } ?y ms:age ?b }`.

The translator now follows the algebra. The patterns of an optional part are translated alone and joined with the rows on the left (`joinLeft`), and only its filters see the joined rows. An `EXISTS` group starts from the solution it is tested on whenever it has anything besides triple patterns and filters; there the order of the elements and that solution matters. No query was found on which the old rule for the second point failed, but the proof has no case for it. The parameters `own` and `pre` of the translator are gone. Golden files did not change, and `DiffTests` has the queries.

Fuzzing against the reference had missed this, because no generated group started with a `UNION` and went on with an `OPTIONAL` that uses its variables. A generator for that shape finds both.

## Shape of the proof of 4.1 (2026-12-23)

Part A (naming) is proved: `query_model` (`SemDefs.lean`). The program of a well-designed query without a hash clash is stratified, has a perfect model, and the model satisfies the equation of every definition the translator wrote (`DefEq`). It also needed `of` to be judged unsafe when one of its variables is unbound, as the engine evaluates it.

Part B (done 2026-12-24, see the last section): whatever satisfies these equations gives the rows of the reference, one lemma per operator. Expected hypotheses besides those of `translate_guarded`: names resolve, and no `GRAPH` inside a `GRAPH` (the recorded deviation of ADR 0046).

## Three more errors found while stating 4.1 (2026-12-23)

All three are in commit `0153fde`.

- **`q.here` as a constant.** A query could name the id of `q.here` as a literal IRI. A reference to it in a stored query means the scope, so `FILTER(?x != <urn:metastrudel:id:…8084>)` had no rows in scope All. No name and no literal id denotes `q.here` now: it is `unknown-name` (`denotes` in `Literal.lean`, proved by `resolveIri_ne_here`).
- **Literal ids in Cypher.** The spec lets a backtick-quoted `urn:metastrudel:id:H` stand for an Element, but Cypher looked it up as a name and rejected it. Cypher now resolves names with `resolveIri`, as SPARQL does.
- **The SPARQL reference evaluator lost rows.** It named the middle node of `p/q` by the position of the subject, which `;` and `,` repeat, so two paths of one subject had to share their middle node. The translator was right. The reference now evaluates a path as the bag of pairs it connects (`pathPairs`) and invents no names. The fuzzer never wrote two paths with one written subject.

## A timing-dependent test outside this change (2026-12-23)

`a_solve_is_cancelled_from_a_second_thread` (`metastrudel-reason-elpi`, `concurrency.rs`) failed in the full runs for task 2.1 and for the third stage of 4.1. The tests of that file share a pool with three offline workers, and two of them fill it with long solves, so a solve could wait in the queue past the fixed 150 ms after which it was cancelled. `a_deadline_ends_a_running_solve` had the same race with its 200 ms deadline. Under CPU load 15 of 25 runs of the suite failed. The cancel test now waits for the first step, and the deadline test tries a longer deadline when a shorter one passed in the queue; both still require a solve that was running. After the fix 0 of 60 runs failed under the same load. The engine is unchanged.

## Part B of 4.1: rows are functions of solutions (2026-12-23)

- `Rep w fe ρ μ` fixes a valuation's columns from the solution: a bound variable's column holds its value, an unbound one's holds the filler, and the flag says which. So a definition's rows determine the solutions, and valuations of two groups can be glued on the variables they share.
- `GS` compares by membership, not by list order or count. The theorem is about sets of rows, so nothing is lost.
- The guard lemma of `unionCore` now also returns the shape of what it builds (`UShape`, `ClausesAre`). The semantic proof starts from that shape instead of running the translator a second time.
- `UShape.sem` takes `Sep` as a hypothesis: goals translated apart use in common only source variables both sides have. The translator meets it because it numbers new variables upwards: `translator_low` proves this by induction on the fuel, over states only (2026-12-24).
- `Ref` evaluates with a fixed fuel (`evalFuel := 4096`), used up per list element too, so no theorem can hold for every query as it stands. The theorem will need either a hypothesis that the fuel suffices or a reference that computes its fuel from the query, as the translator does. The lemmas ask for the fuel `evL` of a group (`SemElt.lean`), so either choice stays open.
- An element's meaning (`ES`) is stated for every scope at once, because `GRAPH ?g` evaluates the same goals in many. No `GRAPH` may stand inside another (`NmElt`), as in ADR 0046.

## Hypotheses of `sparql_translate_sound` (2026-12-24)

There is no Mathlib here, so the equality of sets is stated as equal membership: a row is among the decoded answers of the translated program (`compiledRows`) exactly when it is a row of `Sparql.Ref`. `sparql_translate_ordered` gives equal sequences for `ORDER BY`. The hypotheses:

- `WellDesigned` and `NoClash`, as for `translate_guarded`.
- `NmG`: names and literals resolve, a class pattern names an IRI among `classes`, and no `GRAPH` stands inside a `GRAPH`. The checker and the parser reject the first two kinds of query; that they do is not itself proved, so the theorem takes a query and not a source text. Nested `GRAPH` is accepted and gives other rows than the reference: the recorded deviation `nested-graph` (ADR 0046).
- `ContextsTyped`: every member Context of the scope has the derived type `meta.context`. `GRAPH ?g` finds Contexts by that type, and the reference by `isContext`. They can differ for one kind of view: a Context whose declared type is a refined atom type. There the theorem says nothing, although the requirement speaks of every well-formed view.
- For the sequences, `ValuesOk`: the Values of the view are inside the kernel bounds, where `resultOrder` is a strict total order.

## The reference ran out of fuel on long groups (2026-12-24)

`Sparql.Ref` had a fixed fuel of 4096, and a group uses one unit per element. A group of more than 4096 patterns fits in 64 KiB of source, and the reference then returned no rows. `evalFuel` now takes the query and is at least what it needs (`evL`). The translator was not affected. `DiffTests` has a group of 5000 patterns. This settles the choice left open above: the theorem needs no hypothesis about fuel.

## Hypotheses of `cypher_translate_sound` (2026-12-24)

As for SPARQL, the equality of sets is stated as equal membership, and `cypher_translate_ordered` gives equal sequences for `ORDER BY`. The hypotheses:

- `PartOk`, `SameWidth` and `NoClash`, as for the Cypher `translate_guarded`.
- `SingleNm`: labels, types, property names and literals resolve, each label is among `labels`, a property is read only of a variable that is bound by then, and `RETURN` has no literal. The parser and the checker reject other queries; that they do is not itself proved.
- `SingleProps`: a property the query reads has at most one Value on an element of the scope. The requirement asks this of every property, so the theorem asks less.
- For the sequences, `ValuesOk`, as for SPARQL.

`ContextsTyped` is not needed, because Cypher has no `GRAPH`.

`Cypher/SemTests.lean` has a computable test that implies `SingleNm` (`singleNm_of`). The golden queries and the accepted corpus pass it, and the queries of `DiffTests` pass it and the test for single Values. A last fuzz of the translator against the reference (3,071 accepted queries) found no difference.

## The proof of 4.2 (2026-12-24)

- A Cypher row may carry more columns than the reference's, because one access to `v.k` stays in the environment for later uses. So the invariant (`CS`) compares the non-null values of the variables and says separately what a property column holds (`RowOk`).
- `OPTIONAL MATCH` is translated from a row cut down to the variables the part shares. That is right because the rows a clause adds depend only on the values of its own variables (`kept_move`).
- `optional_rows` of the SPARQL proof is used again, in a more general form (`optional_rows'`).

## Printing back, stage 2 (2026-12-24)

What holds, for both languages:

- `renderFor` returns a text only if that text compiles to the very same Compiled query (program, root id, shape, modifiers, locals). `renderFor_compile` proves it, with no `sorry`. So a rendered text is never wrong.
- `Sparql/Decompile.lean` and `Cypher/Decompile.lean` read a program back definition by definition, and check the result by compiling it (`liftFor`, `liftFor_sound`). The check makes the guesses of the reader harmless.
- Elements are printed by their symbol when there is one, otherwise by their id IRI.
- Every accepted query of the corpora and of `DiffTests` renders (`DecompileTests.lean` of each language).

What does not hold: `sparql_lift_translate` and `cypher_lift_translate` in the form of design D9, that every translated query reads back. It is false for the reader as it is. On random queries, measured on 2026-12-24:

| Queries | Read back |
|---|---|
| SPARQL, three generators (flat, nested groups, paths) | 737 of 738 |
| SPARQL, `EXISTS`, `UNION` and `OPTIONAL` nested in each other | 54 of 61 |
| Cypher | 1021 of 1029 |

The SPARQL misses looked at have a group with two unions that share a variable the first may leave unbound, for example `FILTER EXISTS { { ?w :friend ?z } UNION { ?y :friend ?w } { ?z :friend ?w } UNION { ?w :friend ?w } }`. The Cypher misses looked at put a condition on the wrong one of two `MATCH` clauses; the others are not analysed. Such a query is refused with `not-expressible` and no construct. So the requirement was narrowed (below).

Decisions of this stage:

- **A column is stored by its position.** `ResultShape.columns` held the translator's variable counter, which text with no trace in the program also moves (a filter that is always true, a branch written twice). Two texts with one program then had two shapes, and no reader could know the number. Nothing read it: rows, rendering and Rust go by position.
- **A render request carries the home.** Definition ids are hashes that include the home, so the check needs it. `render_compiled` has a new parameter `home`, and the `render` request starts with `[ids [lang, home]]`.
- **Value classes are not needed to render.** They only make the checker refuse a query, and a query that was compiled had passed.

## The requirement Printing back is narrower than D9 (2026-12-24)

It used to say that a front-end renders every query in the image of its translation. It now says that a rendered text compiles to the same query, and a second requirement says that a query with no text found is refused with `not-expressible` and no construct. The user agreed to this. The reasons: a wrong text is impossible either way, the corpora all render, and the full promise needs a complete reader and a proof estimated at several thousand lines. `sparql_lift_translate` and `cypher_lift_translate` can be a change of their own if the refused queries matter.
