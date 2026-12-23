# Notes: add-query-frontends

Decisions made while implementing, with the evidence for each.

## 2026-12-23: queue and push

`openspec/queue.txt` does not exist. The user confirmed that the queue is this change only and that pushing is allowed again.

## 2026-12-23: nested SPARQL groups gave wrong rows

Preparing the coverage proof of 3.3 (stage 5c) showed a `left_i` definition that negated a variable nothing binds. Comparing the program with `Sparql.Ref` on such queries showed wrong rows. The classes, each with an accepted query:

- A `MINUS` in a nested group shared variables bound only outside it: `?x ms:age ?w OPTIONAL { ?q ms:knows ?z MINUS { ?x ms:friend ?k } }`.
- A filter in a `GRAPH`, or in an `OPTIONAL` inside an `OPTIONAL`, read variables that are unbound there in SPARQL.
- A filter in an `EXISTS` did not see the variables of the solution under test.
- A variable a `UNION` branch leaves unbound was joined through its filler when a later element binds it, or when the `UNION` is in a `GRAPH` or a `MINUS`.
- The outer goals of a definition in a `GRAPH` ran in the named graph, because `q.here` is the innermost scope.

Decision: change the translator, not the reference, which follows the SPARQL algebra. The design is in `tg.md/decisions.md`. The golden programs did not change.

Evidence: generated queries over a view with two named graphs, compared on `SELECT *` with `Sparql.Ref`, each program also checked for the Datalog fragment. After the fix no accepted query disagreed and none was unsafe; the queries found on the way are `#guard`s in `DiffTests` and `TranslateTests`. The generator was a scratch script and is not in the repository. It leaves out `GRAPH` inside `GRAPH`, a recorded deviation (`nested-graph`), and skips the comparison when the reference returns more than 120 rows.

Open point: for a `MINUS` inside an `EXISTS`, the reference counts the variables of the solution under test as bound on the left. SPARQL 1.1 defines `EXISTS` by substitution, where they would no longer be variables. The translator follows the reference.

## 2026-12-23: archived with open proofs

The user approved archiving with tasks open. Tasks 3.3, 3.4, 4.3, 4.4, 5.4 and 5.5 stay unticked here and moved to `add-query-frontends-proofs`, as `add-reasoning` did with its proofs.

The requirement Printing back moved with them: `render` covers only flat SPARQL queries and no Cypher, so the requirement would be false in the main specs. The `Verification:` lines of Translations are safe Datalog and Variable names do not change identity now name the unit checks that exist and say that the proofs are open.

`openspec validate --strict` (part of 12.1) fails only on the length of requirement texts, so 12.1 stays unticked. Splitting the 24 requirements would change ids that code and tests cite.
