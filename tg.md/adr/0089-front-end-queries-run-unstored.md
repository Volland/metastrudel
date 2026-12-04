---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Front-end queries run unstored, with private auxiliary predicates

A front-end run passes its translated program to the engines as a supplied rule base that is never committed. Storing it is a separate request, and auxiliary predicates are named by a hash of their own clauses.

## Context and Problem Statement

A SPARQL or Cypher query translates into an entry predicate and auxiliary predicates. ADR 0065 says front-ends add "no write path", yet also that "every front-end query is a stored query like any other".

The auxiliary predicates serve optional parts, unions, existence and Kleene filters ([ADR 0065](0065-query-front-ends-are-translators.md)).

If the program had to be committed before it runs, every query would be a write, and a query run as of an earlier time could not see its own program. If it runs from memory instead, the M4 rule-base laws must cover a rule base that is not in the view.

Auxiliary predicates are keyed by home, name and arity ([ADR 0042](0042-predicates-are-keyed-by-home-name-and-arity.md)), and M4 merges every visible clause of a predicate. Two queries stored in one library with positional names such as `left_1/2` would share that predicate. Each would then return the union of both optional parts, and the rows would be silently wrong.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="unstored-run-hashed-aux" outcome="chosen">

A front-end run hands the decoded program to the engine as a supplied rule base: the run's Calls of its predicates use those clauses, and Calls of stored predicates use the view's rule base as usual. Nothing is committed, and the run reads one view as of the request's `AsOf`, so time travel works. Storing a Compiled query is a separate, explicit request that commits its `q:` metagraph through the M2 encoder.

Each auxiliary predicate, and the entry predicate, is named by the identity hash of the canonical encoding of its own clauses in α-normal form, with the names of the auxiliary predicates they call already substituted. The naming works bottom-up, because the program is not recursive. Two queries then share a predicate only when they define it by the same clauses, so a predicate is private to its query.

</option>

<option id="commit-then-run" outcome="rejected">

Commit the translated program, then run it. Every read becomes a write that needs the writer slot. A run as of an earlier time cannot see a program committed now, which breaks the time-travel requirement, and stores fill with one-off programs.

</option>

<option id="fresh-counter-names" outcome="rejected">

Keep in-memory runs but name auxiliary predicates with a per-library counter or a random suffix. Names would depend on what the library already holds, so the same query would get different ids in different stores, which breaks content addressing and printing back.

</option>

## Decision Outcome

Chosen option: "unstored-run-hashed-aux".

ADR 0065 is amended: a front-end query runs without being stored, and a stored front-end query is one the caller asked to store. M7 needs two interfaces before it is un-parked: an M4 solve over a supplied rule base that is not stored, and an M3 run of one query clause whose Calls may use that rule base.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A front-end run is read-only: the commit count is unchanged, no writer slot is taken, and a run as of an earlier time works. Compiling a second query into a library never changes the rows of the first.

</consequence>

<consequence kind="bad">

M3 and M4 must accept a rule base that is not in the view, and M4's laws (least fixpoint, routing, budgets, outcomes) must be stated over the view's rule base together with the supplied clauses. Until those interfaces exist, M7 cannot be un-parked.

</consequence>

<consequence kind="risk">

Hashed predicate names are unreadable in printed DSL. The printer shows them as `metastrudel.ref` forms or `q.call`, and printing back to SPARQL or Cypher hides them altogether.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0016-one-language-one-stored-form]] {since: "2026-12-01", note: "front-end queries run unstored; storing is an explicit request"}
- amends:: [[tg.md/adr/0065-query-front-ends-are-translators]] {since: "2026-12-01", note: "a run takes an unstored rule base; storing is an explicit request"}
- motivated_by:: [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]] {since: "2026-12-01", weight: primary, note: "shared positional auxiliary names merge clauses"}
- motivated_by:: [[tg.md/adr/0047-query-time-is-a-run-parameter]] {since: "2026-12-01", weight: secondary, note: "a run reads one view as of AsOf"}
- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {since: "2026-12-01", weight: secondary}
