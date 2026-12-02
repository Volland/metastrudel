---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Query references pin their targets, and a stored query is retracted by the codec

`q:target`, `q:pred` and `q:fun` stay key Links, so an element a live stored query names cannot be retracted; the codec computes the Delta that retracts a stored query.

## Context and Problem Statement

`q:target` (a constant, [ADR 0040](0040-query-constants-are-nodes.md)), `q:pred` (a Call) and `q:fun` (a compound term, [ADR 0042](0042-predicates-are-keyed-by-home-name-and-arity.md)) are key Links.

The kernel rule `key-stable` rejects retracting the object of a live key Link. So any element that a live stored query names (bob, team42, the type `owns`) can never be retracted while that query lives. ADR 0040 does not record this.

Nothing says how a stored query is retracted either. Its nodes are content-addressed and shared within a home: one `q:Var`, `q:Const` or `q:Pred` serves every program of the library that uses it. A client that retracts a program by hand must know which nodes no other program reaches, or the commit fails with `key-stable` or leaves unreachable nodes.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="key-reference-pins" outcome="chosen">

`q:target`, `q:pred` and `q:fun` stay key Links. An element named by a live stored query cannot be retracted (`key-stable`). To retract it, a client first retracts the programs that name it. The codec gains `retractProgram H h root g`: given the live Elements g homed in h, it returns the Delta that retracts the program root, its clauses, every node homed in h that the root reaches and that no other live `q:Program` of h reaches and no live key Link from outside the retracted set names, and every Link homed in h whose subject or object is retracted (including `q:hints` Links). The theorem `retractProgram_commits` says that this Delta commits with no kernel violation and leaves the decoding of every other live program of h unchanged.

</option>

<option id="value-reference" outcome="rejected">

Make `q:target` a non-key Link, or store the referenced id as a Value. The node's id would then not depend on what it names, so two constants of one home would share an id, or the id would have to hash a Value that the kernel does not check for liveness. A stored query could then name a retracted element without `dangling-ref` catching it, and its meaning would change silently.

</option>

<option id="cascade-retract" outcome="rejected">

Let the kernel cascade: retracting an element retracts every stored query that names it. The kernel would need to read `q:` structure, which it treats as ordinary Data, and a retract of one element could delete rules written by others without their knowledge.

</option>

## Decision Outcome

Chosen option: "key-reference-pins". The stored form keeps its integrity guarantee: a live stored query never names a retracted element. Retraction is explicit and goes through the codec, the only code that reads the `q:` metagraph ([ADR 0043](0043-one-lean-decoder-and-a-canonical-query-ast.md)).

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

`dangling-ref` and `key-stable` together keep every live stored query decodable to the meaning it was written with, and retracting a program needs no knowledge of how nodes are shared.

</consequence>

<consequence kind="bad">

Any element named by a live stored query cannot be retracted until every program that names it is retracted first. A type, a link type or a data element used in a library's rules is pinned by those rules, and a client who wants to retract it must find and retract the programs (the `q:target` Links whose object is the element lead to them).

</consequence>

<consequence kind="risk">

`retractProgram` reads every live Element of the home, so its cost grows with the library. A large library makes each program retraction a large request across the ABI.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0011-match-and-call]] {since: "2026-12-01", note: "q:target, q:pred and q:fun pin their targets; retractProgram"}
- amends:: [[tg.md/adr/0040-query-constants-are-nodes]] {since: "2026-12-01", note: "references pin their targets; retraction through retractProgram"}
- motivated_by:: [[tg.md/adr/0019-key-marks-and-recursive-content-ids]] {weight: primary, since: "2026-12-01"}
- motivated_by:: [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]] {weight: secondary, since: "2026-12-01"}
