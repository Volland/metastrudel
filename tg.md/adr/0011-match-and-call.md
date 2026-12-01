---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Stored queries use two atom forms: Match and Call

A stored query is built from two atom forms: Match, an element pattern, and Call, a rule-defined predicate.

## Context and Problem Statement

The predesign encoded every query atom as an edge with positional `q:arg/i` incidences, which assumed the six-kind kernel.

Under the two-shape kernel ([ADR 0002](0002-two-shape-kernel.md)), every stored fact is one Element with five fields. Stored queries are persisted data, so their encoding is hard to change later.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="match-call" outcome="chosen">

`q:Match` is a five-slot element pattern (id, home, type, subject, object) for every EDB access, mapping 1:1 onto `ScanPattern`. `q:Call` is for rule-defined predicates, with `q:arg` links that carry a `q:pos` attribute. The surface sugar (`owns E`, `owner E X`) normalises to these two forms.

</option>

<option id="positional-everything" outcome="rejected">

Every atom is a positional predicate with `q:arg1..n` types, as in the predesign. This gives the planner many atom shapes to map onto scans, and it needs an unbounded family of position types.

</option>

## Decision Outcome

Chosen option: "match-call". A unary surface atom `p X` means derived typing in scope (`of M X p`), consistent with [ADR 0007](0007-one-declared-type.md).

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The planner has one scan form. "Which queries touch `owns`" is a plain query over `q:type` slots.

</consequence>

<consequence kind="bad">

The round-trip law holds modulo surface sugar: `render` prints the canonical form, not the user's original spelling.

</consequence>

## More Information

Amended by [ADR 0019](0019-key-marks-and-recursive-content-ids.md): `q:pos` is key-marked on `q:arg`, so argument position is part of a Call's identity. Amended by [ADR 0032](0032-stored-query-homes-and-vocabulary-ids.md): every element of a stored query has one home, and the `q:` vocabulary has reserved ids.

Amended by [ADR 0077](0077-query-references-pin-their-targets.md): references through `q:target`, `q:pred` and `q:fun` pin their targets, and a stored query is retracted with `retractProgram`.

- motivated_by:: [[concept-model#Concept model#Stored queries]] {weight: primary}
