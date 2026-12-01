---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A rule-defined predicate is a q:Pred atom keyed by its home, name and arity

A predicate that a library defines or calls is a content-addressed `q:Pred` atom with key links `q:symbol` and `q:arity`, homed in the library; function symbols are `q:Sym` atoms keyed by name in the same way.

## Context and Problem Statement

A Call's `q:pred` link needs an element to point at ([ADR 0011](0011-match-and-call.md)), and a clause head defines one. Elpi names predicates by string, and `p/1` and `p/2` are different predicates.

`encode` must stay a pure function of the program and the home, with no fresh-id supply ([ADR 0012](0012-content-addressed-ids.md)), and two programs in one library that use `reach/2` must mean the same predicate.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="keyed-pred" outcome="chosen">

A predicate is a `q:Pred` atom in the library home H, content-addressed by `q:symbol` (Str) and `q:arity` (Int). Its id is a pure function of (H, name, arity), so every program in H that names `reach/2` calls the same predicate, and a predicate in another library is reached through a `q:Name` or an explicit id. Function symbols of compound terms are `q:Sym` atoms keyed by `q:symbol`. Shipped predicates and builtins (`of`, `=`, `!`) are `q:Builtin` atoms with fixed ids.

</option>

<option id="fresh-pred" outcome="rejected">

A predicate atom with a fresh id, created on first use. `encode` would need a fresh-id supply and a lookup of existing predicates, so it would no longer be pure, and two stores would give one query different ids.

</option>

<option id="pred-by-string" outcome="rejected">

The predicate as a Str Value on the Call. A Call would not point at an element, so "which clauses define what this Call calls" is a string match, and predicates of different libraries collide.

</option>

## Decision Outcome

Chosen option: "keyed-pred". The clauses of a predicate are the clauses with a head Call of it; the reasoning milestone decides which of them a solve reads.

A clause head is always a predicate of the clause's own home: a head that Calls `of`, a builtin, a type or another library's predicate is rejected with `head-not-predicate`.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Predicate ids are stable across stores and can be pinned in golden vectors. Each library has its own predicates, told apart from other libraries' predicates by its home.

</consequence>

<consequence kind="bad">

Moving rules to another library changes every predicate id, and so every Call and clause id that refers to them.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0078](0078-hypothetical-clauses-are-not-rules.md): a hypothetical clause is a `q:HypClause`, never a `q:Clause`, so the clauses of a predicate are its home's live `q:Clause` atoms whose head Calls it, read through the codec's `clausesOf`.

- motivated_by:: [[tg.md/adr/0012-content-addressed-ids]] {weight: primary}
- motivated_by:: [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]] {weight: secondary}
