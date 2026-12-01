---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A predicate's clauses share its home, and a rule set reads the caller's scope

The clauses of a rule-defined predicate are the clauses homed in the predicate's home. A rule set applies wherever it is called, and its Match atoms read the scope of the Call, not the rule set's home.

## Context and Problem Statement

[ADR 0013](0013-rules-scoped-by-home.md) scopes `domain`, `range` and `card` rules by the home of the rule link. M4 adds rule-defined predicates, so the same question arises for them: which clauses define a predicate, and which facts do they read?

[ADR 0032](0032-stored-query-homes-and-vocabulary-ids.md) gives every element of a stored query one home, normally a `q:Library` context. If any context could add clauses to any predicate, the meaning of a Call would depend on data the caller never named, and anyone who can write somewhere could change every query that calls the predicate.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="home-defines-caller-scopes" outcome="chosen">

A predicate's definition is the set of `q:Clause` elements, visible in the view, whose head Calls the predicate and whose home is the predicate's home. A clause homed elsewhere never extends it. When a predicate is called in scope S, every Match in its clauses reads S, and a scoped goal `M |- G` inside a clause changes the scope for G only. The rule set's home decides identity and provenance (who defined the predicate), never which facts are read.

</option>

<option id="ambient-by-scope" outcome="rejected">

Mirror ADR 0013 literally: a query in scope M uses every rule set homed in M or in a signature M conforms to, and a predicate collects clauses from all of them. Query meaning would then change when a signature gains a clause, two contexts would answer the same Call differently, and the set of clauses could not be read from the query alone.

</option>

<option id="rules-read-their-home" outcome="rejected">

A rule set's Match atoms read the members of the rule set's own home. Rule sets live in `q:Library` contexts that hold no user data, so every rule would see nothing unless the user restated the scope in each clause.

</option>

## Decision Outcome

Chosen option: "home-defines-caller-scopes". It keeps ADR 0013's principle that home says who asserted something, and adds no new concept.

A Call names its predicate by `Ref(id)`, the predicate's home names its definition, and the Call's scope names the facts.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The clauses a query uses can be listed from the stored query and the view alone, so routing, stratification and caching have a fixed input. Writing into a data context cannot change any predicate.

</consequence>

<consequence kind="bad">

Extending a shipped or shared predicate needs a new predicate in the user's library that calls the old one, not a clause added in place.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0013-rules-scoped-by-home]] {weight: primary, note: "home is provenance, applied to rule-defined predicates"}
- motivated_by:: [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]] {weight: secondary, note: "a predicate's id already includes its home"}
- motivated_by:: [[concept-model#Concept model#Scope and absence]] {weight: secondary}

Amended by [ADR 0078](0078-hypothetical-clauses-are-not-rules.md): the clauses of p are the live `q:Clause` atoms, never `q:HypClause`, and M4 reads them through the codec's `clausesOf`. Amended by [ADR 0079](0079-lean-elpi-program-encoding.md): "a rule set reads the caller's scope" is realised on lean-elpi by an explicit scope argument; inside a clause, `q.here` is the scope of the Call being evaluated.
