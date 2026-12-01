---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Negation is absence in the scoped snapshot; "closed" is about typing only

`not G` means G has no proof from the scope's members at the query time. Closed and open are about typing only.

## Context and Problem Statement

Predesign open question 6 proposed that closed-world negation be allowed only in closed contexts.

That conflates a schema property (the context has a signature) with a query semantics (the closed-world assumption), and it would block the most common negation queries in open contexts and the global view.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="scoped-absence" outcome="chosen">

`not G` in M is negation-as-failure over M's members at the query time, the same everywhere and stratified. Closed and open affect only what may be written. The planner may attach an open-world note to the results.

</option>

<option id="closed-only" outcome="rejected">

Reject or warn on `not` over open contexts. This is purer, but it forces users to design schema just to ask questions.

</option>

## Decision Outcome

Chosen option: "scoped-absence". It resolves predesign open question 6. The scope rule from [ADR 0007](0007-one-declared-type.md) bounds negation over outside endpoints: their links count only if they are members of M.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="risk">

Results over open-world data can be read as "false" when they only mean "not known here". The informational note is the only guard.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0028](0028-global-view-is-a-scope.md): "the global view" is the scope All, which is not a Context.

Amended by [ADR 0075](0075-outcomes-compose-and-faults-end-runs.md): absence over a Call needs a complete solve; otherwise the run ends with that solve's outcome.

- motivated_by:: [[concept-model#Concept model#Scope and absence]] {weight: primary}
