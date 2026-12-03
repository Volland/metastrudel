---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Query safety is order-free, and equality binds a variable

`X = t` binds X when exactly one side is unbound, in M3 queries and M4 rules alike. A scope variable must be bound outside its scope, and Values reach lean-elpi in normal form.

## Context and Problem Statement

In M3, `=` was a test that needed both sides bound, while in M4 rules it binds by unification. The same body was accepted by one engine and refused by the other.

M3 judged safety "up to reordering", yet let a scope variable be bound only inside its own scope (`M |- (el M _ Context _ _)`); the planner then had no eligible Match, and no theorem said that a safe query has a plan. [ADR 0054](0054-datalog-safety-is-judged-left-to-right.md) judges M4 rule safety left to right and lists only `!=`, `<` and `=<` as needing bound sides.

Equality on lean-elpi is syntactic. It agrees with the kernel's Value comparison only if Values reach lean-elpi in normal form: `dec 1.0` and `dec 1.00` must be the same term.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="equality-binds" outcome="chosen">

`X = t` binds X when exactly one side is an unbound variable, in M3 query bodies and M4 rules; it counts as a binder for safety and for head safety. `!=`, `<` and `=<` need both sides bound. In M3, boundness is the least set closed under the binding rules, so it does not depend on goal order. A scope variable of `M |- G` must be bound in the enclosing conjunction by goals other than G, and so must a variable in the type slot of a Match with the closure flag; the body of `M |- G` is judged with only what those other goals bind. Some order of the flattened body must run every goal (the planner's eligibility closure, a least fixpoint), which rules out scopes whose variables each other's bodies bind. Every safe query has a plan (`safe_has_plan`). Values reach lean-elpi in normal form (Dec normalised), so equality there is syntactic, and M4 proves `valueOfTerm_termOfValue`.

</option>

<option id="equality-tests" outcome="rejected">

Keep `=` as a test in both engines. M4 rules that bind by unification would have to be rewritten, and lean-elpi would need a separate builtin for equality that never binds, unlike λProlog's own `=`.

</option>

<option id="route-through-cmp" outcome="rejected">

Leave Values unnormalised on lean-elpi and route `=` and `!=` through the host's `cmp`. Every equality would cross the FFI boundary, and unification in clause heads would still compare terms syntactically.

</option>

## Decision Outcome

Chosen option: "equality-binds". One reading of `=` serves both engines, and the safety rules of M3 and M4 differ only in that M4 judges in stored order to route a clause.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

`X = alice, el X _ _ _ _` means the same in a query and in a rule body, and every safe query is guaranteed a plan.

</consequence>

<consequence kind="bad">

The safety check and the planner of M3 must handle a binder that is not a Match: an `=` step with one side unbound binds, so `ValidPlan` and the planner's eligibility test grow a case.

</consequence>

<consequence kind="risk">

Normal form must hold at every path by which a Value reaches lean-elpi (scan results, host calls, constants in stored clauses); one unnormalised path makes equal Values unequal.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0015-two-reasoning-engines]] {since: "2026-12-01", note: "= binds a variable in Datalog rules"}
- amends:: [[tg.md/adr/0014-rely-on-lean-elpi]] {since: "2026-12-01", note: "= binds a variable on lean-elpi too"}
- amends:: [[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]] {since: "2026-12-01", note: "= binds; scope variables bound outside their scope"}
- motivated_by:: [[tg.md/adr/0048-statistics-are-advisory]] {weight: secondary, since: "2026-12-01", note: "every safe query needs a plan that planOk accepts"}
- motivated_by:: [[tg.md/adr/0015-two-reasoning-engines]] {weight: primary, since: "2026-12-01", note: "both engines must accept the same bodies"}
