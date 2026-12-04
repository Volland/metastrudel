---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# In scope All, the typing predicate judges in Root

When `of` is evaluated in scope All, it judges typing in Root, so Bindings come from Root only and refinements are evaluated over Root's members; a goal that needs a Context's Bindings scopes the goal.

## Context and Problem Statement

M1's `Typed` takes a Context M. A Call of `of` has a scope, which may be All ([ADR 0028](0028-global-view-is-a-scope.md)), and All is not a Context, so `of` needs some Context to judge in.

M4's design maps All to Root, which has no `conforms_to` Link. This was implicit: ADR 0028 says Root is only the top of the home tree, yet typing in All then binds no Parameter, and the scenario "Parameter typed through the scope's Binding" gives no answer in All. The effect is visible to users and needs a record.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="all-judges-in-root" outcome="chosen">

In scope All, `of` judges in Root: `scopeCtx .all = rootId`. Declared types, `sub_of`, Primitives and refinements apply as in any Context; Parameters bound only by other Contexts' Bindings give no answer. A goal that needs a Context's Bindings is written `M |- p X`.

</option>

<option id="all-is-union-of-contexts" outcome="rejected">

In All, `of` holds when it holds in some Context. A Parameter could then mean Person and Robot at once, and `not (agent X)` in All would depend on every Context in the store, which ADR 0028 rules out for scope All.

</option>

<option id="of-refused-in-all" outcome="rejected">

Refuse `of` in scope All. Every unary surface atom `p X` in an unscoped query would fail, although declared types and `sub_of` give a clear answer there.

</option>

## Decision Outcome

Chosen option: "all-judges-in-root". The `reasoning` spec ("Typing predicate scope and domain") states it with a scenario.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

`of` in All has one meaning that does not depend on which Contexts exist, and it equals the FastChecker's judgment in Root.

</consequence>

<consequence kind="bad">

A user who types `agent X` without a scope gets no answer even when every Context binds Agent, and has to learn to scope the goal.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0028-global-view-is-a-scope]] {since: "2026-12-01", note: "typing in All is typing in Root"}
- motivated_by:: [[tg.md/adr/0007-one-declared-type]] {weight: primary, since: "2026-12-01", note: "one typing judgment"}
