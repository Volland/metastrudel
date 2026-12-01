---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A rule base reaches lean-elpi with the scope as an explicit first argument

`Elpi/Compile.lean` translates a rule base into a lean-elpi program in which every predicate takes the current scope as its first argument, `M |- G` replaces that argument, and Matches, routed Calls and comparisons become host predicates.

## Context and Problem Statement

M4 hands rule bases routed to lean-elpi to `Elpi/Solve.lean`, which "decodes the clauses to `Elpi.Host.Ast` and loads them". How the canonical query AST becomes a runnable lean-elpi program was not specified.

That translation is exactly where [ADR 0046](0046-scopes-do-not-accumulate.md) says the engines can disagree: a scoped goal must replace the scope, not accumulate it with `=>`, and every Match, Call and comparison inside a clause must read the scope of the Call being evaluated. Without a fixed encoding the agreement law of [ADR 0015](0015-two-reasoning-engines.md) depends on an unwritten choice.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="explicit-scope-argument" outcome="chosen">

`Elpi/Compile.lean` defines `toRunnable : RuleBase → Elpi.Host.Ast.Program`, a total function:

- every rule-defined predicate takes the current scope as an extra first argument, and every Call in a body passes the scope it is evaluated in;
- `M |- G` compiles G with M in that argument and never uses `=>`;
- a Match becomes `metastrudel.scan` with the current scope as the pattern's `member_of`;
- a Call routed to `datalog`, and every Call of `of`, becomes `metastrudel.call` with the current scope;
- `<` and `=<` become `metastrudel.lt` and `metastrudel.le`; `=` is lean-elpi unification and `!=` its negation, sound because Values reach lean-elpi in normal form ([ADR 0076](0076-safety-is-order-free-and-equality-binds.md)).

`#guard`s pin nested `|-` (the innermost scope wins) and the `of` path.

</option>

<option id="context-by-implication" outcome="rejected">

Load the scope as a hypothetical fact (`current_scope M => G`) and read it in each host call. Nested scopes would accumulate two `current_scope` facts, which is the plain `=>` accumulation ADR 0046 forbids.

</option>

<option id="global-scope-register" outcome="rejected">

Keep the scope in a Rust-side register that host predicates read, switched by `|-`. Backtracking out of a scoped goal would have to restore the register, which lean-elpi's search does not tell the host about.

</option>

## Decision Outcome

Chosen option: "explicit-scope-argument". The translation is part of the `reasoning` spec ("lean-elpi program encoding"), and the agreement proptests generate nested scopes.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The scope a goal reads is visible in the compiled program, so the innermost-scope rule is a property of one total function that `#guard`s and differential tests can check.

</consequence>

<consequence kind="bad">

Every compiled predicate has one more argument than its stored arity, so lean-elpi error messages and proof terms show the extra scope argument and must be mapped back for users and for M6 Certificates.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0015-two-reasoning-engines]] {since: "2026-12-01", note: "rule bases reach lean-elpi through Elpi/Compile.lean"}
- amends:: [[tg.md/adr/0014-rely-on-lean-elpi]] {since: "2026-12-01", note: "rule bases reach lean-elpi through Elpi/Compile.lean"}
- amends:: [[tg.md/adr/0046-scopes-do-not-accumulate]] {since: "2026-12-01", note: "the lean-elpi encoding of innermost scopes"}
- motivated_by:: [[tg.md/adr/0015-two-reasoning-engines]] {weight: primary, since: "2026-12-01", note: "the agreement law"}
- motivated_by:: [[tg.md/adr/0014-rely-on-lean-elpi]] {weight: secondary, since: "2026-12-01", note: "only Elpi.Host"}
