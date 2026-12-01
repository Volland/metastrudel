---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# The FastChecker defers External predicates, and commit mode fails closed without an ElpiChecker

The FastChecker never decides an External predicate: it judges the rest and defers that part. With no ElpiChecker, a deferred commit-mode predicate rejects the commit, and an offline one never blocks it.

## Context and Problem Statement

The predesign routes every refinement outside the decidable fragment to the ElpiChecker as `External(rule_id, mode)`, with mode commit (with a budget) or offline. The ElpiChecker arrives at M6, and an engine may run without it.

The FastChecker evaluates refinements whenever it judges a `range` or `domain` rule. M1 must fix what it does with a predicate it cannot evaluate, because that decides whether unchecked data can enter a closed Context, and because M6 builds on the answer.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="defer-fail-closed" outcome="chosen">

The Lean typing semantics takes the judgment of External predicates as a parameter. The FastChecker computes its verdict with every External predicate counted as holding, so its own violations never depend on one, and it hands each External predicate a Value or Element needs to the ElpiChecker as deferred work (M6 names this an External obligation). With no ElpiChecker, every deferred commit-mode predicate rejects the commit and offline ones stay pending. M1 stores no External predicate (no prelude Link type carries one until M6, and id 34 is left free for it), so in M1 this is a property of the Lean semantics, pinned by examples on a hand-built signature view.

</option>

<option id="fast-fails-it" outcome="rejected">

The FastChecker treats an External predicate as not holding when no ElpiChecker runs, and reports a `range` violation. The FastChecker's verdict would then depend on engine configuration, and the violation would not say that a check was missing.

</option>

<option id="fail-open" outcome="rejected">

Treat every External predicate as holding when no ElpiChecker runs. Data would enter a closed Context without the check its Signature asks for, and nothing would say so.

</option>

## Decision Outcome

Chosen option: "defer-fail-closed".

The FastChecker's violation set is a function of the data alone, and the rejection for a missing ElpiChecker comes from the composed checker of M6, with its own rule id.

**Amendment (review round 3, TY-09).** The deferred work is a list of `Obligation`s, defined in M1 with the fields of M6's obligation identity: checking predicate (an Id), mode, Context, carrier, subject Term and refined type. The judgment parameter is `ExtJudge := Obligation → Bool`; `Typed` takes it and a carrier, and M1 proves `typed_ext_mono`. M1's `deferred` returns `Obligation`s; M6 adds the `Typed` case for Element subjects of refined atom types. Nothing in M1 rejects a commit for a deferred Obligation: "a deferred commit-mode predicate rejects the commit" is a requirement on M6. What `of` sees after M6 is settled by ADR 0071.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The verdict never claims more than was checked, and the FastChecker's differential oracle does not depend on whether lean-elpi is present.

</consequence>

<consequence kind="bad">

M1 has no way to store a refinement outside the decidable fragment. A user who needs one waits for M6.

</consequence>

<consequence kind="risk">

M6 must report the deferred predicates exactly as this semantics defers them; a second, different notion of "deferred" would split the oracle.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0071](0071-of-is-fail-closed-after-m6.md): `of` stays fail-closed for External predicates after M6, for positive occurrences only. See [ADR 0083](0083-commit-mode-guarantee-covers-changed-frames.md) for the commit-mode guarantee.

- motivated_by:: [[tg.md/adr/0005-parameterised-signatures]] {weight: primary}
- motivated_by:: [[tg.md/adr/0014-rely-on-lean-elpi]] {weight: secondary}
