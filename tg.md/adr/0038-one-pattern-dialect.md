---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# One pattern dialect, matched by partial derivatives in Lean and Rust

A `pattern` is a small regular-expression syntax with whole-value matching, whose reference matcher is Antimirov partial derivatives in Lean. Rust implements the same construction.

## Context and Problem Statement

A `pattern` refinement decides whether a Str Value has a type, so the Lean reference and the Rust FastChecker must give the same answer for every pattern and every input.

Common regex engines disagree with each other on syntax and on edge cases (Unicode classes, anchors, empty alternatives, lazy quantifiers), and backtracking engines take exponential time on some patterns, which a write path cannot allow.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="antimirov-restricted" outcome="chosen">

A restricted syntax: literals, `.`, character sets with ranges and negation, `\d`, `\w`, `\s`, grouping, `|`, `*`, `+`, `?` and counted repetition up to 1,000, with no anchors, back-references, look-around, lazy quantifiers or flags. A pattern matches the whole Value, by Unicode scalar value. Its size after counted repetition and `+` are expanded is at most 256 positions (`+` doubles a sub-pattern's positions, `{n,}` multiplies them by n + 1, `{n,m}` by m; review round 3, TY-02), and unescaped `^` and `$` are not literals (TY-03). The Lean matcher computes sets of Antimirov partial derivatives, of which there are at most size + 1, so the work is linear in the input length. Rust implements the same parser and the same construction, and is tested differentially against Lean on generated patterns and inputs.

</option>

<option id="brzozowski" outcome="rejected">

Brzozowski derivatives. Without a normal form the derivatives grow, and the normal form that keeps them finite (similarity up to associativity, commutativity and idempotence) does not bound their number by the pattern size, so the cost guarantee would need a harder proof.

</option>

<option id="rust-regex-crate" outcome="rejected">

Rust uses the `regex` crate and Lean follows its syntax. The crate's syntax and Unicode tables are large and change between versions, and Lean would have to reproduce them to stay the reference.

</option>

## Decision Outcome

Chosen option: "antimirov-restricted". `match_iff` proves that the matcher agrees with an inductive language semantics, and `pderiv_bound` proves the size bound. An invalid pattern is rejected by the kernel's `meta-shape` rule.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

One semantics, proved in Lean, with a bound on the cost of every match that does not depend on the input.

</consequence>

<consequence kind="bad">

Users cannot paste patterns from other engines that use anchors, Unicode property classes or case-insensitive flags. `^` and `$` are not needed (matching is always whole-value) but are rejected rather than ignored.

</consequence>

<consequence kind="risk">

The bound is at most n · (s + 1) derivative steps, O(n · s²) term operations, for an input of n scalar values and a pattern of s positions; the cost is stated and tested as a step count, not as wall time. With s = 256 and a 1 MiB Str, one match can still take noticeable time; the Rust matcher may cache transitions, as long as its answers equal the Lean ones.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary}
- motivated_by:: [[tg.md/adr/0037-value-refinement-link-types]] {weight: secondary}
