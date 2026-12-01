---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Typing violations come from checker "fast", with their own rule ids

The FastChecker reports violations with source `checker("fast")`, rule ids from a separate list, and one violation per failing rule Link.

## Context and Problem Statement

[ADR 0033](0033-violation-model-and-post-delta-view.md) gave a violation a source, but the Lean `Violation.rule` still ranges over kernel rule ids only, and nothing fixes the granularity of a checker's violations.

M1 adds the first real checker. Its violation set is the differential oracle between the Lean FastChecker and the Rust one, so the rule ids, the elements each violation names and its Context must be fixed by the text, as the kernel's are.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="separate-list-per-rule-link" outcome="chosen">

Typing rule ids live in one list, `tg.md/typing-rules.md`, disjoint from the kernel rule ids. `Violation.rule` becomes a sum of a kernel rule id and a typing rule id. The FastChecker's source is `checker("fast")`. A violation names one primary Element, then the related Elements sorted by id, and the Context it was judged in. Where a requirement can fail against several rule Links, there is one violation per failing rule Link, so that the set does not depend on how the rules are grouped.

</option>

<option id="extend-kernel-ids" outcome="rejected">

Add the typing rules to `tg.md/kernel-invariants.md` and to the kernel `RuleId`. The kernel would name rules that it never checks, and a kernel violation could no longer be told from a checker one by its rule.

</option>

<option id="string-rule-ids" outcome="rejected">

Let a checker's rule be any string. A checker could emit a rule nobody listed, and Lean could not prove that the Rust set equals its own without a closed type.

</option>

<option id="per-element-merged" outcome="rejected">

One violation per primary Element, naming every rule Link it fails. It is shorter, but the related list then depends on how many signatures a Context conforms to, which makes small schema edits change unrelated violations.

</option>

## Decision Outcome

Chosen option: "separate-list-per-rule-link".

The names `domain`, `range` and `card` are reused as typing rule ids, as the kernel invariants' cascade example already assumes. No typing rule id equals a kernel rule id, so the JSON format can carry both as plain strings.

**Amendment (review round 3, X-11).** The list in `tg.md/typing-rules.md` is named the **checker rule ids**, grouped by category: category `fast` holds the FastChecker's ids (the typing rule ids, ten from [ADR 0081](0081-refined-value-types.md), which adds `refined-instance`), and category `tx` holds the eight ids M6 adds (`external-shape`, `external-predicate`, `external-fails`, `external-budget`, `external-error`, `external-unavailable`, `ledger-write` and `ledger-scope`), whose violations carry the source of the checker that finds them. No checker rule id equals a kernel rule id or an id of another category. "Typing rule id" means a checker rule id of category `fast`. Non-Violation error codes are not checker rule ids.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A client can tell from the rule alone whether a write broke the kernel or a Signature, and the Rust set can be compared with the Lean set as data.

</consequence>

<consequence kind="bad">

A delta that breaks one Link against three rule Links reports three violations.

</consequence>

<consequence kind="risk">

A later checker (the ElpiChecker at M6) needs its own rule-id list and source name. Reusing `fast` for it would make the two indistinguishable. The amendment above gives each checker a category in one list for this reason.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0033-violation-model-and-post-delta-view]] {since: "2026-12-01", note: "checker violations carry typing rule ids"}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary}
