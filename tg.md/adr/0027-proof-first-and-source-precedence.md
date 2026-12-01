---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Proof-first verification, and which source wins

Verification prefers a Lean proof, then a differential test. On conflict the Lean source wins.

## Context and Problem Statement

The proof-first policy shapes every change, but it was written only in the OpenSpec configuration.

Three documents also called themselves normative: a code block in the predesign, the kernel invariants and the kernel spec. The predesign predates the ADRs and disagrees with them in places, and nothing said which text wins.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="lean-first-ordered" outcome="chosen">

Verification preference: a Lean proof with no `sorry`; then a differential test against the Lean reference; then unit, integration and end-to-end tests, used only where the requirement is about I/O, concurrency, performance or the FFI boundary. Precedence on conflict: (1) the Lean source, (2) OpenSpec specs, (3) `tg.md/kernel-invariants.md`, (4) ADRs, for reasons and for anything no spec covers yet, (5) `docs/predesign.md`, as history and as the plan for milestones with no spec. The Lean development has no axioms, and the `sorry` count never grows.

</option>

<option id="prose-first" outcome="rejected">

Specs are normative and Lean follows them. Then two artefacts need to be kept equal by review, and the differential oracle would be judged against prose.

</option>

## Decision Outcome

Chosen option: "lean-first-ordered". A conflict between two levels is a defect in the lower one and is fixed there.

A Lean change that contradicts a spec scenario lands together with the spec edit, in the same change, and is reviewed as a decision, so the Lean source never becomes normative by accident. "Reference" always means the Lean executable `metastrudel-ref`; the Rust in-memory store is called the in-memory store.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Every law has one oracle, and a reader knows where to look when two documents disagree.

</consequence>

<consequence kind="bad">

A requirement cannot be finished by writing prose: it needs a Lean statement first, which is slower at the start of each milestone.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

From M1, `tg.md/typing-rules.md` (the checker rule ids) ranks with `tg.md/kernel-invariants.md`, under the same clause: a lower source adds scenarios, never conditions.

- motivated_by:: [[constraints#Constraints#lean-elpi trust boundary]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0001-record-architecture-decisions]] {weight: primary}
