---
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# lean-elpi is Nestor's logic-programming engine

## Context and Problem Statement

Nestor needs logic programming for queries, rules and user typing rules. lean-elpi (written in Lean by the project author) already provides the full λProlog engine. It also has a stable host API, a C ABI with a Rust crate, host callback predicates, resumable fuel slices, bulk fact loading, and an LF layer with kernel-checked proof certificates. The predesign planned a stdio sidecar first and a custom in-process ABI later.

## Considered Options

<option id="rely" outcome="chosen">

Use lean-elpi for all higher-order logic programming (Datalog-fragment rules may run natively instead, see ADR 0015), only through `Elpi.Host`. Run it in-process from the start, following lean-elpi's ABI and Rust trampoline pattern. Do EDB access through host predicates with Nestor's byte encoding, budgets and cancellation through fuel slices, and certified user typing rules through the LF layer.

</option>

<option id="sidecar-first" outcome="rejected">

A sidecar first (predesign M4), then a custom in-process ABI (M6). This would rebuild what lean-elpi already ships and delay host-predicate access by two milestones. The sidecar remains only as a debug mode.

</option>

<option id="own-engine" outcome="rejected">

Build Nestor's own logic-programming engine. This duplicates lean-elpi and loses its LF proof layer.

</option>

## Decision Outcome

Chosen option: "rely". The Lean package depends on lean-elpi through Lake and pins its toolchain. lean-elpi's stable surface is a project constraint (`tg.md/constraints.md`). The native Datalog reasoner stays beside it for the first-order fragment ([ADR 0015](0015-two-reasoning-engines.md)).

### Consequences

<consequence kind="good">

User typing rules beyond the decidable fragment can carry certificates checked by the Lean kernel. That extends the proof-first policy past the FastChecker.

</consequence>

<consequence kind="good">

The M4 and M6 milestones shrink: there is no custom ABI design and no sidecar protocol to specify.

</consequence>

<consequence kind="risk">

Nestor's release cadence is tied to lean-elpi's (Lean toolchain bumps, Host API changes). Nestor's needs (byte-encoded host predicates, cancellation) should be raised as lean-elpi changes rather than worked around.

</consequence>

## More Information

lean-elpi is an engine below the single Nestor DSL and its stored `q:` metagraph ([ADR 0016](0016-one-language-one-stored-form.md)).

- motivated_by:: [[constraints#Constraints#lean-elpi platform]] {weight: primary}
