---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# lean-elpi gains host predicates in sliced runs on its stable Host API

Metastrudel needs host predicates and resumable fuel slices in the same run. lean-elpi 0.4.2 offers them only apart, so M4 asks lean-elpi for a Host API change instead of calling engine internals.

## Context and Problem Statement

[ADR 0014](0014-rely-on-lean-elpi.md) says Metastrudel uses lean-elpi only through `Elpi.Host`, with host predicates for EDB access and fuel slices for budgets and cancellation.

In lean-elpi 0.4.2 (`tg.md/constraints.md`), `Host.runSlice` is a pure function, so a slice cannot call an `IO` host predicate. Host predicates exist only on the C ABI path (`leanelpi_solve_host`, JSON term trees, one run with the whole budget), and their Lean side (`CompiledProgram.declareHost`, `Elpi.Ffi.hostBuiltin`, `Elpi.Core.Builtin`) is outside `Elpi.Host`. Metastrudel's Lean package runs lean-elpi in-process, so it would have to call those internals or give up slices.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="upstream-host-change" outcome="chosen">

Propose a lean-elpi change (0.5) that adds to `Elpi.Host`: `declareHost`, which declares a predicate from signature text; a `HostFn` type, a Lean function from the predicate name and argument `ResultTerm`s to `IO` rows or an error; and `runSliceIO`, which runs one fuel slice with a `HostFn` and keeps the contract of `runSlice` (same solutions in the same order for any slice size). Optionally `loadAst`, which loads an `Elpi.Host.Ast.Program` without printing and parsing it. Metastrudel's `Elpi/Builtins.lean` implements `HostFn` and does its own byte encoding; lean-elpi stays agnostic of Metastrudel's encodings.

</option>

<option id="call-internals" outcome="rejected">

Build a `Builtin IO` from `Elpi.Core.Builtins` and drive `Elpi.Runtime` directly. It works today, but it breaks ADR 0014 and ties Metastrudel to code lean-elpi may change in any release.

</option>

<option id="json-ffi" outcome="rejected">

Use the C ABI `leanelpi_solve_host` from Rust. It has no slices, so a budget cannot be checked or a query cancelled between steps, and every fact crosses as JSON.

</option>

## Decision Outcome

Chosen option: "upstream-host-change". M4's lean-elpi tasks are gated on a lean-elpi release with the change; the Datalog engine, routing and the Lean semantics do not wait for it.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The engine boundary stays one stable API, and other lean-elpi hosts gain sliced host predicates.

</consequence>

<consequence kind="risk">

M4's lean-elpi half depends on an upstream release and on a toolchain bump if lean-elpi moves past Lean 4.35.0. The constraint in `tg.md/constraints.md` must be updated to the new version when it lands.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[constraints#Constraints#lean-elpi platform]] {weight: primary, note: "0.4.2 has slices and host predicates only apart"}
- motivated_by:: [[tg.md/adr/0014-rely-on-lean-elpi]] {weight: primary}

Amended by [ADR 0074](0074-budgets-across-engines.md): the last slice runs `min(slice, limit − used)` steps, so slice size changes neither the answers nor the outcome of a sliced run.
