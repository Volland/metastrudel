## Why

A Lean program that embeds LeanElpi in-process (the first is Metastrudel, whose rules read a versioned graph store) needs host predicates and resumable fuel slices in the same run. In 0.4.2 it can have one or the other:

- `Elpi.Host.runSlice` is a pure function, so a slice cannot call an `IO` host predicate.
- Host predicates exist only on the C ABI path (`leanelpi_solve_host`), which runs one query with the whole fuel budget and passes terms as JSON. Their Lean side (`CompiledProgram.declareHost`, `Elpi.Ffi.hostBuiltin`, `Elpi.Core.Builtin`) is outside `Elpi.Host`.

So a Lean host has to call engine internals, or give up slices and with them budgets and cancellation between steps. The machine already runs in any monad (`runLoop` is generic over `m`); what is missing is a stable `Elpi.Host` surface for it.

**Depends on:** `add-host-api` (the `Elpi.Host` façade, `Query`, `Slice`, `runSlice`) and `add-host-callbacks` (`CompiledProgram.declareHost`).

## What Changes

- **`Elpi.Host.declareHost`.** Declares a host predicate on a compiled program from signature text (`pred edge i:node, o:node.`), returning the new program or a located error, as `CompiledProgram.declareHost` does today but through the façade.
- **`Elpi.Host.HostFn`.** `String → Array ResultTerm → IO (Except String (Array (Array ResultTerm)))`: given the predicate name and its arguments (input arguments as zonked `ResultTerm`s, output arguments as `unbound`), the host returns every row at once (one term per output argument) or an error. No rows means the call fails. The host never sees engine terms or the store.
- **`Elpi.Host.runSliceIO`.** `(q : QueryIO) (host : HostFn) (n : Nat) : IO SliceIO`. Same contract as `runSlice`: at most `n` steps from the remaining budget; slices of any size give the same solutions in the same order as one run with the whole budget; a host call counts one step and finishes inside the slice that makes it; running out of the budget is `error outOfFuel`. A host error is `SliceIO.error (.host name msg)`. `buildGoalIO`/`parseGoalIO` build a `QueryIO` the way `buildGoal`/`parseGoal` build a `Query`.
- **Optional: `Elpi.Host.loadAst`.** Loads an `Elpi.Host.Ast.Program` (with its declarations) as a compiled program without printing and parsing it; the result is the program `loadUnits` gives for `Ast.Program.print` of it.
- **Proofs and tests.** `runSliceIO` with slices of 1 step and with one slice gives the same solutions for a goal that calls a host predicate (test over the host-callback corpus, plus a generated one). If `loadAst` ships: `loadAst p = loadUnits [("ast", p.print)]` on the `ParsePrint` corpus.

## Capabilities

### Modified Capabilities
- `elpi-host-api`: new requirements "Host predicates through the façade", "Sliced runs with host predicates", "Host calls are single steps" and "Sliced runs end on errors"; optional "Programs loaded from the AST".

## Impact

**Code:** `Elpi/Host.lean` (`declareHost`, `HostFn`, `QueryIO`, `SliceIO`, `buildGoalIO`, `parseGoalIO`, `runSliceIO`, optionally `loadAst`); `Elpi/Ffi.lean` can reuse the new `HostFn` adapter for `leanelpi_solve_host`. **Compatibility:** additive; `runSlice`, `Query` and the C ABI keep their behaviour. **Release:** 0.5.0, with the CHANGELOG naming the three additions. **Consumer:** Metastrudel ADR 0052 (`add-reasoning` section 6) is gated on this release.
