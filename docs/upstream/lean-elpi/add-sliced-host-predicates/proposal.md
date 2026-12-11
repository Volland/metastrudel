## Why

A Lean program that runs lean-elpi in-process and wants to answer some predicates from its own data (Metastrudel: stored facts and Datalog relations) needs host predicates inside resumable fuel slices. In 0.4.3 `Host.runSlice` is pure, so a slice cannot call an `IO` function, and the host-predicate machinery (`CompiledProgram.declareHost`, `Elpi.Ffi.hostBuiltin`) lives outside `Elpi.Host`.

## What Changes

Implemented on the lean-elpi branch `sliced-host-predicates` (from v0.4.3; commits `b35bca2`, `715b525` and the follow-up that adds `Elpi.Host.LF` to the library), with OpenSpec requirements in `openspec/changes/add-host-api` ("Host predicates in sliced runs", "LF solves with host judgments"), tests (`tests/Host/HostPreds.lean`, `tests/Host/LF.lean`) and a CHANGELOG entry:

- `Host.declareHost p name sigSrc`, `Host.HostFn` (the predicate name and all argument terms, to rows of output values or an error) and `Host.runSliceIO fn q n` (one fuel slice in `IO`, slice-size independent, returning the fuel it used), `Host.solveSlicedIO`.
- `Host.Query` carries `ioEnv` and `hostPreds`.
- `Elpi.Host.LF`: `lfLoad`, `LFHostFn`, `lfSolveIO` (an LF goal's first answer with its proof term, bindings, fuel used and host-judgment leaves).
- Not done: `loadAst`, which Metastrudel does not need (it prints and loads).

## Impact

Additive; `Host.Query` gains two fields (code that builds a `Query` by hand must add them). Release: 0.5.0 (or 0.4.4). Metastrudel consumer: `add-reasoning` tasks 6.2 to 6.4, whose lakefile points at the branch until the release (TEMP commit `54b4575`).
