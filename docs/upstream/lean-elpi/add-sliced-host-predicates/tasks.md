## 1. Façade

- [ ] 1.1 `Elpi.Host.declareHost` over `CompiledProgram.declareHost`, with located errors
- [ ] 1.2 `HostFn`, `QueryIO`, `SliceIO`, `buildGoalIO`, `parseGoalIO`
- [ ] 1.3 `runSliceIO` over `runLoop` in `IO`, with the `hostBuiltin` adapter built from a `HostFn` (and `Elpi.Ffi.solveHost` moved onto it)
- [ ] 1.4 Optional: `loadAst`

## 2. Tests

- [ ] 2.1 `tests/Host/HostSlices.lean`: one test per scenario of "Host predicates through the façade" and "Sliced runs with host predicates"
- [ ] 2.2 Generated equivalence: random host tables and goals, slices of 1 step against one slice
- [ ] 2.3 If 1.4 ships: `loadAst` against `loadUnits` on the `ParsePrint` corpus

## 3. Release

- [ ] 3.1 Component and change sections in `tg.md/`; CHANGELOG entry naming `declareHost`, `HostFn` and `runSliceIO`
- [ ] 3.2 Release 0.5.0
