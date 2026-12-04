## ADDED Requirements

### Requirement: Host predicates through the façade
`Elpi.Host` SHALL let a caller declare a host predicate on a compiled program from signature text, and SHALL define `HostFn`, a function from the predicate name and its arguments as result terms to `IO` rows or an error. Input arguments SHALL reach the host zonked; output arguments SHALL reach it as `unbound`. Each row SHALL hold one term per output argument; a row of another length, or a term that does not check against the declared type, SHALL be an error naming the predicate.

#### Scenario: Declared host predicate
- **WHEN** `pred edge i:node, o:node.` is declared as a host predicate and a goal `edge a X` runs with a host that returns the rows `[b]` and `[c]`
- **THEN** the solutions bind `X` to `b`, then to `c`

#### Scenario: Bad row length
- **WHEN** the host returns a row with two terms for `edge`, which has one output argument
- **THEN** the run ends with a host error naming `edge`

#### Scenario: Host predicate without a host
- **WHEN** a program with a declared host predicate runs through `runSlice`, which has no host
- **THEN** calling the predicate is a runtime error naming it, as through `leanelpi_solve`

### Requirement: Sliced runs with host predicates
`Elpi.Host.runSliceIO` SHALL run at most `n` resolution steps of a query from its remaining budget with a `HostFn`, returning a solution with a resumable query, `exhausted`, `paused` with a resumable query, or an error. Slices of any size SHALL give the same solutions in the same order as one run with the whole budget.

#### Scenario: Slice size does not change the answers
- **WHEN** a goal that calls a host predicate runs once with slices of 1 step and once in one slice
- **THEN** both runs give the same solutions in the same order

### Requirement: Host calls are single steps
A host call SHALL count one resolution step and SHALL complete inside the slice that makes it, so a slice boundary never falls inside a host call.

#### Scenario: Pause between host calls
- **WHEN** a goal calls a host predicate 10 times and runs with slices of 1 step
- **THEN** the run pauses at least 10 times and the host is called exactly 10 times

### Requirement: Sliced runs end on errors
Running out of the budget SHALL end a sliced run with `error outOfFuel`. A host error SHALL end it with an error that names the predicate and carries the host's message.

#### Scenario: Host error
- **WHEN** the host returns an error for `edge`
- **THEN** the slice returns an error naming `edge` with the host's message, and no further solution

#### Scenario: Budget runs out
- **WHEN** a goal needs more steps than its budget
- **THEN** the last slice returns `error outOfFuel`

### Requirement: Programs loaded from the AST
`Elpi.Host.loadAst` SHALL load an `Elpi.Host.Ast.Program` as a compiled program without printing and parsing it, and the result SHALL behave as the program `loadUnits` gives for the printed AST. (Optional for 0.5.0: if `loadAst` does not ship, drop this requirement.)

#### Scenario: AST and text agree
- **WHEN** every program of the parse-print corpus is loaded once through `loadAst` and once through `loadUnits` of its printed form
- **THEN** the same goals give the same solutions on both
