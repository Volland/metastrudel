# reasoning

## MODIFIED Requirements

### Requirement: Lean runtime threading
Every call into the Lean runtime SHALL run on a dedicated pool of OS threads registered with Lean once, owned by `metastrudel-lean-sys`, by default `min(4, available cores)`. A lean-elpi solve SHALL stay on one worker; its suspended query stays in a Lean-side table, and only a `u64` handle crosses the ABI. Host predicates, and calls a worker makes into its own pool, SHALL run on that worker ([[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]]).
Verification: integration; benchmark.

#### Scenario: More solves than workers
- **GIVEN** a pool of 4 workers
- **WHEN** 16 solves are started at once
- **THEN** all 16 complete with the answers each gets alone

#### Scenario: A job calls the pool from its worker
- **WHEN** a job on either lane calls the pool on either lane
- **THEN** the inner call returns its result, and nothing waits for the outer job to end

### Requirement: Typing predicate evaluation
`of` SHALL route to `datalog` as a leaf SCC. The Datalog engine SHALL compute its rows with M1's Rust `typed` through a `Typer` trait in `metastrudel-core`, which `metastrudel-types` implements and `metastrudel-engine` supplies, calling it at most once per (scope, element, type) in a solve. lean-elpi SHALL reach `of` only through `metastrudel.call`.
Verification: differential (generated views with `sub_of`, Bindings and refinements); integration.

#### Scenario: lean-elpi asks Datalog for of
- **GIVEN** `safe X :- person X, pi y\ (trusted y => reach X y).` routed to lean-elpi
- **WHEN** `safe X` is solved in scope team42
- **THEN** `person X` is answered through `metastrudel.call` from the Datalog engine's `of` relation in team42

#### Scenario: A solve reads its own view
- **GIVEN** a Typer that typed `email` in one view, in which Email is a type
- **WHEN** a new solve begins over a view without Email, at the same address and as-of
- **THEN** the typing fails, as in that view
