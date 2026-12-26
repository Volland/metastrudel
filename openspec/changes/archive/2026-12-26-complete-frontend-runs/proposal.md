# Proposal

## Why

Splitting the long `frontends` requirements (`tighten-frontends-requirements`) showed three obligations that the front-end run (M7) meets only in part:

- A request must accept a deadline and a cancellation token. `FrontendRunOptions` has neither, although `RunOptions` below it has both.
- Rows must be assembled one Answer at a time. `RowStream` does so, but only tests use it: `run_compiled` collects every Answer, then every row.
- A result must carry the note `multi-valued-property`. `multi_valued_properties` is called only by tests, and `FrontendOutput` has no place for a note. It also matches the exact key type, while a property access matches subtypes of the key too, so it misses some cases.

## What Changes

- `FrontendRunOptions` gets `deadline` and `cancel`, passed on to the run.
- A new `stream_compiled` hands each row to the caller as its Answer arrives. `run_compiled` is built on it.
- `FrontendOutput::Rows` gets `notes`. The run finds the accessed keys in the Compiled program and looks for the first Element with several Values, subtypes of the key included.
- The three `implements` edges lose `confidence: partial`.

## Capabilities

### Modified Capabilities
- `frontends`: Multi-valued properties are noted; Result rows are streamed; Requests carry run budgets; Front-end limits (one scenario reworded, `notes.md`).

## Impact

`crates/metastrudel-engine/src/frontend.rs`, `crates/metastrudel-frontends/src/rows.rs` and their tests. `FrontendOutput::Rows` has a new field, so code that builds it must change; code that matches it with `..` does not. No Lean code, wire format or theorem changes. ADRs 0074, 0075 and 0089 bind the area and are unchanged.
