# Notes

## Three obligations met only in part (2026-12-25)

All three were hidden in long requirements, where a link for one behaviour made the whole requirement look implemented.

- **Run budgets.** A request must accept a deadline and a cancellation token. `FrontendRunOptions` (`crates/metastrudel-engine/src/frontend.rs`) has only the step, version and answer limits. `RunOptions` below it has both fields.
- **Streamed rows.** Rows must be assembled one Answer at a time. `RowStream` does this and is tested, but only tests use it: `run_compiled` collects all Answers and all rows first.
- **The `multi-valued-property` note.** The result must carry it. `multi_valued_properties` computes it and is tested, but only tests call it, and `FrontendOutput` has no field for notes.
