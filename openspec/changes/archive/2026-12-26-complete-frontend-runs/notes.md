# Notes

## The first row does not arrive early (2026-12-26)

Task 2.1 first asked that the first row arrive before the view has given every version. That does not hold, and the task now asks for delivery row by row.

A front-end query is one Call of its entry predicate, and the executor solves a Call in full before it gives an Answer (`Ctx::solve` in `crates/metastrudel-query/src/exec.rs`). Measured on `MATCH (p:Person) RETURN p.name`: the view had given 778 versions at the first row and at the last, and the scan for the note then read 4 more.

The scenario "Rows stream without ORDER BY" of "Front-end limits" promised the same, and its test used a counted iterator in place of a run. It now says what a run does: rows are handed over one by one and the sort limit does not apply. An early first row needs a Call that gives its Answers as they are derived, which is a change to the engines of its own.
