# Changelog

All notable changes to Metastrudel. Versions follow [Semantic Versioning](https://semver.org/);
before 1.0 a minor version may change any interface. Crates are not published (`publish = false`).

## [0.2.0] — unreleased

Milestones M2 (query codec) and M3 (query engine), both in progress.

### Added

- **Query codec (M2, `add-query-codec`, 26/34 tasks).** The shipped `q:` vocabulary and base
  initial graph; the canonical query AST and its wire format; codec encode, decode, clauses,
  normalize, surface parse and print, present, retract and echo behind a C ABI with a runtime
  lifecycle; the link to lean-elpi through `Elpi.Host`; `ElpiFrontend`; codec test vectors and
  differential commits of stored queries.
- **Query engine (M3, `add-query-engine`, 22/37 tasks).**
  - Lean: query semantics (`Eval`), plans with `planOk` (`Plan`), history scans (`History`),
    the front door of a query (instantiate, then refuse a Call, an unsafe variable or an
    unsupported goal, in that order) and format 2 query and store vectors
    (`testvectors/v2/query/`, `testvectors/v2/store/`).
  - Store read contract: advisory statistics (`Stats`: versions, estimates, distinct counts),
    fallible `get`, streaming `scan`, history scans with cursors and the future-view check,
    on the in-memory store and in the store conformance suite (new `query_store` tests with a
    fault-injecting view).
  - `metastrudel-query`: the safety check, the cost-based planner (filters as soon as
    eligible, then the cheapest eligible Match; lookups for known ids) and the streaming
    executor (cursor stack, negation as a first-witness probe, answer sets, answer and version
    limits, deadline, cancellation, `Failed` on a store fault, outcome precedence).
  - `metastrudel-query-conformance`: `run_all::<S>()` replays every `queries` and `planChecks`
    vector entry through the engine and runs the query requirement tests against any store;
    the in-memory store passes it.

### Changed

- Workspace version 0.1.0 → 0.2.0.
- `metastrudel-store-conformance` exposes its vector parsing helpers and replays history
  entries; `Target::history` returns a `HistoryPage`.

### Not yet done

- M3 Lean proofs (tasks 3.1–3.6; 22 tracked `sorry`, target 14), differential tests against
  `metastrudel-ref` (10.1, 10.2), and the trace, docs and final sweeps (12–14).
- M2 task 0.2 (lean-elpi upstream requests) and its remaining tasks.

## [0.1.0] — 2026-12-02

Milestones M0 (kernel) and M1 (typing), both archived.

### Added

- **Kernel (M0, `add-kernel`).** The Lean kernel as one list-based model that is both the
  specification and the executable reference `metastrudel-ref` (serve, gen, check-small);
  both encodings, BLAKE3 content ids, the prelude, commit and its laws with proofs.
  The Rust core (types, codecs, identity, prelude table, kernel, store traits), the in-memory
  store, the store conformance suite, trybuild, loom and fuzz checks, differential testing
  against `metastrudel-ref`, mutation testing and the format 1 test-vector corpus.
- **Typing (M1, `add-typing`).** The FastChecker, `Sig`/`Typing`/`FastCheck` in Lean,
  `metastrudel-types` and the typing vectors.
- Specs for milestones M1–M7 as OpenSpec changes, ADRs 0001–0069, the typed-graph docs in
  `tg.md/`, and the project site.
