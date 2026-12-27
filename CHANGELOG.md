# Changelog

All notable changes to Metastrudel. Versions follow [Semantic Versioning](https://semver.org/);
before 1.0 a minor version may change any interface.

## [Unreleased]

### Fixed

- `metastrudel import` is judged as a client commit. It could write into the Verdict ledger, and it
  took every External predicate to hold.
- On redb, `export_retained` of a compacted database left index entries that `verify` reports.
- A typer reused for a second solve could answer from the view of the first.
- A Call handler that calls back into the Lean pool no longer waits for itself for ever.

### Changed

- New crate `metastrudel-store-kv`: the code the redb and SQLite stores had two copies of.
- A solve reads the whole view for the External check only if a rule negates a typing goal.
- A commit that leaves the schema alone no longer reads the whole store. With 100,000 Elements, a
  one-Atom commit went from 89 to 0.12 ms in memory, from 140 to 5.8 ms on redb and from 104 to
  21 ms on SQLite. Compaction reads only the versions it removes.
- **A corrupt record now stops only the commits and compactions that read it.** Before, it stopped
  all of them. Run `verify` to look for corruption (ADR 0092).
- The retention thread sleeps between its checks.
- `Typer` has `begin_solve`, `Timer` has `sleep_for`, `WriteTx` has `index` and `Checker` has
  `reads`, all with defaults. A Checker that keeps the default still sees the whole graph.

## [0.3.0] — 2026-12-27

### Fixed

- Scans by member-of missed a Member when one commit made both a subtype of Membership and a Link of
  it, and the Link's id was the lower one. All three stores were affected.
- Every database that was the first one its process created had the same store identity. New ones
  draw it at random; existing databases keep theirs.
- On systems other than Unix, creating a SQLite store left it locked under its temporary name only.
  Not tested: there is no Windows build.

### Changed

- The time of a commit no longer grows with the square of its size: importing 100,000 links takes
  about 4 s on redb and 6 s on SQLite, down from 90 s and 101 s.
- The index-set version of a database is 2. A database made by an earlier version rebuilds its
  indexes when it is next opened, **and earlier versions then refuse to open it**.
- Member-of filters, the choice of an index for a scan, and joins on the answers of rules read only
  what they need. Certificate requests carry the obligation's Frame, not the whole store.

### Known limits

- A commit and a compaction read every retained version, so both grow with the size of the store.

## [0.2.2] — 2026-12-26

### Added

- `metastrudel import --store PATH [--home ID] (FILE | -)` loads a file of JSON lines: types, link
  types, attributes, contexts, atoms and links that name each other. It is one checked commit, so a
  file is imported whole or not at all, and importing it again into the same library changes nothing.
- `metastrudel create --engine redb|sqlite --store PATH` makes an empty store.
- `metastrudel query` reads SQLite stores as well as redb ones, and finds out which from the file.

### Fixed

- A view of `metastrudel-store-sqlite` can be shared between threads. The engine requires that,
  so SPARQL, Cypher and the reasoners could not run on SQLite before.

### Known limits

- The time of a commit grows with the square of its size: importing 10,000 links took about 1 s and
  100,000 about 95 s on an Apple silicon laptop. Split a large file into several.

## [0.2.1] — 2026-12-26

The first release on crates.io. Nothing changes in how the crates behave.

### Added

- Sixteen crates are published: the core, stores, query engine, reasoners, checker, front ends
  and `metastrudel-cli`. The conformance suites, the reference bridge and `xtask` are not.
- `metastrudel-lean-sys` carries the Lean sources and builds them in the crate that uses it.
  That build needs `elan`, a C compiler and network access (lean-elpi comes from GitHub).
- `LICENSE` (Apache-2.0) and `PUBLISHING.md`.

### Fixed

- Linux: programs that use `metastrudel-lean-sys` link again. They linked GNU's C++ library,
  while the Lean runtime needs the LLVM one that comes with the Lean toolchain.
- The front-end conformance job passes on GitHub, and runs on pushes to `main` and on pull
  requests again.

## [0.2.0] — 2026-12-26

Milestones M2 to M7: stored queries, a query engine, reasoning, durable stores, certified
checking, and SPARQL and Cypher front ends. The Lean specification has no open proof: the
`sorry` count is 0.

### Added

- **Query codec (M2, `add-query-codec`).** The shipped `q:` vocabulary; queries and rules as
  stored, content-addressed Elements; the canonical query AST and its wire format; encode,
  decode, parse and print in Lean behind a C ABI, linked in-process through lean-elpi's
  `Elpi.Host`; `ElpiFrontend` for the Metastrudel DSL.
- **Query engine (M3, `add-query-engine`).** Query semantics and plans in Lean; the safety
  check, cost-based planner and streaming executor in `metastrudel-query`; scoped goals
  (`M |- G`), bitemporal as-of runs and history scans; limits, deadlines and cancellation;
  a query conformance suite for any store.
- **Reasoning (M4, `add-reasoning`, `add-reasoning-proofs`).** Calls of rule-defined predicates,
  with stratified negation. `metastrudel-engine` routes each group of rules that call each
  other to the semi-naive Datalog engine or to lean-elpi, under one Budget.
- **Durable stores (M5, `add-persistent-stores`).** `metastrudel-store-redb` and
  `metastrudel-store-sqlite`: durability on commit, one process per database, a versioned
  on-disk format with checksums, compaction with a retention policy, and offline verify,
  index rebuild and export. A durable conformance suite with crash and fault injection.
- **Certified checking (M6, `add-certified-checking`).** User-written External predicates,
  judged by lean-elpi at commit or offline; a Ledger of Verdicts that go stale when the data
  they describe changes; LF rules whose proofs export as Certificates for the Lean kernel.
- **Front ends (M7, `add-query-frontends`).** Read-only SPARQL and Cypher subsets that compile
  to the Metastrudel DSL, and `metastrudel query --lang sparql|cypher` over a durable store.
  Checked against reference evaluators in Lean and corpora taken from the W3C SPARQL 1.1
  tests and the openCypher TCK.
- **Front-end runs (`complete-frontend-runs`).** A request may carry a deadline and a
  cancellation token; `stream_compiled` hands over rows one at a time; a Cypher result notes
  a property with several values on one Element (`multi-valued-property`).
- **Proofs (`add-query-frontends-proofs`, `prove-checker-invariants`).** Translated SPARQL and
  Cypher queries are safe, non-recursive Datalog and have the rows of the reference
  evaluators; Ledger commits keep typing and the obligations of other Contexts.
- **Agent memory.** A runnable case study and a paper draft in `docs/paper/agent-memory/`.

### Changed

- Workspace version 0.1.0 → 0.2.0.
- `ReadView::get` and `scan` are fallible, and history is a stream with a limit and a cursor.
- lean-elpi is a dependency of the Lean package, pinned to release 0.4.6.
- Test vectors have formats 1 to 3; the harness fails on a format it does not know.

### Fixed

Found while proving or fuzzing the code of this release:

- The mode of an External predicate is read only from its one `chk:mode` Link. Before, another
  Link with a mode-like text could turn an offline check into a commit check that nothing had
  judged. None or several mode Links now give `commit 0`, which fails closed.
- A Ledger commit may assert only Verdicts and their own Links.
- An incomplete Verdict no longer counts as settling its obligation.
- Accepted SPARQL and Cypher queries with nested groups no longer return wrong rows.

### Known limits

- Some translated queries, such as SPARQL ones with nested unions, cannot be printed back as
  text and are refused. Every text that is returned is proved to compile to the same query.
- The front ends have no writes, aggregation, sub-queries or recursive paths.
- A front-end query is solved in full before its first row is returned.
- The two row-preservation theorems have hypotheses, such as that no two definitions of one
  program share a hashed id; see `notes.md` of `add-query-frontends-proofs`.
- The on-disk format may change before 1.0.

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
