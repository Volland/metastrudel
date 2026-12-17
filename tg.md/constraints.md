---
type: Constraint
source: "lean-elpi 0.4.2 (github.com/Volland/lean-elpi, commit 5b3376e, checked 2026-12-01)"
---
# Constraints

Rules Metastrudel did not choose and cannot change on its own: the platforms and upstream libraries it builds on, and the fixed constraints of `openspec/config.yaml`.

## lean-elpi platform

Metastrudel's Elpi runtime is lean-elpi 0.4.6, which pins Lean 4.35.0 with no Mathlib. Metastrudel's Lean package must use the same toolchain and must not pull in Mathlib unless an ADR accepts the build cost.

It binds the certified-checking requirements "Fuel is counted per obligation" and "LF checking predicates" (must): the step counts and the LF export are lean-elpi's, so a Certificate is built against 0.4.6 only. They are named here because `tg` resolves `openspec:` links only in code annotations.

- constrains:: [[decisions#Rust and Lean run the same engine, and the differential tests everything around it]] {strength: must, note: "one engine, one version"}

Source: lean-elpi `lean-toolchain`, `CHANGELOG.md` 0.4.6 (2026-12-14), checked 2026-12-14 at commit 707b200

- constrains:: [[tg.md/adr/0014-rely-on-lean-elpi]] {strength: must, note: "toolchain pin and the Elpi.Host surface"}
- constrains:: [[tg.md/adr/0011-match-and-call]] {strength: must, note: "stored-query encoding targets the lean-elpi AST"}
- constrains:: [[decisions#Typing judgments in Lean]] {strength: must, note: "List structures, structural or fuel recursion"}
- constrains:: [[tg.md/adr/0038-one-pattern-dialect]] {strength: must, note: "the pattern parser and matcher are total List functions"}
- constrains:: [[decisions#Plans are checked, not trusted]] {strength: must, note: "Eval.lean and Plan.lean: total List definitions, no Mathlib, for ofDecoded, planOk, run and eval"}
- constrains:: [[decisions#Datalog IR lowered from the decoded clauses]] {strength: must, note: "Datalog.lean: total, no Mathlib"}
- constrains:: [[decisions#lean-elpi reached through host predicates]] {strength: must, note: "only Elpi.Host; Elpi/*.lean are executable shells"}

Coverage verified for the §7 DSL:

| Feature | Status |
|---|---|
| `=>`, `pi`, `sigma`, cut, `not` | present, in the public `Elpi.Host.Ast.Goal` |
| modes, typecheck, constraints, CHR | present |
| step budget | present as fuel, with resumable slices (`runSlice` / `solveSliced`) |
| cancellation | no flag; done cooperatively by not resuming the next slice |
| public term AST | `Elpi.Host.Ast` (names as strings) and `Elpi.Core.Term` |
| host callbacks into Rust | `leanelpi_declare` / `leanelpi_solve_host`: JSON term trees, synchronous on the calling thread |
| host predicates in sliced Lean runs | present in 0.4.4: `Host.declareHost`, `Host.HostFn`, `Host.runSliceIO` (slice-size independent, returns the fuel used) and `Host.solveSlicedIO`, as ADR 0052 asked (`loadAst` was not needed). `add-reasoning` section 6 builds on them |
| LF solves with host judgments | present in 0.4.4 and later: `Elpi.Host.LF` (`lfLoad`, `LFHostFn`, `lfSolveIO`): the first answer's proof term, bindings, fuel used and the host atoms the proof used (`lf.leaf`) |
| given judgment families | present in 0.4.6: `#given <family> = <LeanFn>` in an `#lf` file, `certifyProof` with a caller `leaf`, and `Elpi.Host.LF.lfExportSource` / `lfCertify`; Metastrudel's certificate builder (add-certified-checking 4.3) uses them |
| bulk ground facts | `Host.addFacts` (proved atomic) |
| dependent signatures and proofs | LF layer: λΠ checker, modes, totality, proof terms, export to Lean inductives, kernel-checked certificates |
| source printer | `Host.Ast.print` (PR #3; released in 0.4.3) |
| parse without compiling, reporting unrepresented constructs | `Host.parseAst` and `Host.parseGoalAst` with `Ast.Unsupported` (PR #3; released in 0.4.3) |
| infix `!=` and `\|-`, prefix `\+` | present (PR #4; released in 0.4.3): `!=` at the level of `=`, `M \|- G` right-associative at the level of `=>`, `\+ G` binding tighter than `,`; Elpi's own table has none of them |

Metastrudel pins lean-elpi in `lean/lakefile.lean` at tag `v0.4.3` (commit `e767581`, released 2026-12-04 to PyPI, npm and crates.io), which ships PR #3 and PR #4. The pin moves to the next tag once lean-elpi releases host predicates in sliced runs.

This constraint binds the query-codec requirement "Parsing through Elpi.Host only" (must); `tg` resolves `openspec:` links only in code annotations, not in docs, so it is named here rather than as a typed edge.

It also binds the reasoning requirements "lean-elpi runs in-process through Elpi.Host", "lean-elpi program encoding" and "lean-elpi host API change" (must); `tg` resolves `openspec:` links only in code annotations, so they are named here rather than as typed edges.

## lean-elpi literal set

lean-elpi has only `int`, `float` and `str` literals. The codec must encode Bool, Dec, Bytes, Time, Duration and Iri as tagged applications (for example `metastrudel.dec "1.50"`), and must never use `float` for Dec.

Source: `Elpi/Host/Ast.lean`, `Elpi/Core/Term.lean` (lean-elpi 0.4.3)

- constrains:: [[tg.md/adr/0009-closed-primitives]] {strength: must, note: "how the codec encodes the closed primitives"}
- constrains:: [[decisions#Comparisons use M3's cmp in both engines]] {strength: must, note: "lean-elpi's native < is not used"}
- constrains:: [[decisions#lean-elpi reached through host predicates]] {strength: must, note: "termOfValue emits the normal form"}

It binds the reasoning requirements "Value comparisons agree across engines" and "Values reach lean-elpi in normal form" (must); `tg` resolves `openspec:` links only in code annotations, so they are named here rather than as typed edges.

- constrains:: [[tg.md/adr/0068-front-end-values-follow-closed-primitives]] {strength: must, note: "front-end literals map to the eight Primitives; Dec is never a float"}
- constrains:: [[decisions#Optional parts compile to bound flags and Kleene filters]] {strength: must, note: "comparisons in T(φ) and F(φ) use M3's cmp"}

It binds the front-end requirements "Literals map to Primitives", "Unsupported literals are rejected" and "Comparisons follow closed primitives" (must, add-query-frontends); they are named here because `tg` resolves `openspec:` links only in code annotations.

## lean-elpi trust boundary

lean-elpi's interpreter and parser are not formally verified, so Metastrudel trusts its solver for answers. Where a typing rule is written in LF, its exported proof terms are checked by the Lean kernel.

A `certified` Verdict does not trust lean-elpi's solver. It trusts exactly: the Lean kernel; lean-elpi's LF export (which defines what `Holds_p` means); the Lean compiler and runtime; the compiled total functions `mkEdb` and `mkStatement` of `Cert/Base.lean` (pinned by golden vectors and `mkEdb_ctors`); the compiled `factsIn` (source proved, `factsIn_iff`); the compiled `Codec.lean` decoding (round trip proved); the unverified `Cert/Check.lean` IO shell and Lean's axiom collector; and the identity hash, for frame-digest collisions. Commit-mode judgments and plain offline Verdicts trust the solver. Claims about a Certificate stop at the export.

It binds the requirements "Certificate statement", "Commit-mode judgment" and "Certificate frame" (must, add-certified-checking), named here for the same reason.

- constrains:: [[decisions#A Certificate's statement is built from its listed facts alone]] {strength: must}
- constrains:: [[decisions#A commit judges the obligations its delta can change, and offline ones pass through]] {strength: must, note: "commit-mode judgments trust the solver"}

The source tree has 7 theorems, about JSON round-trip, type equality and fact atomicity.

Source: lean-elpi source tree at commit 5b3376e (0 `sorry`, 7 theorems)

Claims about verified behaviour must stop at the codec.

- constrains:: [[tg.md/adr/0011-match-and-call]] {strength: must, note: "round-trip claims stop at the codec"}
- constrains:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {strength: must, note: "what counts as proved"}

It binds the reasoning requirement "Engines agree where lean-elpi terminates" (must): proofs stop at `Datalog.lean`, lean-elpi is tested differentially. `tg` resolves `openspec:` links only in code annotations, so it is named here rather than as a typed edge.

- constrains:: [[decisions#Front-ends translate into DSL programs]] {strength: must, note: "the front-end reaches the codec, it does not bypass it"}
- constrains:: [[decisions#Lean holds the whole front-end]] {strength: must, note: "the soundness theorems are about eval and the codec, not lean-elpi's solver"}

It binds the front-end requirements "Front-ends translate into the DSL", "SPARQL semantic preservation" and "Cypher semantic preservation" (must, add-query-frontends); they are named here because `tg` resolves `openspec:` links only in code annotations.

## Decidable write-time checking

Every check that runs at commit is a terminating Bool function over the decidable fragment. Anything stronger is opt-in: a commit-mode check with a budget, or an offline one.

Source: `openspec/config.yaml`, fixed constraints

- constrains:: [[typing-rules#Category fast]] {strength: must, note: "each typing rule is a Bool check proved equal to its Prop"}
- constrains:: [[kernel-invariants#^meta-shape]] {strength: must, note: "length and pattern objects are parsed by a total parser"}
- constrains:: [[decisions#Affected contexts]] {strength: must}
- constrains:: [[tg.md/adr/0037-value-refinement-link-types]] {strength: must, note: "refinement predicates are decidable"}
- constrains:: [[tg.md/adr/0038-one-pattern-dialect]] {strength: must, note: "linear-time matching, bounded pattern size"}
- constrains:: [[tg.md/adr/0039-external-refinements-fail-closed]] {strength: must, note: "External predicates are deferred, not judged at commit by the FastChecker"}

## Crate dependency rule

Store, query and reasoning crates depend only on `metastrudel-core` traits, never on each other.

The reasoning crates add nothing else but `metastrudel-lean-sys` (the lean-elpi reasoner) and `metastrudel-codec`, which depends on the core and `lean-sys` only and frames the bytes of the solve calls (add-reasoning 6.4).

Source: `docs/predesign.md` §4 and `openspec/config.yaml`, fixed constraints

- constrains:: [[decisions#FastChecker crate]] {strength: must, note: "metastrudel-types depends on metastrudel-core only"}
- constrains:: [[decisions#Crate layout]] {strength: must}
- constrains:: [[decisions#One Reasoner trait over both engines]] {strength: must, note: "metastrudel-reason-* depend on metastrudel-core only"}
- constrains:: [[decisions#One Budget and a closed error list]] {strength: must, note: "Budget, Outcome and errors live in the core"}

It binds the reasoning requirements "Reasoning crates depend only on the core", "Reasoner interface" and "Typer takes an explicit External judgment" (must); `tg` resolves `openspec:` links only in code annotations, so they are named here rather than as typed edges.

## Operating-system durability

A write is durable only once the operating system's sync for it returns (`fsync`, `F_FULLFSYNC` on macOS, and a directory sync after a rename).

Source: POSIX `fsync`/`rename` semantics and the macOS `F_FULLFSYNC` note, as relied on by redb and SQLite

- constrains:: [[tg.md/adr/0085-crash-model-and-synchronous-durability]] {strength: must}

It binds the persistence requirement "Durable commit" (must). `tg` resolves `openspec:` links only in code annotations, not in docs, so the typed edge goes to the ADR and the requirement is named here.

## Advisory locks

File locks between processes are advisory, belong to the open file description (`flock`) or the process (POSIX record locks), and are unreliable on network file systems.

Source: `flock(2)` and `fcntl(2)` on Linux and macOS, and the `fs4` crate

- constrains:: [[tg.md/adr/0057-one-process-per-database]] {strength: must}

It binds the persistence requirement "One process per database" (must). `tg` resolves `openspec:` links only in code annotations, not in docs, so the typed edge goes to the ADR and the requirement is named here.

## Crash model

A crash may lose any write after the last completed sync, keep any subset of them, and tear the last one at a sector boundary; synced writes survive (ADR 0085).

Source: [[tg.md/adr/0085-crash-model-and-synchronous-durability]]

- constrains:: [[tg.md/adr/0085-crash-model-and-synchronous-durability]] {strength: must}

It binds the persistence requirement "Fault-injection testing" (must). `tg` resolves `openspec:` links only in code annotations, not in docs, so the typed edge goes to the ADR and the requirement is named here.
