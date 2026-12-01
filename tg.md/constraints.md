---
type: Constraint
specs: ["adr:0009", "adr:0011"]
source: "lean-elpi 0.4.2 (github.com/Volland/lean-elpi, commit 5b3376e, checked 2026-12-01)"
---
# Constraints

Rules Nestor did not choose and cannot change on its own: the platforms and upstream libraries it builds on.

## lean-elpi platform

Nestor's Elpi runtime is lean-elpi 0.4.2, which pins Lean 4.35.0 with no Mathlib. Nestor's Lean package must use the same toolchain and must not pull in Mathlib unless an ADR accepts the build cost.

Source: lean-elpi `lean-toolchain`, `CHANGELOG.md` 0.4.2 (2026-10-31), checked 2026-12-01 at commit 5b3376e
Binds ADR 0011 (stored-query encoding) and the Lean package setup. It must hold.

Coverage verified for the §7 DSL:

| Feature | Status |
|---|---|
| `=>`, `pi`, `sigma`, cut, `not` | present, in the public `Elpi.Host.Ast.Goal` |
| modes, typecheck, constraints, CHR | present |
| step budget | present as fuel, with resumable slices (`runSlice` / `solveSliced`) |
| cancellation | no flag; done cooperatively by not resuming the next slice |
| public term AST | `Elpi.Host.Ast` (names as strings) and `Elpi.Core.Term` |
| host callbacks into Rust | `leanelpi_declare` / `leanelpi_solve_host`: JSON term trees, synchronous on the calling thread |
| bulk ground facts | `Host.addFacts` (proved atomic) |
| dependent signatures and proofs | LF layer: λΠ checker, modes, totality, proof terms, export to Lean inductives, kernel-checked certificates |

## lean-elpi literal set

lean-elpi has only `int`, `float` and `str` literals. The codec must encode Bool, Dec, Bytes, Time, Duration and Iri as tagged applications (for example `nestor.dec "1.50"`), and must never use `float` for Dec.

Source: `Elpi/Host/Ast.lean`, `Elpi/Core/Term.lean` (lean-elpi 0.4.2)
Binds ADR 0009 (closed primitives) in the codec. It must hold.

## lean-elpi trust boundary

lean-elpi's interpreter and parser are not formally verified, so Nestor trusts its solver for answers. Where a typing rule is written in LF, its exported proof terms are checked by the Lean kernel.

The source tree has 7 theorems, about JSON round-trip, type equality and fact atomicity.

Source: lean-elpi source tree at commit 5b3376e (0 `sorry`, 7 theorems)
Binds ADR 0011: claims about verified behaviour must stop at the codec.
