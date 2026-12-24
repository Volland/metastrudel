# Tasks

## 1. Test the statements

- [x] 1.1 Run `tyD`, `obligations_affected`, `ledger_step` and `drain_quiescent` as checks over generated graphs and commits (design D1). Record the result for each in `notes.md`; keep a counterexample as a `#guard` and correct the statement. _Done (2026-12-24): two statements were false; `Check/LedgerCommitTests.lean` pins the counterexamples._

## 2. Ledger commits

- [x] 2.1 Extend `ledgerScope` and `LedgerDelta` as in design D2, in Lean and in `guard.rs`. Verify with `#guard`s for the three counterexamples, a Rust test for each, and the checker differential tests. _Done (2026-12-24): `ledgerShape` in Lean and Rust; the Rust tests of `metastrudel-tx` pass, and the 1,000-case differential agrees with 87 `ledger-scope` rejections._
- [x] 2.2 Prove `ledger_commit_keeps_frames`. Verify `lake build` and lower `lean/.sorry-baseline`. _Done (2026-12-24): `Check/LedgerFrames.lean` and `Check/DecodeSame.lean`; baseline 4; axioms `propext`, `Classical.choice`, `Quot.sound`._
- [x] 2.3 Prove `ledger_step`. Verify as in 2.2. _Done (2026-12-24): `Check/LedgerTyping.lean`; baseline 3; the same three axioms._
- [x] 2.4 Make `pending` ignore an incomplete Verdict, in Lean and in Rust (design D5), and prove `drain_quiescent`. Verify as in 2.2, with a `#guard` and a Rust test for the incomplete Verdict. _Done (2026-12-24): `Check/DrainProof.lean`; baseline 2; the same three axioms; the tests of `metastrudel-tx` pass._

## 3. Affected Contexts

- [x] 3.1 Prove `tyD`. Verify as in 2.2. _Done (2026-12-24): `FastCheck.lean`; baseline 1; the same three axioms._
- [x] 3.2 Read the mode only from the `chk:mode` Link, in Lean and in Rust (design D6), and prove `obligations_affected`. Verify as in 2.2, with `#print axioms` of the commit-mode guarantee showing no `sorryAx`, and with a `#guard` and a Rust test for the mode. _Done (2026-12-24): `Check/ObligationsKept.lean`; baseline 0; `txCheck_invariant` rests on the three standard axioms._

## 4. Verification

- [x] 4.1 Run `lake build Metastrudel ImportCheck metastrudel-ref`, `scripts/sorry-count.sh`, `cargo test --workspace --all-features`, `openspec validate prove-checker-invariants --strict`, `tg check`, `tg ontology check` and `tg trace certified-checking --gaps`.
