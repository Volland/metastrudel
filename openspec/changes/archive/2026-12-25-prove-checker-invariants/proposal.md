# Proposal

## Why

Five statements about the Checker are still a `sorry` (`lean/.sorry-baseline` is 5). They carry two guarantees of `certified-checking`: that a commit-mode External predicate holds in every reachable graph, and that recording Verdicts does not make them stale.

Three of the five are false as stated (checked 2026-12-24 by running commits; see `notes.md`). `ledger_commit_keeps_frames` speaks of any commit whose asserts are homed in `chk:Ledger`. Three such commits pass the kernel and change the Frame of an obligation in another Context: a Type homed in the Ledger, a Link on that Context, and a Membership of a Ledger-homed Atom in that Context. The tx guard (`ledger-scope`, in Lean and in Rust) looks only at the home, so it lets them through too. The offline checker writes only Verdicts, so it does not make such commits, but nothing enforces that.

`drain_quiescent` is false too, because of a defect in the checker itself (found while proving it): `drain` retracts a Verdict with two Links of one type, but `pending` still counted it as settling its obligation. So one drain left that obligation without a Verdict, and only the next drain judged it again.

The commit-mode guarantee itself had a hole (found while proving `obligations_affected`): the mode of an External predicate was read from the first Link on the `external` Link whose text parses, not from its `chk:mode` Link. With a `chk:note` "commit 1000" on it, re-asserting the mode Link unchanged turned the obligation into a commit-mode one that no judge had seen.

`obligations_affected` misses a hypothesis: replacing the mode of an `external` Link creates an obligation in a Context that is not affected. The Checker is right here (it judges every obligation whose Frame changed); only the lemma is too strong.

## What Changes

- The guard rule `ledger-scope` also limits what a Ledger commit may assert: Verdict Atoms, and the Links of a Verdict on a Ledger-homed subject. In Lean and in Rust, with differential tests.
- `LedgerDelta` gets the same limits, and `ledger_commit_keeps_frames`, `ledger_step` and `drain_quiescent` are proved for it.
- `pending` counts only a Verdict that is current and complete, in Lean and in Rust.
- The mode is read only from the one `chk:mode` Link, in Lean and in Rust; none or several give `commit 0`, which fails closed.
- `obligations_affected` also assumes an unchanged Frame, and `tyD` and `obligations_affected` are proved.
- `lean/.sorry-baseline` goes from 5 to 0.

## Capabilities

### Modified Capabilities
- `certified-checking`: Ledger commits keep Verdicts current; Verdict currency; the mode Link alone states the mode (new).

## Impact

`lean/Metastrudel/{FastCheck,Check/*}.lean`, `crates/metastrudel-tx/src/{guard,ledger}.rs`, `crates/metastrudel-types/src/typed.rs`, the checker vectors if a case is added. A program that writes other Elements into the Ledger through a Ledger commit is now rejected.
