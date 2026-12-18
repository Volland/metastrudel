# Proposal

## Why

`add-reasoning` (milestone M4) implements and tests every requirement of the `reasoning` and `query` capabilities (64 and 45 requirements, all implemented and verified by tests, differential runs and `#guard`s). Three of its Lean proofs are still open, each a large piece of work of its own, and they hold three of the five `sorry`s of `lean/.sorry-baseline`: closing `add-reasoning` waits for none of them, and none of them changes behaviour, since the code and the tests already agree with what they state. They move here so that `add-reasoning` can be archived.

## What Changes

Proofs only; no code, spec or behaviour changes except where a proof shows a statement to be wrong (as it did for `answers_noCall_eq_eval`, which needed `OrderedSafe d`).

- **`answers_scope_local`** (`Datalog/Semantics.lean`): answers in a scope depend only on the scopes reached from it (`scopesReached`), the active domain and `supers`.
- **`answers_noCall_eq_eval`** (`Datalog/Semantics.lean`): on Call-free, ordered safe goals `answers` equals M3's `eval` (`eval`, with `Safe`, `Annotated` and `unscopedL` from `ofDecoded`).
- **`plan_preserves_answers_calls`** (`Plan.lean`, `Eval.lean`): the scope on `Goal.call`, the Call step of the planner and the scope-indexed `Interp`, with M3's `plan_preserves_answers` as its Call-free instance.
- **`sccwise_eq_perfect`** is proved in `Datalog/SccWise.lean` (task 4.1), under an arity hypothesis and no clause headed by `of`; `check-small --reasoning` still checks it exhaustively.

## Capabilities

### Modified Capabilities
- none (the proofs add `verifies:: … {level: proof}` annotations to requirements of `reasoning` and `query`).

## Impact

`lean/Metastrudel/Datalog/Semantics.lean`, `lean/Metastrudel/Eval.lean`, `lean/Metastrudel/Plan.lean` and their tests; the Rust mirror of M3's planner changes only with the scope-on-Calls refactor (task 3).
