# Design

## D1. Test each statement before proving it

Each open statement is first run as a check over generated graphs and commits. A statement that fails is corrected, with the counterexample kept as a `#guard`. Two failed (`ledger_commit_keeps_frames`, `obligations_affected`); the results are in `notes.md`.

## D2. What a Ledger commit may assert

An Atom of type `chk:Verdict`, or a Link of one of the Verdict Link types whose subject is homed in `chk:Ledger`, asserted in the same commit or live before it. That is what `verdictOps` writes. The other choice, to state the theorem only for the delta of `drain`, would leave the requirement unenforced for any other writer.

The invariant that goes with it, `LedgerShaped` (every live Ledger-homed Element has that form), is proved for reachable graphs and is a hypothesis of the three Ledger theorems, since a retract can also change a Frame (`notes.md`, task 2.2).

## D3. Order

`ledger_commit_keeps_frames` comes before `ledger_step` and `drain_quiescent`, which use it. `tyD` comes before `obligations_affected`, which needs its analogue in the other direction. The two groups do not depend on each other.

## D4. `obligations_affected` assumes an unchanged Frame

`chk_step` uses the lemma only where the Frame of the obligation is the same before and after; the other case is covered by the second part of `commitObligations`. Widening the affected set instead would make the FastChecker re-type Contexts whose typing did not change.

## D5. An incomplete Verdict settles nothing

`drain` keeps only complete Verdicts, so `pending` must ask for the same; otherwise a drain retracts a Verdict it does not replace. The other choice, to keep an incomplete Verdict, would leave a Verdict with two outcomes or two step counts in the Ledger.

## D6. The mode is the object of the one `chk:mode` Link

`modeOf` took the first Link whose text parses, so its answer depended on another Link's text and on the order of the live set, which a Frame does not hold. Reading only the `chk:mode` Link, and `commit 0` when there is not exactly one, makes the mode a function of the Frame. Taking the Link with the least id would also be a function of the Frame, but would still let a note state a mode.
