# Notes

## Task 1.1: the statements, tested before proving (2026-12-24)

Random commits over the checker-vector fixtures, compiled Lean, nine runs of 45 seconds. The samples for obligations are small, so these are evidence, not a substitute for the proofs.

- `ledger_commit_keeps_frames`: **false**. A Ledger-homed Type, a Ledger-homed Link on another Context and a Ledger-homed Membership in another Context each pass the kernel and change a Frame. Correction: design D2.
- `obligations_affected`: **false as stated**. In a graph with an `external` Link that has no mode, a commit that adds only its `chk:mode` Link creates an obligation outside the affected Contexts. The same happens when a commit replaces the mode of an `external` Link (`offline` to `commit`), which a store can do. The composed Checker still judges the obligation, because its Frame changed: with a judge that always fails, all 16 commits tried were rejected, wherever the mode Link was homed (12 by the judge, 4 earlier by `allowed-type` or `ledger-write`), and the obligation was in `commitObligations` in all 16. Correction: the lemma also assumes that the Frame of the obligation is the same before and after, which `chk_step` has at the point of use. Six runs of the corrected statement: 28 obligations checked, none wrong.
- `tyD`: no counterexample in 48,614 checks.
- `ledger_step`: no counterexample in 55 Ledger commits, all made by `drain`.
- `drain_quiescent`: no counterexample in 55 drains (31 offline obligations).

## Task 2.2: `ledger_commit_keeps_frames` (2026-12-24)

Two more hypotheses were needed, and both hold where the theorem is used.

- **The Ledger holds only Verdicts and their Links** (`LedgerShaped`). Task 2.1 limits the asserts of a Ledger commit; a retract could still remove a Type homed in the Ledger, which is in every Frame (`retractType` in `Check/LedgerCommitTests.lean`). No such Type can be there: `ledger_shaped` proves it for every graph reached by checked client commits and Ledger commits.
- **The Context and the predicate of the obligation are live and outside the Ledger.** The statement ranged over any obligation, also one that names the id this commit gives to a new Verdict. A stored obligation names live Elements. In exchange, the hypothesis that no rule home is the Ledger is gone: it is now proved.

The decoder of stored rules takes its fuel from the number of live Elements, which a Ledger commit changes. `Check/DecodeSame.lean` proves that this fuel is always enough (`fuel_enough`), so the number has no effect. No decoder code changed.

## Task 2.3: `ledger_step` (2026-12-24)

Proved in `Check/LedgerTyping.lean` by one idea: every typing function gives the same list on a live set as on that set without its Ledger-homed Elements, and a Ledger commit leaves the second as it is. So the typing violations and the live obligations are the same before and after. The proof does not use `tyD`.

## Task 2.4: `drain_quiescent` (2026-12-24)

**False as stated, because of a defect in the checker.** A current Verdict with a second `chk:steps` Link was retracted by `drain` (it is incomplete) while its obligation did not count as pending (it had a current Verdict). After one drain the obligation was pending without a Verdict. The 55 drains of task 1.1 had no such Verdict. The guard allows that Link, so a Ledger writer other than the offline checker could cause it; the next drain repaired it. Fixed in `pending` (Lean) and `pending_in` (Rust), pinned by the `doubled` guards in `Check/Drain.lean` and by `a_current_but_incomplete_verdict_is_judged_again_in_one_pass` in `tests/offline.rs`.

The proof (`Check/DrainProof.lean`) needs no further hypothesis. It shows that a new Verdict reads back exactly as written, that a kept one reads as before (its required Links name nothing in the Ledger, so no cascade reaches them), and that there are no others.

## Task 3.1: `tyD` (2026-12-24)

Proved as stated, by the plan in its docstring. One simplification: the lemma judges External predicates with `holdsAll`, so an Element of a refined atom type has every type of its chain (`chain_typed`), and only the chain and one path to the name have to be compared.

The certificate tests of `metastrudel-tx` read the compiled Lean files, so they fail (`status 4`) while `lake build` rewrites them. Do not run the two at the same time.

## Task 3.2: `obligations_affected` (2026-12-24)

**A soundness hole, found while planning the proof.** `modeOf` read the first Link on the `external` Link whose text parses as a mode. Take an `external` Link with mode `offline 100` and a `chk:note` with the text "commit 1000". A commit that retracts the mode Link and asserts it again with the same id, content and valid interval leaves the Frame equal but moves the Link behind the note. The obligation became `commit 1000`; it was neither deferred nor in `commitObligations`, and the composed Checker accepted the commit with a judge that refuses everything. Rust read the mode the same way. Fixed in `modeOf` and `mode_of` (design D6), pinned in `Check/LedgerCommitTests.lean` and by `only_the_chk_mode_link_states_the_mode`. Three hand-built test views used an ordinary attribute as the mode Link; they now use `chk:mode`.

The proof is simpler than the docstring planned. A Frame holds the whole Schema Layer, so an equal Frame means that no `sub_of`, `refines`, predicate or mode Link changed, and typing in an unaffected Context reads nothing else that can change. `tyD` is not needed for it. The lemma no longer assumes `TypedWF`; it assumes that those Links are in the Schema Layer after the commit, which `relLayer_of_wf` proves for every well-formed graph.

## The differential tests need a fresh reference executable (2026-12-24)

`lake build` does not build `metastrudel-ref`, and the differential tests of `crates/metastrudel-ref-bridge` and `metastrudel-tx` call that file whatever its age. The 1,000-case checker differential first run for task 2.4 compared the new Rust code with an executable from before the change, so it proved nothing about it. The final run of task 4.1 builds the executable first. All 513 vectors that `metastrudel-ref gen` writes (without the random ones) are byte for byte the stored ones after both fixes.

## Task 4.1: final run (2026-12-25)

Full suite with a freshly built reference executable: 104 jobs, 526 tests passed, 0 failed, 5 ignored; `sorry` count 0 (baseline 0). After that run only `@tg:` comments changed; Lean was built again and the Rust workspace checked. `tg trace certified-checking --gaps`: 49 of 49 requirements implemented, verified and documented.
