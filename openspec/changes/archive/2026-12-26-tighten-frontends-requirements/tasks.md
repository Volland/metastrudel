# Tasks

## 1. Requirements

- [x] 1.1 Reword the 26 requirements and split off the 21 new ones (design D1). Verify `openspec validate tighten-frontends-requirements --strict`.
- [x] 1.2 Compare every sentence of the old text with the new. Verify that no obligation is lost.

## 2. Links

- [x] 2.1 Add `implements` and `verifies` for the new requirements. Mark partial implementations (design D3).
- [x] 2.2 Record the partial implementations in `notes.md` and in `tg.md/decisions.md`.

## 3. Verification

- [x] 3.1 Run `lake build`, `scripts/sorry-count.sh`, the tests of the crates whose files changed, `tg check`, `tg ontology check` and, after archiving, `openspec validate --all --strict` and `tg trace frontends --gaps`. Verify that all pass and that no requirement is without an `implements` and a `verifies`.
