# Proposal

## Why

A second architecture review (2026-12-27, of 0.3.0) named four defects and a refactoring roadmap. Each defect was reproduced with a failing test before it was fixed, or was found not to hold.

| Reported defect | Finding |
|---|---|
| redb's `export_retained` leaves entries below the horizon | True: `verify` reported them. SQLite was right; the two copies had drifted. |
| A nested call on the reserved Lean worker deadlocks | True for a Call handler that uses the codec. The engine's own handler does not, so no shipped path hit it. |
| `ViewTyper` keys its reading by a raw address and drops its memo tables | True: a later view at the same address got the earlier view's answers. |
| `stream_compiled` skips the External check, `import` skips the TxChecker | The first is not a defect: the router makes that check on every solve. The second is, and a client could write into the Ledger. |

## What Changes

- The three defects and the import gap are fixed.
- An External-under-negation check reads the view only if a `not` reaches an `of`. It read the whole store on every solve.
- `metastrudel-store-kv` holds what the redb and SQLite stores had two copies of and that touches neither library.
- A data commit reads what its delta reaches, and compaction what it removes (ADR 0092, which amends ADR 0086).
- The retention thread sleeps until its next check instead of looking 200 times a second.

## Capabilities

### Modified Capabilities
- `reasoning`: nested pool calls; a Typer's reading ends with its solve.
- `persistence`: an export of a compacted database verifies; a corrupt record fails only what reads it.
- `store`: commits read what their delta reaches.
- `command-line`: an import is judged by the TxChecker.

## Impact

`metastrudel-lean-sys`, `-types`, `-core` (trait methods with defaults, and the index a store may offer), `-reason-datalog`, `-engine`, `-cli`, the durable stores, and one new published crate. No change to the Lean reference, to the file format or to any verdict of the kernel.
