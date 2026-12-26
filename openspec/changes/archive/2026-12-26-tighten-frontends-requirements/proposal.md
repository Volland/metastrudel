# Proposal

## Why

`openspec validate frontends --strict` fails: 26 of the 45 requirements of `frontends` (M7) are longer than the 500 characters OpenSpec allows. This is the last check of `add-query-frontends` 12.1 that does not pass. Many of these requirements state several behaviours, so a link to one of them does not say which behaviour the code implements or the test proves.

## What Changes

- 26 requirements are reworded to fit. Their names stay, so links to them keep working.
- 21 requirements are added. Each takes one behaviour out of a long requirement, with its own scenario and its own `implements` and `verifies` links.
- The 26 keep all their scenarios. The new scenarios come from cases the tests already cover; two `#guard`s are added (a minus sign on a SPARQL variable, and a lone Cypher node).
- The meaning does not change, and no program behaviour changes.

Splitting showed three obligations that the code meets only in part. They stay in the spec as written, and their `implements` edges say `confidence: partial` (`notes.md`).

## Capabilities

### Modified Capabilities
- `frontends`: shorter requirements, one behaviour each.

## Impact

`openspec/specs/frontends/spec.md`; `@tg` comments in `lean/Metastrudel/Frontend/`, `crates/metastrudel-{frontends,engine,ref-bridge,reason-datalog}` and `scripts/frontend-conformance.sh`. The ADRs that bind the area (0065–0069, 0074, 0075, 0089, 0090) are unchanged. No theorem is added or changed.
