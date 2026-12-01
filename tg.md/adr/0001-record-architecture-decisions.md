---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
---
# Record architecture decisions

Architecture decisions are recorded as numbered markdown records that live in the typed graph, next to the code.

## Context and Problem Statement

We need to record the architectural decisions made on this project, with their reasons, so people and coding agents can find out why the code is the way it is.

## Decision Outcome

Chosen option: "Markdown architecture decision records (MADR) in `tg.md/adr/`", because they live next to the code and review like code.

Each record is a typed `Decision` note in the graph. Docs point at it by its full name, for example `[[tg.md/adr/0002-two-shape-kernel]]`, and code with `@tg: implements::`. The records first lived in `docs/adr/` and moved into the vault on 2026-12-01, so that links to them are checked and their own edges are part of the graph.

### Consequences

What becomes easier, harder or riskier because of this decision.

* Good, because every significant decision has one numbered, linkable record.
* Bad, because records must be written while the decision is fresh.

## More Information

Copy `Templates/ADR.md` to the next number for a new decision, add it to the index in `tg.md/adr/adr.md`, and give every section a short leading paragraph.
