# Project

This directory defines the high-level concepts, business logic and architecture of the project in markdown, managed with the `tg` CLI (compatible with lat.md). Run `tg check` to validate it.

- [[code-ontology]] — shared vocabulary of intent types and typed edges between intent and code
- [[concept-model]] — Metastrudel data model: Element, Link, Type, Context, Signature
- [[kernel-invariants]] — the single list of kernel rules (deltas, shape, layers, home, containment, content identity, immutability)
- [[adr]] — architecture decision records, one typed Decision note per decision
- [[constraints]] — upstream platform rules: lean-elpi version, literal set, trust boundary
- [[decisions]] — local design decisions of the M0 kernel (one Lean model, one commit driver, crates, store concurrency, bridge, scans)
