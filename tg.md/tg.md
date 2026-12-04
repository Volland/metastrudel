# Project

This directory defines the high-level concepts, business logic and architecture of the project in markdown, managed with the `tg` CLI (compatible with lat.md). Run `tg check` to validate it.

- [[code-ontology]] — shared vocabulary of intent types and typed edges between intent and code
- [[concept-model]] — Metastrudel data model: Element, Link, Type, Context, Signature
- [[kernel-invariants]] — the single list of kernel rules (deltas, shape, layers, home, containment, content identity, immutability)
- [[typing-rules]] — the single list of checker rule ids: the FastChecker's typing rules (category `fast`), their granularity, and category `tx` for M6
- [[adr]] — architecture decision records, one typed Decision note per decision
- [[constraints]] — upstream platform rules: lean-elpi version, literal set, trust boundary
- [[persistence]] — durable stores: the database file, compaction and the horizon, the view registry, the crash model, corruption recovery, the base version and the retention policy
- [[decisions]] — local design decisions of the M0 kernel (one Lean model, one commit driver, crates, store concurrency, bridge, scans) and of M1 typing (Lean judgments, signature view, affected contexts, FastChecker crate, rule-table cache)
