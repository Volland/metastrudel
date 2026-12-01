# Project

This directory defines the high-level concepts, business logic and architecture of the project in markdown, managed with the `tg` CLI (compatible with lat.md). Run `tg check` to validate it.

- [[code-ontology]] — shared vocabulary of intent types and typed edges between intent and code
- [[concept-model]] — Nestor data model: Element, Link, Type, Context, Signature
- [[kernel-invariants]] — rules every store and checker must uphold (lifetime containment, immutability)
- [[constraints]] — upstream platform rules: lean-elpi version, literal set, trust boundary
