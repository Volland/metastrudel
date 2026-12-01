---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# One decoder in Lean produces a canonical query AST that every engine consumes

Stored queries are decoded only by `Codec.lean`, into a canonical AST with ids for names and binding-order indices for variables, which Rust receives through the ABI as bytes.

## Context and Problem Statement

[ADR 0016](0016-one-language-one-stored-form.md) expects two decoders of the `q:` metagraph, one in Lean for lean-elpi and one in Rust for the Datalog engine, kept in agreement by a differential test. Every engine and the planner need the same reading of a stored query.

The round-trip law (predesign §9, `decode_encode`, `encode_alpha`) is stated in Lean. A second decoder would be a second place where meaning is defined, and it would need its own law.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="lean-decoder" outcome="chosen">

`Codec.lean` is the only code that reads or writes the `q:` metagraph. It decodes to a canonical AST (`Query.lean`): names are ids, Value syntax is Values, sugar is gone, and variables are numbered in the order their binding sites are reached (de Bruijn levels by first binding), so α-equivalent programs have one AST. The AST crosses the ABI in a fixed byte format and is mirrored as plain Rust types in `metastrudel-core`, with no logic. Variable names are kept only as a non-key `q:hints` Str on each clause, used for printing.

</option>

<option id="two-decoders" outcome="rejected">

A Rust decoder for Datalog beside the Lean one (ADR 0016's consequence). Two definitions of meaning, one of them without a proof, joined by a differential test.

</option>

<option id="hints-on-variables" outcome="rejected">

A `q:hint` attribute on each `q:Var` (predesign §7.3). A variable atom is shared by every clause of the home that uses the same index, so one variable would collect the names of unrelated clauses.

</option>

## Decision Outcome

Chosen option: "lean-decoder". Engines and the planner consume the decoded AST; lean-elpi receives it as `Elpi.Host.Ast` from the same module.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

One proved reading of every stored query. A Datalog engine needs only a lowering from the decoded AST, not a parser of elements.

</consequence>

<consequence kind="bad">

Decoding needs the Lean runtime in-process; a Rust-only build cannot read stored queries.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amendment note (round 3, QC-01 to QC-03): the canonical AST names library predicates and function symbols by id, computed with the hash `H` that `normalize` and `present` now take. `normalize` returns the program, its locals (the `q:Pred` and `q:Sym` nodes it needs) and the variable-name hints; `decodeLocals` reads the locals back. Every codec law is stated under `Normal ∧ Encodable` and, where locals matter, `LocalsOk`. Single clauses are decoded by `decodeClause` and `clausesOf` ([ADR 0078](0078-hypothetical-clauses-are-not-rules.md)), still in Lean only.

- amends:: [[tg.md/adr/0016-one-language-one-stored-form]] {since: "2026-12-01", note: "one decoder, in Lean; Rust holds the decoded AST as data"}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary}
- motivated_by:: [[constraints#Constraints#lean-elpi trust boundary]] {weight: secondary}
