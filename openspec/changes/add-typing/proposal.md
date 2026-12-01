# Proposal

## Why

Milestone **M1 Typing** (`docs/predesign.md` §11): Metastrudel's model is judged inside a Context (`M ⊢ x : T`), but M0 enforces only the kernel invariants and runs a no-op Checker, so a closed Context accepts any data. M1 makes Signatures bind: the FastChecker enforces the decidable fragment of predesign §6.2 at every commit, incrementally over the affected Contexts, with its semantics stated and proved in Lean and the Rust implementation tested differentially against `metastrudel-ref`.

ADRs 0004, 0005, 0007, 0013 and 0031 fix the concept model of typing but leave open what the checker must decide: how rules of one Signature combine, when an empty intersection is raised, how predicates attach to `refines`, which regular expressions are allowed and how they are matched, what a typing violation names, and what happens to External predicates before M6. ADRs 0035–0039 (accepted) settle those points, and ADRs 0080–0082 (proposed, from review round 3) settle the checker's lifetime per store, refined value types, and `card` conflicts with `domain` narrowing.

## What Changes

- **ADRs 0035–0039** (`tg.md/adr/`, accepted at commit 13c06d4): typing violations and rule ids, rule intersection and conflicts, value refinement Link types, one pattern dialect, and External predicates deferred and failing closed. **ADRs 0080–0082** (status `proposed`): the store records each commit's checker and the FastChecker runs a full check after a foreign one; refined types classify Values only; `card` intervals conflict only on one exact link type, and a new `domain` rule may narrow a `card` check.
- **Lean** (`lean/Metastrudel/`):
  - `Pattern.lean`: the pattern syntax, its parser, the inductive language `Matches` and the Antimirov matcher `matchB`.
  - `Sig.lean`: the signature view `decodeSig`, extension closure, Parameters, Bindings and the rule table of a closed Context.
  - `Typing.lean`: `Typed` with `typedB`, refinement predicates, one violation function, Prop and `check_iff` per typing rule, `Conforms`, `SigConsistent`, `RefinementsOk`.
  - `FastCheck.lean`: `affected`, `fastCheck`, `commitChecked` and the typing laws.
  - `Prelude.lean`, `Graph.lean`: five prelude Link types (`min_value`, `max_value`, `one_of`, `length`, `pattern`, ids 29–33), their `meta-shape` rows, and `Violation.rule` as a kernel or typing rule id.
  - `Json.lean`, `Ref.lean`: format 2 (a checker per request; `typed`, `affected` and `matches` queries) and `check-small --typing`.
- **Rust** (`crates/`):
  - `metastrudel-core`: `pattern` (parser and matcher, shared with the kernel's `meta-shape` check), the typing rule ids in `Violation`, `Checker::committed(&CommitNotice)`, `PostDeltaView::{store_id, last_commit, last_checker}` and `CommitResult.checker`, the new prelude rows.
  - New `metastrudel-types`: `decode_sig`, `typed`, the typing rules, `affected`, the `FastChecker` (checker name `fast`) and its rule-table cache.
  - `metastrudel-ref-bridge`, `metastrudel-store-conformance`: format 2 and checker-aware replay.
- **`testvectors/`**: `v1/` regenerated for the M1 prelude; typing vectors in `v2/typing/`.
- **Out of scope:** External predicates and the ElpiChecker, `metastrudel-tx` (M6); refinement of atom or link types (M6); Bindings on `extends` Links; membership fan-in statistics; using `Typed` from queries (M3, M4).

**Milestone and ADRs realised:** M1. [[tg.md/adr/0004-signatures-are-contexts]] (`decodeSig` and the `Sig` view), [[tg.md/adr/0005-parameterised-signatures]] (Parameters and Bindings), [[tg.md/adr/0007-one-declared-type]] (derived typing), [[tg.md/adr/0010-negation-is-scoped-absence]] (closed and open describe typing only), [[tg.md/adr/0013-rules-scoped-by-home]] (rules bind by home), [[tg.md/adr/0022-membership-by-subtype]] (Members through Membership subtypes), [[tg.md/adr/0031-meta-link-shapes-and-frozen-families]] (the predicate Link types promised for M1), [[tg.md/adr/0033-violation-model-and-post-delta-view]] (the checker's violations and the post-delta view), and the new ADRs 0035–0039 and [[tg.md/adr/0080-checker-lifetime-per-store]], [[tg.md/adr/0081-refined-value-types]], [[tg.md/adr/0082-card-on-exact-subject-and-domain-narrowing]].

**Departures from accepted ADRs and the predesign**, each with its amending record:

| Source | Departure | Amended by |
|---|---|---|
| [[tg.md/adr/0013-rules-scoped-by-home]] | rule Links also intersect inside one Signature; a rule conflict is raised on every change that creates it, not only on `extends` and `conforms_to` | [[tg.md/adr/0036-rule-intersection-and-conflicts]] |
| [[tg.md/adr/0031-meta-link-shapes-and-frozen-families]] | the predicate is five Link types, and the kernel parses `length` and `pattern` objects | [[tg.md/adr/0037-value-refinement-link-types]] |
| [[tg.md/adr/0033-violation-model-and-post-delta-view]] | a violation's rule is a kernel or a typing rule id; checker violations have a fixed granularity | [[tg.md/adr/0035-typing-violations-and-rule-ids]] |
| `docs/predesign.md` §8.4 | `metastrudel-tx` arrives at M6, not M1 | design D7 |
| `docs/predesign.md` §5.3 | Parameters are inherited through `extends`, never re-declared or bound on the `extends` Link | design D2 |
| `docs/predesign.md` §6.2 | membership acyclicity is dropped: M1 has no typing rule for it, and none of ADRs 0001–0039 requires it | design D4 (no rule id) |
| `docs/predesign.md` §6.2 | `allowed-type` exempts every Member whose declared type is a prelude Element, so Atoms of declared type Node, Edge, Context or Type enter any closed Context unchecked | design D4 |
| [[tg.md/adr/0033-violation-model-and-post-delta-view]] | the post-delta view names the store, its last commit and that commit's checker; checkers are notified of applied commits | [[tg.md/adr/0080-checker-lifetime-per-store]] |
| [[tg.md/adr/0036-rule-intersection-and-conflicts]] | `card` intervals conflict only on one exact link type; adding a `domain` rule may remove a `card` violation | [[tg.md/adr/0082-card-on-exact-subject-and-domain-narrowing]] |
| [[tg.md/adr/0037-value-refinement-link-types]] | refined types classify Values only; `sub_of` into a refined type needs a refining subject | [[tg.md/adr/0081-refined-value-types]] |

**Lean theorems this change states**, all to be proved in this change. A tracked `sorry` is allowed only for `affected_complete` and `pderiv_bound`, with the reason recorded in tasks:

| Theorem | Law |
|---|---|
| `match_iff`, `pderiv_bound`, `parse_size` | the matcher decides the pattern language, with at most positions + 1 partial derivatives, and a parsed pattern has at most 256 positions |
| `decodeSig_sound`, `closure_mono` | the signature view and the extension closure |
| `typed_check_iff`, `typed_sub`, `refined_sub` | derived typing is decidable, closed under `sub_of`, and refinements inherit along `refines` |
| `typed_ext_mono`, `typed_carrier_irrel` | a larger External judgment types more; `holdsAll` and `holdsNone` never read the carrier |
| `refined_sound` | only Values have a refined type, and they meet the predicates of its whole `refines` chain |
| `ruleTable_union`, `conforms_antitone` | rule tables combine by union of requirements; a larger rule table with no new `domain` rule only adds violations |
| `<rule>_check_iff` (one per typing rule id, 10 ids) | each typing rule's Bool check agrees with its Prop |
| `conforms_check_iff`, `sigConsistent_check_iff`, `refinementsOk_check_iff` | the judgments are decidable |
| `affected_complete`, `refinement_untouched` | Contexts outside the affected set keep their violations (with the downward `refines` closure of clause 5) |
| `fullcheck_iff`, `deferred_sound` | the full check decides typed-well-formedness; every deferred Obligation belongs to an affected closed Context |
| `fastcheck_sound`, `fastcheck_exact`, `fastcheck_preserves_typedwf` | the FastChecker accepts exactly the deltas that keep every closed Context conforming |
| `fastcheck_open_silent`, `fastcheck_source` | no violation names an open Context; every violation is from `checker "fast"` with a typing rule |
| `commitChecked_kernel_first`, `commitChecked_nil`, `prelude_typedwf`, `commitChecked_typedwf` | the checker runs after the kernel, and every graph whose last commit was made with the FastChecker is typed-well-formed, whatever checkers earlier commits used |
| `prelude_wf`, `metaShape_check_iff` (re-proved) | the larger prelude is well-formed, and the new shapes are checked |

## Capabilities

### New Capabilities

- `typing`: typing inside a Context. It covers closed and open Contexts, the signature view, extension, Parameters and Bindings, derived typing, rule applicability and conflicts, allowed member types, the `domain`, `range`, `card` and member cardinality rules, value refinements and the pattern dialect, External predicates before M6, conformance, affected Contexts, the FastChecker in Lean and Rust, its cache, its violations, and the reference and differential tests.

### Modified Capabilities

- `kernel`: Prelude and Meta link shapes gain the five refinement predicate Link types (new scenarios; the conditions live in `tg.md/kernel-invariants.md`).
- `store`: adds Checker sees the commits it builds on and Commits record their checker; Lean reference and test vectors gains checker-named vectors and format 2.

## Impact

- **New code:** `lean/Metastrudel/{Pattern,Sig,Typing,FastCheck}.lean`, `crates/metastrudel-types`, `crates/metastrudel-core/src/pattern.rs`, `testvectors/v2/typing/`.
- **New dependencies:** none outside the workspace. `metastrudel-types` has dev-dependencies on `metastrudel-store-mem` and `metastrudel-ref-bridge`.
- **Docs and graph sections touched** (from `tg search`):
  - New `tg.md/typing-rules.md`: the single list of typing rule ids and their granularity (design D4).
  - `[[kernel-invariants#^prelude-table]]` and `[[kernel-invariants#^meta-shape]]` gain rows for ids 29–33.
  - `[[concept-model#Concept model#Signature]]`, `#Parameters and bindings`, `#Declared and derived types` and `#Values` are explained by `typing` and get `openspec: [typing]` in their file's frontmatter.
  - `[[decisions]]` gains the local decisions D1, D2, D5, D7 and D9; D3, D4, D6 and D8 are ADRs 0037, 0035/0036, 0038 and 0035/0039.
  - `CONTEXT.md` already lists the glossary additions below under "Proposed terms"; task 1.3 moves them into the main sections, and its Meta paragraph lists the predicate Link types.
  - `tg.md/adr/adr.md` lists ADRs 0035–0039 and 0080–0082.
- **Decisions and constraints binding the area** (`tg cypher` over `motivated_by`, `constrains`, `amends`): [[tg.md/adr/0013-rules-scoped-by-home]] amends [[tg.md/adr/0004-signatures-are-contexts]]; [[tg.md/adr/0005-parameterised-signatures]] and [[tg.md/adr/0007-one-declared-type]] are `motivated_by` `[[concept-model#Concept model#Parameters and bindings]]` and `#Declared and derived types`; `[[constraints#Constraints#lean-elpi platform]]` `constrains` [[tg.md/adr/0014-rely-on-lean-elpi]] (toolchain, no Mathlib); `[[constraints#Constraints#lean-elpi trust boundary]]` `constrains` [[tg.md/adr/0027-proof-first-and-source-precedence]] (what counts as proved). No `contradicts` edge binds the area.
- **Requirements added:** every requirement of `specs/typing`, from [[openspec:typing#Closed contexts are the only typed contexts]] through [[openspec:typing#Typing reference and differential testing]], [[openspec:store#Checker sees the commits it builds on]] and [[openspec:store#Commits record their checker]].
- **Requirements modified:** [[openspec:kernel#Prelude]], [[openspec:kernel#Meta link shapes]], [[openspec:store#Lean reference and test vectors]].

## Glossary additions

Terms for `CONTEXT.md` (task 1.3), each with one line:

- **FastChecker**: the Checker named `fast` that enforces a Context's Signatures at commit over the decidable fragment, in Lean (`fastCheck`) and in Rust.
- **Signature view**: the rules, member types, Parameters and member cardinalities of one Signature, decoded from its Members and the rule Links homed in it (`decodeSig`).
- **Rule table**: the rules that bind one closed Context: the union, over its `conforms_to` Links, of each Signature's extension closure, with Parameters read through that Link's Bindings.
- **Conformance**: a closed Context conforms when it breaks no rule of its rule table (`Conforms`). _Avoid_: validity, compliance.
- **Affected context**: a Context or Signature whose typing a delta can change, and so the only kind the FastChecker judges for that delta.
- **Rule conflict**: rules that no type can meet together: `domain` or `range` types with no common lower type, or cardinalities with an empty intersection.
- **Refinement predicate**: a `min_value`, `max_value`, `one_of`, `length` or `pattern` Link from a refined type, narrowing the Values it admits. _Avoid_: facet, constraint.
- **Base primitive**: the one Primitive that a refined type's `refines` chain ends at.
- **Pattern**: the Str object of a `pattern` Link, in Metastrudel's own regular-expression syntax, matched against a whole Value. _Avoid_: regex flavour.
- **Typed-well-formed**: a graph in which every closed Context conforms, every Signature is free of rule conflicts and foreign Parameters, every refinement is well-formed, and no Element has a refined type as declared type.
- **Refined type**: a type with a base primitive. It classifies Values only: no Element has it as declared type. _Avoid_: facet type, restricted type.
- **Checker rule id**: the id of a violation that a Checker reports, from the one list in `tg.md/typing-rules.md`, grouped by category (`fast` for the FastChecker's typing rule ids; `tx` from M6). Disjoint from kernel rule ids.
- **Carrier**: the Element whose typing raises an External obligation: the subject itself, or the Link whose subject or object the subject is.
