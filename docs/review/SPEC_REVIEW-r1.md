# Metastrudel specification review

Reviewed 2026-12-01 at commit `a4767ee` plus the uncommitted `openspec/changes/add-kernel/` change.

**Resolution (2026-12-01, later the same day).** Every finding below has been applied to the specs. The quotes in this document are from the text as reviewed, so they no longer match the files. The fixes are in ADRs 0017–0027 (status `proposed`), `tg.md/kernel-invariants.md`, `CONTEXT.md` and the rewritten `add-kernel` change. Where the review left a choice to the authors, the recommended option was taken; section 7 lists those choices and section 9 maps each finding to its fix.

**Moved since.** The ADRs now live in `tg.md/adr/` as typed `Decision` notes, so every `docs/adr/` path and `ADR nnnn` citation below refers to `tg.md/adr/nnnn-*.md`.

**Scope.** `docs/adr/`, `docs/predesign.md`, `CONTEXT.md`, `tg.md/`, `openspec/` (config and the `add-kernel` change). The review prompt's scope placeholders were left unfilled, so the whole specification surface was taken. There is no implementation code yet, so every claim is checked against text only.

**Abbreviations used in citations.**
`K` = `openspec/changes/add-kernel/specs/kernel/spec.md`, `S` = `openspec/changes/add-kernel/specs/store/spec.md`, `D` = `openspec/changes/add-kernel/design.md`, `P` = `openspec/changes/add-kernel/proposal.md`, `T` = `openspec/changes/add-kernel/tasks.md`, `KI` = `tg.md/kernel-invariants.md`, `CM` = `tg.md/concept-model.md`, `PD` = `docs/predesign.md`, `CTX` = `CONTEXT.md`, `CFG` = `openspec/config.yaml`, `ADR nnnn` = `docs/adr/nnnn-*.md`.

**Labels.** FACT = what the text says (quoted or cited). INFERENCE = what follows from it. OPINION = taste. In the findings table the *Evidence* column is FACT and the *Problem* column is INFERENCE unless marked otherwise.

---

## 1. Executive summary

**Maturity.** The concept model and decision record are unusually disciplined for a pre-code project, and the verification method (Prop + Bool + agreement theorem, one Rust mirror, differential tests) is sound. The M0 kernel spec is not yet implementable as written: several core definitions are contradictory or missing, and the Lean work will force silent choices unless they are settled first.

**Top 5 risks.**
1. The Layer of an element is not a well-defined function: the four defining sentences conflict, and one scenario cannot be made to fail (F-01).
2. Id uniqueness and re-asserting an id that already exists (live or retracted) are undefined; content addressing makes this case routine (F-02).
3. The content-id rule being frozen in M0 cannot distinguish `p X Y` from `p Y X` under the ADR 0011 query encoding (F-03).
4. The single axiom (hash injectivity) is false as stated, so every theorem that uses it rests on an inconsistent assumption (F-04).
5. Home has no root, no check and no protection on retract; "live" is undefined under two time axes (F-05, F-07).

**Top 5 strengths.** A glossary with forbidden synonyms; ADRs that record rejected options and negative consequences; the `check_iff` pattern with Rust mirroring the Bool function; kernel checks implemented once in `metastrudel-core` with a store-generic conformance library; versioning of bytes, vectors and hash domains from the first commit.

---

## 2. Inventory and traceability map

### 2.1 Documents

| Path | Title | Status | Purpose |
|---|---|---|---|
| `docs/predesign.md` | Design Handover | "design handover, ready for implementation", dated 2026-11-25; partly rewritten after the ADRs | Architecture, module contracts, milestones M0–M7 |
| `CONTEXT.md` | Metastrudel glossary | living | Canonical terms and avoided synonyms |
| ADR 0001 | Record architecture decisions | accepted | Use MADR in `docs/adr/` |
| ADR 0002 | Two-shape kernel | accepted | Atom and Link only; the rest are types |
| ADR 0003 | Home implies membership | accepted | Members = home ∪ Membership links |
| ADR 0004 | Signatures are contexts | accepted, amended by 0013 | Schema as data; rules as links on link types |
| ADR 0005 | Parameterised signatures | accepted | Dependency = parameters + bindings; refinement for values |
| ADR 0006 | Three named layers | accepted (self-amended same day) | Data / Schema / Meta, Meta closed |
| ADR 0007 | One declared type | accepted | One global type; other typing derived per context |
| ADR 0008 | Immutable elements | accepted | Assert and retract are the only writes |
| ADR 0009 | Closed primitives | accepted | Eight primitives, no composite values |
| ADR 0010 | Negation is scoped absence | accepted | NAF over the scoped snapshot |
| ADR 0011 | Match and Call | accepted | Two stored query atom forms |
| ADR 0012 | Content-addressed ids | accepted | `hash(home, type, key links)` |
| ADR 0013 | Rules scoped by home | accepted, amends 0004 | Rules bind the signature that asserts them |
| ADR 0014 | Rely on lean-elpi | accepted, amended by 0015 | lean-elpi in-process via `Elpi.Host` |
| ADR 0015 | Two reasoning engines | accepted, amends 0014 | Datalog + lean-elpi, routed per SCC |
| ADR 0016 | One language, one stored form | accepted | Engines are backends below the DSL |
| `tg.md/concept-model.md` | Concept model | typed `Concept` | Summary of ADRs 0002–0013, 0016 |
| `tg.md/kernel-invariants.md` | Kernel invariants | typed `Requirement` | Six rules: containment, cascade, type-in-use, key-hash, key-stable, no-update |
| `tg.md/constraints.md` | Constraints | typed `Constraint` | lean-elpi platform, literal set, trust boundary |
| `openspec/config.yaml` | OpenSpec config | active | Sources of truth, proof-first policy, Lean practices, artifact rules |
| `P`, `D`, `T` | add-kernel proposal, design, tasks | proposed (uncommitted, 0 of 37 tasks done) | Milestone M0 |
| `K` | kernel spec delta | proposed | 15 requirements |
| `S` | store spec delta | proposed | 12 requirements |

### 2.2 ADR → spec map

| ADR | Realised by (M0) | Notes |
|---|---|---|
| 0002 | `K` Element shapes | consistent |
| 0003 | `K` Home and membership; `S` Pattern scans (member-of) | see F-05, F-09 |
| 0006 | `K` Layers, Layer rule, Prelude | see F-01, F-15 |
| 0007 | `K` Element shapes (declared type field) | derived typing deferred to M1 |
| 0008 | `K` Immutability, Retraction preserves the past; `S` Retraction never deletes | consistent |
| 0009 | `K` Primitive values, Canonical byte encoding | see F-26 |
| 0012 | `K` Content-addressed identity, Key stability | see F-02, F-03, F-04, F-06 |
| 0004, 0005, 0013 | none | expected: M1 |
| 0010, 0011, 0016 | none | expected: M2–M3 |
| 0014, 0015 | none | expected: M4, M6 |

**Requirements with no ADR behind them** (decisions made in `D` or `KI` only): bitemporal time model (`D` D2), id space and hash (`D` D3), wire format (`D` D5), cascade-versus-reject retraction policy (`KI` Lifetime containment), atomic commit and isolation (`S`), the Lean-reference bridge (`D` D9), and the proof-first policy itself (`CFG` only). See section 5.

**Supersession.** Nothing is superseded. Two `amends` edges: 0013 → 0004, 0015 → 0014.

### 2.3 Missing or not reviewed

- `openspec/specs/` is empty: there is no baseline spec, only the proposed delta.
- `tg.md/decisions.md` does not exist yet (`T` 1.4 creates it).
- No spec exists for `metastrudel-tx`, `metastrudel-types`, `metastrudel-query`, reasoning or the C ABI beyond `PD` prose; expected at this stage.
- `Types/`, `Templates/`, `tg.md/code-ontology.md` and `.claude/skills/` describe the documentation tooling, not Metastrudel. They were read only through `tg ontology` and are not reviewed.
- Tool results at review time: `tg check` passes, `tg ontology check` passes, `openspec validate add-kernel --strict` passes. These check structure and links, not the semantic problems below.

---

## 3. What works well

Keep these; several findings below are fixable precisely because these are in place.

1. **A glossary that forbids synonyms and records resolved ambiguities.** `CTX` gives every term an `_Avoid_` list and a "Flagged ambiguities" section ("'In' always means Member"). `CFG` rules/specs enforce it: "Write requirements and scenarios only in CONTEXT.md vocabulary."
2. **ADRs record rejected options and negative consequences.** Every ADR from 0002 on has `<option outcome="rejected">` entries with reasons, and most name a cost, for example ADR 0003: "retracting either can break a cardinality"; ADR 0012: "two authors of the same query in one context see each other's variable names".
3. **Spec and executable side by side.** `CFG` Lean encoding practices: "state each judgment as a Prop … implement it as a … Bool function, with a theorem that they agree … The Rust FastChecker must match the Bool function, not the Prop." `D` D1 applies it to every invariant. This gives each law a defined oracle.
4. **Kernel checks implemented once.** `D` D6: checks live in `metastrudel-core::kernel`, "Stores therefore only store and index", with the rejected alternative stated ("N implementations to keep consistent with Lean instead of one").
5. **A conformance suite as a library.** `D` D7 turns the predesign's `tests/conformance.rs` into `run_all<S: Store>` and records the deviation and its reason.
6. **Versioning from the first byte.** `D` D5 "version byte `0x01`"; `D` D3 domain tags `"metastrudel/v1/el"` and `"metastrudel/v1/kl"`; `D` D9 "an unknown format fails the harness"; `S` "Format version mismatch" scenario.
7. **Trust is bounded and counted.** `CFG`: axioms only in `Metastrudel/Axioms.lean`, no `native_decide` in proofs, "the repository-wide `sorry` count must never grow". `T` 1.3 and 3.2 turn both into executable checks. `CFG` operations/apply: "Never weaken a theorem statement to make a proof go through."
8. **Honest external constraints.** `tg.md/constraints.md` cites a version, commit and check date for lean-elpi, and states the limit: "lean-elpi's interpreter and parser are not formally verified … claims about verified behaviour must stop at the codec."
9. **Canonicity proved in both directions.** `K` Canonical byte encoding requires `decode_encode_bytes` and `encode (decode b) = b`, so non-canonical input is rejected by theorem, not by convention.
10. **Per-requirement verification level and traceability.** Every requirement in `K` and `S` carries a `Verification:` line, and `T` requires `implements::` / `verifies::` annotations checked by `tg trace --gaps` (`T` 14.1).

---

## 4. Findings

Lens: T = testability, P = provability, R = reliability, A = architecture. Effort: S < 1 day, M = days, L = a week or more, counting spec work only.

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| F-01 | Critical | P, T | `K` Layers; `K` Layer rule; `PD` §5.2 | Layer is not a function of the text. (a) An atom whose declared type is Meta is "Schema" by `K`, but `team42 : Context` or a `Node` instance must be Data. (b) A Membership link from a Data context is Schema by the "declared type is Meta" sentence and Data by the "subject's Layer" sentence. (c) The scenario "Schema type cannot classify schema" cannot fail: an element whose declared type is `Person` is, by the same requirement, simply a Data element. (d) `universe_strict` is false for prelude elements, which have declared types (`T` 4.1) and nothing above them. The Lean proof of "`layer` is total and deterministic" will pick one reading silently. | `K` Layers: "An Element whose declared type is Meta is Schema. An Element whose declared type is Schema is Data. A Link takes its subject's Layer." `K` Layer rule scenario: "a Membership Link is asserted from a Data Context and from a Signature … both are accepted". `PD` §5.2: "A **Data** element has a Schema or Meta declared type." and "nothing types them". `K` Layer rule: "`universe_strict`: a declared type's Layer is strictly above its Element's Layer". | Define `layer` by cases, in order: prelude id → Meta; Link → layer of subject; Atom → by a fixed table over the Meta type at the root of its declared type (`Type`, `LinkType`, `Signature`, `Parameter` → Schema; everything else → Data). State `universe_strict` for non-Meta elements only. Replace scenario (c) with one that can fail, e.g. a Link whose subject is a Schema element and whose type is a Schema link type. Record as an amendment to ADR 0006. | M |
| F-02 | Critical | P, R | `K` Fresh identity; `K` Content-addressed identity; `D` D1, D8; `T` 5.1 | No requirement states that ids are unique, and nothing defines an assert whose id already exists. For content-addressed types this is the normal case: assert `€5`, retract it, assert it again gives the same id. `D` D8 stores one row per id, so either the content can never exist again in that home or the store needs several versions per id. The same applies to two asserts with different valid intervals. No violation id covers a duplicate. | `K`: "both asserts produce the same id, and the store holds one Element". `D` D8: "Rows are stored once in a `BTreeMap<Id, Row>`". `D` D1: "`Op := assert Element \| retract Id`", "`Graph := List Element`". `T` 5.1 violation ids: "`containment \| cascade \| type-in-use \| key-hash \| key-stable \| no-update \| layer \| prelude \| malformed`". `KI` Content identity: "stays valid for the element's whole life". | Add a requirement "Id uniqueness": in any view at most one Element per id is visible. Decide and state: (1) assert of a live content id with equal content is a no-op, or an error; (2) re-assert after retract creates a new version (rows keyed by `(id, tx.start)`) or is rejected; (3) assert of an existing fresh id is a `duplicate-id` violation. Add the violation id and scenarios for each case. | M |
| F-03 | High | P | ADR 0011 option `match-call`; ADR 0012; `KI` `key-hash`; `D` D3 | Argument order is not part of a `q:Call` id. The position sits on a link on the `q:arg` link, and the content id covers only direct key links as `(type, object)`. `p X Y` and `p Y X` in one home therefore hash to the same Call atom and the same two `q:arg` links, and their `q:pos` links merge. `friend X Y, friend Y X` in one clause is enough to trigger it, which breaks `decode_encode`. M0 freezes this rule under `"metastrudel/v1/el"`. | ADR 0011: "`q:Call` is for rule-defined predicates, with `q:arg` links that carry a `q:pos` attribute". `KI`: "`id = hash(home, type, sort(key links as (type, object)))`, and a key link's id is `hash(subject, type, object)`". ADR 0012: "every structural `q:` link is key". | Decide before M0 fixes the hash. Options: make the content id cover the key-link subtree (key links on key links, recursively); or give `q:arg` an object that carries the position (an argument atom keyed by position and term). Add a `#guard` in M0 that two atoms differing only in a link-on-link key get different ids, or state that they do not and amend ADR 0011. | M |
| F-04 | High | P | `D` D4; `P` What Changes (`Axioms.lean`); `K` Content-addressed identity | The axiom is false as stated. A function from unbounded byte strings to 128 bits cannot be injective, and `D` D4 defines the hash as a concrete Lean function, so the axiom contradicts the definitions. Any theorem that depends on it is unsound in principle, whether or not proofs unfold the hash. Separately, a 128-bit truncation gives roughly 64-bit collision resistance, and no collision is ever detected: a colliding assert is silently treated as the existing element. | `D` D4: "`Axioms.lean` declares one axiom, injectivity of the 128-bit truncation on domain-tagged inputs". `D` D3: "the first 16 bytes of `BLAKE3(…)`". `K`: "collision-freedom is the single axiom". | Remove the global axiom. State the laws under a hypothesis instead: `NoCollision g` (distinct key contents in `g` have distinct ids), which is a decidable property of a graph. Make it enforceable: on assert of an existing content id, compare key content and reject with a `key-hash` violation on mismatch. Record the 128-bit choice and its threat model in an ADR. | M |
| F-05 | High | P, R | `K` Home and membership; `D` D6; `KI` cascade; `T` 4.1 | Home is an invariant with no check and no root. (a) Nothing requires the home to be an existing element of a Context type; `check_delta` has no home check and there is no violation id. (b) Retracting a Context cascades only to links, so elements whose home it is stay live with a retracted home; types are protected by type-in-use, homes are not. (c) Every Context needs a home, and the prelude lists no context instance, so the home of the prelude elements and of the first user context is undefined. | `K`: "Every Element SHALL have exactly one home Context". `D` D6 check list: "`cascade`, `check_containment`, `check_type_in_use`, `check_key_stable`, `check_layer` and `check_prelude`". `KI` cascade: "retracts every live link whose subject or object is that element". `K` Prelude lists 19 names, none a context instance. `T` 4.1: "with declared types and homes". | Add a prelude root Context whose home is itself, and say so. Add requirement "Home exists": at assert, home is a live element whose declared type is `Context` or a subtype. Add `home-in-use` (reject retract of a Context that is the home of a live element), parallel to type-in-use. Amend ADR 0003. | M |
| F-06 | High | P, T | `K` Content-addressed identity; `PD` §5.2, §5.5; ADR 0012, ADR 0013 | The kernel must decide whether an element is content-addressed, and the text does not say how. The object and subject of a `key` link are never defined, and "its link types" has no global meaning because `domain` is scoped to a signature while `key` is global. Also undefined: the home of a key link (its id excludes home, so the same key link asserted in two homes is one id with two homes, the case ADR 0012 rejected for atoms), and what happens to existing ids when a `key` mark is added or retracted. | `K`: "An Element whose type has key Link types". `PD` §5.2: "`key` \| link type \| marks a link type as part of its subject's identity". `PD` §5.5: "when one or more of its link types are marked `key`". ADR 0013: "What a type *is* (`sub_of`, `refines`, `key`, the declared type) is global. What is *allowed* (`domain`, `range`, `card`) binds only contexts…". ADR 0012: "one id with two homes, which contradicts ADR 0003". | Define the `key` link exactly, e.g. subject = atom type, object = link type ("`Money key amount`"), so "T is content-addressed" is a global lookup. Require a key link's home to equal its subject's home. Add `key` to type-in-use style protection: reject asserting or retracting a `key` mark while the type has live instances. | S |
| F-07 | High | P, T | `K` Home and membership, Cascading retract, Type in use; `S` Read views; `D` D2 | "Live" is used in four requirements and defined nowhere, and there are two time axes. Competing readings: tx interval open; or visible in the current view; or also valid at some time. `S` makes `Now` and `Tx(t)` views ignore valid time, so "the members of M" in such a view include elements valid only in 2030 or only in 2019. Cardinality, cascade and type-in-use each give different answers under the different readings. | `K`: "the live Elements whose home is M", "every live Link", "declared type of a live Element". `S` Read views: "exactly the Elements whose transaction interval contains the transaction time and, for a bitemporal view, whose valid interval contains the valid time". | Add "Live" to `CTX` with one definition (suggested: transaction interval open at the commit being evaluated; valid time plays no part in kernel checks). State what valid time `AsOf::Now` and `AsOf::Tx` use, or rename them to make "all valid times" explicit. | S |
| F-08 | High | R | `S` Read views, Atomic commit; `D` D8 | A view as of a transaction time later than the last published commit can observe a commit in progress and is not repeatable, because visibility is decided by interval containment alone. The contract also says nothing about isolation: whether a write transaction sees its own writes, what concurrent write transactions see, and against which state commit checks run. Future stores cannot be held to a level that is not written. | `S`: "A store SHALL open read views as of now, as of a transaction time…", "Other read views SHALL never observe a partly applied transaction." `D` D8: "visibility is decided purely by interval containment at the view's timestamp", "`AsOf::Now` reads the last published timestamp". `PD` §8.1: "`pub trait WriteTx: ReadView`". | Require `AsOf::Tx(t)` with `t` greater than the last committed timestamp to be rejected or clamped. Add requirement "Isolation": commits are serializable in commit-timestamp order; kernel and checker run against the state as of the previous commit plus the delta; a `WriteTx` read view does (or does not) include its own pending writes. | S |
| F-09 | High | P, A | `K` Home and membership; `PD` §5.1, §7.3; `S` Logical indexes | Ambiguous: does "Membership Link" mean declared type exactly `Membership`, or any subtype? `PD` §7.3 needs the closure reading (`q:head` / `q:body` are subtypes of Membership). Under that reading `member` depends on `sub_of` at the view time, the member index must be maintained when `sub_of` links change, and asserting one `sub_of Membership` link changes the membership of every context after the fact. Under the exact reading, stored clauses have no members. | `K`: "the objects of live Membership Links whose subject is M". `PD` §5.1: "`∃ live l : Membership, l.link = some (M, .ref x)`". `PD` §7.3: "`q:head` / `q:body` (subtypes of Membership)". | Choose and state it. If closure: add a scenario for a Membership subtype, add the index-maintenance rule, and consider rejecting `sub_of Membership` while links of the subtype exist. Also state whether a Membership link with a Value object is malformed. | S |
| F-10 | Medium | P, A | `K` Type in use vs `KI` `type-in-use`; `KI` `cascade` | The spec restates the invariant more narrowly while citing it, against the config rule. The dropped clause also conflicts with the cascade rule in the same file: a rule link that mentions the type is a link touching it, so the cascade retracts it before any check runs and the clause can never fire. | `KI`: "…or is mentioned by a live signature rule." `K`: "Retracting a type SHALL be rejected while it is the declared type of a live Element." `KI` cascade: "The cascade is added to the delta before checking". `CFG`: "reference it … instead of copying it". | Decide whether rule links cascade or block. Then make `K` and `KI` say the same thing; if the second clause is M1 scope, say so in `K` in one sentence. | S |
| F-11 | Medium | T | `S` Invariant violations are reported precisely; `T` 5.1; `D` D1 | (a) The violation must carry "its rule id from the kernel invariants", but `layer`, `prelude` and `malformed` are not rules in `KI`. (b) `cascade` and `no-update` cannot be triggered by any client input, so they are untestable. (c) The oracle demands equal rule id and element ids, but commit returns one violation and no order of checks or of elements is specified, so a correct Rust store can diverge from Lean on any delta with two violations. | `S`: "names the kernel rule broken (its rule id from the kernel invariants)", "the Rust violation's rule id and Element ids equal those of metastrudel-ref". `D` D1: "`Except Violation Graph`". `KI` rule ids: containment, cascade, type-in-use, key-hash, key-stable, no-update. | Add the missing rules to `KI` so it is the single list. Drop unreachable ids or define what triggers them. Specify selection: fixed check order, and within a check the smallest element id; or return the full set and compare sets. | S |
| F-12 | Medium | T | `K`, `S` (whole); `D` D1 | Delta edge cases are not enumerated: retract of an unknown id; retract of an already retracted id; assert and retract of the same element in one transaction; a link whose subject is asserted later in the same delta; an empty delta; a dangling subject, object or type reference. `D` models the delta as an ordered list, while "Type and instances together" implies checks on the final state. Also unstated: whether differential generators start from arbitrary graphs or only from graphs reachable by commits, and what commit does on an ill-formed starting graph. | `D` D1: "`Delta := List Op`". `K` Type in use scenario: "Person and every Person instance are retracted in one transaction … the commit succeeds". `D` D9: "A request is a graph and a delta". | Add a requirement "Delta semantics": a delta is judged as a set against the state before it; list each edge case with its outcome and violation id. State that vectors start from reachable graphs (built by replaying commits from the prelude). | S |
| F-13 | Medium | T, A | `D` D2, D3; `K` Fresh identity; `PD` §8.1 | Ambiguous: who assigns ids and transaction time. `put` takes a whole `Element` (with `id` and `tx`), the Lean `Op` carries a whole Element, yet "Clients never set" transaction time and elements "receive" fresh ids. The differential tests need Rust and Lean to agree on both, and the `Store` trait has no way to inject a clock or id source. It is also unstated whether transaction time is wall-clock or a logical counter; "strictly increasing" and "microseconds since the Unix epoch" pull in different directions when the clock steps back. | `D` D2: "assigned by the store at commit … Clients never set it." `K`: "SHALL receive a fresh id". `PD` §8.1: "`fn put(&mut self, s: Element)`". `D` D1: "`commit : Graph → Delta → Timestamp → …`". | Separate the input type from the stored type (`NewElement` without `tx`). State that fresh ids are supplied by the caller through an `IdGen` in `metastrudel-core`, and that a store takes a `Clock`. Define transaction time as `max(previous + 1, wall clock)`. | S |
| F-14 | Medium | P, R | `K` Prelude, Layer rule; `CTX` Meta; ADR 0006 | "Users cannot extend Meta" is not enforced by any requirement. Only retraction of prelude elements is forbidden. A client can assert `Node sub_of Edge`, a second `sub_of` on `Membership`, or an element with an id in the reserved range. `sub_of` acyclicity is an M1 check, but M0 scans already walk the closure. | `K` Prelude: "Clients SHALL NOT retract prelude Elements." `CTX`: "users cannot extend it in v1". `D` D3: "reserved range `[1, 2^16)`". `D` D10: "expands to the `sub_of` closure". `PD` §6.2 lists acyclicity under the FastChecker. | Add to `K` Prelude: asserting a Link whose subject is a prelude element, or any element with an id in the reserved range, is a `prelude` violation. Require the closure walk to terminate on cycles, or move `sub_of` acyclicity into the kernel checks. | S |
| F-15 | Medium | P, A | `K` Prelude; `PD` §5.2, §5.3; `T` 4.1 | The prelude is under-specified and its ids are permanent. (a) The eight primitive types are needed as elements (`range = Str`, `primTy p`) and are not in the list. (b) The prelude table contains links (`Signature sub_of Context`, `Parameter sub_of LinkType`) that are elements with ids and are not counted in "19". (c) The declared type and home of each prelude element are not given. (d) `Role` and `Attribute` are used as classifiers by instance-of (`owner : Role`), while `Membership` is used as a link's own declared type and extended by `sub_of`; the same table calls all three "base link types". | `K` Prelude: the 19 names. `PD` §5.3: "`owner : Role, domain = owns…`", "`name : Attribute, … range = Str`". `PD` §5.2 table: "`Signature` \| atom type, `sub_of Context`", "`Role`, `Attribute`, `Membership` \| link types \| base link types". `CTX` Primitive: "One of the eight fixed value types in **Meta**". | Put the full prelude in one table in `K`: id, name, shape, declared type, home, and the prelude links. Add the primitives. State for each of Role, Attribute and Membership whether user link types are instances or subtypes. | M |
| F-16 | Medium | P | `KI` `key-stable`, `cascade`; `K` Key stability | Undefined: retracting the *object* of a key link (for example the currency atom of a Money value). Cascade retracts the key link; key-stable forbids that unless the subject is retracted too. By the letter the commit is rejected, so an element cannot be retracted while any content-addressed element refers to it; the other reading is that cascade propagates to the subject. | `KI`: "Retracting a key link is rejected unless its subject is retracted in the same transaction." and "retracts every live link whose subject or object is that element". | State the outcome and add a scenario. | S |
| F-17 | Medium | T | `S` Logical indexes; `T` 11.2; `S` Pattern scans | The bound "proportional to the result size" has no constant and cannot hold over history: retracted versions stay in the indexes, so a scan reads rows that are not in the result. The planned test (100k elements, no stated retractions) would pass without exercising this. The "by transaction start time" index has no scan pattern that uses it, so no test can observe it. | `S`: "the number of Elements it reads is proportional to the result size", "and by transaction start time". `PD` §8.1 `ScanPattern` has no time field. `S` Retraction never deletes. | Restate: elements touched ≤ c × (rows matching the pattern in any version) + O(log n), with c fixed in the test, and include a high-churn case. Either add a time-range pattern or drop the time index from M0. | S |
| F-18 | Medium | A | `PD` header, §5.1, §5.6, §7.4, §8.4, §9, §10; `K` Purpose; `CFG` Sources of truth | No rule says which source wins on conflict, and three call themselves normative. `PD` is partly stale against accepted ADRs and against itself. | `PD` §5.1: "Lean specification (normative)"; `PD` §5.6: "The invariants in `tg.md/kernel-invariants.md` are normative"; `K`: "The Lean specification is normative". Stale items: `PD` §7.4 "`ids: &mut dyn IdGen`" vs §7.3 "there is no fresh-id supply"; `PD` §10.2 "sidecar (phase 1), in-process (phase 2)" and `lean_elpi_mode = "sidecar"` vs ADR 0014 "Run it in-process from the start"; `PD` §10.1 "`metastrudel.contains`", "`q:Atom`" vs §7.3; `PD` §5.1 "`int (i : Int)`" vs `D` D5 "**Int:** `i64`"; `PD` M0 "Lean `Kernel`/`Sig`" vs `P` "deferred to M1". | State precedence once (suggested: Lean source > OpenSpec specs > `KI` > ADRs for rationale > `PD` as history). Mark `PD` as non-normative for anything a spec covers, and fix or strike the listed lines. `T` 13.2 already updates §8.1 and §10.2; extend it. | S |
| F-19 | Medium | A | `D` D6; `PD` §6.2, §8.4; `KI` cascade | Three components are named as the owner of kernel-invariant enforcement and commit ordering: `metastrudel-core::kernel` called from each store's `commit`, the FastChecker, and `metastrudel-tx`. `metastrudel-tx` has no requirement in any spec. Enforcement by convention ("every store calls `check_delta`") is weaker than enforcement by structure. | `D` D6: "`WriteTx::commit` in every store calls `kernel::check_delta` and then the supplied `Checker`." `PD` §6.2: FastChecker "checks: Layer rule and the kernel invariants". `PD` §8.4: "`metastrudel-tx` … compute the delta → `FastChecker` → …". `KI`: "so the FastChecker judges the full consequence". | Give commit ordering one owner. OPINION: a non-overridable commit driver in `metastrudel-core` that calls a store's `apply(checked_delta)` removes the convention. Update `PD` §6.2 and `KI` to say the kernel checks precede any Checker, and state `metastrudel-tx`'s remaining role or remove it. | S |
| F-20 | Medium | A | `D` D2, D3, D5; `T` 1.4; `CFG` rules/design; ADR 0001 | Three persisted, hard-to-reverse choices (time model, id space and hash, wire format) are recorded only in a change's design file and, per `T` 1.4, in a second decision registry. `P` then says the change departs from no ADR, which is true only because no ADR covers them. | `CFG`: "Hard-to-reverse choices that surprise without context … become an ADR in docs/adr/". `T` 1.4: "Record design decisions D2–D8 as typed sections in `tg.md/decisions.md`". ADR 0001: "every significant decision has one numbered, linkable record". | Promote D2, D3 and D5 to ADRs in this change. Keep `tg.md/decisions.md` for local, reversible choices only, or drop it. | S |
| F-21 | Medium | P, R | `S` Atomic commit; `D` D8, D11 | The requirement is labelled "proof", but the theorem is about a pure function that returns `Except`, where atomicity holds by construction. The property at risk is the Rust store under concurrent readers, which is covered by one integration test. `D` D8 also describes readers proceeding without copy-on-write while the writer inserts into shared maps; the text does not say what synchronises them. | `S`: "Verification: proof (the Lean commit model returns either the new graph or the old one unchanged); integration (concurrent reader test)." `D` D8: "no copy-on-write maps are needed". | Label the level honestly: "integration; the Lean model is atomic by construction". State the reader/writer synchronisation in `D` D8 and model-check the in-memory store's commit/publish protocol (see section 6). | S |
| F-22 | Medium | P | `P` theorem table; `D` D11 | The planned theorems are per-check agreements plus two cascade lemmas. No theorem says that every graph reachable from the prelude by commits satisfies all invariants together. Without it, `check_iff` proves that the checker matches a predicate, not that the system stays inside it. Past-view stability is stated for retract only, though asserts must preserve it too. | `P`: "`check_iff` (one per invariant)", "`cascade_preserves_containment`", "`retract_monotone_time`". | Add `commit_preserves_wf : WF g → commit g d t = .ok g' → WF g'` and `prelude_wf`, where `WF` is the conjunction of all invariants (including id uniqueness and home). Generalise to `commit_monotone_time` for any delta. | M |
| F-23 | Medium | R | `D` D3, D5, Risks | Content ids hash the canonical value bytes, so a wire-format change to any primitive changes every content id that contains it. The design calls widening Dec "a format-version bump" without this consequence. Ids are permanent and referenced by other elements. | `D` D3: "The canonical key bytes are the home, then the declared type, then the key Links sorted by `(type, object)` canonical bytes." `D` Risks: "Widening them later is a format-version bump." | State that the identity encoding (`metastrudel/v1`) is versioned separately from the storage encoding (`0x01`) and that a storage bump must not change it; or record that a bump is a re-identification migration. | S |
| F-24 | Low | A | `P` What Changes, Impact vs `D` D7, `T` 1.2; `P` theorem table vs `D` D11 | `P` contradicts `D` on the crate list and omits theorems that `D` and `T` add. | `P`: "`metastrudel-store/tests/conformance.rs`", "`crates/metastrudel-store`". `D` D7: "`metastrudel-store-conformance`: a **library**", "`metastrudel-ref-bridge`". `D` D11 adds "`commit_atomic`", "`encode_decode_bytes`". `CFG`: "List the Lean theorems the change will state, by name". | Update `P` to match `D`. | S |
| F-25 | Low | A | `PD` §5.4; `K` Element shapes; `CFG` Lean practices | The Rust row allows the illegal state the Lean type forbids, and a scenario titled "unrepresentable" then tests rejecting it. | `PD` §5.4: "`subject: Option<Id>` … `object: Option<Term>` (invariant: `subject.is_some() == object.is_some()`)". `CFG`: "Make illegal states unrepresentable". `K`: "Scenario: Link without object is unrepresentable … the store rejects it as malformed". | Use `link: Option<(Id, Term)>` in Rust. Move the malformed case to the byte decoder, where it can occur. | S |
| F-26 | Low | T | `K` Primitive values, Canonical byte encoding; `D` D5 | Value edge cases are open: the rank order of the eight primitives; the canonical form of Dec zero and its scale; rejection of invalid UTF-8; whether an Iri is validated at all; maximum sizes for Str and Bytes. | `K`: "totally ordered first by Primitive and then by value". `D` D5: "normalised so the mantissa has no trailing zeros", "**Str and Iri:** UTF-8 bytes as given". | Add the rank order and one line per edge case to `K`, each with a scenario or a `#guard`. | S |
| F-27 | Low | T | `S` Generated differential testing, Store conformance suite, Reference store, Lean reference and test vectors | Several SHALL statements constrain people or cannot fail a test: "shrunk to a minimal case", "which is added to the vector corpus" (the scenario says "can be saved"), "before it is used", "SHALL serve as the reference implementation", "fails loudly". | Quoted in the problem column. | Reword to observable behaviour ("the harness exits non-zero and prints the shrunk case"), and move process rules to `T` or CI. | S |
| F-28 | Low | A | Glossary conflicts across `CTX`, `CM`, ADRs, `PD`, `KI`, `S` | Terms used in two ways. See the glossary of conflicts below. | See below. | Fix each in the owning document. | S |
| F-29 | Low | R, T | `K` Fresh identity; `D` D3, D7; `S` Pattern scans; `PD` §8.1 | (a) ULID generation reads a clock and a random source inside `metastrudel-core`, which `D` D7 describes as "No I/O"; ULIDs created in the same millisecond do not sort by creation unless a monotonic mode is required. (b) Scan results are compared for equality with no statement that they are sets. (c) `CommitInfo` is undefined, so nothing requires commit to return the transaction time that later as-of reads need. | `K`: "Fresh ids SHALL sort by creation time." `D` D7: "`metastrudel-core`: types, codec, traits and `kernel`. No I/O." `PD` §8.1: "`fn commit(self, checker: &dyn Checker) -> Result<CommitInfo>`". | Require monotonic ULIDs per generator and inject the generator. State that scan results are sets. Require commit to return its transaction timestamp. | S |

### Glossary of conflicts (F-28)

| Term | Uses | Where |
|---|---|---|
| Layer / level | "Lean keeps `level : Fin 3`" vs `inductive Layer \| data \| schema \| meta`, while the glossary says to avoid "level" | ADR 0006 Decision Outcome; `CM` Layers; `PD` §5.1; `CTX` Layer |
| reference | the Lean executable ("Lean reference", "reference checker"), and the in-memory Rust store ("reference store") | `S` Reference store; `S` Lean reference; `PD` §10.1; `P` Why ("Rust reference store") |
| normative | applied to the Lean code, to `KI` and to a code block in `PD` | F-18 |
| intervals close | "Only its time intervals close" vs "A retract SHALL only close the Element's transaction interval" | `KI` Immutability; `K` Immutability |
| live | undefined | F-07 |
| Role, Attribute | a link type's classifier, and a "base link type" | F-15 |
| EDB / IDB | listed under `_Avoid_` for Match and Call, used in ADR 0011 and `PD` §7.3, §13 | `CTX` Match, Call; ADR 0011 option `match-call` |
| Membership link | exact type or subtype closure | F-09 |

### Lenses with no findings

- **RFC 2119 usage.** `K` and `S` use SHALL / SHALL NOT / MAY consistently in requirement bodies. No finding beyond F-27 and the unkeyworded definitional sentences already covered by F-01.
- **ADR form.** ADRs 0002–0016 each record context, options, outcome and consequences. ADR 0001 lists no alternatives; not worth a finding.
- **Security.** M0 has no network, FFI or untrusted-code boundary. The only exposure is hostile bytes into the decoder (covered by the canonicity requirement) and hash collisions (F-04).
- **Durability and recovery.** Out of scope for an in-memory store, and `S` says so ("with no persistence"). It becomes a gap at M5; see the roadmap.

---

## 5. Proposed new or changed ADRs

| # | Title | Decision in one line | Why |
|---|---|---|---|
| new | Layer assignment | A fixed, ordered function gives every element its layer; Meta types are split into those whose instances are Schema and those whose instances are Data. | F-01. Amends ADR 0006. |
| new | Identity uniqueness and re-assertion | At most one visible element per id per view; define assert of an existing live id and of a retracted id. | F-02. Amends ADR 0008 and 0012. |
| new | Positional structure in content ids | The content id covers key links on key links (or query arguments carry position in their object). | F-03. Amends ADR 0011 and 0012. Must precede freezing `metastrudel/v1`. |
| new | Identifier space | `u128`; reserved prelude range; monotonic ULIDs; BLAKE3 truncated to 128 bits with collision detection on assert; no global injectivity axiom. | F-04, F-20, F-29. Promotes `D` D3 and D4. |
| new | Root context and home integrity | A self-homed root Context in the prelude; home must be a live Context; a Context that is a home cannot be retracted. | F-05. Amends ADR 0003. |
| new | Bitemporal time model | Half-open microsecond intervals; store-assigned, strictly increasing transaction time; client valid time; what "live" and each `AsOf` mean. | F-07, F-13, F-20. Promotes `D` D2. |
| new | Retraction policy | Links cascade; types, key links and homes block. | F-10, F-16. Today this lives only in `KI`. |
| new | Canonical encoding and identity encoding versions | Storage encoding and identity encoding are versioned separately. | F-20, F-23. Promotes `D` D5. |
| new | Store isolation contract | Serializable commits in timestamp order; views bounded by the last commit. | F-08. |
| new | Proof-first policy and source precedence | Lean is normative; then specs; then invariants; ADRs give reasons; the predesign is history. | F-18. Today the policy is only in `CFG`. |
| amend 0003 | Membership by subtype | State whether subtypes of Membership confer membership. | F-09. |
| amend 0012 | Definition of `key` | State the subject and object of a `key` link and the home of key links. | F-06. |

---

## 6. Test and verification strategy

Priority 1 = needed before M0 can be called done; 2 = during M0; 3 = later.

| Property | Kind | Method and lightest suitable tool | Priority |
|---|---|---|---|
| `layer` is total, deterministic, and matches the table (F-01) | invariant | Lean proof; `decide` over the full prelude; one `#guard` per row of the table | 1 |
| Reachable graphs are well-formed: `prelude_wf`, `commit_preserves_wf` (F-22) | safety | Lean proof. If the proof stalls, a stateful property test in Lean and Rust that replays random commit sequences from the prelude and runs every `check` after each commit | 1 |
| Id uniqueness per view; re-assert outcomes (F-02) | safety | Lean proof as part of `WF`; scenario vectors for each case | 1 |
| Content id: order independence, sensitivity to link-on-link keys (F-03), collision rejection (F-04) | safety | Lean proof under `NoCollision`; Rust unit test with an injected 8-bit hash to force collisions; differential on vectors | 1 |
| Codec round trip and canonicity | safety | Lean proof (planned); golden vectors; `cargo-fuzz` target on the Rust decoder asserting `decode(b) = ok(e) ⇒ encode(e) = b` | 2 |
| Cascade closure and containment | safety | Lean proof (planned); differential. Cascade termination is a liveness claim: prove by a measure on the finite graph | 2 |
| Past views are stable under any later commit (`commit_monotone_time`) | safety | Lean proof; differential with multi-commit sequences, not single deltas | 2 |
| Commit atomicity and reader isolation in the in-memory store (F-08, F-21) | safety under concurrency | `loom` (or `shuttle`) model check of the commit / publish / read protocol; keep the planned reader-loop test as a smoke test | 2 |
| Scans equal the Lean filter, for every pattern combination | functional | Differential, generating all 2⁶ presence combinations of pattern fields | 2 |
| Member index equals home ∪ Membership under interleaved asserts and retracts | invariant | Stateful differential property test | 2 |
| Index bound (F-17) | performance contract | Integration test with a stated constant and a high-churn case | 2 |
| Violation selection is deterministic (F-11) | oracle | Differential with deltas built to contain two violations | 2 |
| Tests are strong enough to catch a wrong check | meta | `cargo-mutants` on `metastrudel-core::kernel`; every surviving mutant is a missing vector | 2 |
| Prelude tables equal in Lean and Rust | consistency | Generated from one source (the vector file), not compared by test | 2 |
| Datalog and lean-elpi agreement; `decode_encode` for queries | later milestones | As planned in ADR 0015 and `PD` §9; add an Alloy or small-scope Lean enumeration of clause encodings before M2 to find collisions like F-03 | 3 |
| Crash recovery and durability of persistent stores | safety | TLA+ (or a simpler crash-point test harness) for the commit protocol at M5; not needed before | 3 |

**Oracles.** For every row marked differential the oracle is `metastrudel-ref`; that is only sound once F-11 (which violation), F-12 (delta semantics) and F-13 (who supplies ids and time) are written down, because today those three are decided by whatever the Lean code happens to do.

---

## 7. Open questions for the authors

1. Is an atom of declared type `Context`, `Node` or `Edge` (a Meta type) a Data element? If so, what rule separates it from `Person : Type`, which is Schema? (F-01)
2. Should content that was retracted be assertable again in the same home, and if so is it the same element or a new version of it? (F-02)
3. Are valid-time corrections meant to change the identity of a fresh-id atom? `D` D2 says they are "retract plus assert", which gives a new id and cascades every link. (F-02, F-07)
4. Is the content id meant to be recursive over links on links? If not, how is argument order part of a Call's identity? What is the home of the atoms inside a clause: the clause or the enclosing program? (F-03)
5. Who may assert content-addressed elements: only trusted code, or any client? This sets how much a 128-bit id matters. (F-04)
6. What is the home of the prelude elements and of a user's first context? Is there a "global view", as ADR 0010 mentions, and is it a Context? (F-05)
7. What are the subject and object of a `key` link? (F-06)
8. In a `Now` view, should an element whose valid interval has ended or not yet started be visible? (F-07)
9. Does a subtype of `Membership` confer membership? (F-09)
10. Should retracting a type that a signature rule mentions cascade to the rule or be rejected? Should retracting the object of a key link be rejected or cascade to the subject? (F-10, F-16)
11. Is transaction time wall-clock time or a logical counter that happens to use microseconds? (F-13)
12. Does `metastrudel-tx` still exist as a crate after `D` D6? (F-19)
13. Is `docs/predesign.md` meant to stay normative for the parts no spec covers yet (sections 6 to 9)? (F-18)

---

## 8. Roadmap

### Do now (before any Lean in `add-kernel` is written)

1. Settle F-01: write the layer function and fix the scenario.
2. Settle F-02 and F-05: add the id-uniqueness and home requirements, the root context, and the missing violation ids.
3. Settle F-03 and F-06: fix the content-id rule and the `key` definition before `metastrudel/v1` is used anywhere.
4. Replace the injectivity axiom with a `NoCollision` hypothesis and a collision check (F-04).
5. Define "live" and the meaning of each `AsOf` (F-07); bound `AsOf::Tx` and state isolation (F-08).
6. Decide Membership by subtype (F-09).
7. Write the full prelude table (F-15).

### Next (inside `add-kernel`, alongside the tasks)

8. Make `KI` the single list of kernel rules and align `K` with it (F-10, F-11, F-16).
9. Add the "Delta semantics" requirement and the id and clock injection points (F-12, F-13, F-14).
10. Add `commit_preserves_wf` and `commit_monotone_time` to the theorem list (F-22).
11. Promote D2, D3 and D5 to ADRs; add the retraction-policy and precedence ADRs (F-18, F-20).
12. Give commit ordering one owner (F-19); relabel the atomicity verification and add the `loom` check (F-21).
13. Restate the index bound (F-17); align `P` with `D` (F-24); fix F-25 to F-29.

### Later

14. Strike or rewrite the stale parts of `docs/predesign.md` as each milestone's specs replace them (F-18).
15. Before M2: enumerate small clause encodings to check the query codec for id collisions (F-03 follow-up).
16. Before M5: specify durability, crash recovery and the storage-versus-identity encoding migration (F-23), and model the persistent commit protocol.

---

## 9. Resolution map

Added after the fixes were applied. `K`, `S`, `D`, `P`, `T`, `KI`, `CTX`, `PD` as above.

| Finding | Fixed in | Choice taken |
|---|---|---|
| F-01 | ADR 0017; `K` Layers, Layer rule; `KI` `layer` | Five ordered cases; strictness outside Meta only; three scenarios that can fail |
| F-02 | ADR 0018; `K` Versions and liveness, Id uniqueness, Re-assertion creates a version; `KI` `duplicate-id`, `no-update` | An id has versions; identical content-addressed re-assert is a no-op; re-assert after retract is a new version |
| F-03 | ADR 0019; `K` Content-addressed identity; `KI` `key-hash`; `D` D3 | Key entries are recursive over key links on key links |
| F-04 | ADR 0020; `K` Content id collisions are detected; `KI` `id-collision`; `D` D4 | No axiom; `NoCollision` in `WF`; collisions rejected; hash is a parameter |
| F-05 | ADR 0021; `K` Home, Home in use, Prelude; `KI` `home`, `home-in-use` | Root context, self-homed; home must be a live context; a home blocks retract |
| F-06 | ADR 0019; `K` Key marks; `KI` `key-mark` | `key` link from type to link type; not inherited; frozen while instances live; key link shares home and valid interval |
| F-07 | ADR 0023; `CTX` Live; `K` Versions and liveness; `S` Read views | Live = open transaction interval; `Tx(t)` shows all valid times; `Now` is bitemporal at the last commit |
| F-08 | ADR 0026; `S` Read views (future view), Isolation; `D` D8 | Views after the last commit refused; one writer; no read-your-writes |
| F-09 | ADR 0022; `K` Membership, Membership types are frozen while in use; `KI` `member-type` | Subtypes count; the family is frozen while links exist |
| F-10 | ADR 0024; `KI` `cascade`, `type-in-use`; `K` Type in use | `domain` and `range` links block instead of cascading |
| F-11 | `KI` (single rule list, `violations`); `S` Invariant violations; `T` 5.1 | Full violation set, compared as a set; `cascade` is not a violation id; `no-update` is now reachable |
| F-12 | `K` Delta semantics, Reference integrity; `KI` `delta-set`, `unknown-id`, `dangling-ref`; `D` D9 | Delta is a set; unknown retract is a violation; empty delta is a no-op; vectors replay from the prelude |
| F-13 | ADR 0023; `S` Transaction time; `K` Fresh identity; `D` D2, D3, D7 | `NewElement` without tx; caller `IdGen`; store `Clock`; tx = max(clock, previous + 1) |
| F-14 | `K` Closed Meta, Subtype acyclicity; `KI` `prelude`, `sub-cycle` | No client link on a prelude subject; reserved ids enforced; acyclicity in the kernel |
| F-15 | `K` Prelude table; `CTX` Role, Attribute, Membership; `PD` §5.2 | 32 prelude elements with ids and types; primitives added; Role and Attribute classify link types |
| F-16 | ADR 0024; `K` Key stability; `KI` `key-stable` | Retracting a key link's object is rejected unless the subject goes too |
| F-17 | `S` Logical indexes; `D` Non-Goals | Bound 2 × matching versions + 64; churn scenario; time index deferred to M3 |
| F-18 | ADR 0027; `CFG`; `PD` header and stale lines | Lean > specs > invariants > ADRs > predesign |
| F-19 | `S` Commit order is fixed by the kernel; `D` D6; `PD` §6.2, §8.4 | One commit driver in `metastrudel-core`; `CheckedDelta` type; `metastrudel-tx` composes checkers from M1 |
| F-20 | ADRs 0019, 0020, 0023, 0025; `T` 1.4 | Time, ids and encodings are ADRs; `tg.md/decisions.md` holds only local choices |
| F-21 | `S` Atomic commit; `D` D8, D11; `T` 11.2 | Labelled integration; `RwLock`; `loom` model check |
| F-22 | `K` Well-formed graphs, Commits preserve the past; `P` theorem table; `T` 5.5 | `prelude_wf`, `commit_preserves_wf`, `commit_monotone_time`, `commit_perm` |
| F-23 | ADR 0025; `K` Identity encoding is versioned apart from storage; `D` D5 | Frozen `metastrudel/v1` identity encoding; golden ids |
| F-24 | `P` rewritten to match `D` | — |
| F-25 | `K` Element shapes; `D` D7; `PD` §5.4 | Rust `link: Option<(Id, Term)>`; malformed shape only at the decoder |
| F-26 | `K` Primitive values; `D` D5 | Rank order fixed; Dec zero is (0, 0); UTF-8 checked; Iri non-empty; 1 MiB limit |
| F-27 | `S` Store conformance suite, Lean reference and test vectors, Generated differential testing, In-memory store | Reworded to observable behaviour |
| F-28 | `CTX` Flagged ambiguities; ADR 0017, ADR 0027; `KI` Immutability | Layer, reference, live, EDB/IDB settled |
| F-29 | `K` Fresh identity; `S` Pattern scans, Commit result; `D` D7 | Monotonic generator in `metastrudel-id`; scan results are sets; commit returns its transaction time |

**Still open for the author.** ADRs 0017–0027 are `proposed` (`T` 0.1). The defaults most worth a second look: valid time plays no part in liveness (ADR 0023), key marks are not inherited by subtypes (ADR 0019), the cascade still runs on a valid-time correction (ADR 0018), and the 1 MiB value limit (ADR 0025). Review question 5 (who may assert content-addressed elements) and question 4's second half (the home of atoms inside a clause) are M2 topics and remain unanswered.
