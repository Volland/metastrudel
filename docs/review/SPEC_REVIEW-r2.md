# Metastrudel specification review, round 2

**Resolution (2026-12-01, later the same day).** Every finding below has been applied to the specs, taking the recommended option where the review offered a choice. The quotes in this document are from the text as reviewed, so they no longer match the files. The fixes are in ADRs 0028–0034 (status `proposed`), edits to the draft ADRs 0017–0027, amendment notes on the accepted ADRs, `tg.md/kernel-invariants.md` (new rules `id-kind`, `meta-shape` and `context-type`, plus the violation granularity table), the `add-kernel` specs, design and tasks, `CONTEXT.md`, `tg.md/concept-model.md`, `docs/predesign.md` and `openspec/config.yaml`. Section 10 maps each finding to its fix.

Reviewed 2026-12-01 against the working tree on top of commit `a4767ee`: the ADRs in `tg.md/adr/` (0017–0027 are new and `proposed`) and the rewritten `openspec/changes/add-kernel/`. Round 1, whose findings produced ADRs 0017–0027, is kept in `docs/review/SPEC_REVIEW-r1.md`. This round reviews the specs as they stand. It does not re-check round 1's resolution map. Two round-1 questions remain open and are carried over (N-02, N-06).

**Scope.** `CONTEXT.md`, `docs/predesign.md`, `tg.md/` (concept model, kernel invariants, constraints, all 27 ADRs), `openspec/config.yaml` and the `add-kernel` change (proposal, design, tasks, `kernel` and `store` spec deltas). The review prompt's scope placeholders were left unfilled, so the whole specification surface was taken. There is no code, so every claim is checked against text alone. The tooling ontology (`Types/`, `tg.md/code-ontology.md`), `Templates/` and `site/` are out of scope.

**Citations.** `K` = `openspec/changes/add-kernel/specs/kernel/spec.md`, `S` = `…/specs/store/spec.md`, `D` = `…/design.md`, `P` = `…/proposal.md`, `T` = `…/tasks.md`, `KI` = `tg.md/kernel-invariants.md`, `CM` = `tg.md/concept-model.md`, `PD` = `docs/predesign.md`, `CTX` = `CONTEXT.md`, `CFG` = `openspec/config.yaml`, `ADR nnnn` = `tg.md/adr/nnnn-*.md`. `K Home` means the requirement "Home" in `K`. `KI ^rule` means `<rule id="rule">` in `KI`.

**Labels.** FACT = what the text says, quoted or cited. INFERENCE = what follows from it. OPINION = taste. In the findings table, *Evidence* is FACT, and *Problem* is INFERENCE unless it is marked OPINION.

---

## 1. Executive summary

**Maturity.** High for a pre-code project. The M0 kernel spec is now precise enough to formalise: every rule has an id, a scenario and a named theorem, and the commit path cannot skip the checks. What remains are edge cases that the Lean proof of `commit_preserves_wf` will hit, plus two promises the rules do not keep: deduplication by content and a global view.

**Top 5 risks.** (1) Content addressing does not deduplicate under the default valid interval, and the first writer fixes a value's lifetime for everyone (N-01). (2) Root is called the global view, but the membership rules make it nearly empty (N-02). (3) Retracting a link type that has `domain`/`range` rules is undefined, and `cascade_closed` is false as stated (N-03). (4) Any client can claim another element's content id in advance at no cost, because fresh ids and content ids share one space and the client chooses fresh ids (N-04). (5) Retracting a `sub_of` link can turn a live home into a non-Context, and `commit_preserves_wf` is then unprovable (N-05).

**Top 5 strengths.** One rule list whose ids are the Violation ids. Prop + Bool + `check_iff` per rule, with Rust mirroring the Bool. The kernel owns commit order through a private `CheckedDelta`. No axioms, an injectable hash and testable collision detection. An index performance contract with concrete, testable numbers.

---

## 2. Inventory and traceability map

### 2.1 Documents

| Path | Title | Status | Purpose |
|---|---|---|---|
| `CONTEXT.md` | Metastrudel glossary | living | Canonical terms, avoided synonyms, resolved ambiguities |
| `docs/predesign.md` | Design Handover | history where a spec exists, plan for M1–M7 (header) | Architecture, typing, DSL, module contracts, milestones |
| `tg.md/concept-model.md` | Concept model | typed `Concept` | Summary of the model with `decided_by` edges |
| `tg.md/kernel-invariants.md` | Kernel invariants | typed `Requirement` | The 22 kernel rules (17 violation ids, plus `delta-set`, `violations`, `cascade`, `layer-fn`, `prelude-table`) |
| `tg.md/constraints.md` | Constraints | typed `Constraint` | lean-elpi 0.4.2 toolchain, literal set, trust boundary |
| `tg.md/adr/adr.md` | ADR index | index | One line per ADR |
| ADR 0001 | Record architecture decisions | accepted | MADR records in `tg.md/adr/` |
| ADR 0002 | Two-shape kernel | accepted | Atom and Link; the rest are prelude types |
| ADR 0003 | Home implies membership | accepted, amended by 0021, 0022 | Members = homed ∪ Membership objects |
| ADR 0004 | Signatures are contexts | accepted, amended by 0013 | Schema as data; rules as links |
| ADR 0005 | Parameterised signatures | accepted | Parameters and bindings; value dependency only by refinement |
| ADR 0006 | Three named layers | accepted, amended by 0017 | Data / Schema / Meta; Meta closed |
| ADR 0007 | One declared type | accepted | One global type; others derived per context |
| ADR 0008 | Immutable elements | accepted, amended by 0018 | Assert and retract only |
| ADR 0009 | Closed primitives | accepted | Eight primitives, no composite values |
| ADR 0010 | Negation is scoped absence | accepted | NAF over the scoped snapshot |
| ADR 0011 | Match and Call | accepted, amended by 0019 | Two stored query atom forms |
| ADR 0012 | Content-addressed ids | accepted, amended by 0018, 0019, 0020 | `hash(home, type, key links)` |
| ADR 0013 | Rules scoped by home | accepted, amends 0004 | `domain`/`range`/`card` bind their home signature |
| ADR 0014 | Rely on lean-elpi | accepted, amended by 0015 | lean-elpi in-process via `Elpi.Host` |
| ADR 0015 | Two reasoning engines | accepted | Datalog + lean-elpi, routed per SCC |
| ADR 0016 | One language, one stored form | accepted | Engines below one DSL and the `q:` form |
| ADR 0017 | Layer assignment | **proposed** | Five ordered cases; `Layer` enum |
| ADR 0018 | Versions and re-assertion | **proposed** | Versions per id; at most one live |
| ADR 0019 | Key marks, recursive content ids | **proposed** | `key` type→link type; key entries recurse |
| ADR 0020 | Identifier space | **proposed** | u128; reserved `[1, 2^16)`; collisions detected; no axiom |
| ADR 0021 | Root context, home integrity | **proposed** | Root is its own home; home checks; home-in-use |
| ADR 0022 | Membership by subtype | **proposed** | Subtypes of Membership count; frozen while in use |
| ADR 0023 | Bitemporal time model | **proposed** | tx = max(clock, prev+1); live = tx open |
| ADR 0024 | Retraction policy | **proposed** | Links cascade; structure blocks |
| ADR 0025 | Identity and storage encodings | **proposed** | Frozen `metastrudel/v1`; versioned storage `0x01` |
| ADR 0026 | Store isolation | **proposed** | One writer; views bounded by the last commit |
| ADR 0027 | Proof-first, source precedence | **proposed** | Lean > specs > KI > ADRs > predesign |
| `openspec/config.yaml` | OpenSpec config | active | Sources of truth, policies, artifact rules |
| `P` | add-kernel proposal | change in progress | M0 scope, theorem list, ADR departures |
| `D` | add-kernel design | change in progress | D1–D11: Lean model, time, ids, BLAKE3, encodings, commit driver, crates, concurrency, bridge |
| `T` | add-kernel tasks | 0 of 40 done | Ordered Lean → Rust → differential tasks |
| `K` | kernel spec delta | change in progress | 30 requirements |
| `S` | store spec delta | change in progress | 17 requirements |
| `openspec/specs/` | — | empty | No archived capability yet |

### 2.2 ADR → spec map

| ADR | Realised by |
|---|---|
| 0002 | K Element shapes |
| 0003, 0021, 0022 | K Home, Home in use, Membership, Membership types are frozen while in use, Prelude (Root) |
| 0006, 0017 | K Layers, Layer rule, Prelude, Closed Meta |
| 0007 | The single `type` column in K Element shapes; there is no requirement of its own (none is needed in M0) |
| 0008, 0018 | K Versions and liveness, Id uniqueness, Re-assertion creates a version, Immutability |
| 0009, 0025 | K Primitive values, Canonical byte encoding, Identity encoding is versioned apart from storage |
| 0012, 0019, 0020 | K Fresh identity, Key marks, Content-addressed identity, Content id collisions are detected, Key stability |
| 0023 | K Versions and liveness; S Transaction time, Asserted elements carry no transaction interval, Read views, Views are bounded |
| 0024 | K Cascading retract, Type in use, Key stability |
| 0026 | S Atomic commit, Isolation, Commit order is fixed by the kernel |
| 0027 | CFG policy; the *Verification* line of every requirement |
| 0004, 0005, 0010, 0011, 0013, 0014, 0015, 0016 | No spec yet (M1–M2). Expected: P scopes them out |
| 0001 | Process |

**Supersession.** No ADR is superseded; all changes are `amends` edges. **Orphan specs** (no ADR, decided in D or PD only): S Logical indexes (the `2n + 64` bound), S Pattern scans, S Point lookup, and S Store conformance suite. These are implementation contracts, so the missing ADR is acceptable. T 1.4 records D1, D6–D10 as `tg.md/decisions.md` sections.

### 2.3 Not reviewed or missing

- `tg.md/decisions.md` does not exist yet (T 1.4).
- `tg trace --gaps` reports 47 requirements with 0 implemented, 0 verified and 0 documented. That is expected before code exists; "documented" waits on T 13.1 (`openspec:` frontmatter).
- `tg check` and `tg ontology check` both pass.

---

## 3. What works well

These are worth protecting from later edits.

1. **One rule list, mechanically tied to the code.** FACT: KI "a rule id here is the rule id a Violation carries". T 5.1 checks by script that the Lean `Violation` ids equal the KI `<rule id>` set minus the five non-violation rules. A rule cannot be added to the code without being added to the docs.
2. **Every requirement names its verification level and theorem.** FACT: each K/S requirement has a *Verification* line, and CFG requires "`check_iff : check … = true ↔ …`" with Rust mirroring "the Bool function, not the Prop". This removes the usual gap between proof and implementation.
3. **The kernel owns commit order, enforced by types.** FACT: D D6 "`CheckedDelta` has a private constructor", and T 10.1 adds a `trybuild` test. D D6 rejects the alternative because "one forgotten call removes every invariant". The invariant holds by construction, not by convention.
4. **Deltas are sets, and failures report every violation.** FACT: KI ^delta-set, D D1 `commit_perm`, and D D1 rejecting "return only the first violation" because "first depends on iteration order". This choice is what makes the differential oracle exact.
5. **No axioms, and the collision path can be tested.** FACT: ADR 0020 drops the injectivity axiom, D D4 makes the hash a parameter, and K "a Rust test with an 8-bit hash injected". T 1.3 makes the `sorry` and `axiom` counts fail CI.
6. **Identity and storage encodings are separate and domain-tagged.** FACT: ADR 0025, and D D3 `"metastrudel/v1/el"` vs `"metastrudel/v1/kl"`. Atom ids and key-link ids cannot collide by construction.
7. **The time model is honest about its trade-offs.** FACT: ADR 0023 rejects valid-time liveness because "the same graph could be well-formed today and ill-formed tomorrow", and names the cost ("A person valid only last year still counts as a member"). tx = max(clock, prev+1) handles clock regression (S Transaction time scenario "Clock steps back").
8. **Performance is a testable contract.** FACT: S Logical indexes "at most twice the number of versions … plus 64", with worked numbers in the scenarios (84; 2,066).
9. **ADRs record losing options and bad consequences.** FACT, for example: ADR 0017 "Users cannot attach their own attribute links to schema elements"; ADR 0022 "A link type with data cannot be turned into a membership type".
10. **Departures from ADRs are listed.** FACT: P "Departures from accepted ADRs", a table from each accepted ADR to its amending ADR.
11. **Tasks carry their own verification commands.** FACT: every T item ends in "Verify …", and T 9.2 runs mutation testing on the kernel.

---

## 4. Findings

Severity is impact on correctness and risk. **High** means the Lean model must make an unrecorded choice, or a stated promise of the system is false.

| ID | Sev | Lens | Location | Problem | Evidence | Recommended fix | Effort |
|---|---|---|---|---|---|---|---|
| N-01 | High | P, R | K Id uniqueness; S Asserted elements carry no transaction interval; ADR 0012; CTX Content-addressed type | Content addressing does not deduplicate under the default valid interval. Asserting €5 (or a stored query) a second time without an explicit valid interval gets a new default start, so it is `duplicate-id`, not a no-op. The first asserter also fixes the value's lifetime for every later user: a link from a 2020 order to €5 fails `containment`, because €5's valid interval starts at its first commit and there is only one live version. | "defaults to the open interval that starts at the commit's transaction time" (S); "identical home, declared type, subject, object and valid interval SHALL be a no-op" and scenario "Same content with another valid interval is rejected" (K); "Identical queries and equal Money values are one element per context" (ADR 0012); "two `€5` Money atoms in one context are one atom" (CTX) | Make content-addressed Atoms and their key links timeless: their valid interval is always `[min Timestamp, ∞)`, and supplying any other is `malformed`. K Id uniqueness: "…identical home, declared type, subject, object and valid interval…" → "…identical home, declared type and key content. A content-addressed Element is valid at all times." Record the decision as ADR A-2 (§5). | M |
| N-02 | High | P, A | ADR 0021 Decision Outcome; CTX Root; ADR 0010; K Membership | Root is not the global view. M's members are the elements homed in M plus the objects of Membership links from M, and no client link may have Root as its subject. So Root's members are only the elements homed directly in Root: a negation or scan scoped to Root does not see team42's data. Round-1 question 6 was answered with a definition that contradicts the membership rule. | "Root is what ADR 0010 calls the global view" (ADR 0021); "It is open, and it is the global view" (CTX Root); "the live Elements whose home is M, together with the Element objects of live Membership Links whose subject is M" (K Membership); "no client Link has a prelude element as its subject" (KI ^prelude) | Define the global view as a scope that is not a Context (`Scope::All`: everything visible in the view), and keep Root as the top home only. CTX Root: "It is open, and it is the global view" → "It is open. The global view is the scope All, which is not a Context." Same edit in ADR 0021. | S |
| N-03 | High | P | KI ^cascade, ^type-in-use; K Cascading retract, Type in use; T 5.3; P theorem `cascade_closed` | Retracting a link type that is the *subject* of a `domain`/`range` link has no defined outcome. The cascade skips those links, and `type-in-use` covers only the *object* side, so the rule link stays live on a retracted subject. The commit then fails by accident under `containment`, and `cascade_closed` ("no live link touches a retracted element") is false as stated. | "`domain` and `range` links are the exception: they block instead" (KI ^cascade); "or the object of a live `domain` or `range` link" (KI ^type-in-use); "skipping `domain` and `range` links" (T 5.3) | Narrow the exception to the object side. KI ^cascade: "`domain` and `range` links are the exception" → "a `domain` or `range` link whose *object* is the retracted element is the exception". Rules on a retracted link type then cascade. Add the scenario "Retracting an unused link type retracts its rules", and restate `cascade_closed` with the exception. | S |
| N-04 | High | R | ADR 0020 option and risk; K Fresh identity; D D3 | Any client can claim a content id before its content is asserted, at no cost. Content ids are a public, deterministic function of home, type and key content, and the caller picks fresh ids, with no tag separating the two kinds. Asserting any fresh-id element whose id equals H(shop, Money, €5) makes every later €5 in `shop` fail (`duplicate-id`, `no-update` or `id-collision`) forever, because ids are never freed. ADR 0020's risk statement assumes a collision attack ("with large effort"), not this. | "Fresh ids come from a caller-supplied generator"; "Fresh ids, content ids and prelude ids share one space with no tag bit"; "A party that can assert chosen content can, with large effort, make another party's assert fail" (ADR 0020) | Tag the id kind. Content and key-link ids set the top bit (127 bits of BLAKE3); fresh ids must have it clear; `key-hash` (or a new `id-kind` rule) rejects a fresh-id Element with the bit set. Cost: one bit of collision resistance. Or record in ADR 0020 that all clients are trusted, and make that the threat model. | S |
| N-05 | High | P | KI ^home; K Home; ADR 0021, ADR 0022 | The Context family can change under live elements. Home requires a declared type that is Context or a subtype, and nothing freezes `sub_of` links into Context the way `member-type` freezes Membership. Example: `Team sub_of Org`, `Org sub_of Context`, team42 : Team is the home of alice. Retracting the unused type `Org` passes `type-in-use` and cascades both `sub_of` links, so team42 is no longer a Context. Either `home` is re-checked on untouched elements (unspecified, with unknown violation ids), or `commit_preserves_wf` is false. | "declared type is Context or a subtype of it" (KI ^home); ^member-type covers "descends from Membership" only; ^type-in-use blocks only a declared type in use or a `domain`/`range` object | Generalise ^member-type into a frozen-family rule: "A `sub_of` change that alters whether a type descends from Membership **or Context** is rejected while that type or one of its subtypes has a live instance." Add the scenario "Detaching a used context type from Context". | S |
| N-06 | High | P, A | ADR 0019 Decision Outcome; PD §7.3; CTX Schema; KI ^prelude-table | The stored-query identity that ADR 0019 freezes at M0 cannot be computed as described. (a) The home of a clause's atoms is unstated. If it is the clause, the ids form a cycle: clause id → `q:body` key entry → atom id → atom home → clause id. If it is the program's home, every query atom becomes a member of the user's context by home, so it shows up in that context's scans and must pass its signature. (b) The `q:` vocabulary and the predicate `of` are Schema elements with no fixed ids, so the same query gets different content ids in different stores, and golden query ids cannot exist. Round-1 question 4 is unanswered. | "fixed in the identity encoding `metastrudel/v1` at M0, before any stored query exists" (ADR 0019); "Context of type `q:Clause`, a member of the program. Its atoms are linked by `q:head` / `q:body`" and "`q:Call` of the prelude predicate `of`" (PD §7.3); the 32-element prelude table has no `q:` element (KI); "including the query vocabulary (`q:`)" (CTX Schema) | Before `metastrudel/v1` is frozen: give `q:` and `of` reserved ids in a shipped vocabulary prelude (Schema layer, home Root), and home clause atoms in their `q:Program` context, which is itself homed apart from user data. Otherwise drop "frozen at M0" from ADR 0019 and freeze the query encoding at M2. ADR A-5 (§5). | M |
| N-07 | Medium | P | KI ^key-mark, ^malformed; CTX Membership | The prelude link types that kernel rules interpret have no kernel-checked endpoints. Nothing rejects a `key` link to a Value or to an atom type, a `sub_of` link to a Value or a Data atom, a Membership link from a non-Context, or `conforms_to` to a non-Signature. Yet `key-hash`, `sub-cycle`, `home`, `member-type` and subtype scans all read these links. | "whose subject is a Context" (CTX Membership) is not a rule; KI ^malformed checks only "a Membership link has a Value as its object"; "A key mark is a `key` link from a type T to a link type L" (KI ^key-mark) is a definition with no check | Add a rule `meta-shape` holding the prelude's endpoint table: `sub_of` type → type of the same kind; `key` type → link type; Membership Context → Element; `conforms_to` Context → Signature; `domain`/`range` link type → type or Parameter; `card` link type → Value. One Prop and check, and one scenario per row. | M |
| N-08 | Medium | P | KI ^key-hash; K Key marks; ADR 0019 "T may be an atom type or a link type" | The id of a Link whose type is key-marked, but which is not itself a key link, is undefined. Example: `rating` is key-marked with `scale`, and a `rating` link sits on alice, whose type Person does not mark `rating`. KI gives formulas for an Atom of a marked type and for a key link only. The CTX formula `hash(home, type, key links)` omits subject and object, so two such links on different subjects would collide. | KI ^key-hash's two formulas; "A type T SHALL be content-addressed exactly when a live `key` Link has T as its subject" (K Key marks) | Define the id for every Link of a marked type as `hash("kl", subject, key entry)`. Or reject a key mark on a link type unless that link type is itself key-marked on some type. | S |
| N-09 | Medium | P | K Key marks; K Re-assertion creates a version; KI ^id-collision | Whether a type is content-addressed can change once all its instances are retracted. Re-asserting a retracted €5 after a mark change then fails `key-hash`, or the same content gets a second id. "Different key content" in `id-collision` has no single meaning across versions. | "rejected … while T has a live instance" (K Key marks); "MAY be asserted again" (K Re-assertion); "a version with different key content" (KI ^id-collision) | Freeze marks while T has any version, live or retracted, since identity is permanent. KI ^key-mark: "while T has a live instance" → "while T has an instance, live or retracted". | S |
| N-10 | Medium | P, T | KI ^key-hash; K Content-addressed identity; ADR 0013 | Identity does not require key links to be complete or single. A Money with no `currency`, or with two, is accepted, and every Money with only `amount 5` collapses to one element. Signature cardinality cannot prevent this, because `card` binds only conforming contexts. | K Content-addressed identity states no presence or count; "binds only contexts conforming to the signature" (ADR 0013) | Add to KI ^key-hash: "An instance of a content-addressed type has exactly one key link of each link type marked on its type." Add a rejecting scenario. | S |
| N-11 | Medium | A, T | KI intro, ^violations and cascade example; S Invariant violations, Checker veto; T 5.1 | `Violation` is closed over the 17 kernel rule ids, yet commit must also report checker rejections. The KI example expects "a `card` Violation", which is not a kernel id, and S Checker veto does not say what the caller receives. | "a rule id here is the rule id a Violation carries" (KI); "a rule id from the kernel invariants" (S); "rejected with a `card` Violation naming Team-42" (KI ^cascade example); T 5.1's closed list | `Violation { source: Kernel \| Checker(name), rule, elements, context }`. S Checker veto: add "…and the commit returns the checker's violations". | S |
| N-12 | Medium | T | KI ^violations; S Invariant violations; K scenarios | The exact violation set is the differential oracle, but only future Lean code will fix its granularity. The prose leaves open: one `type-in-use` violation per instance, or one naming them all; which rules carry a context id; and whether an element that fails `dangling-ref` also gets `layer` or `home`. Some scenarios say "exactly" and others do not. | "exactly one violation naming rule `type-in-use`, Person and alice" (S); "a `dangling-ref` violation naming both" (K, without "exactly") | Add a per-rule granularity table to KI ^violations: one violation per (rule, primary element), the related ids sorted, and which rules carry a context. Add: "An element that fails `malformed` or `dangling-ref` is not evaluated by other rules." | M |
| N-13 | Medium | P | KI ^layer-fn case 2; K Layers; P `layer` | `layer` recurses on the subject, and K itself admits deltas whose Links are each other's subjects. A total Lean `layer` needs fuel or a measure there, and whether it returns `none` (adding a `layer` violation) changes the violation set. | "A Link has the layer of its subject" (KI); scenario "Links that are each other's subject" (K); "`layer` is a total function to `Option Layer`" (K) | Define `layer` with an explicit subject-depth bound, and exempt elements that fail `dangling-ref` (ties to N-12). | S |
| N-14 | Medium | T, P | KI ^type-in-use vs ^home-in-use; K Type in use | The two retract blocks use different wording for the same lifting condition. Example: retracting alice and the link type `name` together. Alice's `name` link is retracted by the cascade, not "explicitly", so by one reading `name` is still in use. | "unless the same transaction retracts that element or that link explicitly" (^type-in-use); "that the same transaction does not retract" (^home-in-use) | Use one phrase in both: "…unless the delta, including its cascade, retracts it." Add the alice + `name` scenario. | S |
| N-15 | Medium | A | KI intro; K Purpose; K Id uniqueness, Re-assertion, Closed Meta; ADR 0020 | KI is no longer the single list of rules. K adds normative conditions that KI lacks, and precedence ranks K above KI, so KI drifts without anyone noticing. Three divergences: the no-op condition ("identical fields" vs an explicit field list including the valid interval); same-delta re-assertion (KI "whose versions are all retracted" vs K "or whose live version the same delta retracts"); and the reserved range (ADR 0020 `[1, 2^16)` vs K "below 65,536", which includes 0). | "The kernel rules are listed once, in `tg.md/kernel-invariants.md`" (K Purpose); ADR 0027 precedence "(2) OpenSpec specs, (3) `tg.md/kernel-invariants.md`" | Copy K's three precise wordings into KI. Add to the T 14.1 checklist: "no K requirement that cites `^rule` adds a condition the rule lacks". | S |
| N-16 | Medium | A, R | ADR 0026 option `read-your-writes`; S Isolation; PD §6.1 `check_delta(view, delta)`; KI ^dangling-ref | Every kernel rule, and every M1 checker, judges "last commit plus delta". That is the overlay ADR 0026 rejected as too costly. The Checker trait receives only the last-commit view, so each checker must rebuild post-delta state (card counts, membership) for itself. | "Every index would need an overlay" (ADR 0026, rejected option); "a live version in the state after the delta" (KI ^dangling-ref) | Specify a read-only `PostDeltaView` (last commit + normalised delta + cascade), built once by the kernel and passed to the kernel checks and the Checker. Correct ADR 0026's rationale: the overlay exists, but only per commit and read-only. | M |
| N-17 | Medium | R | ADR 0018; ADR 0021; K Key stability; D Risks | A valid-time correction on a context, or on an atom that key links point at, has no bound. Correcting team42 means retracting and re-asserting everything homed there (`home-in-use`). Correcting EUR means doing the same for every Money keyed on it, transitively. ADR 0018 names only the cost on links. | "a valid-time correction of a well-connected atom rewrites all its links" (ADR 0018); "Retracting the object of a key link is rejected" (K) | Accept this for M0, but state the full closure in ADR 0018's consequence. Plan an `amend-valid` operation with its own containment theorem (§8 Later). | S |
| N-18 | Medium | R | S Read views; ADR 0023 | "Now" is not now. If there have been no commits since Monday, an element valid from Tuesday is still invisible in the "now" view on Friday. *Ambiguous* intent: either "current as of the last write" or "wall-clock now". | "A view as of now SHALL be the bitemporal view whose transaction time and valid time are both the last commit's transaction time" (S) | Either `Now = Bitemporal { tx: last commit, valid: clock() }`, with the scripted clock in differential tests, or rename it `AsOf::LastCommit`. | S |
| N-19 | Medium | P | KI ^malformed; D D5; ADR 0025 | Time and Duration *values* are frozen into `metastrudel/v1` with no unit or epoch. Units are defined only for transaction and valid time. | "Int, Time, Duration: `i64`" (D D5); ADR 0023 defines µs for intervals only; "It never changes" (ADR 0025) | KI ^malformed and D D5: "Time is microseconds since 1970-01-01T00:00:00Z (UTC); Duration is microseconds." | S |
| N-20 | Medium | P, A | CTX Subtype of / Refines; PD §5.2 prelude table, §6.2 | `refines` has two incompatible objects, and its link type is already in the M0 prelude, so M0 clients can assert either form. | "Links between **Types**" (CTX); "type → type, and type → refinement predicate" (PD §5.2); "a `refines` whose predicate is `External(rule_id, mode)`" (PD §6.2) | Fix the shape now: `T refines B` type → type, with the predicate on a separate prelude link. Or reject client `refines` links until M1. | S |
| N-21 | Low | A | ADRs 0017–0027 front matter; CFG context | Eleven `proposed` ADRs, including 0027, which sets precedence, drive `must` rules, while CFG calls the ADRs "accepted decisions". Tracked by T 0.1. | "status: proposed"; "tg.md/adr/0002..: accepted decisions" (CFG) | Keep T 0.1 as a hard gate before T 2.x. Add to T 14.1 a `tg cypher` query that no `must` rule is `decided_by` a proposed ADR. | S |
| N-22 | Low | R | S Isolation; D D8 | A write transaction that is dropped or leaked has no release rule, so one stuck client blocks all writes. | "opening a second SHALL fail with a write-busy error" (S); nothing on abandonment | Add: "Dropping a write transaction without commit releases it and writes nothing." Add a scenario. | S |
| N-23 | Low | R | P Out of scope ("Deferred to M5: durability"); S Atomic commit | The store trait and conformance suite are being fixed now with no statement of what a successful commit promises across a crash. The deferral is honest (FACT: D Non-Goals), but M5 will need a trait change. | as cited | Add one sentence now: "A store states whether commits are durable. The in-memory store is not." This gives the trait the hook. | S |
| N-24 | Low | A | S Lean reference and test vectors; D D9; ADR 0025 | *Ambiguous*: is storage encoding `0x01` an API-level canonical form or a physical layout? Vectors carry storage bytes that "every store SHALL reproduce … exactly", while "Storage layout can evolve per store". | quotes from S and ADR 0025 | ADR 0025: "The canonical storage encoding is part of the store API; physical layout is each store's choice." | S |
| N-25 | Low | P | KI ^containment; K Lifetime containment | "Those of its subject" does not say which version when the subject has several. | "`link.valid ⊆ subject.valid ∩ object.valid`" (KI) | "…of the subject's version that is live at the link's transaction start". | S |
| N-26 | Low | P | K Membership; ADR 0022; T 4.4 | Membership is defined with "live" in K, but "at the view's time" in ADR 0022 and T 4.4. The two differ in historical views. | quotes | K Membership: "live" → "visible in the view (live, for kernel checks)". | S |
| N-27 | Low | T | K Delta semantics; S Commit result | A delta whose operations are all no-ops (identical re-asserts) is not empty. It is unstated whether it takes a transaction time. | "An empty delta SHALL commit nothing and take no transaction time" (K) | "A delta that changes no version takes no transaction time and returns the last commit's time." | S |
| N-28 | Low | T | K Fresh identity | The kernel cannot test "SHALL carry an id supplied by the caller's id generator": it sees an id, not where it came from. | quote | Split the requirement. Kernel: "a non-content-addressed Element carries an id outside the reserved range (and, after N-04, with the content bit clear)". The generator's monotonicity stays a separate requirement. | S |
| N-29 | Low | A | see the glossary table below | The same term has different meanings in different documents. | table below | Fix each in the document that owns the term. | S |
| N-30 | Low | A | ADR 0027 | OPINION: lean-first precedence makes the Lean source its own oracle. A Lean bug that contradicts a spec scenario is, by rule, a defect in the spec. This is acceptable only with a process guard. | "A conflict between two levels is a defect in the lower one" (ADR 0027) | Add to ADR 0027: "A Lean change that contradicts a spec scenario lands together with the spec edit, reviewed as a decision." | S |

### Glossary of conflicts (N-29)

| Term | Meaning A | Meaning B | Owner to fix |
|---|---|---|---|
| Root / Home | CTX Root carries two `_Avoid_` lines, the second ("source, graph, provenance context, asserted-in") | which belongs to **Home**, which has none | CTX |
| Signature | "A Context whose members are the Types" (CTX) | Rule links are homed in the signature (ADR 0013), so by home ⇒ member they are members too. PD §5.3 also lists link types and a Parameter as members | CTX: "whose members are the types, link types, parameters and rules another context may use" |
| Edge | "an atom that is the subject of role links. A node is an atom that is not an edge" (CTX) | An atom whose declared type is (a subtype of) `Edge` (KI ^prelude-table, ^layer-fn case 4) | CTX: define by declared type only |
| Parameter | "A type slot" (CTX) | "both a type slot and the link type of its own bindings" (PD §5.3); `Parameter sub_of LinkType` (KI) | CTX and ADR 0005: state the dual role |
| Rule | "A `domain`, `range` or `card` link on a **Link type**" (CTX) | "member cardinality is a link on the membership link" (PD §5.3) | Decide at M1; CTX |
| Layer function | "any other atom is Data" (CM Layers) | "An element that no case covers has no layer" (KI ^layer-fn) | CM |
| Layer vs level | "schema stored as level-1 data" (CM Signature); "(level 1)", "level-2 meta-signature" (ADR 0004) | "The word is Layer everywhere" (CTX); Meta "nothing types it" (CM Layers) | CM; amendment note on ADR 0004 |
| Language name | "The query and rule language is Elpi (λProlog)" (CFG context) | Metastrudel DSL, with "Elpi" on its `_Avoid_` list (CTX) | CFG |
| Predesign status | "§5.1 Lean specification (normative)" (PD heading) | "History wherever an OpenSpec spec covers the topic" (PD status line) | PD |
| Cascade example | "Team-42's membership link to her" and a "`card` Violation" (KI ^cascade example) | Membership needs no link when alice is homed in Team-42; `card` is not a KI rule id | KI |
| (structure) | CM Element has the same `decided_by` line twice | — | CM |

### Lenses with no findings

- **K Canonical byte encoding (T, P, R): no findings.** It uses a fixed-width layout with length prefixes, both round-trip directions are proved, and the decoder is fuzzed (FACT: D D5, T 2.3, T 7.2).
- **S Transaction time (T, R): no findings.** Clock regression is specified, tested with a scripted clock, and mirrored in `metastrudel-ref`.
- **S Atomic commit (T, R): no findings for M0.** There is a single write lock, failed commits never take it (D D8), and `loom` covers one commit against two readers.
- **K Primitive values (T, P): no findings.** The bounds, the cross-primitive order and normalisation are all explicit, with scenarios at the boundaries.

---

## 5. Proposed new or changed ADRs

| # | Title | Decision (one line) | Why |
|---|---|---|---|
| A-1 | The global view is a scope, not a Context (amends 0021, 0010) | `Scope::All` shows every visible element. Root is only the top of the home tree. | N-02: as written, Root's members are a handful of elements |
| A-2 | Content-addressed elements are timeless (amends 0012, 0018, 0023) | Content-addressed Atoms and their key links have valid interval `[min, ∞)`, and re-asserting identical content is always a no-op. | N-01: makes the dedup promise true and removes first-writer lifetimes |
| A-3 | Id kinds are tagged (amends 0020) | The top bit marks hash-derived ids, and fresh ids must have it clear. | N-04: closes content-id squatting for the cost of one bit |
| A-4 | Kernel shape of Meta links, and frozen classification families (amends 0022, 0021) | A `meta-shape` rule checks the endpoints of prelude link types, and `sub_of` changes that move a type in or out of the Membership **or Context** family are blocked while it has instances. | N-05, N-07: the kernel rules depend on these links being well-formed |
| A-5 | Stored-query homes and vocabulary ids (amends 0011, 0019) | `q:` and `of` get reserved ids, and clause atoms are homed in their `q:Program`. Or the query encoding is frozen at M2, not M0. | N-06: the identity rule frozen at M0 cannot yet be computed for queries |
| A-6 | Violation model and post-delta view (amends 0026) | Violations carry a source (kernel or checker). Kernel checks and the Checker receive one read-only post-delta view. | N-11, N-16 |
| A-7 | Key marks are permanent and complete (amends 0019) | Marks are frozen while any version of an instance exists, and an instance has exactly one key link per marked link type. | N-09, N-10 |

---

## 6. Test and verification strategy

| Property | Kind | Tool | Priority |
|---|---|---|---|
| `commit_preserves_wf`, after N-03 and N-05 are fixed (otherwise it is false) | safety invariant | Lean proof; tracked `sorry` allowed (T 5.5) | P0 |
| Small-scope exhaustiveness: for every graph reachable from the prelude with ≤ 6 client elements and every delta of ≤ 3 ops, a successful commit keeps every check true | bounded model check | `metastrudel-ref` enumerator (no Mathlib needed). Run it before the proofs, because it finds N-03/N-05-style holes in minutes | P0 |
| `cascade_closed`, restated with the object-side exception (N-03) | safety | Lean proof | P0 |
| `<rule>_check_iff` for all 17 rule ids | agreement | Lean proof, per T 3.4, 4.3, 5.2 | P0 |
| Identity encoding is injective (prefix-free) over (home, type, sorted key entries). Then any equal id is a true hash collision, never an encoding ambiguity | lemma | Lean proof, structural like `decode_encode_bytes` | P1 |
| Golden content ids per primitive, plus nested key entries and the Call argument-order case | regression | `golden-ids.json` (T 6.2, T 8.2) | P0 |
| Same-delta retract + re-assert keeps the id, and old views are unchanged | property | proptest vs `metastrudel-ref`, plus `commit_monotone_time` | P1 |
| Deduplication: assert the same content twice without a valid interval → no-op (after A-2) | scenario + property | vector + proptest | P1 |
| Content-id squatting is rejected (after A-3) | scenario | vector | P1 |
| Violation-set equality, including granularity (N-12) | differential | proptest bridge (T 12.1) | P0 |
| Generator quality: the share of accepted commits and the hit count per rule id, reported per run, with a CI floor (e.g. ≥ 30% accepted, every rule id hit) | coverage | proptest statistics | P1. Without it, random deltas mostly fail `dangling-ref` and the deep rules go untested |
| Kernel-check mutants are killed | test adequacy | `cargo-mutants` (T 9.2) | P1 |
| Commit vs readers atomicity | concurrency | `loom` (T 11.2) | P0 |
| Dropping a write transaction releases the writer (N-22) | liveness | integration test | P2 |
| Index bound `2n + 64` | performance contract | integration, stats counter (T 11.2) | P1 |
| Crash atomicity for durable stores | recovery | fault injection at M5 | Later |
| Datalog ↔ lean-elpi agreement on the Datalog fragment | differential | M2 | Later |

**Note on `prelude_wf` by `decide`.** Kernel reduction of `List`-based checks over `UInt128` and `Int64` can be slow. Budget for a small `Decidable` instance written for kernel reduction, rather than switching to `native_decide`, which CFG forbids.

---

## 7. Open questions for the authors

1. Is the global view meant to show every element? If so, is it a Context, or a scope beside Contexts? (N-02)
2. Should value-like content (Money, stored queries) have a lifetime at all, or is it timeless? (N-01)
3. What is the threat model? Can one client be hostile to another's writes? The answer decides N-04 and the weight of ADR 0020's risk statement.
4. What is the home of a clause's atoms, and who asserts the `q:` vocabulary, with which ids? (N-06; round-1 question 4)
5. Should the Context family be frozen like Membership, or should `home` be re-checked when `sub_of` changes? (N-05)
6. Must a content-addressed instance have exactly one key link of each marked type? (N-10)
7. What is the granularity of a violation: one per offending element, or one per rule and subject? (N-12)
8. Does "now" mean the last commit, or wall-clock time? (N-18)
9. What is the object of a `refines` link, and where does the predicate live? (N-20)
10. May clients subtype `Type`, `LinkType`, `Signature`, `Parameter`, `Role` or `Attribute`? If so, what are the instances of such a subtype? KI classifies by exact declared type for these and by subtype for Context. (related to N-07)

---

## 8. Roadmap

### Do now (before T 2.x; fold into T 0.1)

1. Decide A-1, A-2, A-3 and A-4, and edit KI, K and CTX accordingly (N-01, N-02, N-04, N-05, N-07).
2. Fix the cascade exception and restate `cascade_closed` (N-03).
3. Decide A-5, or move the query-encoding freeze to M2 (N-06).
4. Sync KI with K's precise wordings: the no-op condition, same-delta re-assertion, the reserved range (N-15). Unify the "explicitly" wording (N-14).
5. Write the violation granularity table (N-12), and the `layer` treatment of subject cycles (N-13).
6. Accept or change ADRs 0017–0027 (N-21, T 0.1).

### Next (inside `add-kernel`)

7. Key-mark permanence and completeness (N-09, N-10), and ids for content-addressed link types (N-08).
8. Time and Duration units in `metastrudel/v1` (N-19). This must land before golden ids are pinned.
9. The `Violation` source field and the Checker-veto result (N-11). The post-delta view contract (N-16).
10. The small-scope exhaustive WF check in `metastrudel-ref`, and generator coverage metrics (§6).
11. Write-transaction release (N-22), the durability hook sentence (N-23), the storage-encoding wording (N-24), the "now" semantics (N-18).
12. The glossary fixes in the N-29 table, plus N-25, N-26, N-27 and N-28.

### Later

13. The `refines` shape and the signature glossary (N-20, the Rule and Signature rows), at M1.
14. An `amend-valid` operation with its own containment proof (N-17), at M3.
15. A process guard for lean-first precedence (N-30).
16. Crash-atomicity testing for durable stores, at M5.

---

## 9. Self-check

- **Citations.** Every finding cites a file and a requirement, rule or heading, with a quote in *Evidence*. N-29 cites through its table.
- **Cross-document checks.** ADR ↔ spec: N-01 (ADR 0012 vs K/S), N-02 (ADR 0021 vs K), N-04 (ADR 0020 vs K), N-06 (ADR 0019 vs PD), N-15 (K vs KI), N-16 (ADR 0026 vs KI/PD), N-20 (CTX vs PD).
- **Is each High blocking?** N-03 and N-05 make a stated theorem false or unprovable. N-01 and N-02 make a stated product promise false. N-04 is a zero-cost denial of writes. N-06 blocks freezing the identity encoding, which ADR 0019 schedules for M0. None is stylistic.
- **Strengths.** Section 3 lists 11 strengths, with evidence for each.

---

## 10. Resolution map

Where the review offered options, the recommended one was taken unless noted. `K`, `S`, `KI` and the other abbreviations are as above. New requirements are named in *italics*.

| Finding | Fix | Where |
|---|---|---|
| N-01 | Content-addressed Atoms and their key links are timeless (`[min Timestamp, ∞)`); the no-op compares home, type, subject, object and key content; key links are contained by their subject only | ADR 0029; KI ^key-hash, ^duplicate-id, ^containment; K Id uniqueness, Content-addressed identity; S Asserted elements |
| N-02 | The global view is the scope All, not Root | ADR 0028; ADR 0021, 0010 notes; CTX Root, Scope; CM; K *Global view*; S Pattern scans |
| N-03 | The `domain`/`range` exception applies to the object side only; rules on a retracted link type cascade | KI ^cascade; K Cascading retract (new scenario); T 5.3; P `cascade_closed`; ADR 0024 |
| N-04 | Bit 127 tags hash-derived ids; new rule `id-kind` | ADR 0030; ADR 0020 note; KI ^id-kind; K *Id kinds*; D D3 |
| N-05 | New rule `context-type` freezes the Context family while it is in use | ADR 0031; KI ^context-type; K *Context types are frozen while in use*; D D10 |
| N-06 | Every element of a stored query has one home; the `q:` vocabulary gets reserved ids `[2^15, 2^16)`, listed at M2 | ADR 0032; ADR 0019, 0011, 0020 notes; KI ^prelude-table, ^prelude; CTX Stored query; PD §7.3 |
| N-07 | New rule `meta-shape` with the endpoint table; clients may not subtype the classifier types (open question 10) | ADR 0031; KI ^meta-shape; K *Meta link shapes* |
| N-08 | The second option was taken: a link of a key-marked type must be a key link of its subject. The recommended alternative would have needed a third identity rule once values became timeless | ADR 0034; KI ^key-hash; K *Key-link counts* |
| N-09 | Marks are frozen while the type has an instance in any version | ADR 0034; KI ^key-mark; K Key marks |
| N-10 | A mark fixes the count of key links: an optional `card`, otherwise exactly one (`q:arg` carries `0..*`, so the review's "exactly one" was relaxed) | ADR 0034; KI ^key-hash, ^meta-shape; K *Key-link counts*; CTX Key mark, Rule |
| N-11 | A Violation carries `source` (kernel or a named checker) | ADR 0033; KI ^violations; S Invariant violations, Checker veto; D D1, D6; PD §6.1 |
| N-12 | Granularity table; elements failing `malformed` or `dangling-ref` are not judged by other rules | KI ^violations; K, S scenarios |
| N-13 | `layer` takes a subject-depth bound; subject cycles give `dangling-ref` only | KI ^layer-fn; K Reference integrity scenario |
| N-14 | One wording, "unless the delta, including its cascade, retracts it" | KI ^type-in-use, ^home-in-use; K; ADR 0024; CTX Cascade |
| N-15 | KI now carries K's exact conditions; the reserved range is `[0, 2^16)`; KI states that a spec adds scenarios, never conditions | KI intro, ^duplicate-id, ^no-update, ^prelude-table; K Closed Meta; ADR 0020 |
| N-16 | One read-only `PostDeltaView` for kernel checks and the Checker | ADR 0033; ADR 0026 note; S Isolation; D D6; PD §6.1; T 10.1 |
| N-17 | The full closure of a valid-time correction is recorded; `amend-valid` is planned for M3 | ADR 0018; D D2 |
| N-18 | Now = (last commit tx, max(clock, last commit) valid) | ADR 0023; S *View as of now*; D D2 |
| N-19 | Time is µs since the Unix epoch (UTC); Duration is µs | KI ^malformed; D D2, D5; CTX Primitive; ADR 0023 |
| N-20 | `refines` is type → type of the same kind; the predicate attaches at M1 | ADR 0031; KI ^meta-shape; CTX; PD §5.2 |
| N-21 | T 0.1 gates all Lean work; T 14.1 adds a cypher check against `proposed` decisions | T 0.1, 14.1; CFG |
| N-22 | A dropped write transaction releases the store | ADR 0026 note; S *Abandoned write transaction*; D D8; T 10.1 |
| N-23 | Stores declare durability | S *Durability is declared*; T 10.1 |
| N-24 | The canonical storage encoding is part of the store API | ADR 0025; S Lean reference and test vectors; D D5 |
| N-25 | Containment names the versions live at the link's transaction start | KI ^containment; K Lifetime containment |
| N-26 | Membership is defined per view; kernel checks use the post-delta live state | K Membership |
| N-27 | A delta that changes no version takes no transaction time | KI ^delta-set; K Delta semantics (new scenario); S Commit result |
| N-28 | Split into *Id kinds* (kernel) and Fresh identity (generator only) | K |
| N-29 | Every row of the glossary table fixed in its owning document | CTX, CM, ADR 0004 note, CFG, PD §5.1, KI example |
| N-30 | Lean changes that contradict a spec scenario land with the spec edit | ADR 0027 |
| §6 | Small-scope model check, `identityBytes_injective`, generator coverage floor | T 3.5, 6.3, 12.1; D D5, Risks; P theorem table |

**Still open for the author.** ADRs 0017–0034 are `proposed` (T 0.1). The defaults most worth a second look are the following:

- timeless values (ADR 0029): a value may name a currency outside the currency's valid time;
- 127-bit content ids (ADR 0030);
- the ban on subtyping classifier types (ADR 0031);
- the `q:Library` convention, which is not enforced (ADR 0032);
- clock-following "now" (ADR 0023), which makes a "now" read depend on the store clock.
