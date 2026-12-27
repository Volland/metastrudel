---
type: Decision
status: accepted
date: 2026-12-01
openspec: [kernel, store, typing, query-codec, persistence, certified-checking, reasoning, command-line]
---
# Decisions

Local design decisions of the M0 kernel, M1 typing, M2 codec, M3 query engine, M5 durable stores, M4 reasoning and M7 front-ends; each section names its change and design item. The other design decisions are ADRs and are not copied here.

## One list-based Lean model for spec and reference

The Lean kernel is one list-based model (`Graph := List Element`, `Delta := List Op` read as a set) that is both the specification and the executable reference `metastrudel-ref`.

- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary, note: "the spec is the reference, so nothing is proved about a second implementation"}
- motivated_by:: [[constraints#lean-elpi platform]] {weight: secondary, note: "no Mathlib, so simple List structures"}

`commit` returns the sorted, duplicate-free set of every kernel violation, never only the first.

<option id="list-model" outcome="chosen">

`Graph := List Element`, as-of as a filter, every rule as Prop + Bool check + `check_iff`.

</option>

<option id="hashmap-refinement" outcome="rejected">

`Std.HashMap` executables proved to refine the list model: vectors are small in M0, and refinement proofs add cost without assurance yet.

</option>

<option id="first-violation" outcome="rejected">

Return only the first violation: "first" depends on iteration order, which the Rust store would then have to copy.

</option>

## One commit driver in metastrudel-core

`metastrudel-core::kernel::commit` alone orders a commit: normalise, cascade, build the post-delta view, run the kernel checks, run the supplied Checker, then call the store's `apply(CheckedDelta, Timestamp)`.

- motivated_by:: [[tg.md/adr/0033-violation-model-and-post-delta-view]] {weight: primary}
- motivated_by:: [[concept-model#Assert and retract]] {weight: secondary, note: "a delta is judged as a set"}

`CheckedDelta` has a private constructor, so a store cannot apply an unchecked delta.

<option id="single-driver" outcome="chosen">

The kernel owns commit order; stores only store and index.

</option>

<option id="per-store-call" outcome="rejected">

Each store's commit calls `check_delta` by convention: one forgotten call removes every invariant, and only a test would notice.

</option>

## Crate layout

M0 ships five crates: `metastrudel-core` (types, codecs, traits, kernel; no I/O, clock or randomness), `metastrudel-id`, `metastrudel-store-conformance` (a library), `metastrudel-store-mem` and the dev-only `metastrudel-ref-bridge`.

- motivated_by:: [[concept-model#Element]] {weight: secondary, note: "link: Option<(Id, Term)> makes a subject without an object unrepresentable"}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary, note: "the conformance suite is reused by every store"}

<option id="conformance-library" outcome="chosen">

The conformance suite is a library exposing `run_all<S: Store>`, so future stores adopt it with one call.

</option>

<option id="conformance-tests-dir" outcome="rejected">

The predesign's `metastrudel-store/tests/conformance.rs`: a suite under `tests/` cannot be reused by other crates.

</option>

## In-memory store concurrency

The in-memory store keeps its state behind one `RwLock`, with a separate writer `Mutex`; commit checks run on the read side and take the write lock once to apply.

- motivated_by:: [[tg.md/adr/0026-store-isolation]] {weight: primary}

A reader therefore never sees a half-applied commit, and views after the last commit are refused.

Beside the lock, a view registry records the time of every open view and history scan; compaction reads it to clamp its horizon, so a compaction never removes a version an open view can see ([[decisions#Decisions#Register then recheck for views and compaction]]).

<option id="rwlock" outcome="chosen">

One `RwLock` over versions and indexes, one writer guard, released on commit or drop.

</option>

<option id="lock-free" outcome="rejected">

Lock-free reads decided by interval containment: needs unsynchronised access to maps under mutation, and lets a future view observe a commit in progress.

</option>

## The Lean–Rust bridge

`metastrudel-ref` has a `gen` mode that writes JSON test vectors and a `serve` mode speaking line-delimited JSON; every sequence replays commits from the prelude.

- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary, note: "differential testing against the Lean reference"}

Ids are 32-hex strings, bytes base64, 64-bit integers decimal strings; vector files carry `"format": 1`, or `"format": 2` for the typing vectors of `testvectors/v2/`.

Format 2 (`lean/Metastrudel/Json.lean`) adds a checker name per request and per commit (`none` runs `commit`, `fast` runs `commitChecked (fastCheckAfter last)`), `typed`, `matches` and `affected` entries, and the checker in each `ok` result. `last` is the checker of the last commit that changed a version. `lean/Metastrudel/TypingVectors.lean` builds the typing vectors from the scenario fixture of `specs/typing`.

- motivated_by:: [[tg.md/adr/0073-test-vector-format-registry]] {weight: secondary, note: "format 2 as the registry assigns it to M1"}

Format 3 (`add-persistent-stores` D9) is format 2 with maintenance steps in the `commits` array: `{"compact": "<µs>"}` runs `Db.compact` and `{"reopen": true}` is the identity in the reference. A step's reply holds `compact` (`{"ok": {"horizon", "removed"}}` or `{"err": {"future-horizon": {"horizon", "last"}}}`) or `reopen: true` in place of `result`. Every read goes through the horizon: views, queries and plans below it, and history ranges starting below it, answer `"compacted-view"`, spelled like `"future-view"`. Formats 1 and 2 refuse the steps, and their replies are unchanged because the horizon starts at `Timestamp.min`. A `{"retain": {"now", "keepFor"?, "keepCommits"?, "maxSkew"?}}` step runs one retention policy run (`Db.retain`, D11) and replies `{"ok": {"horizon", "removed", "outcome"}}` with outcome `compacted` or `clock-ahead`. `testvectors/v3/` holds the named format-3 vectors (`lean/Metastrudel/CompactionVectors.lean`), and `check-small` compacts every new state at each reachable horizon.

- motivated_by:: [[tg.md/adr/0073-test-vector-format-registry]] {weight: secondary, note: "format 3 as the registry assigns it to M5"}

<option id="replay-from-prelude" outcome="chosen">

Replay sequences of commits from the prelude, so every tested graph is reachable.

</option>

<option id="arbitrary-graphs" outcome="rejected">

Ship arbitrary graphs: behaviour on ill-formed graphs is not defined, so comparing it tests nothing.

</option>

## Scan semantics for subtype closure

`TyFilter::WithSubtypes(t)` expands to the global `sub_of` closure at the view's time; the member index uses the same closure under Membership.

- motivated_by:: [[tg.md/adr/0013-rules-scoped-by-home]] {weight: primary, note: "sub_of is global"}
- motivated_by:: [[tg.md/adr/0022-membership-by-subtype]] {weight: secondary}
- motivated_by:: [[concept-model#Type]] {weight: secondary, note: "sub_of is acyclic, so the walk terminates"}

<option id="global-closure" outcome="chosen">

The closure depends only on the view's time, not on a Context.

</option>

## Typing judgments in Lean

M1 typing is four total Lean modules (`Pattern`, `Sig`, `Typing`, `FastCheck`); each judgment is a Prop, a Bool function and a `check_iff` theorem, and `Typed` is defined over any present set.

- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary, note: "the Lean model is the specification and the executable reference"}
- motivated_by:: [[constraints#lean-elpi platform]] {weight: secondary, note: "no Mathlib: List structures, structural or fuel recursion"}
- motivated_by:: [[concept-model#Declared and derived types]] {weight: secondary, note: "one derived-typing judgment for checking and for queries"}

`Typed ext S M k` takes an External judgment `ext` and a carrier `k`; M1's FastChecker passes `holdsAll`, and `typed_ext_mono` and `typed_carrier_irrel` are the laws M4 and M6 build on.

<option id="typed-over-present-set" outcome="chosen">

`Typed` over any present set `S`: the live set after a delta when checking, a view when querying.

</option>

<option id="typed-over-cand" outcome="rejected">

`Typed` over the candidate `Cand` only. M3 and M4 need the same judgment over views, and a second definition would need its own agreement proof.

</option>

## Signature view and Parameters

`decodeSig` reads a Signature's types, Parameters, rule Links homed in it and member cardinalities; Parameters are inherited through `extends` and bound only on `conforms_to` Links.

- motivated_by:: [[tg.md/adr/0013-rules-scoped-by-home]] {weight: primary, note: "a rule Link homed outside a Signature binds nothing"}
- motivated_by:: [[tg.md/adr/0005-parameterised-signatures]] {weight: primary}
- motivated_by:: [[tg.md/adr/0031-meta-link-shapes-and-frozen-families]] {weight: secondary, note: "meta-shape allows Bindings only on conforms_to Links"}
- motivated_by:: [[concept-model#Parameters and bindings]] {weight: secondary}

A Context binds a Parameter to one type, so two `conforms_to` Links that bind it differently are a [[typing-rules#^binding]] violation, and closing and binding are one delta. This departs from predesign §5.3, which let the extender re-declare or bind the extended Signature's Parameters.

<option id="params-on-conforms-to" outcome="chosen">

Bindings only on `conforms_to` Links; Parameters inherited through extension.

</option>

<option id="params-on-extends" outcome="rejected">

Bindings also on `extends` Links. It needs a `meta-shape` change and a second resolution path, for a case no M1 requirement needs.

</option>

## Affected contexts

The FastChecker judges only the affected Contexts and Signatures of a delta, found by five clauses over the touched Elements, before and after; clause 5 closes the touched types downward through `refines`.

- motivated_by:: [[constraints#Decidable write-time checking]] {weight: primary, note: "every commit check is a terminating Bool function, with a cost that follows the delta"}
- motivated_by:: [[tg.md/adr/0080-checker-lifetime-per-store]] {weight: primary, note: "the affected set suffices only after a FastChecker commit; otherwise a full check"}
- motivated_by:: [[concept-model#Context]] {weight: secondary, note: "typing is judged per Context"}

`affected_complete` says a Context outside the affected set keeps its violations when the graph before the delta is typed-well-formed (`TypedWF holdsAll c.G`), so `fastcheck_preserves_typedwf` holds. Without that hypothesis it is false: `Fx.ceGiven` in `FastCheck.lean` builds a graph with a refinement violation on r' where a predicate on r0 changes r''s judgment up a `sub_of` edge and back down a `refines` edge, outside the affected set (decided 2026-12-03). The downward closure of clause 5 fixes review round 3, TY-01.

In Lean (`lean/Metastrudel/FastCheck.lean`) the touched Elements are `c.N` and the live versions of `c.C`, and the laws hold for candidates shaped as `mkCand` builds them (`Cand.Shaped`). `affected_complete` is proved for candidates `mkCand` builds (`∃ H g d clock, c = mkCand H g d (txTime g clock)`), since `Shaped` alone admits a candidate whose retract set skips the cascade (`Fx.ccGiven`); the lemmas are in `AffectedLemmas.lean` (decided 2026-12-03).

`metastrudel-ref check-small --typing` (`lean/Metastrudel/CheckSmallTyping.lean`) checks `affected_complete` and `fastCheck = fullCheck` by evaluation on every kernel-clean delta of at most 2 operations over three graph sources: exhaustive with at most 6 client Elements, `ext-chains` with at most 10 and `ref-chains` with at most 11. Removing any clause, or the downward closure of clause 5, makes it fail on a named witness vector in `testvectors/v2/typing/coverage/`.

Mutation testing of `metastrudel-types` (add-typing task 10.5) found three parts that are redundant by construction rather than untested:

- **Clause 1's Membership-Link part.** Clause 2 already covers it, because a new Element's Membership Links are asserted with it and a retraction cascades to the Links naming the Element.
- **The `refTouched` guard.** It only saves work. A FastChecker builds on a typed-well-formed graph, and `refinement_untouched` keeps its refinement violations empty.
- **`refTouched`'s Primitive test.** It never fires, because the kernel rejects Elements whose type is a Primitive.

<option id="affected-set" outcome="chosen">

Re-judge in full every closed Context and Signature in the affected set, plus the refinement rules when a refinement is touched.

</option>

<option id="rejudge-all" outcome="rejected">

Re-judge every closed Context on every commit. Correct, but the cost grows with the store, not the delta.

</option>

<option id="rule-dependencies" outcome="rejected">

Re-judge only the rules that mention touched types (predesign §6.3) as the specification. Its completeness proof would follow every rule's dependencies; it stays allowed as a Rust optimisation inside an affected Context.

</option>

## FastChecker crate

The FastChecker lives in a new crate `metastrudel-types` that depends on `metastrudel-core` only, mirrors the Lean modules name for name, and plugs into the existing `Checker` slot as checker `fast`.

- motivated_by:: [[constraints#Crate dependency rule]] {weight: primary, note: "the store conformance suite cannot call the FastChecker"}
- motivated_by:: [[tg.md/adr/0033-violation-model-and-post-delta-view]] {weight: secondary, note: "the Checker interface and the post-delta view"}
- motivated_by:: [[decisions#One commit driver in metastrudel-core]] {weight: secondary, note: "kernel::commit runs the supplied Checker"}

The FastChecker reads the touched Elements and both live sets from `PostDeltaView::candidate()`, the kernel's candidate of the commit. The pattern parser and matcher live in `metastrudel-core::pattern`, because the kernel's `meta-shape` check parses `pattern` objects. `metastrudel-tx` is not created in M1, which departs from predesign §8.4.

<option id="types-crate" outcome="chosen">

`metastrudel-types` on `metastrudel-core`, handed to `kernel::commit` directly by the engine.

</option>

<option id="tx-from-m1" outcome="deferred">

Create `metastrudel-tx` in M1 to compose checkers. With one checker there is nothing to compose; M6 creates it for the FastChecker and the ElpiChecker.

</option>

## Pattern engine in Rust

`metastrudel-core::pattern` mirrors `Pattern.lean` name for name, but keeps every structure flat so that no input can exhaust the call stack.

- motivated_by:: [[constraints#Decidable write-time checking]] {weight: primary, note: "the kernel parses every pattern object at commit"}
- motivated_by:: [[tg.md/adr/0038-one-pattern-dialect]] {weight: primary}
- motivated_by:: [[decisions#FastChecker crate]] {weight: secondary, note: "the kernel and the FastChecker share the parser"}

The parser runs Lean's `pAlt`, `pAltTail`, `pCat` and `pAtom` with an explicit stack of open groups and no fuel: Lean's fuel of 4 · (length + 1) never runs out, since a call at depth d has used at most three calls per `(`, two per `|` and one per other character, so both accept the same patterns. A parsed `Pat` is an arena whose nodes follow their children, so the syntax count and the expansion are one pass in order. Core terms are hash-consed (`r{1000}` costs one node per copy), `pd` runs on an explicit stack, `dedup` keeps the last occurrence as Lean's does, and a matcher may cache transitions between held term sets (at most 4,096). One step is one `pd c` on one held term, counted for the step-bound test. The kernel's `meta-shape` check calls `parses`, which counts positions without expanding.

<option id="flat-iterative" outcome="chosen">

Flat arenas and explicit stacks, with the fuel argument above in place of Lean's fuel.

</option>

<option id="recursive-mirror" outcome="rejected">

Recursive descent with fuel, as in Lean. A pattern of 2,047 nested groups overflows a 2 MiB test thread in a debug build, and the kernel parses client input at commit.

</option>

## Rule-table cache

The FastChecker caches decoded Signatures, rule tables and the type order, tagged with the store and the last commit it reflects, and is told of each applied commit.

- motivated_by:: [[tg.md/adr/0080-checker-lifetime-per-store]] {weight: primary, note: "store identity, last commit and Checker::committed"}
- motivated_by:: [[decisions#Affected contexts]] {weight: secondary, note: "only affected entries are evicted"}

A commit the cache was not told about (another checker, a race, a restart, another store) clears it, so a stale entry is never read.

In Rust (`crates/metastrudel-types/src/cache.rs`) an entry is read for the live set before the delta always (the tag names that state), and for the live set after the delta only for a Signature or Context outside the affected set, and for the type order only when no `sub_of` or `refines` Link is touched. Clause 5 of `affected` reads the live set after the delta without the cache. A Signature's view changes only through a touched Element homed in it or a touched Membership Link from it, which clauses 1 and 2 put in the affected set, so evicting the affected entries on a matching notice leaves only entries that still hold.

<option id="notify-and-tag" outcome="chosen">

Notification after apply, with the `(store, last commit)` tag as a fallback that empties the cache.

</option>

<option id="no-cache" outcome="rejected">

Decode every affected Signature on every commit. Simple, but a Signature with many conforming Contexts is decoded once per Context per commit.

</option>

<option id="tx-range-scan" outcome="deferred">

Ask the store what changed since the tag through a transaction-time range scan. That index arrives at M3; revisit then.

</option>

## Shipped vocabulary as the initial graph

The `q:` vocabulary is 141 shipped Elements with fixed ids in `[2^15, 2^16)`, and every store starts from `base := prelude ++ shipped` (add-query-codec D1); M6 adds the 16 `chk:` Elements and `external` (id 34).

- motivated_by:: [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]] {weight: primary}
- motivated_by:: [[tg.md/adr/0078-hypothetical-clauses-are-not-rules]] {weight: secondary, note: "q:HypClause takes a free id: the table is append-only"}
- motivated_by:: [[constraints#lean-elpi platform]] {weight: secondary, note: "base_wf by decide +kernel, as prelude_wf"}

`WF` accepts a reserved id only for an Element of `qVocab`, which must still pass the shape, content-id and key checks; the `prelude` rule rejects a retract of any reserved id. Layers are unchanged: `q:Match` is Schema and a builtin is Data.

In Rust, `metastrudel_core::vocab::base` is the one seed of every store and of every test graph that stands for a fresh store; `prelude::prelude` alone is the prelude table and nothing more. `vocab::base_version` hashes the base tables (the prelude, then `q`), each length-prefixed, for the database header of [[tg.md/adr/0072-base-version-on-disk]].

M6 grows the base without changing an earlier version: `base_tables` is the prelude of M0 and M1 (37 Elements, without `external`), `q`, then `external` (one Element) and `chk` (16), so a database seeded by an earlier binary carries the version of a prefix and `upgrade_base` seeds the rest. `WF` accepts a reserved id for an Element of `shipped` (`qVocab` then `chkVocab`), and the kernel's `meta-shape` rule checks an `external` Link (subject an atom type, object an Element).

<option id="shipped-base" outcome="chosen">

`Vocab.lean` is the source; `metastrudel-ref` writes `q-vocab.json`, Rust generates its table from it and seeds every store after the prelude.

</option>

<option id="client-asserted" outcome="rejected">

Clients assert the vocabulary into each store: reserved ids cannot be asserted by clients, and fresh ids would make query ids differ between stores.

</option>

<option id="in-prelude" outcome="rejected">

Add the vocabulary to the prelude: the prelude is Meta, and the glossary puts the `q:` vocabulary in Schema.

</option>

## Query node shapes

Every node of a stored query is a content-addressed atom of the query's home, whose key Links its marks list, so a node's id depends only on its children's ids (add-query-codec D2).

- motivated_by:: [[tg.md/adr/0040-query-constants-are-nodes]] {weight: primary}
- motivated_by:: [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]] {weight: primary}
- motivated_by:: [[tg.md/adr/0077-query-references-pin-their-targets]] {weight: secondary, note: "q:target, q:pred and q:fun stay key Links"}

The ten "(C)" node types are subtypes of Context and `q:clause`, `q:head`, `q:body`, `q:assume` are subtypes of Membership, so the goals of a clause are a member scan.

`Query.lean` computes each node's id directly from the canonical AST (`localId`, `clauseId`, `goalId`): a list part is one key entry per element with a 1-based `q:pos` sub-entry, a Match slot is a `q:Var` or `q:Const` node (or a Value in the object slot), and a clause node's `q:head` is the id of the Call of its predicate. `rootId` is the `q:Program` over the clause ids, so `encode` only has to emit the Elements behind ids that are already fixed.

<option id="within-node" outcome="chosen">

`M |- G` is its own node `q:Within`, and `q:Hyp` keeps only real hypothetical clauses (`q:HypClause`).

</option>

<option id="hyp-facts" outcome="rejected">

The predesign's `q:Hyp` with a "facts of M" assumption: the planner would have to recognise a scope change inside a hypothetical.

</option>

## Decode checks each node, then the whole program

`decode` checks every node it reads (home, key-link ids, key hash), then checks the decoded program against `Normal`, `Encodable` and `LocalsOk`. So it fails on anything it cannot read, and never guesses (add-query-codec D3, task 3.2).

- motivated_by:: [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]] {weight: primary}
- motivated_by:: [[decisions#Query node shapes]] {weight: secondary, note: "the node table it reads"}

`readNode` (`lean/Metastrudel/Codec.lean`) counts a Link as a node's key Link when `qVocab` key-marks its type on the node's type. All other Links, such as `q:hints`, are ignored, and so are Elements outside the walk. Of several copies of one id, only the first is read, the same rule `findEl` uses. A child of the wrong type is `malformed-node` naming the parent. A wrong home, shape or id names the node itself.

The recursive decoders take two counters. The fuel is `|g| + 1`; when it runs out, decode fails with `malformed-node` naming the root. The depth budget is the one `Term.ok`, `Goal.ok` and `Clause.ok` use; when it runs out, decode fails with `too-large`. `checkDecoded` then runs `isNormal` per clause (`non-canonical`), `Clause.ok` per clause (`malformed-node` naming the clause, for a bad head or Call arity), and `isEncodable` and `isLocalsOk` on the whole program. `decode_encodable` therefore follows from the final checks.

The laws that decode an encoding (`decode_encode`, `decodeLocals_encode`, `decodeClause_encode`), and `encode_keyHash` and `encode_commits`, assume `CollisionFree H h q ls`: no two Elements of the encoding share an id. Decode finds nodes by id, so a collision misleads it; with `H := fun _ => []` a `Good` program does not decode. `rootId_injective` assumes the id function `hashToId ∘ H` is injective, not `H`, because an id keeps only 127 bits of the hash. `Encodable` also bounds every id a program names below 2^128, and every node's key-Link count below 2^32: both are written into the identity bytes, and larger values would collide.

`decode` and `decodeLocals` are projections of one `decodeAll`. The locals are the `q:Pred` and `q:Sym` atoms of h among `q.refs`, in order of first occurrence. `decodeClause` runs the same walk and checks on a one-clause program. `clausesOf` decodes every live `q:Clause` of h in id order, then keeps the clauses whose head is p.

<option id="final-good-check" outcome="chosen">

Check the decoded program as a whole against `Good`, and check inline only what needs a precise id (a node's type, home, id, positions, slots, builtin arity).

</option>

<option id="inline-only" outcome="rejected">

Do every `Encodable` condition inline during the walk. The error ids would be more precise, but proving `decode_encodable` would mean restating `Encodable` piece by piece.

</option>

## Parse and print through Elpi.Host

Only the shell `Surface.lean` touches lean-elpi's parser and printer; the codec laws stop at `Elpi.Host.Ast` (add-query-codec D4).

- motivated_by:: [[tg.md/adr/0014-rely-on-lean-elpi]] {weight: primary}
- motivated_by:: [[constraints#lean-elpi platform]] {weight: primary, note: "0.4.2 has no printer and no parse that reports unrepresented constructs"}

Text is scanned once for bracket depth before the Host parser runs, so the unverified parser never recurses past the worker's stack. LF declarations are `unsupported-construct` until M6.

`Surface.lean` (`parse`, `print`, `presentText`, `parseNormalize`) imports `Elpi.Host`, and `Normalize.lean` imports `Elpi.Host.Ast`; the default target `ImportCheck` fails the build if any Metastrudel module imports another lean-elpi module. `parse` reports every construct in the Host's unsupported list as `unsupported-construct` at its position. `print` writes a one-clause `q.answer` program as `?- G.` only when re-reading that text gives the same program.

<option id="upstream-host-api" outcome="chosen">

Request `Host.parseAst` (parse without compiling, listing every construct outside the view with its position) and `Host.Ast.print` from lean-elpi, and use them from a release.

</option>

<option id="ast-fallback" outcome="rejected">

Keep `Host.ast`, which compiles first and silently omits CHR, macros and clause attributes: allowed only as the temporary parse fallback, rejecting every program with declarations.

</option>

<option id="local-printer" outcome="rejected">

A printer in `Surface.lean`: it keeps a second copy of the grammar; allowed only as a temporary fallback with a `-contradicts::` edge to ADR 0014.

</option>

## Name resolution and predicates on use

A surface name resolves through shipped names, explicit ids, the `q:Name` atoms of the encoding scope and then library predicates; a predicate-position name nothing resolves becomes a predicate of the library (add-query-codec D6).

- motivated_by:: [[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]] {weight: primary}
- motivated_by:: [[tg.md/adr/0042-predicates-are-keyed-by-home-name-and-arity]] {weight: primary}

The shipped builtin table is closed (21 builtins); a new builtin is a new shipped Element. A clause head must be a local predicate of the home.

`normalize` (`lean/Metastrudel/Normalize.lean`) spells the prelude's named Elements `meta.<snake_case>` (`meta.link_type`, `meta.membership`) and the `q:` atom and link types `q.<Name>` with their case kept (`q.Match`, `q.clause`). Lower-casing them would make `q:Clause` and `q:clause`, and `q:Match` and the reserved form `q.match`, the same spelling. A target's declared type decides its sugar: Type gives typing sugar, LinkType, Role, Attribute or Parameter gives a `q:isa` Match, and anything else is a Call. Error details never quote a variable or binder name, so alpha-equivalent programs fail with the same error.

<option id="unknown-constant-error" outcome="chosen">

An unknown constant is `unknown-name`; only function symbols in compound terms become `q:Sym`, where the head position makes the intent clear.

</option>

<option id="unknown-constant-sym" outcome="rejected">

Make every unknown constant a fresh `q:Sym`: a typo of `team42` would silently become a new symbol.

</option>

## Variable numbering and hints

Variables are numbered by binding order within the outermost clause, and the user's names travel as one `q:hints` string per clause, outside every id (add-query-codec D7).

- motivated_by:: [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]] {weight: primary}

A `q:Var` is keyed by its index only and is shared by every clause of its home, so names cannot live on it. `normalize` returns the hints and Rust asserts a `q:hints` Link only when the clause has none, which keeps `encode` pure.

`normalize` gives each named variable, binder and `_` a temporary id while it walks the source, then renumbers every program clause by `sites` of its canonical events. The numbering therefore follows the canonical traversal even where the surface order differs (`G <= H`). A last check (`finish`) returns the program only when it is `Normal`, `Encodable` and `LocalsOk`, with the first failing `Encodable` condition as the error otherwise. `normalize_good`, `normalize_normal` and `hints_length` follow from that check; `encode_alpha` is still open.

In `Query.lean`, the binding sites of a clause are its variable events in traversal order (head arguments, goals in order, parts in field order): every binder where it stands, every other variable at its first use. `Normal` says they are `0, 1, …, n-1`. Hypothetical clauses contribute their events inline, so they share the outer clause's numbering.

<option id="per-clause-hints" outcome="chosen">

One hint string per clause, returned by `parse` and asserted by Rust.

</option>

<option id="hint-per-var" outcome="rejected">

The predesign's `q:hint` on each `q:Var`: a shared node cannot carry clause-specific names.

</option>

## Retracting a stored program

`retractProgram` retracts the root and the nodes only it reaches by key Links, keeping any node that a live Element outside the retracted set links to or is homed in (add-query-codec D3, task 3.7).

- motivated_by:: [[tg.md/adr/0077-query-references-pin-their-targets]] {weight: primary}
- motivated_by:: [[decisions#Query node shapes]] {weight: secondary, note: "the key Links it walks"}

The kernel cascade removes the key Links of the retracted nodes and every Link joining them, so the Delta lists atoms only, root first, the rest in id order. The ABI `retract` returns those ids.

The function reads only the live Elements of the home, so `retractProgram_commits` assumes `HomeClosed g h`: no live Element of another home is homed in, typed by, or linked from or to an Element of the home. Without it the law is false: an atom of another home homed in the program's `q:Clause` makes the commit fail with `home-in-use`.

<option id="hypothesis" outcome="chosen">

Keep the input to the Elements of the home and state the law under `HomeClosed`. Elements of other homes that refer into a library are left to the client, which retracts them first.

</option>

<option id="widen-input" outcome="rejected">

Also pass the live Elements that refer to the home, by link, type or home. The law would need no hypothesis, but Rust would add scans by object, type and home for every node of the library.

</option>

## Presenting a canonical program

`present` writes a canonical program back as `Elpi.Host.Ast` with one spelling per form, and `normalize_present` holds for the programs `presentError` accepts (add-query-codec D3/D4, task 3.5).

- motivated_by:: [[decisions#Name resolution and predicates on use]] {weight: primary, note: "a name is written only when it resolves back"}
- motivated_by:: [[decisions#Parse and print through Elpi.Host]] {weight: secondary}
- motivated_by:: [[decisions#Variable numbering and hints]] {weight: secondary, note: "when a hint is usable"}

A Call is written by name only when `normalize` reads that name back as the same Call; otherwise `q.call` with the name or `metastrudel.ref`. A constant without a resolving name is `metastrudel.ref`. A hint names the variables only when its names are distinct, read as variables, and clash with no name of the clause.

Some `Good` programs have no surface spelling: a library predicate whose name a shipped name or `q:Name` of the scope shadows, a library node used as a constant, a function symbol nothing names, a binder index used outside its binder. `presentError` reports the first, and the ABI `print` returns it as status 1.

The proof (`PresentProof`) fixed two definitions. The fresh-name search in `clauseNames` is bounded by the clause's name count plus one, so a free name always exists. An empty program is `notAProgram`, because no surface text reads back as one.

<option id="presentable-hypothesis" outcome="chosen">

State `normalize_present` under `Good` and `Presentable`, and refuse to print the rest. The canonical AST and the codec stay as they are.

</option>

<option id="explicit-local-spelling" outcome="rejected">

Add a surface form for library nodes by id (such as `q.pred "<hex>"`), so every `Good` program prints. A new reserved form would only cover a case that the name table, not the program, makes unprintable.

</option>

## Codec vectors carry ABI request bytes

A codec vector is a format 1 request whose codec calls hold the exact ABI request bytes, and whose expected reply holds the status, the response bytes and a readable summary (add-query-codec D11, task 5.1).

- motivated_by:: [[tg.md/adr/0073-test-vector-format-registry]] {weight: primary, note: "new request kinds bump no format number"}
- motivated_by:: [[decisions#Codec ABI and the Lean worker pool]] {weight: secondary}

The replay of task 9.2 sends the bytes through `metastrudel_<call>` and compares the response bytes, so the vectors test the wire format and the codec together, without a JSON form of the canonical AST. Encoded programs enter commit sequences as ordinary asserts, so the kernel replay checks those commits with no codec; it ignores the codec replies.

[[crates/metastrudel-codec/tests/vectors.rs#replay]] also rebuilds each summary from the actual response and compares it: a program's root is the `q:Program` atom of its encoding through `LeanCodec`, since Rust does not compute `rootId` itself. The golden query ids are checked end to end, by parsing and encoding each golden text with the name table of its golden vector.

## Codec ABI and the Lean worker pool

The codec crosses a C ABI of byte buffers (`metastrudel_<f>`) through a shim with a three-state lifecycle, and `metastrudel-lean-sys` owns the Lean worker pool with one worker reserved for commit-path checks and codec calls (add-query-codec D9).

- motivated_by:: [[tg.md/adr/0088-lean-pool-ownership-and-priority]] {weight: primary}
- motivated_by:: [[tg.md/adr/0053-lean-runtime-on-a-dedicated-pool]] {weight: secondary}

`lake build metastrudel_lean` merges the Metastrudel modules, the shim (`lean/ffi/metastrudel.c`, passed to the `Metastrudel` lib as `moreLinkObjs`) and lean-elpi's `Elpi` library into one `libmetastrudel_lean.a`. The `build.rs` of `metastrudel-lean-sys` runs that build and links the archive statically with the Lean runtime libraries found by `lean --print-prefix`, so a Rust binary has no Lean shared library to ship.

Each `metastrudel_*_impl` returns one ByteArray: a status byte, then the response payloads. The shim splits it, so Lean decides statuses 0, 1, 2 and 4, and the shim alone decides status 3 (not ready) and the 64 MiB refusal, before any Lean code runs.

No `lean_object*` leaves the shim; the ABI `encode` checks `isEncodable` and `isLocalsOk` first, since a Rust caller can build any program. Every Rust function Lean calls (from M4) is an `extern "C"` trampoline in `catch_unwind`.

`Wire.lean` decodes the recursive AST payloads with fuel, one unit per nesting level, so a buffer nested deeper than `maxDepth` stops a structurally recursive decoder instead of needing a separate prescan. Its validity predicates are structural only (bounds, ids, Values, depth); the codec rules of `isEncodable` stay in the ABI `encode`. A `CodecError` code travels as its wire number, 1–16.

<option id="worker-pool" outcome="chosen">

Rust callers send requests over a channel to registered Lean workers (default `min(4, cores)`, 64 MiB stacks).

</option>

<option id="any-thread" outcome="rejected">

Call Lean from any Rust thread after `lean_initialize_thread`: every caller would need registration, and M4's sessions must stay on one worker anyway.

</option>

## Pool lanes and the codec over a view

`metastrudel-lean-sys::pool` runs every Lean call on a worker of one of two lanes, and `metastrudel-codec` builds wire requests, decodes responses on the worker, and reads and writes `q:` Elements of a view (add-query-codec 7.1, 8.1).

- motivated_by:: [[decisions#Codec ABI and the Lean worker pool]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0088-lean-pool-ownership-and-priority]] {weight: primary}

The pool checks the ABI version through an injectable probe, then its first worker calls `metastrudel_init` and serves only the Reserved lane; the other workers share one Offline queue. A one-worker pool serves both lanes from that worker, Reserved first. A panic inside a job is caught on the worker and becomes `CallError::Internal`. The reserved worker does not take Offline work when idle yet: ADR 0088 allows it, and it waits for M4's sliced solves, where a slice bounds how long a commit could wait behind it.

`LeanCodec` encodes the request, calls the entry point and decodes the response inside one pool job, so the Rust mirror of `Wire.lean` recurses on a 64 MiB stack as Lean does. The mirror decodes with the same fuel as `decT`/`decG`/`decC` and is checked byte for byte against every request and response of the codec vectors.

`load` takes the key closure from the root over Links homed in the root's home; `load_home` is the live Elements of a home. `names` reads `q:Name` atoms that are members of the scope, keeps those with a Str `q:symbol` and a live `q:target`, and sorts them by symbol and target. `store_hints` takes the clause ids in program order (`clause_ids` reads them from the `q:clause` Links and their 1-based `q:pos`) and emits a fresh-id `q:hints` Link only for a clause with no live one and no earlier one in the same call.

<option id="lanes-two-queues" outcome="chosen">

One channel for the reserved worker and one shared queue for the others: a codec call never queues behind an offline job, which the busy-pool test checks with every offline worker held.

</option>

<option id="reserved-borrows-offline" outcome="rejected">

Let the idle reserved worker take Offline jobs now. Without slicing, an offline job it took would block a later codec call for the job's whole length.

</option>

## Unknown names are reported together

`ElpiFrontend` reports every unknown name of a text in one `unknown-name` error, although the Lean parser stops at the first (add-query-codec 8.2, design risk "Names must be declared").

- motivated_by:: [[decisions#Pool lanes and the codec over a view]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]] {weight: primary}

[[crates/metastrudel-dsl-elpi/src/lib.rs#ElpiFrontend]] parses through `LeanCodec`. On `unknown-name` it binds the name to a placeholder (target and declared type the top id, which resolves as a plain constant) and parses again, up to 64 names. The error carries the position of the first and the names in the order met, joined by `, `. Once a name was unknown, any later error of another code may come from a placeholder, so the unknown names are reported instead. `compile` is that parse then `encode`; `render` is `decode` then `print` with the hints that `stored_hints` reads from the clauses' `q:hints` Links in the loaded graph.

<option id="retry-with-placeholders" outcome="chosen">

Collect names in Rust by re-parsing: the Lean normaliser and its proofs stay as they are, and a text with n unknown names costs n+1 parses.

</option>

<option id="lean-collects-names" outcome="rejected">

Make `normalize` collect every unknown name. It changes a proved, total function and its error type (one `CodecError` per call) for a usability gain the front end can give on its own.

</option>

## Canonical programs are generated by construction

The marshalling proptest builds canonical programs from a list of random choices, not by generating any program and filtering it through `isNormal` and `isEncodable` (add-query-codec 9.1).

- motivated_by:: [[decisions#Variable numbering and hints]] {weight: primary}
- motivated_by:: [[decisions#Pool lanes and the codec over a view]] {weight: secondary}

[[crates/metastrudel-codec/tests/gen/mod.rs#B]] numbers variables in the event order of `Clause.evs`: a binder takes the next number where it stands, and a use is an earlier number or the next one, so the binding sites are `0..n` by construction. Heads and Calls of local predicates get their arity, and only a Match object slot holds a Value. The local ids come from a Lean parse of `p0. p1 A. p2 A B. p3 A B C. p1 (f0 A).`, so Rust never computes `localId`, and the locals are those ids in the order `Program.refs` meets them. Each scenario runs 1,000 cases, and a coverage check requires every goal and term form to appear. The differential test of task 9.3 includes the same module by path, with constants drawn from live targets.

## Differential commits of stored queries

`metastrudel-ref-bridge`'s codec differential encodes generated programs through the ABI and commits them on the in-memory store and on `metastrudel-ref serve`, and requires identical replies (add-query-codec 9.3, design D11).

- motivated_by:: [[decisions#Canonical programs are generated by construction]] {weight: primary}
- motivated_by:: [[decisions#Codec vectors carry ABI request bytes]] {weight: secondary}

[[crates/metastrudel-ref-bridge/tests/codec_differential.rs#generate]] builds each case on a Rust store, so `load`, `load_home` and `retractProgram` see the live graph. A case is a setup commit (library and six targets), one to three program commits, then up to two retractions, with scans for `q:target`, `q:type`, `q:isa` and the members of a clause after every commit. Faults carry the rule both sides must report: constants pointing at a dead id (`dangling-ref`), a key Link's Int object changed after encoding (`key-hash`), and retracting a referenced target (`key-stable`). A fault-free program must commit (`encode_commits`), and after `retractProgram` every other program must decode unchanged. It runs behind the `differential` feature, in release, as the M0 differential does.

## Plans are checked, not trusted

The Rust planner may order a query however it likes; Lean's `planOk` judges each plan, and `run` of any plan that passes has exactly the query's Answers (add-query-engine D5).

- motivated_by:: [[tg.md/adr/0048-statistics-are-advisory]] {weight: primary}
- motivated_by:: [[tg.md/adr/0076-safety-is-order-free-and-equality-binds]] {weight: secondary}

`Plan.lean` holds `Access` (a lookup by a bound id, or a scan with the bound slots pushed), `Step`, `Plan`, `ValidPlan` and its check `planOk`, and `run`, a nested loop over the `scan` and `lookup` of `Graph.lean`. `run_iff_isAnswer` (from `SatAll_perm` and `scan_pushed_iff`) gives `mem_eval_iff` at the canonical plan and `plan_preserves_answers` at any checked plan, so it must be proved with no `sorry`. Differential tests send each Rust plan to `metastrudel-ref`, so a planner bug shows as a `planOk` failure, never as a wrong Answer.

<option id="check-plans" outcome="chosen">

Model plans in Lean and check every Rust plan against `planOk`: an invalid order is caught on any graph, small or large.

</option>

<option id="prove-the-planner" outcome="rejected">

Prove the Rust planner's algorithm in Lean. The cost arithmetic would be written twice for no gain in answer correctness.

</option>

<option id="answers-only" outcome="rejected">

Compare only Rust Answers with `eval`. A planner bug that shows only on large graphs would never reach the small differential cases.

</option>

## Pull-based executor

`Executor::run` returns a `Run`, an iterator of Answers with an `Outcome` set when it ends; each Match step is a cursor on a stack, and Answers are deduplicated in a `HashSet` (add-query-engine D7).

- motivated_by:: [[tg.md/adr/0045-query-answers-are-sets]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] {weight: primary}

`RunOptions` carries the answer limit, the version limit (default 10,000,000), the deadline and a cancellation flag; arguments are instantiated before planning. The outcome is checked in the order failed, cancelled, exhausted, truncated, complete, so it never depends on which check ran first. A version counts as received when `get` returns it or a scan yields it, negation probes included; the limit, deadline and cancellation are checked every 1,024 versions and before each Answer. A negation runs its sub-plan and stops at the first witness. A store error ends the run with `Failed` and keeps the Answers already returned.

<option id="pull" outcome="chosen">

The caller pulls Answers. Limits and cancellation are checks between pulls, and memory is bounded by the plan apart from the answer set.

</option>

<option id="push" outcome="rejected">

Push Answers to callbacks. Stopping early and cancelling become harder to get right.

</option>

<option id="hash-join" outcome="rejected">

Hash joins. Deferred: they materialise one side and need memory budgets; the nested loop with index probes meets the M3 bound.

</option>

## Streaming scans with batch locks

`ReadView::scan` returns a stream of `Result<Element, StoreError>` and `get` a `Result`; the in-memory store takes its read lock per batch of 64 index entries and resumes from the last key (add-query-engine D8).

- motivated_by:: [[tg.md/adr/0058-store-reads-are-fallible]] {weight: primary}
- motivated_by:: [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] {weight: secondary}

A stream yields results, then at most one error, and ends. Batch locking is sound for a view at or after the horizon: commits add only versions that start after the view's time, compaction removes only versions the view cannot see while the open-view registry holds the horizon down, and a version visible in the view stays visible when its transaction end is later set. A scan reads at most 2m + 64 versions, m the versions matching its most selective single indexed constraint. `scan_all` keeps the old `Vec` result for M0 callers, and `PostDeltaView` implements `Stats` by counting its overlay.

<option id="batch-locks" outcome="chosen">

Lock per batch of 64 entries: a slow consumer never blocks a commit, and the visibility filter skips entries added after the view.

</option>

<option id="hold-the-lock" outcome="rejected">

Hold the read lock for the life of the iterator. A slow consumer would block every commit.

</option>

## Query crates and format 2

The engine form lives in `metastrudel-core::query::engine`, the planner and executor in `metastrudel-query` (which depends only on `metastrudel-core`), and the conformance suite in `metastrudel-query-conformance` (add-query-engine D10).

- motivated_by:: [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0047-query-time-is-a-run-parameter]] {weight: secondary}

The engine form sits in a submodule beside the codec's decoded form so the names do not collide. `metastrudel-ref serve` gains the `query`, `planCheck` and `history` requests; their vectors are format 2 (`testvectors/v2/`), shared with `add-typing`, and the harness accepts formats 1 and 2 and fails on any other. `run_all<S: OpenStore>` runs every `query` requirement test and replays every query vector against a store.

<option id="separate-query-crate" outcome="chosen">

A `metastrudel-query` crate with no store dependency: every store, and the codec, can use the engine without pulling in the others.

</option>

<option id="engine-in-core" outcome="rejected">

Put the planner and executor in `metastrudel-core`. Core would grow the cost model and executor, which the kernel does not need.

</option>

## Engine semantics fit the proofs

`Eval.lean` reads a scope as `Option Scope`, a view without intervals, and a lookup as a filter of the view, so that flattening, commit stability and plan completeness hold as stated (add-query-engine D1).

- motivated_by:: [[tg.md/adr/0010-negation-is-scoped-absence]] {weight: primary}
- motivated_by:: [[tg.md/adr/0046-scopes-do-not-accumulate]] {weight: secondary}
- motivated_by:: [[decisions#Plans are checked, not trusted]] {weight: secondary}

A scope that names no live Context is `none`, which has no members, so a negation under an invalid scope holds and `flatten` keeps meaning. `View g a` maps `observe` over the view, dropping the intervals, so a commit after the view's time leaves the Answers unchanged (`eval_commit_past`). A lookup step reads every visible version of its id, `V.filter (·.id == x)`, as a scan does. `ValidPlan` is defined as `planOk = true`, following the codec's checked definitions. Scope variables of an annotated query are never negation-local (`Annotated.localsFree`), which `scope_flatten` needs.

<option id="option-scope" outcome="chosen">

Read an invalid scope as no members: `flatten` is meaning-preserving for every query.

</option>

<option id="refuse-invalid-scope" outcome="rejected">

Refuse a query whose scope names no live Context. Whether it does depends on the view, so the refusal would move from conversion to evaluation and `flatten` would still need a side condition.

</option>

## Query refusals have a fixed order

A run refuses a query before it opens a view, in one order: an unknown argument, then a Call, then the first unsafe variable, answer variables first and then the goals in order (add-query-engine task 4.1).

- motivated_by:: [[tg.md/adr/0076-safety-is-order-free-and-equality-binds]] {weight: primary}
- motivated_by:: [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] {weight: secondary}

`Query.prepare` in `Plan.lean` annotates the query, instantiates its arguments, then checks Calls and safety on the instantiated query, so an argument can make a query safe. `Goal.unsafeV` mirrors `Goal.safeB` and lists the variables that fail it. A query that fails only because a comparison or a closure type slot is `_` is refused with `unsupported-goal`, since no variable is to blame. The Rust executor must refuse in the same order, because the vectors fix the error each query gets.

<option id="fixed-order" outcome="chosen">

One order, defined in Lean, so a vector names exactly one error.

</option>

<option id="any-error" outcome="rejected">

Let the engine return any applicable error. Vectors would then compare error sets, and a client could not rely on which variable is named.

</option>

## Query vectors cover what the reference decides

Format 2 vectors in `testvectors/v2/query/` and `testvectors/v2/store/` cover the scenarios that a `queries`, `planChecks` or `history` entry decides. Rust tests cover conversion, planner choices, executor behavior and read bounds.

- motivated_by:: [[tg.md/adr/0073-test-vector-format-registry]] {weight: primary}
- motivated_by:: [[decisions#Plans are checked, not trusted]] {weight: secondary}

`QueryVectors.lean` builds each vector from the graphs of `EvalTests.lean`, so a vector and its `#guard` share a GIVEN. The store conformance suite replays the history entries on every store and drops the `queries` and `planChecks` replies before comparing; the query conformance suite (task 11.1) replays those through the engine.

## Query conformance replays refused plans by contrast

The query conformance suite runs a `planChecks` plan only when the reference accepts it; for a refused plan it checks that the engine's own plan differs.

- motivated_by:: [[decisions#Plans are checked, not trusted]] {weight: primary}
- motivated_by:: [[decisions#Query vectors cover what the reference decides]] {weight: secondary}

The engine has no plan checker, and the answers of a refused plan are not a contract, so running one would make an engine detail a test. For an accepted plan the suite runs the vector's plan and the engine's own plan, and both must give the vector's answer set. Answer sets compare as sets: each Answer sorted by variable, the set by text. The requirement tests that read a store live in `metastrudel-query-conformance` with the replay, generic over the store, so a new store runs them with one `run_all::<S>()` call. The tests that need no store stay in `metastrudel-query/tests`.

## Query differential shares the commit generator

The query differential (add-query-engine 10.1) builds its graphs with the M0 commit generator, moved to a shared test module, and its queries from elements of the generated graph.

- motivated_by:: [[decisions#Canonical programs are generated by construction]] {weight: primary}
- motivated_by:: [[decisions#Query conformance replays refused plans by contrast]] {weight: secondary}

Each Match is shaped after a live element, with each slot kept as a term, made a variable or left `_`, so that answer sets are often non-empty; the test fails if fewer than 30% are. A case sends its queries, the engine's plan and a plan from random estimates as `planChecks`, and limited and resumed history scans, in one format 2 request; the replies are compared by the query conformance replay. A divergence prints a format 2 vector, which `cargo xtask save-vector` writes to `testvectors/v2/regressions/`; the query replay reads that folder too.

The reference must answer large cases in reasonable time, so `normalizeAnswers` sorts by `Answer.key` and then drops adjacent duplicates, which is O(n log n). The membership-based `dedup` it replaced hung a 1,000-case run on a case with a very large raw answer list. `Answer.key_inj`, from the prefix-free `termK`, proves the result has no repeats. The reference still enumerates every tuple of a plan before deduplicating, so the test first runs each safe query on the Rust engine with a budget of 20,000 versions and drops a query that exhausts it, such as a cross product of unjoined Matches. It reports the dropped count and fails if more than 10% of safe queries are dropped.

## Safety asks that some order runs every goal

A safe query's flattened body must be runnable by the planner's eligibility closure, and a scoped body is judged with only what the goals around it bind (add-query-engine 10.1).

- motivated_by:: [[tg.md/adr/0076-safety-is-order-free-and-equality-binds]] {weight: primary, since: "2026-12-03"}
- motivated_by:: [[decisions#Query differential shares the commit generator]] {weight: secondary, note: "the differential found both gaps"}

The query differential found two safe queries with no plan. In `Team42 |- (M |- (el _ M Person _ _))` the inner body counted its own binding of M as bound before it. In `M |- (el _ _ Person N _), N |- (el M _ _ _ _)` each scope variable is bound by goals other than its own scope, but only inside the other scope. Lean's `eval` ran a partial canonical plan for them, and `safe_has_plan` was false as stated. `Query.stuck`, in `Eval.lean` next to `Safe`, runs the closure; `Query.safe`, `Safe` and `firstUnsafe` include it, so the theorem keeps its statement. The Rust planner now reports a goal it cannot place as an error instead of dropping it. The history replay refuses a future range before an unsupported pattern, as `historyReply` does; the differential found that too and its vector is in `testvectors/v2/regressions/`.

## A Call is unsafe until M4

In M3 a Call goal is not safe (`SafeGoal`, `Goal.safeB`, Rust `safe`), and a checked scan has its scope variables bound (`accessOk`), so `safe_has_plan` and `scan_pushed_iff` hold as stated (add-query-engine 3.5).

- motivated_by:: [[decisions#Safety asks that some order runs every goal]] {weight: primary}
- motivated_by:: [[decisions#Plans are checked, not trusted]] {weight: secondary}

The proofs found two definitions that disagreed with the planner. `Query.stuck` let a Call through because it waits for no variable, yet the canonical plan never schedules one, so `⟨[], [call p []]⟩` was safe with no valid plan and `eval` gave it an answer. A run already refuses a Call with `call-needs-reasoner` before the safety check, so making it unsafe changes no reply; `add-reasoning` decides when a Call can run. `accessOk` did not ask a scan's scope variables to be bound, while `eligible` did; it now does, which every plan the planner makes already meets.

In Rust, M4 (add-reasoning 7.7) keeps `safe::check` and `prepare` unchanged and adds `check_with` and `prepare_with`: given a reasoner, a Call is safe and binds its argument variables. The Lean `SafeGoal` accepts a Call since add-reasoning-proofs 3.2 ([[decisions#A planned Call reads finite facts]]); `prepare` still refuses one before it asks for safety.

## Views are well-formed for reachable graphs

`view_wf` gives `ViewOk` for the live set of every graph a store reaches through commits (`RunReachable`), not of every `WF` graph (add-query-engine 3.1).

- motivated_by:: [[decisions#Safety asks that some order runs every goal]] {weight: secondary, note: "the same kind of correction to a false statement"}

`WF` accepts a client link `sub_of(sub_of, Membership)`, which turns the prelude link `Signature sub_of Context` into a Membership link whose subject is not a Context, so the statement for `WF` graphs was false; `view_wf_needs_reachability` in `ViewWf.lean` checks that graph in the kernel. The commit rule for prelude ids refuses such a link, so the theorem now assumes reachability. It lives in `ViewWf.lean`, which imports `FastCheck.lean` for `RunReachable`; `memberB_nonctx` keeps taking `ViewOk`. The proof carries its own invariant over `RunReachable` and does not rest on the unproved `commit_preserves_wf`: Membership-typed links keep Context subjects because `memberType` and `contextType` freeze those type families while they have instances, and `Rules.prelude` keeps the 14 prelude link types that `shapeOk` checks first out of the Membership family.

## Compaction is a filter over transaction ends

Compaction to h removes exactly the versions whose transaction interval ended strictly before h; it is a function, not a judgment, and Lean states its laws for graphs a store reaches (add-persistent-stores D1).

- motivated_by:: [[tg.md/adr/0055-compaction-horizon]] {weight: primary}
- motivated_by:: [[concept-model#Assert and retract]] {weight: secondary, note: "retraction closes a version; only compaction removes one"}
- motivated_by:: [[decisions#Views are well-formed for reachable graphs]] {weight: secondary, note: "the same correction: WF constrains only live versions"}

The strict boundary keeps the retracts at h, so `lastTx` survives (`compact_lastTx`) and a history scan starting at the horizon is exact. `WF` constrains only live versions, so the laws about closed versions (`compact_lastTx`, `compact_closed`, `compact_preserves_wf`, `compact_commit_accepts`) are stated for `StoreReachable` graphs, reached from the base by commits and compactions; two WF graphs in `Compaction.lean` show the WF-only statements are false (decided 2026-12-03). `metastrudel-core::kernel::retained` is the Rust twin every store uses.

<option id="strict-filter" outcome="chosen">

Remove a version only when its transaction end is before h.

</option>

<option id="inclusive-filter" outcome="rejected">

Remove versions that ended at or before h. The last commit's retracts could go, losing `lastTx` and the retracts a history scan at h needs.

</option>

<option id="compaction-commit" outcome="rejected">

Compaction as a kernel commit that retracts history. It would take a transaction time and show in views as a change.

</option>

## Register then recheck for views and compaction

A view registers its time, then rechecks the horizon and the pending horizon; compaction publishes a pending horizon before it reads the registry, so neither can miss the other (add-persistent-stores D2).

- motivated_by:: [[tg.md/adr/0055-compaction-horizon]] {weight: primary, note: "the clamp and the amendment on racing"}
- motivated_by:: [[tg.md/adr/0023-bitemporal-time-model]] {weight: secondary}

`horizon` and `pending` are read and written under the registry mutex. Views below a compaction's target wait for it and are then refused; views at or above it never wait. A `loom` model and a `stateright` model check the protocol.

<option id="register-recheck" outcome="chosen">

Register, then re-check against `horizon` and `pending`; compaction clamps to the least registered time.

</option>

<option id="fail-on-open-views" outcome="rejected">

Fail compaction while a view below h is open. A long-running report would stop compaction for good.

</option>

## Kernel judges retained versions only

`WriteTx::snapshot` returns only the retained versions, and `kernel::commit` judges them unchanged apart from fallible reads, so compaction can change a later verdict (add-persistent-stores D3).

- motivated_by:: [[tg.md/adr/0056-kernel-judges-retained-history]] {weight: primary}

This is why `compact_violations_agree` excludes `no-update`, `id-collision` and `key-mark`: those rules read removed versions.

<option id="retained-only" outcome="chosen">

Hide every version `retained(horizon, _)` rejects, even if still on disk.

</option>

<option id="id-ledger" outcome="rejected">

Keep an id ledger beside the graph so compaction never changes a verdict. A second structure for the kernel and Lean to model.

</option>

## Storage faults classified by the first sync

A storage fault before a transaction's first sync is `Applied::No` and leaves the store usable; at or after it, `Applied::Unknown` poisons writes; `Corrupt` never poisons (add-persistent-stores D4).

- motivated_by:: [[tg.md/adr/0058-store-reads-are-fallible]] {weight: primary}
- motivated_by:: [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] {weight: secondary, note: "a scan error ends the run failed"}
- motivated_by:: [[tg.md/adr/0086-corruption-detection-and-recovery]] {weight: secondary}

Views keep answering after a fault because they read through the in-process `last` and `horizon`, which advance only after the storage commit returns.

<option id="classify-by-sync" outcome="chosen">

Classify by where the fault happened; poison only when the outcome is unknown.

</option>

<option id="poison-always" outcome="rejected">

Poison on every storage error. A full disk before any write would need a reopen to recover.

</option>

## One logical table layout for both durable stores

redb and SQLite share one layout: a primary `versions` table of canonical bytes plus CRC32C, six derived indexes, `by_tx` and `commits`, all with fixed-width big-endian keys (add-persistent-stores D5).

- motivated_by:: [[tg.md/adr/0059-on-disk-format-versioning]] {weight: primary}
- motivated_by:: [[tg.md/adr/0072-base-version-on-disk]] {weight: secondary, note: "base in the header"}

Timestamps flip the sign bit so byte order is numeric order. Open reads the file signature, then only `meta`, and checks the header field by field before writing anything; an older `index_set` rebuilds the derived tables.

<option id="canonical-bytes-and-indexes" outcome="chosen">

Canonical storage bytes in one primary table; every index derived and rebuildable.

</option>

<option id="column-per-field" outcome="rejected">

A column per field, as rejected in ADR 0059.

</option>

## Durable when commit returns

Every commit and compaction is one storage transaction synced before it returns (redb `Durability::Immediate`, SQLite WAL with `synchronous = FULL`); in-process `last` advances only after (add-persistent-stores D6).

- motivated_by:: [[tg.md/adr/0085-crash-model-and-synchronous-durability]] {weight: primary}
- motivated_by:: [[constraints#Operating-system durability]] {weight: primary}

Create builds the database at a temporary path, syncs it, renames it and syncs the directory, so a half-created database is never opened.

<option id="synchronous" outcome="chosen">

Sync before commit returns.

</option>

<option id="relaxed" outcome="rejected">

Return before the sync. A third answer to "Durability is declared"; it can come later as a separate setting.

</option>

## Exclusive open locks the database file

Open refuses network file systems, then takes an exclusive `fs4` lock on the main database file's own descriptor before any storage library reads it (add-persistent-stores D7).

- motivated_by:: [[tg.md/adr/0057-one-process-per-database]] {weight: primary}
- motivated_by:: [[constraints#Advisory locks]] {weight: primary}

The lock belongs to the file, so symlinks, hard links and other spellings of the path reach the same lock; a second open in one process fails too.

On macOS an `flock` on the main file conflicts with SQLite's own POSIX locks, in the same process and in others (task 8.1, `tests/locks.rs` of `metastrudel-store-sqlite`). There the SQLite store locks `.metastrudel-<dev>-<inode>.lock` in the database's real directory instead: named by the main file's device and inode, so every spelling of the path that resolves to that directory reaches the same lock. Linux keeps the lock on the main file. The store reads the file signature before it locks, so a file of another kind gets no lock file.

<option id="lock-the-file" outcome="chosen">

`try_lock_exclusive` on the database file itself.

</option>

<option id="lock-file-beside" outcome="rejected">

A `<path>.lock` file. Named by the path string, so two spellings get two locks.

</option>

<option id="library-locks" outcome="rejected">

redb's lock and SQLite's `locking_mode = EXCLUSIVE`. SQLite locks only at the first write, and the two stores would report different errors.

</option>

## Durable conformance suite with a fault layer

Durable stores run `run_all_durable`: the store-agnostic suite plus durability tests driven through a fault-injecting storage layer and a kill-and-reopen harness (add-persistent-stores D8).

- motivated_by:: [[tg.md/adr/0085-crash-model-and-synchronous-durability]] {weight: primary, note: "the power-loss adversary the fault layer plays"}
- motivated_by:: [[constraints#Crash model]] {weight: primary}

The fault layer is a redb `StorageBackend` wrapper and a SQLite VFS shim, each behind its crate's `fault-injection` feature and never in a release build.

`run_all` refuses a store that declares durability, naming `run_all_durable`. That entry point takes a `DurableFixture` (open a database in a directory, the store's `FaultPlan`, header doctoring, primary records), runs the shared store-contract list `run_store_tests` on fresh databases, then the durable tests, so a store crate supplies only its fixture (tasks 6.1, 6.2). The suite's list store doubles as a stub durable store (`tests/durable_stub.rs`) whose databases live in a per-path registry, so reopening keeps them.

The redb store (`metastrudel-store-redb`, task 7.1) is the first real fixture: one file, locked with `fs4` and handed to redb through the store's own `StorageBackend`, its header read through an in-memory overlay so a refusal writes nothing. Commits and compactions are each one `Durability::Immediate` write transaction, and a storage failure counts as applied only if a sync happened. The suite's cost is the kernel checker, so the workspace optimises `metastrudel-core` and `redb` in dev builds: the in-memory suite went from 470 s to 77 s, the redb suite runs in about 210 s.

The durable tests are written against the fixture alone: it opens databases, names the main file, reads and doctors the header and primary records, and empties the indexes. Kill tests re-run the test binary as a child (`METASTRUDEL_DURABLE_CHILD`) that acknowledges each step on stdout. The parent kills it at a seeded moment, and `crash.rs` requires the reopened state to come after a prefix of the script that includes every acknowledgement. The reference prefixes come from a run without kills on the same store, which itself replays the Lean vectors. A test that needs files, children or the fault layer skips with a message, so the stub runs the whole list. `METASTRUDEL_DURABLE_ONLY` picks tests by name.

The redb fault layer (`fault-injection`) keeps every write after the last sync in memory, so it can drop them, keep a seeded subset, or tear the last one. redb refuses every call after an I/O error, so the store reopens it on the same locked file after any failure: a fault with `applied: No` leaves a working store, and views already open keep their snapshot. Freed pages in the middle of the file are only given back by `Database::compact`, which the store runs after a compaction when no view is open.

The SQLite store (`metastrudel-store-sqlite`, tasks 8.1–8.4) keeps the redb store's structure and the same keys in `WITHOUT ROWID` tables. It reads the header without touching the database files: through a read-only `immutable` connection when the `-wal` holds no frames, and from a temporary copy of the main file and the `-wal` when it does, so SQLite's log replay never writes the originals. One writer connection runs each commit and compaction as `BEGIN IMMEDIATE … COMMIT`; views take reader connections from a pool up to `max_readers`. After each write it checkpoints with `TRUNCATE` when no view is open, else with `PASSIVE` once the log passes 64 MiB. A clean close removes the `-wal`, so a `-wal` found at open is reported as `recovered`. A failed fsync is `applied: Unknown`; any other failure is `applied: No`, because SQLite rolls back before the log sync. The database uses `auto_vacuum = INCREMENTAL`, and a compaction with no view open runs `incremental_vacuum` in its own transaction, as the redb store runs `Database::compact`. Its fault layer is a VFS registered under its own name per fixture, wrapping the default VFS. It buffers the writes to the main file and the `-wal` per file until that file's sync, passes the `-shm` through, and after a simulated power loss ignores truncations and deletions too.

<option id="fault-layer" outcome="chosen">

Inject faults below the storage library, including dropped and torn unsynced writes.

</option>

<option id="kill-only" outcome="rejected">

Only kill the process. It never exercises lost or torn writes after a power loss.

</option>

## Retention policy drives background compaction

A retention policy given at open turns into a horizon in a background run that calls the same compaction; its duration rule is measured from the last commit, not the clock (add-persistent-stores D11).

- motivated_by:: [[tg.md/adr/0087-retention-policy]] {weight: primary}
- motivated_by:: [[tg.md/adr/0026-store-isolation]] {weight: secondary, note: "the run takes the writer slot only when free"}

Runs compact in batches (equal to one compaction by `compact_compose`), never make a commit wait at its start, skip when the clock is more than `max_clock_skew` ahead, and are idempotent (`compact_idem`). The default policy keeps everything and starts no thread.

In both durable stores the policy is the code of `metastrudel-store-kv` ([[decisions#Decisions#Durable stores share what does not touch their storage]]). The state lives in an `Arc` shared with one policy thread, which wakes on a one-slot channel each commit signals after `last` advances, and on the store's `Timer` (counted from open, never from the thread's start). The writer slot is free, held (a write transaction or an explicit compaction: a second request gets `WriteBusy`) or held by a policy batch (a request waits). Each batch compacts to the greatest horizon that removes at most `batch_versions` versions, read from the retract entries of `by_tx`, and between batches the run hands the slot to waiting writers. A failed run with `applied: Unknown` ends the thread. `RetentionStatus.runs` counts finished runs, so tests wait on it rather than sleep.

<option id="policy-at-open" outcome="chosen">

A pure target function of clock, policy, horizon and commit times, run in the background.

</option>

<option id="manual-only" outcome="rejected">

Only `compact(h)`. Every deployment would need its own scheduler.

</option>

<option id="policy-in-header" outcome="rejected">

Store the policy in the header. It changes the versioned header, and a policy belongs to a deployment.

</option>

## Durable stores meet the M3 store contract

The durable stores implement M3's streaming and history scans, planner statistics and counters through their indexes and `meta` counts (add-persistent-stores D12).

- motivated_by:: [[decisions#Query vectors cover what the reference decides]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0049-history-scans-on-a-transaction-time-index]] {weight: primary}

History scans read `by_tx` and register their range start in the view registry, so compaction cannot pass them.

The statistics are per-index counts in `meta` (stored versions and distinct values of each index key), changed in the same storage transaction as the commit, compaction or rebuild that changes the index, so a view reads its own snapshot's counts in constant time. A database whose `meta` lacks a count, or holds one that does not parse, has its indexes and counts rebuilt at open (`OpenReport.rebuilt_indexes`); the durable test `statistics_match_the_stored_versions` compares the counts with a full count of the stored versions after commits, retracts, reopen, compaction and rebuild.

<option id="contract-through-indexes" outcome="chosen">

Meet every M3 store requirement through the shared layout.

</option>

<option id="snapshot-reads" outcome="rejected">

Answer scans from a decoded snapshot. It breaks the index bound.

</option>

## Corruption is detected on decode and recovered offline

Every decode checks a CRC32C and re-hashes content ids; corruption is `Corrupt`, never poisons, and is repaired offline by `verify`, `rebuild_indexes` or `export_retained` (add-persistent-stores D13).

- motivated_by:: [[tg.md/adr/0086-corruption-detection-and-recovery]] {weight: primary}

A corrupt retained record stops the commits and compactions that read it until it is repaired ([[tg.md/adr/0092-commits-read-what-they-judge]]).

In the redb store, `verify` recomputes every derived index entry from the primary records that decode and compares both ways, then runs the well-formedness check over the retained versions. `export_retained` creates the new file through the same atomic create, replaces its primary table and header with the source's, and rebuilds the indexes.

<option id="detect-and-export" outcome="chosen">

Checksums on every record and an offline export of what verifies.

</option>

<option id="trust-the-library" outcome="rejected">

Rely on the storage library's own checks. A flipped bit that still decodes would go unnoticed.

</option>

## Base version checked on open

The header records the base version, the hash of the prelude and shipped-vocabulary tables; open refuses a different base, and `upgrade_base` commits the missing reserved Elements (add-persistent-stores D14).

- motivated_by:: [[tg.md/adr/0072-base-version-on-disk]] {weight: primary}

The binary carries its list of base versions, oldest first, so it knows what it can upgrade.

The upgrade writes its commit directly, as create seeds the base, because the kernel refuses reserved ids in a user commit; the commit is at the later of the clock and the last commit plus one, so views before it do not see the new Elements.

<option id="refuse-or-upgrade" outcome="chosen">

Refuse a different base unless the operator runs `upgrade_base`.

</option>

<option id="seed-on-open" outcome="rejected">

Seed missing Elements silently on open, the upgrade-on-open ADR 0059 rejects.

</option>

## Commit preserves well-formedness for reachable graphs

`commit_preserves_wf` is stated for graphs reached from the base through successful commits (`Reachable` in `Cascade.lean`), not for every `WF` graph (decided 2026-12-03).

- motivated_by:: [[decisions#Views are well-formed for reachable graphs]] {weight: primary, note: "the same correction to a false statement"}

`WF` lets two closed versions of a key link share an id with different objects while their subject has never been live, because `noCollisionB` compares only content-addressed versions. A commit that then asserts the subject makes both content-addressed, so the result is not `WF`; `commit_preserves_wf_needs_reachability` in `CommitWfCex.lean` checks that graph. `commitChecked_typedwf` carries `Reachable` in its induction. The proof carries `KInv` (`CommitInv.lean`): versions of one id agree on home, type and link, and on key content when content-addressed, plus the reference and fuel invariants. `commit_preserves_wf_of_inv` keeps `WF ∧ KInv`, and compaction keeps `KInv` (`KInv.sub`), so `Db.inv_commit` holds for store-reachable graphs too.

## Bound names shadow reserved spellings

A name bound by `pi`, `sigma` or a lambda is a variable even when it is spelled like a reserved form, so renaming a binder never changes a program (add-query-codec 3.4).

- motivated_by:: [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]] {weight: primary, note: "one canonical form per program"}

The reserved forms are `el`, `q.atom`, `q.match`, `q.call`, `|-`, `true`, `fail`, `!` and `metastrudel.ref`.

The first `normalize` matched reserved forms before binders, which made `encode_alpha` false (`p A B C :- pi el\ el A B C` was read as an `el` goal, its renamed form refused). A goal or hypothetical-clause head that is a bound variable is `unsupported-construct` in every spelling.

## Codec laws assume no hash collision among nodes

`CollisionFree` says that nodes of an encoding with one content id have the same type, fields and canonical key entries, not only that the encoded Elements have distinct ids (add-query-codec 3.3, decided 2026-12-03).

- motivated_by:: [[decisions#Decode checks each node, then the whole program]] {weight: primary, note: "decode rejects a node whose key links do not hash to its id"}

With the old form, a hash that sent two different `q:Var` nodes to one id merged them under `eraseDups`, kept their key links apart, and made `decode` and `keyHashOk` fail; `CodecTests.lean` keeps that hash (`Hw`) as a regression. `encode_commits` also assumes `CollisionFreeIn g` (an encoded id already in the graph has the same key content: the `Hc` regression), and `retractProgram_commits` assumes `RootUnreferenced` (no live Link of the home outside the program names the root: the `pr1`/`pr2` regression, refused by `key-stable`). `retractProgram` itself is unchanged.

## Datalog IR lowered from the decoded clauses

`Datalog.lean` lowers M2's decoded clauses into a small first-order IR (`DTerm`, `DMatch`, `Lit`, `DClause`); `lower` refuses anything outside the fragment with the first `FragmentReason` of a closed precedence (add-reasoning D1).

- motivated_by:: [[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]] {weight: primary, note: "OrderedSafe walks the body in q:pos order"}
- motivated_by:: [[tg.md/adr/0076-safety-is-order-free-and-equality-binds]] {weight: secondary, note: "X = t binds X"}
- motivated_by:: [[tg.md/adr/0043-one-lean-decoder-and-a-canonical-query-ast]] {weight: secondary, note: "Rust mirrors lower over the canonical AST, never the q: metagraph"}

The reasons are `higher-order`, `hypothetical`, `cut`, `chr` (kept, never produced), `function-symbol`, `unsafe-variable` and `unsafe-head`, in that order, so Rust and `metastrudel-ref` compare them exactly. `q.here` lowers to `DTerm.here`; `>` and `>=` lower as swapped `<` and `=<`. `DMatch` has five `Option` slots, `withSubtypes` and `shape`, because M2's `MatchPat` takes no type parameter.

In `Datalog.lean`, `OrderedSafe` is stated over one left-to-right walk (`walkBody`) that returns the bound set and the variables used before binding; a `not` must already bind the variables it shares with the rest of the clause, and `;` binds what both branches bind. `orderedSafe_check_iff` and `inFragment_check_iff` are proved. `stratify` orders SCCs by the most negations on a path below them and reports a negative cycle in cycle order; `stratify_sound` and `stratify_complete` are stated, with proofs due in task 2.2.

<option id="own-ir" outcome="chosen">

A first-order IR that only fragment clauses reach.

</option>

<option id="m2-ast-directly" outcome="rejected">

Define the semantics over M2's AST. Every theorem would case-split over the higher-order constructors the fragment excludes.

</option>

## Scope-indexed perfect model

A Call means the stratified perfect model indexed by (scope, predicate), evaluated on demand from the goal; `naive`, a total function with structural fuel, is the reference evaluator (add-reasoning D2).

- motivated_by:: [[tg.md/adr/0010-negation-is-scoped-absence]] {weight: primary, note: "stratified negation as scoped absence"}
- motivated_by:: [[tg.md/adr/0046-scopes-do-not-accumulate]] {weight: secondary, note: "M |- G evaluates G in M alone"}
- motivated_by:: [[tg.md/adr/0050-derived-facts-are-not-stored]] {weight: secondary, note: "the per-solve cache unit is one (predicate, scope) pair"}
- motivated_by:: [[concept-model#Scope and absence]] {weight: secondary}

The fact set is `FactSet`, not `Interp`, since M3's `Eval.Interp` is the Prop-level reading; `toInterp` turns it into the scope-indexed `Eval.Interp`. Inside a clause `q.here` is the scope of the Call being evaluated: `ref m` in `ctx m`, and in All a Match slot holding it matches no Element, because All is not an id. Demand changes cost, not answers (`answers_demand`).

<option id="perfect-model" outcome="chosen">

Stratified negation with the perfect model, per (scope, predicate).

</option>

<option id="well-founded" outcome="rejected">

Well-founded semantics. lean-elpi's negation-as-failure does not compute it, so the engines would not agree.

</option>

<option id="scope-as-argument" outcome="rejected">

Scope as an ordinary first argument added by the decoder. Arity would depend on lowering, and `answers_scope_local` would be stated over that encoding.

</option>


Task 1.3 fixed these points in `Datalog/Semantics.lean` and `Datalog/Route.lean`, open for review:

- In scope All, `here` in a Match slot or a predicate Call argument matches nothing; `of here X T` judges in Root; `here |- G` is G.
- A scope that is not a Context has no answers, so `answers_scoped` and `answers_noCall_eq_eval` assume `IsContext s`.
- `ruleBase` reads the observed view `Eval.View g a`, so a past view uses the clauses live then; typing and Matches read `view g a`.
- `clausesOf` returns no clause ids, so a rule base holds (home, clause) pairs and notes name a home and predicate.
- Rust `rule_base` hands the codec each version observed as live, as Lean's `ruleBase` reads `Eval.View`, so a view as of the past keeps the clauses retracted later (found by the vector replay, 7.5).
- Rule-base collection reads each stored clause's head first, through the codec's `clauseHeads` (exported as `metastrudel_heads`, so Rust never reads `q:` Links, ADR 0043). A clause headed by `of` or by another home's predicate is never decoded and never fails a solve; it is skipped with `typing-clause-ignored` or `foreign-clause`, which name its `q:Clause` id. Only a clause of a collected predicate, or one whose head does not read, can fail a solve with `engine` (decided by the user, 2026-12-04).
- `answers_scope_local` also assumes equal active domains, `sub_of` closures and Context sets.
- The active domain is the view's terms plus the rule base's constants; an unstratified rule base gives `naive` no facts (it routes to lean-elpi).
- `plan_preserves_answers_calls` waits for task 2.9, which designs the Call step of a plan.

## Routing per SCC reads the rule base only

An SCC routes to Datalog exactly when it and every SCC below it are in the fragment and stratified, else to lean-elpi; routing never reads data, budgets or past runs (add-reasoning D4).

- motivated_by:: [[tg.md/adr/0015-two-reasoning-engines]] {weight: primary}
- motivated_by:: [[tg.md/adr/0071-of-is-fail-closed-after-m6]] {weight: secondary, note: "the separate external-under-negation check"}

The query body is not routed; it stays with M3's executor, which hands each Call to the reasoner. Router findings are notes from a closed list: the fragment reason, `floundering-risk`, `not-stratified`, `foreign-clause` and `typing-clause-ignored`. Apart from the route, `extUnderNeg` reads the view's Schema and fails a solve with `external-under-negation` when a `not` reaches an `of` whose type has an External refinement.

`route_downward_closed` in `lean/Metastrudel/Datalog/Route.lean` proves that a Datalog SCC depends only on Datalog SCCs. Its proof rests on `rbSCCs_pairwise`: the rule base's components are disjoint because reachability over any edge list is exact at the fuel `rbSCCs` uses, so `sccs` needs no change.

## One Reasoner trait over both engines

Both engines implement `Reasoner::solve`, which returns the deduplicated answer set with an `Outcome` and the steps used; `RoutedReasoner` in the new `metastrudel-engine` crate routes SCCs between them (add-reasoning D5).

- motivated_by:: [[constraints#Crate dependency rule]] {weight: primary, note: "Outcome and cmp move to metastrudel-core; Codec and Typer arrive as trait objects"}
- motivated_by:: [[tg.md/adr/0074-budgets-across-engines]] {weight: secondary, note: "one shared BudgetMeter"}
- motivated_by:: [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] {weight: secondary}

A `CallHandler` serves lean-elpi's `metastrudel.call` from a per-solve cache keyed by (predicate, scope). A `CallFailure` makes the host predicate raise an error, never return zero rows. The view bound is `ReadView + Sync`, since host predicates read it from a Lean worker.

<option id="answer-set" outcome="chosen">

Return a finished answer set.

</option>

<option id="lazy-stream" outcome="rejected">

A lazy stream of answers. Datalog produces relations, and a stream across the Lean boundary would hold a worker between pulls; `max_answers` covers "first n".

</option>

Shipped in `metastrudel_core::reason` (add-reasoning 4.1): `Outcome` and `cmp` live in `metastrudel_core::query::engine` so the reasoning crates need only the core, and `metastrudel-query` re-exports them. The core reads no clock: `BudgetMeter::expired(now)` takes the time from the caller. `metastrudel_types::ViewTyper` is the view-based `Typer`, one per solve.

`metastrudel-engine`'s `RoutedReasoner` (add-reasoning 7.1) routes on the whole rule base and solves the goal's SCC on its engine: a Datalog SCC runs on the Datalog part of the rule base only, which by `route_downward_closed` calls no lean-elpi SCC. The lean-elpi engine plugs in through a `LeanElpiEngine` trait that takes a per-solve `CallHandler`; `DatalogCalls` serves `metastrudel.call` from a (predicate, scope) cache on the caller's `BudgetMeter`, and never answers an unfinished relation as empty. Until lean-elpi is built, a goal whose SCC routes to it fails with `engine`, naming the SCC. A `ViewTyper` is built per solve.

## Semi-naive Datalog engine returns no partial relation

`metastrudel-reason-datalog` evaluates each stratum semi-naively over the demanded (predicate, scope) pairs, and returns no answers when a solve is exhausted, cancelled or failed (add-reasoning D6).

- motivated_by:: [[decisions#Scope-indexed perfect model]] {weight: primary, note: "a negation above an unfinished stratum would accept wrong answers"}
- motivated_by:: [[tg.md/adr/0074-budgets-across-engines]] {weight: secondary, note: "step units and check intervals"}

Matches become `ReadView::scan` calls with `member_of` set to the current scope. The engine uses the same `lower` as the reference and is tested against `naive` rather than modelled in Lean.

<option id="no-partial" outcome="chosen">

Return nothing on interruption.

</option>

<option id="partial-relation" outcome="rejected">

Return the partial relation, as lean-elpi does. A negation above an unfinished stratum would accept answers the complete run rejects.

</option>

Shipped in add-reasoning 5.1: demand is decided at run time (a pair is evaluated when a Call reads it, scope variables once bound), a subset of Lean's static `demanded`, equal in answers by `answers_demand`. Steps are rule firings, versions received (gets, membership and `sub_of` reads included) and `Typer` calls; answers hold one Term per goal argument, as Lean's `goalClause` does. The `Typer` and the External-under-negation check are injected at construction, since the crate depends on the core only. Until `RoutedReasoner` exists, a rule base with an SCC routed to lean-elpi is refused with `engine`.

The differential (add-reasoning 5.2) runs its 1,000 cases in parallel threads, each with its own `serve` process, without proptest shrinking: the reference's `naive` takes up to minutes on a case, so a failure prints the case's rule texts, a `VECTOR:` line and a replayable `CHOICES:` line instead. The feature tally asserts coverage only at the full case count.

## lean-elpi reached through host predicates

lean-elpi runs compiled rule bases in-process; stored facts, Datalog relations and comparisons reach it through host predicates declared with `Elpi.Host.declareHost` (add-reasoning D7).

- motivated_by:: [[constraints#lean-elpi platform]] {weight: primary, note: "only Elpi.Host; declareHost, HostFn and runSliceIO are proposed upstream"}
- motivated_by:: [[tg.md/adr/0052-host-predicates-in-sliced-runs]] {weight: primary}
- motivated_by:: [[tg.md/adr/0079-lean-elpi-program-encoding]] {weight: primary, note: "toRunnable"}
- motivated_by:: [[constraints#lean-elpi literal set]] {weight: secondary, note: "termOfValue emits normal form"}

`toRunnable` gives every rule-defined predicate the scope as an extra first argument, compiles `M |- G` without `=>`, and turns Calls routed to Datalog and every Call of `of` into `metastrudel.call`. The Rust side clamps the last slice to `min(slice, limit − used)`, so slice size changes nothing. In `metastrudel-ref` the same host predicates are Lean functions over `naive` and `ofB`.

The Lean worker reaches the Rust view through one C callback per solve (`metastrudel_host_call`, `externBackend` in `Elpi/Builtins.lean`): a request of a kind byte and bytes (scan, get, member, call), an answer of `[status][body]` with status 0 a body, 1 a store fault and 2 an error. `host_callback` in `metastrudel-reason-elpi` checks cancellation and the deadline at every call, charges each version to the budget, catches panics, and records why a solve failed, so that a store fault ends it `failed`, a nested exhaustion or cancellation ends it with that outcome (never an empty relation), a panic is `host`, an unbound scope is `scope-unbound` and anything else `engine`. The wait for a worker is covered by `Pool::run_until`, which withdraws a queued job at the deadline. A reasoner can be `forced` to run every clause on lean-elpi, which is how the agreement law is tested; a checker's own clauses (`RuleBase::from_clauses`) travel as a fifth payload of `metastrudel_solve_start`, and `startLF`/`solveLF` solve an LF goal with host judgments and report the proof term and its leaves.

<option id="host-predicates" outcome="chosen">

Read facts per Match through `metastrudel.scan` and friends.

</option>

<option id="bulk-load-facts" outcome="rejected">

Load the scoped facts with `Host.addFacts` before each solve. It copies the whole scope per query; it stays the way snapshots are loaded for tests and offline checks.

</option>

## Comparisons use M3's cmp in both engines

`=`, `!=`, `<` and `=<` mean exactly M3's `Eval.cmp`: `<` and `=<` hold only between Values of one Primitive, and lean-elpi's native `<` is never used (add-reasoning D9).

- motivated_by:: [[constraints#lean-elpi literal set]] {weight: primary, note: "tagged Values would not compare by value"}
- motivated_by:: [[tg.md/adr/0076-safety-is-order-free-and-equality-binds]] {weight: secondary, note: "X = t binds in rules as in query bodies"}

`Datalog.lean` and `Elpi/Builtins.lean` call the same `cmp`, and the Rust `cmp` moves to `metastrudel-core::query::engine`, so the engines cannot differ.

<option id="m3-cmp" outcome="chosen">

M3's `cmp`, false across Primitives and on ids.

</option>

<option id="kernel-total-order" outcome="rejected">

The kernel's total order on `Value`. A Call-free goal would compare differently in a clause and a query, and `answers_noCall_eq_eval` would be false.

</option>

## One Budget and a closed error list

A solve has one Budget (steps, deadline, answers, versions) with per-engine step units; errors are a closed list, and a store fault ends a solve `failed`, never as an error (add-reasoning D10).

- motivated_by:: [[tg.md/adr/0074-budgets-across-engines]] {weight: primary}
- motivated_by:: [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] {weight: primary, note: "failed, cancelled, exhausted, truncated, complete"}
- motivated_by:: [[tg.md/adr/0058-store-reads-are-fallible]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]] {weight: secondary, note: "an undecodable stored clause is engine, deterministic in the data"}

A Datalog step is a derived tuple, a version received or a `Typer` call; a lean-elpi step is a fuel unit. Defaults: 1,000,000 steps, 10,000,000 versions, slices of 10,000. The errors are `unknown-predicate`, `arity`, `non-ground-answer`, `scope-unbound`, `external-under-negation`, `engine`, `host` and `runtime`. A stored clause of the rule base that does not decode fails the solve with `engine`, carrying the `CodecError` code and the clause id.

<option id="shared-meter" outcome="chosen">

Nested work draws on the enclosing `BudgetMeter`; M6 sizes each obligation's Budget.

</option>

<option id="commit-budget" outcome="rejected">

The predesign's separate `elpi_commit_budget_steps`. Dropped.

</option>

## The builtin of is M1's Typed

`of` is M1's `Typed` under `holdsNone`, judged in the Call's scope (Root for All); it has no case list of its own, and no stored clause extends it (add-reasoning D13).

- motivated_by:: [[tg.md/adr/0007-one-declared-type]] {weight: primary, note: "one typing judgment for checker and queries"}
- motivated_by:: [[concept-model#Declared and derived types]] {weight: primary}
- motivated_by:: [[tg.md/adr/0039-external-refinements-fail-closed]] {weight: primary}
- motivated_by:: [[tg.md/adr/0060-commit-mode-fails-closed]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0071-of-is-fail-closed-after-m6]] {weight: primary}
- motivated_by:: [[tg.md/adr/0091-typing-in-scope-all-is-typing-in-root]] {weight: secondary}

`ofB` is `isContextB` and `typedB holdsNone` with the scope's Context as both M and carrier. Fail-closed holds for positive occurrences only, so a `not` reaching an `of` with an External refinement is refused (`external-under-negation`). In Rust, `metastrudel-types` adds a view-based `Typer` with an explicit `ExtJudgment`; `of` is a leaf SCC routed to Datalog.

<option id="m1-typed" outcome="chosen">

Define `of` from M1's `Typed` and `typedB`.

</option>

<option id="m4-only-of" outcome="rejected">

An M4-only `of` (members, declared type, `sub_of`), extended later. Queries and the FastChecker would disagree until then.

</option>

<option id="members-only" outcome="rejected">

Require x to be a member of the scope. M1 types endpoints outside M, so `of` would disagree with the checker.

</option>

<option id="holds-all" outcome="rejected">

Judge External predicates as holding. A query has nothing to defer to, so it would fail open.

</option>

<option id="typedb-in-elpi" outcome="rejected">

Evaluate `of` inside lean-elpi with `typedB`. The whole present set would be copied into Lean per solve.

</option>

## The reference answers solves on Datalog, and on lean-elpi in serve

`metastrudel-ref serve` answers a format 1 `solves` entry with the rule base, routes, strata and notes, then evaluates it: on Datalog (`naive`) when every SCC routes there, on lean-elpi with Lean host functions otherwise (add-reasoning 3.1, 3.4).

The generated vectors say `not-run` for an SCC that routes to lean-elpi; `serve` runs it (`solveAtIO`): scans, `get` and `member` read the graph, `metastrudel.call` and `of` are `naive` and `ofB`, so a mixed rule base is judged with no Rust in the loop.

- motivated_by:: [[decisions#Scope-indexed perfect model]] {weight: primary, note: "naive over the demanded pairs is what the reference runs"}
- motivated_by:: [[decisions#Routing per SCC reads the rule base only]] {weight: primary}
- motivated_by:: [[tg.md/adr/0073-test-vector-format-registry]] {weight: secondary, note: "solve is a format 1 request kind"}

`Datalog/Solve.lean` replays the request's commits from the prelude, reads the rule base with `ruleBase` from the resolved view, and replies under `solves.<name>`. The goal is one Call; its answer tuples hold one Term per argument, so a `q.here` argument in All drops every tuple, and vectors wrap such goals in a clause. `unknown-predicate` is checked on the goal's predicate only, `arity` against its clauses, and `external-under-negation` before evaluation. Steps are the derived tuples of `naive`, which is informational: Datalog step counts are not replayable across engines. `not-run` is a reference-only value, outside the run outcomes, kept for the pure `runAll` that writes vectors; its reply lists the SCCs under `notRun` and has no `answers`. The `serve` reply runs those SCCs and carries the outcome (`complete` when the search ends, `exhausted` at the step limit), the steps used and the answers. A program lean-elpi cannot load (a function symbol, say) stays `not-run` with its analysis intact and a `notRunReason`, so the routing differential still reads routes, strata and notes; and since `serve` honours the request's `stepLimit` (default 1,000,000,000), a step limit of 0 asks for the analysis alone (routes, strata, notes), nothing evaluated, which the routing differential uses.

<option id="not-run" outcome="chosen">

Reply with the routes and notes, outcome `not-run` and no answers, when an SCC routes to lean-elpi.

</option>

<option id="force-datalog" outcome="rejected">

Evaluate every lowerable clause with `naive` regardless of its route. It would give answers lean-elpi may not give (an unstratified rule base has no perfect model), and vectors would claim answers the agreement law does not promise.

</option>

## The reasoning tests compare the engines with each other and with the reference

The two engines, the router and the reference are tested against one another, not only against fixed vectors (add-reasoning 7.2 to 7.5, 7.7, 8.2).

- motivated_by:: [[decisions#One Reasoner trait over both engines]] {weight: primary, note: "the agreement law: equal answers wherever lean-elpi terminates"}
- motivated_by:: [[decisions#lean-elpi reached through host predicates]] {weight: secondary}

`reasoning_agreement.rs` solves 1,000 generated stratified fragment rule bases on acyclic and cyclic data on Datalog and with every SCC forced to lean-elpi (equal answer sets when lean-elpi completes, a subset when it is exhausted, at least half completing), and 500 generated mixed programs routed against all-on-lean-elpi. `reasoning_vectors.rs` replays the 45 vectors on lean-elpi too, and on the vectors the reference does not run. `query_calls_differential.rs` compares a query body with Calls run by the executor (one solve per (Call, scope), joined) with the reference's answers for the same body as one rule. `reference_elpi.rs` compares a mixed rule base solved by `metastrudel-ref serve` with `RoutedReasoner`. `route_differential.rs` compares the rule base, routes, strata and notes of 1,000 generated rule bases with the reference. `concurrency.rs` covers cancellation, 16 solves on 4 workers, the reserved worker, a deadline during the wait for a worker, a panicking view, a store fault and slice-size independence. Its tests share one pool, so a solve may wait for a worker: a test that needs a running solve waits for its first step (or retries with a longer deadline), never for a fixed time. `errors.rs` has one test per error kind of the lean-elpi reasoner. A step limit is the cost control: exhausted cases cost about the square of the limit in time, so the proptests use 10,000 steps, the figure the spec's own scenario names.

<option id="differential-against-the-reference" outcome="chosen">

Test every behaviour two ways: engine against engine, and engine against the Lean reference, with a coverage floor asserted in each generated run.

</option>

<option id="vectors-only" outcome="rejected">

Replay fixed vectors only. The corpus is small and written by hand: it did not find the `of` arity mismatch between the Lean host call and the Rust handler, or `q.here` in All raising an error on lean-elpi, which the generated and replayed cases did.

</option>

## Reasoning vectors cover what the Datalog reference decides

Format 1 vectors in `testvectors/v1/reasoning/` cover the reasoning scenarios whose THEN a solve reply decides: rule base, routes, strata, notes, error or answer set (add-reasoning 3.2).

- motivated_by:: [[decisions#The reference answers solves on Datalog, and on lean-elpi in serve]] {weight: primary}
- motivated_by:: [[decisions#Query vectors cover what the reference decides]] {weight: secondary, note: "the same split between vectors and Rust tests"}

`ReasonVectors.lean` commits a schema at 100, the data at 200 and the rule set, encoded by the codec from source text, at 300. Scenarios that need a lean-elpi answer, a Rust engine property, a hand-built view with an External refinement, or two evaluators compared have no vector. The codec refuses to decode a clause whose head is not a local predicate of its home, so no committed graph yields the `foreign-clause` or `typing-clause-ignored` notes; such a clause in a library fails every solve over that library with `engine`. The store conformance replay drops the `solves` replies before comparing.

## Small-scope check of the Datalog semantics

`metastrudel-ref check-small --reasoning` checks `naive` on every rule base of at most 4 clauses from 16 templates over 3 unary predicates and every graph of at most 6 client elements (add-reasoning 3.3).

- motivated_by:: [[decisions#Scope-indexed perfect model]] {weight: primary, note: "closed under tp, least per stratum, equal to evalSCCs"}

A stratum's part of the model is compared with every closed subset of it when it holds at most 10 facts, else with every subset missing one fact; with `tp_monotone` that makes it the least model. `--neg-reads-current` runs the checks on a mutant whose `not` reads the current stratum, and must fail. The run takes about half a minute.

## A Call in a query runs as one solve per Call and scope

M3's executor answers a Call with one solve per (Call, scope), with the Call's variables unbound and its constants kept, joined into the run by argument position (add-reasoning 7.7, design D14).

- motivated_by:: [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] {weight: primary, note: "a solve that is not complete ends the run with the composed outcome"}
- motivated_by:: [[tg.md/adr/0074-budgets-across-engines]] {weight: primary, note: "solves draw on the run's BudgetMeter"}
- motivated_by:: [[decisions#One Reasoner trait over both engines]] {weight: secondary}

The reasoner reaches `metastrudel-query` as `RunOptions::reasoning` (a `Reasoner`, a `Codec` and an optional External check), so the query crate depends on no reasoner; without it a Call is refused as in M3 (`call-needs-reasoner`). The planner runs a Call whose variables are all bound as a filter as soon as its scope is known, and otherwise prefers Matches. Because the solve does not depend on what the run has bound, it is cached by (predicate, arguments as written, scope). Any solve that is not complete ends the run at once, positive or under `not`, since Datalog returns no partial relation. The External-under-negation check runs before the first Answer. A reasoning error ends the run with `Run::error()`.

Open: rule-base collection and the `ViewTyper` snapshot are not yet charged to the run's meter, and the Lean side (`Plan.lean` over a scope-indexed interpretation, task 2.9) does not exist, so the query differential does not yet cover Calls.

## Supplied clauses join the rule base as if stored

A solve and a run may take supplied clauses, decoded clauses in no view, which rule-base collection merges with the view's as one rule base (add-reasoning 7.8, front-end interfaces A9 and A10).

- motivated_by:: [[tg.md/adr/0089-front-end-queries-run-unstored]] {weight: primary, note: "a front-end's Compiled program runs without a commit"}
- motivated_by:: [[decisions#A Call in a query runs as one solve per Call and scope]] {weight: secondary}

`rule_base_with` (Rust) and `ruleBaseVWith` (Lean) treat a predicate that is no stored `q:Pred` but heads a supplied clause as homed with its first supplied clause. A predicate's clauses are its stored ones, then its supplied ones homed with it. A supplied clause homed elsewhere, or headed by `of`, is skipped with the router's note and named by the id `0`, since it has no stored id. `RunOptions::reasoning.supplied` passes the clauses to every Call's solve. The differential `supplied_equals_stored` checks that a solve over the data alone with the stored rule base's clauses supplied equals the solve over the store that holds them. lean-elpi receives a rule base's stored Elements, not its supplied clauses, so a supplied clause routed to lean-elpi waits for section 6.

## Front-ends translate into DSL programs

A SPARQL or Cypher query compiles by a pure Lean `translate` into a Compiled query: a DSL program, its result shape and its request modifiers (add-query-frontends D1).

- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {weight: primary}
- motivated_by:: [[tg.md/adr/0016-one-language-one-stored-form]] {weight: primary, note: "one stored form, one semantics"}
- motivated_by:: [[constraints#Constraints#lean-elpi trust boundary]] {weight: secondary, note: "verified claims stop at the codec, so a front-end reaches the codec rather than bypassing it"}
- motivated_by:: [[concept-model#Concept model#Stored queries]] {weight: secondary}

`compile src home` applies the M2 encoder to the program and keeps the shape and modifiers; `compile_eq_encode` pins that there is no second encoder. The DSL text of a Compiled query is the M2 printer applied to its program. Every predicate name in the program is `auxName` of its own clauses. The requirement "Front-ends translate into the DSL" states it.

<option id="translate-to-dsl" outcome="chosen">

Translate into a `Query.Program` and store it, on request, through the M2 encoder.

</option>

<option id="emit-q-elements" outcome="rejected">

Emit `q:` Elements directly: a second encoder with its own id obligations.

</option>

<option id="translate-in-rust" outcome="rejected">

Translate in Rust: the translation would be implemented in Rust and specified in Lean, linked only by a differential test.

</option>

## Lean holds the whole front-end

Lexers, parsers, printers, `translate`, `lift`, the projections and the reference evaluators are total Lean functions in `Metastrudel/Frontend/`; Rust only marshals byte buffers (add-query-frontends D2).

- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary, note: "the translation that runs is the one the theorems are about"}
- motivated_by:: [[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]] {weight: secondary, note: "Rust builds the name table from q:Name atoms, Lean stays pure"}
- motivated_by:: [[decisions#Front-ends translate into DSL programs]] {weight: secondary}

`Export.lean` exposes `metastrudel_frontend_compile`, `metastrudel_frontend_render`, `metastrudel_frontend_assemble` and `metastrudel_frontend_print` (parse then print, for the print-then-parse proptest). A Lean pass collects the names a query uses, Rust looks up their `q:Name` atoms in the view, and Lean translates with the resulting table. `metastrudel-frontends` depends only on `metastrudel-core`, `metastrudel-codec` and `metastrudel-lean-sys`, checked by `scripts/check-reasoner-deps.sh`.

<option id="lean-front-end" outcome="chosen">

One grammar and one translation, in Lean, reached through the codec's ABI.

</option>

<option id="rust-parser" outcome="deferred">

A pure-Rust parser beside the Lean one, behind the same trait and tested differentially; deferred until a benchmark shows the need.

</option>

## Optional parts compile to bound flags and Kleene filters

The entry predicate carries a Bool flag and a Term per projected variable; each optional part becomes `left_i`, `opt_i` and `ex_i` clauses, and filters become negation-free goals T(φ) and F(φ) (add-query-frontends D5).

- motivated_by:: [[tg.md/adr/0069-optional-patterns-compile-to-binding-shapes]] {weight: primary}
- motivated_by:: [[tg.md/adr/0010-negation-is-scoped-absence]] {weight: secondary, note: "an optional part with no match is not of its shared variables"}
- motivated_by:: [[tg.md/adr/0009-closed-primitives]] {weight: secondary, note: "no null Value; the filler under a false flag is never compared"}
- motivated_by:: [[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]] {weight: secondary, note: "positive goals first, then comparisons, then negations"}

A filter inside an optional part belongs to its condition, and the shared variables S include the outer variables it uses. A variable that may be unbound is guarded by `B = true` before any Match or Call. Well-designedness is required, and a possibly unbound variable may not reach `EXISTS`, `NOT EXISTS`, `MINUS` or a path predicate. `kleene_sound` and `translate_guarded` carry the requirements "Filters use three-valued logic" and "Optional patterns compile to presence masks".

<option id="flags-per-variable" outcome="chosen">

One entry predicate with a flag per projected variable: linear in the number of optional parts.

</option>

<option id="predicate-per-mask" outcome="rejected">

One entry predicate per presence mask: exponential in the number of optional parts.

</option>

## Front-end answers are sets with request modifiers

The rows of a front-end query are the Answers of its entry predicate as a set; ordering, offset and limit are request modifiers applied after the run and never stored (add-query-frontends D6).

- motivated_by:: [[tg.md/adr/0067-front-end-answers-are-sets]] {weight: primary}
- motivated_by:: [[tg.md/adr/0045-query-answers-are-sets]] {weight: secondary}

`resultOrder` compares the sort keys, then every column in order, with `none < ref < value` for SPARQL and `ref < value < none` for Cypher, ids as unsigned integers and Values by the kernel order; `resultOrder_total` makes sorting and slicing deterministic. Without `ORDER BY`, `OFFSET` o with `LIMIT` k sets the run's answer limit to o + k, and the slice is taken as the Answers arrive; `run_compiled` then returns the kept rows in whole-row order. Only a complete run, or one truncated at a limit the front-end set, returns rows; any other outcome is a run error.

<option id="modifiers-in-request" outcome="chosen">

Modifiers belong to the request, so two queries that differ only in `LIMIT` share a stored id.

</option>

<option id="bag-semantics" outcome="rejected">

Bag semantics with stored modifiers: needs a second query semantics beside M3's sets.

</option>

## Printing back recognises the translation's image

A Compiled query is rendered by reading its program back into a source query and compiling that again: a text is returned only if it gives the same Compiled query. Otherwise rendering fails with `not-expressible` (add-query-frontends D9).

- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {weight: primary, note: "the stored form stays the DSL; printing back is a view of it"}
- motivated_by:: [[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]] {weight: secondary, note: "render prints names from q:Name atoms"}

`renderFor_compile` (`lean/Metastrudel/Frontend/Bridge.lean`) proves that program, shape and modifiers all come back for every text that is returned. That a text is found for every translated query is not proved, and does not hold for some queries, such as SPARQL ones with nested unions; those are refused with no construct named. The corpora are covered. The check needs the home, because definition ids are hashes that include it, so a render request carries it. A column is stored by its position, because the variable number it held before also depended on text that leaves no trace in the program. A program outside the image names `recursion`, `pi`, `hypothetical`, `cut` or `non-flag-entry`. The requirements "Printing back" and "A query with no text found is refused" state it.

<option id="lift-image" outcome="chosen">

Recognise the shapes D5 produces, rebuild a normalised source AST, and accept it only if it compiles to the same query.

</option>

<option id="general-decompiler" outcome="rejected">

Decompile any DSL program into SPARQL or Cypher: most programs (recursion, `pi`, hypothetical clauses) have no source form.

</option>

## Front-end queries run as a supplied rule base

A run passes the Compiled program as supplied clauses to the engines and runs one query clause that Calls the entry predicate; nothing is committed, and storing is a separate request (add-query-frontends D12).

- motivated_by:: [[tg.md/adr/0089-front-end-queries-run-unstored]] {weight: primary}
- motivated_by:: [[decisions#Supplied clauses join the rule base as if stored]] {weight: primary, note: "interfaces A9 and A10"}
- motivated_by:: [[tg.md/adr/0047-query-time-is-a-run-parameter]] {weight: secondary, note: "a run as of an earlier time still sees the program"}

The query clause `q(B1, V1, …, Bn, Vn) :- entry(B1, V1, …, Bn, Vn)` has only variables in its head, so M3's accepted query form holds; union branches put constants in the heads of supplied clauses. `store_compiled(compiled, home)` commits the `q:` metagraph through the M2 encoder, with the auxiliary predicates homed with the entry. Hashed predicate names keep them private, the requirement "Auxiliary predicates are private to their query".

The run runs on the router's choice by default. `FrontendRunOptions::lean_elpi` forces every component onto lean-elpi (`RoutedReasoner::forced_lean_elpi`; the supplied clauses travel as the fifth payload of the solve, and only `of` and stored predicates are reached through `metastrudel.call`), so the outcome rules of ADR 0075 (budgets, store faults) are tested on both engines. The options also carry the request's step, version and answer limits, its `deadline` and its `cancel` token, passed on to the run.

<option id="run-unstored" outcome="chosen">

Run the program as a supplied rule base: reads stay reads, and time travel sees the program.

</option>

<option id="commit-then-run" outcome="rejected">

Commit, then run: every read becomes a write, and a run as of an earlier time cannot see the program.

</option>

## Front-end common definitions fix three open readings

`Metastrudel/Frontend/` reads three points design D5–D8 leave open: union branches in well-designedness, what an auxiliary name hashes, and the rows the result order is total on (add-query-frontends 2.3, 2.5, 2.6).

- motivated_by:: [[tg.md/adr/0069-optional-patterns-compile-to-binding-shapes]] {weight: primary, note: "well-designedness and absence patterns"}
- motivated_by:: [[tg.md/adr/0089-front-end-queries-run-unstored]] {weight: primary, note: "auxiliary names hash their own clauses"}
- motivated_by:: [[tg.md/adr/0067-front-end-answers-are-sets]] {weight: secondary, note: "the result order is total"}
- motivated_by:: [[decisions#Optional parts compile to bound flags and Kleene filters]] {weight: secondary}

`WellDesigned` checks each `UNION` branch with the context of the union, as Pérez et al. do for their union normal form, so a variable shared only between two branches is no fault. Occurrences in `EXISTS`, `NOT EXISTS` and on the right of `MINUS` do not count, like filter occurrences; a possibly unbound variable there is `optional-var-in-absence` instead. A `not-well-designed` fault blames the outside occurrence, which for an optional part is its `OPTIONAL` keyword.

`auxName` hashes the wire encoding (`Wire.encProg`) of the clauses with the head predicate replaced by a placeholder id `0`, under a domain separator, and spells the name `aux.` plus 32 hex digits; `auxName_private` assumes no hash collision between the two definitions compared, since `hashToId ∘ H` is never injective. `resultOrder_total` holds on rows whose Values are within the kernel bounds, because two unnormalised Decs can compare equal.

## SPARQL parser stops at an excluded construct

The Lean SPARQL parser steps over excluded constructs it can skip and stops at the others, so an excluded construct is never `syntax`; limits are faults of the phase that measures them (add-query-frontends 3.1).

- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {weight: primary, note: "closed subset, precise errors"}
- motivated_by:: [[decisions#Lean holds the whole front-end]] {weight: secondary, note: "total parser"}

A path modifier, `FROM`, a variable class and `OPTIONAL` inside `MINUS` are recorded and parsing goes on; at any other excluded construct the parser stops, and the result is the construct faults recorded up to and including it. A syntax fault after that point is then not seen. The parser is total by a fuel of eight times the token count; running out, or nesting deeper than the depth limit, is the `depth` limit in phase 1, with the source-size limit checked before lexing. Phase 5 measures the optional-part and union-branch limits; the program-clause limit is measured by translation, after phase 5. Value classes come with the name table (`Env.valueClasses`, every Primitive included), since a refined value type is not visible in the table's declared type.

## SPARQL translation names its predicates from the home and keeps the optional part's left side

`Sparql.translate H h env q` takes the hash and the home because an auxiliary predicate's id is `auxPred H h`; `Compiled` carries the `locals` the M2 encoder needs, and `compile` is that encoder and nothing else (add-query-frontends 3.2).

- motivated_by:: [[tg.md/adr/0089-front-end-queries-run-unstored]] {weight: primary, note: "names hash the predicate's own clauses, bottom-up"}
- motivated_by:: [[decisions#Optional parts compile to bound flags and Kleene filters]] {weight: secondary}
- motivated_by:: [[decisions#Front-ends translate into DSL programs]] {weight: secondary}

`translate` is total by fuel, computed from the query (`fuelOf`, the calls its nesting needs), so no accepted query runs out of it and the proofs of 3.3 are inductions on it. Definitions are created callee-first, which lets `nameDefs` replace placeholder ids by the ids already assigned, renumber each clause by binding order and hash it. An optional part adds `left_i`, `ex_i` and `opt_i`, with S the variables of the enclosing pattern that the part mentions; the enclosing clause keeps the left side's own goals and then calls `opt_i`, so the variables of the left side outside S stay bound, which the design's `left_i(S), opt_i(...)` form would lose. Goals are ordered positive, comparison, negation in every clause. A union gives its variables a flag when some branch leaves one unbound. When a variable the outside already binds is left unbound by some branch, the left side goes into every branch clause and the union's arguments carry all in-scope variables with their flags, so that branch keeps the outside's value as SPARQL's compatible join does (the golden query `?x ms:p ?y . { ?x ms:q ?y } UNION { ?x ms:r ?w }`). Known gap for the proofs: the source variable names (`q:hints`) are dropped from `Compiled`.

A nested group is translated as SPARQL evaluates it: on its own, then joined with what is outside (2026-12-23). A `UNION` branch, a `MINUS` group and a `GRAPH` group start from no goals and an empty environment. The patterns of an `OPTIONAL` part do too, and `joinLeft` joins them with the rows on the left; its filters are the one place the left side is visible, so they are translated over the joined rows. An `EXISTS` group reads the solution it is tested on. It starts from a call of a `left` definition that binds that solution (`readsOuter`), unless it has only triple patterns and filters and is certain to bind every variable it shares with the outside; then it is a definition of its own over those variables (`sharedBound`). An optional part inside it is dropped only when no filter uses its variables and no later pattern uses one it may be the first to bind (`dropFrom`).

This replaces the scheme of 2026-12-21, which put the outer goals into a `GRAPH` definition under `within q.here`: `q.here` is the innermost scope, so those goals ran in the named graph. It also passed the whole outside environment to every nested group, which gave wrong rows for accepted queries.

A variable that a `UNION` may leave unbound is never joined through its filler. When a later element binds it, `trElts` makes the goals so far a definition and translates the element once per way to bind those variables (`presence`): bound, with the flag tested `true`, or unbound, with the variable gone from the environment and the definition called with a fresh variable in its place (`envArgsSub`). `unionCore` joins the results. When a union branch or a `GRAPH` group is the side that may leave the variable unbound, `unionCore` makes that branch a definition and calls it once per way; a `MINUS` gets one definition per way. No goal is ever renamed, so the coverage proof needs no injectivity of the variable table. The cost is two clauses per such variable, multiplied over them, and the clause limit bounds it.

Earlier versions passed outside goals and variables into nested groups (`pre`, `own`) and gave wrong rows three times: for a `UNION` inside `GRAPH` inside `EXISTS`, for a nested `OPTIONAL` that read an outside value too early, and for an optional part of an `EXISTS` group that a later pattern needs. The proofs of add-query-frontends-proofs found each of them, and `DiffTests` has the queries. Only the Cypher front end still uses `closeWith`, for the property accesses of a path predicate.

The fragment, ordered-safety and non-recursion properties of a translation are checked by `#guard` on the golden queries and the accepted corpus (`TranslateTests.safeProgram`); `sparql_translate_fragment`, `sparql_translate_nonrecursive` and `sparql_translate_rename` and `translate_guarded` are proved.

Stage 1 of 3.3 is proved in `Frontend/Sparql/Safety.lean`: a body of positive literals followed by comparisons and negations of positive literals, whose variables the positive part binds, has no unsafe variable and binds exactly the positive part's variables (`walkBody_ordered`, `orderedSafe_of_ordered`). It is the Datalog half of ordered safety for `orderGoals`; what is left is the translator-side invariant that every variable a comparison or negation uses is bound by an earlier goal, then the `nameDefs` and `canonClause` lemmas.

Stage 2a is proved in `Frontend/Sparql/TMGrows.lean`: `Preserves m` says running a translator step from any state leaves the earlier definitions, the fresh-variable counter and the filter atoms as a prefix of the final ones. `pres_translator` proves it for `trExpr`, `trElt` and `trElts` at every fuel, by induction on the fuel with a `pres2` tactic that follows the shape of the `do` blocks. So a Call to a definition that exists stays a Call to an earlier definition; what remains is the invariant about which variables are bound.

Stage 2b is proved in `Frontend/Sparql/SafeOrder.lean`: for simple goals (Matches, Calls, and negations of non-comparison Calls) lowering keeps the goal's rank, so `orderGoals` lowers to the positive literals, then the comparisons, then the negations, and `ordered_safe_of_covered` gives ordered safety of such a clause when every variable of a comparison, a negation and the head occurs in a positive literal. What is left of 3.3: that coverage hypothesis for what the translator emits, the scoped case for `GRAPH`'s `within` goal, the `nameDefs` and `canonClause` lemmas, and `translate_guarded`.

Stage 3a (the first step towards that coverage hypothesis) is in `TMGrows.lean`: `Grows` also records that the variable table only extends, `lookup_of_prefix` shows a variable's value variable never changes once assigned, and `varOf_run` gives what `varOf v` returns and records; `run_bind`, `run_pure`, `run_get`, `run_fresh` and `run_modify` let a proof compute a translator step without unfolding the monad. The coverage invariant itself (every value and flag variable of `fe` occurs in a positive goal of the clause so far) is not started; it relies on the parser's guarantee that a subject or a `GRAPH` name is never a literal.

Stage 4a (2026-12-21) is `RenameSafe.lean`, the Datalog half of `sparql_translate_rename` and of the renumbering step of `sparql_translate_fragment`: renaming the variables of a lowered clause by an injective function renames, and does not change, what the ordered-safety walk finds (`walk_ren`, `walkL_ren`, `walkBody_ren`, `orderedSafe_ren_iff`); lowering commutes with renaming (`lower_rename`, with the reasons of a clause unchanged); and `inFragment_canonClause` shows a clause renumbered by `canonClause` is in the fragment exactly when it was, because `renum` agrees on the clause's variables with an injective function (`renumInj`, `sites_mem`). Left for the fragment theorem: the coverage invariant over what the translator emits, `substL` of hashed ids for placeholders (non-recursion, and that no hashed id is a builtin), and the `eraseDups` of clauses.

Stage 4b (2026-12-22) is `SubstSafe.lean`: substituting predicate ids keeps a clause in the fragment (`inFragment_subst`) when the substitution never turns an ordinary predicate into `!`, an arithmetic builtin or a comparison, or the reverse (`PredSafe`; placeholders are at least `2^136` and hashed ids at least `2^127`, above every builtin id). `nameDefs_fragment` then reduces the fragment half of `sparql_translate_fragment` to one statement about the translator: every clause `(args, body)` of every definition it builds is in the fragment when headed by a placeholder (`InFragment h (Clause.mk auxSelf args body)`). That statement (the coverage invariant) and non-recursion were proved on 2026-12-23; non-recursion turned out to need no collision-freeness hypothesis (see below).

A fourth counterexample was found while preparing the coverage invariant: an inverse path whose far end is a literal (`?x ^ms:p "a"`) makes the literal a subject, which `linkGoal` turns into `fail`, leaving `?x` bound by nothing. `trPath` now binds the other end with a membership goal in that case (`#guard`s in `TranslateTests`). The invariant needs the checker's guarantee that a subject is never a literal only for the top-level triple; paths no longer rely on it.

Stage 5a and 5b (2026-12-22) set up the coverage invariant. `OkWalk.lean` defines `Lit.okAfter B l`, a checkable sufficient condition for ordered safety that includes `within`: a Match or a Call binds its variables, a comparison and a negation of positive literals need all their variables already in `B`, and a scope needs its scope term in `B` and passes its body's result on; `orderedSafe_of_okAfter` turns a passing body whose result binds the head variables into `OrderedSafe`. `OkGoal.lean` lifts it to goals as `GOk B gs B'` (`GOk_append`, `GOk_within`, `GOk_match`, `GOk_inert`), shows `orderGoals` of goals whose positive part passes and whose comparisons and negations are inert over what it binds passes too (`orderGoals_ok`), and `inFragment_of_GOk` concludes a clause is in the fragment. What remains is to prove `GOk` for what each translator function emits.

## The rule base's clauses decode in the view clausesOfPred reads

`ruleBase_noHyp` says a rule-base clause is a live `q:Clause` of its home that decodes in the sub-view `clausesOfPred` reads, not in the whole view (add-reasoning 2.6).

- motivated_by:: [[decisions#One Reasoner trait over both engines]] {weight: secondary, note: "Rust passes the same filtered view"}

`clausesOfPred` removes the stored clauses whose head Calls another predicate before it decodes, in Lean and in the Rust `clauses_of_pred`. `clausesOf_sound` therefore proves the decode in that filtered view. Stating it in the full view would need the decoder to be shown unchanged by removing other clause atoms (fuel `|g| + 1` is monotone, and an id has one type), which is not proved; the design only requires the type `q:Clause`, which excludes a `q:HypClause`.

The stratification proofs of add-reasoning 2.2 live in `Datalog/Strata.lean`, not in `Datalog.lean`, so that the definitions of `stratify` stay where the other files read them; the definitions are unchanged.

## The Cypher parser stops at an excluded construct and reads a parenthesis as a path first

The Cypher front-end parses like the SPARQL one: it stops at the first excluded construct, so the result is that construct and never `syntax`, and it reads a `WHERE` parenthesis first as a path predicate (add-query-frontends 4.1).

- motivated_by:: [[decisions#SPARQL parser stops at an excluded construct]] {weight: primary, note: "the same rule for Cypher"}
- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {weight: secondary}

A `WHERE` parenthesis is tried as a path pattern; if it parses and holds a relationship it is a path predicate, otherwise the parser goes back and reads a grouped expression, so `(a)` alone is a syntax fault and `(a)-->(b)` is a predicate. Whitespace inside `-[…]->` is allowed, as openCypher allows it. A sign directly before a digit is part of the number, so `a.x - 1` is the construct `arithmetic` and `-a.y` is `unary-minus`. The optional-part limit counts each `OPTIONAL MATCH` and each property access `v.k` in `WHERE`, `RETURN` and `ORDER BY` (design D5). A sort key is projected when it is a returned variable, an alias, or the same `v.k` returned without an alias; `RETURN *` projects every named variable. Nesting depth counts parenthesised expressions and chains of `NOT`.

## Cypher translation reuses the optional part and shares property accesses

The Cypher translation builds `OPTIONAL MATCH` and every property access `v.k` with the optional-part construction of the SPARQL translation, and one access to `v.k` serves every use of it in a query (add-query-frontends 4.2).

- motivated_by:: [[decisions#Optional parts compile to bound flags and Kleene filters]] {weight: primary}
- motivated_by:: [[decisions#SPARQL translation names its predicates from the home and keeps the optional part's left side]] {weight: secondary}

A node is an Atom of the scope, one typing atom per label and one link per property-map entry; a relationship is a `link` Match, an undirected one or one with several types is an auxiliary predicate with a clause per direction and type, and two relationship variables of one `MATCH` differ. The part for `v.k` is guarded by `v`'s flag and is kept in the environment under a key no variable can have (`propKey`), so `RETURN p, p.name` and `WHERE p.name = 'x'` read one value. A `UNION` part may not have `RETURN *`, `ORDER BY`, `SKIP` or `LIMIT`, and the parts return the same columns, which the parser checks (a syntax fault), so the entry predicate has one head shape. A definition equal to an earlier one, and a clause equal to an earlier clause of its definition, is not added again, since answers are sets.

Variables, anonymous elements and property values are known by keys that never meet (2026-12-23): a quoted name may hold any character, so a name that starts like another kind of key gets U+0002 in front (`varKey`), and `propKey` counts out the length of the variable's name. Until then a quoted name with U+0001 could stand for a property value, in the translator and in the reference alike. A sort key names an alias or the variable itself, not a column that is shown under the same text.

The Cypher theorems of add-query-frontends-proofs 2.1 are proved (2026-12-23). `cypher_translate_fragment` and `cypher_translate_nonrecursive` (`Cypher/CoverQuery.lean`) hold for every AST. `cypher_translate_rename` (`Cypher/Rename.lean`) holds for any injective renaming of variables and aliases, because `keyMap_exists` turns it into an injective map of the keys; only column names change, as a property column is named after its variable. The Cypher `translate_guarded` (`Cypher/GuardQuery.lean`) reuses the layouts of the SPARQL proof. It asks for a well-designed query, anonymous elements at places of their own, equally many columns in each part of a `UNION`, and no hash clash. The parser and the checker give the first three.

Semantic preservation is proved for Cypher too (add-query-frontends-proofs 4.2, 2026-12-24). `cypher_translate_sound` (`Cypher/SemQuery.lean`) says that the translated program and the reference evaluator have the same set of rows, and `cypher_translate_ordered` (`Cypher/SemOrder.lean`) that the sequences agree with `ORDER BY`. It also asks that names resolve and that each property the query reads has at most one Value on an element. `Cypher/SemTests.lean` checks the hypotheses on names on the corpora.

## Translations are checked against the reference evaluators inside Lean

`Frontend/DiffTests.lean` runs a translated program through the M4 Datalog semantics over a view and compares its rows, as sets, with the reference evaluator (add-query-frontends 5.2, 5.3).

- motivated_by:: [[tg.md/adr/0090-front-end-reference-semantics-by-projection]] {weight: primary}
- motivated_by:: [[decisions#Reasoning vectors cover what the Datalog reference decides]] {weight: secondary}

The view is a list of Elements evaluated in scope All; the stratum fold of `naive` is repeated over that list (`tpOn`), because `naive` takes a Graph. The reference reads a constant predicate, a relationship type and a property key as itself or any subtype (the recorded deviation `subtype-predicate`), and a property access gives one row per Value, so the test data is single-valued. The 39 queries are guards, so a change that breaks the agreement fails `lake build`. This is evidence, not the theorems `sparql_translate_sound` and `cypher_translate_sound` (5.4, 5.5).

## Zero-commit dry runs expose the post-delta view

`kernel::dry_run` and `kernel::dry_run_view` evaluate a delta through the kernel and Checker without applying it or advancing transaction time, returning a `DryRun` whose `PostDeltaView` supports read-only queries over the hypothetical state.

- motivated_by:: [[decisions#One commit driver in metastrudel-core]] {weight: primary, note: "hypothetical checks reuse the exact commit pipeline without mutating the store"}
- motivated_by:: [[tg.md/adr/0033-violation-model-and-post-delta-view]] {weight: secondary, note: "PostDeltaView already implements ReadView + Sync"}

`dry_run` drops its `WriteTx` before running the Checker and never calls `apply` or `Checker::committed`. `dry_run_view` runs lock-free over any `ReadView` (including historical `AsOf` views) so agent "what-if" checks do not contend on the single writer slot or pollute transaction history.

## Schema export and repair diagnostics stay in metastrudel-types

Closed-context JSON Schema export (`ContextSchema`) and violation repair diagnostics (`RepairDiagnostic`) live in `metastrudel-types` with no extra dependencies, resolving `Parameter` bindings, refinements and conflicting live links.

- motivated_by:: [[decisions#FastChecker crate]] {weight: primary, note: "metastrudel-types depends on metastrudel-core only"}
- motivated_by:: [[tg.md/adr/0005-parameterised-signatures]] {weight: secondary, note: "tool schemas and range errors must resolve Parameters inside the target Context"}
- motivated_by:: [[tg.md/adr/0035-typing-violations-and-rule-ids]] {weight: secondary, note: "repair hints enrich the canonical violation set without changing its wire contract"}

Both modules format deterministic JSON directly without adding `serde` to `metastrudel-types`. `diagnose` inspects the pre-delta `Present` and rejected `Delta` to surface exact conflicting live link ids for `card` violations, enabling single-retry retract-and-assert belief revision.

## The front-end calls reuse the codec payloads and add one status

The calls from Rust to the Lean front-end send and receive the payloads of the codec wire format and add the response status 5 for a `FrontendError`; no payload kind is added (add-query-frontends 6.1).

- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {weight: primary, note: "Lean holds the whole front-end; Rust marshals"}
- motivated_by:: [[decisions#Lean holds the whole front-end]] {weight: secondary}

`names` takes `[ids [lang], text src]` and returns the names the query uses, so Rust can look up their `q:Name` atoms in the view. `compile` takes `[ids [lang], id home, nameTable, ids valueClasses, text src]` and returns `[program, locals, id entry, ids layout, text columns]`, where the layout ids carry the positions of the columns and the request modifiers and the columns are NUL-separated names. `render` takes `[ids [lang, home], nameTable]` followed by the payloads of a `compile` response, and returns the text. A fault in phase 1 to 5 is status 5 with `[ids numbers, text strings]`, the kind and construct being their index in `ErrorKind.all` and `Construct.all`. Reusing `ids` and `text` keeps the ABI version at 1 and the wire decoders of both sides unchanged.

The error strings are NUL-separated like the columns, so the Lean side shows a NUL inside one as `␀` (U+2400): source text echoed into a message, such as an unexpected character, would otherwise shift the fields and reach Rust as `Codec(Internal)`. Fuzzing of the two parsers found this (add-query-frontends 7.5).

## The metastrudel command line runs front-end queries

`metastrudel query` (crate `metastrudel-cli`) runs a SPARQL or Cypher query over a durable redb store and prints SPARQL Results JSON or Cypher row JSON; scope and time come from flags, never from the query text.

The language is `--lang sparql|cypher`, else `[frontend] impl` of the file given by `--config` (`metastrudel-engine::frontend_config`), else a usage error. `--home` names the library that resolves names, `--scope` is `all` or a Context id, and `--as-of-tx T` with an optional `--valid V` gives the view, defaulting to now. Ids are decimal or `0x` hex.

`--explain` prints the clause count, the engine each strongly connected component routes to and the planner notes (`metastrudel-engine::frontend::explain`), and runs nothing. A missing store is never created. Usage errors exit 2, compile or run errors exit 1 with nothing on stdout, so a run error never looks like an empty result. The command sets no budget beyond the defaults and does not print the notes of a result.

`crates/metastrudel-cli/tests/cli.rs` drives the real binary: a link retracted at a later commit is returned as of its first commit and not as of now, the language comes from the configuration, and the error exits.

- motivated_by:: [[tg.md/adr/0047-query-time-is-a-run-parameter]]
- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]]

## Front-end differentials run the engine against the reference on generated views

The front-end differential asks `metastrudel-ref` for the reference rows of a generated query on a generated view and requires the Datalog engine's row set to equal them, and the reference's translated run to agree (add-query-frontends 8.1, 8.2).

Each case also runs on lean-elpi (every component forced there, 10,000 steps) and its rows must equal the Datalog engine's, as a sequence under `ORDER BY` and as a set otherwise; a run that exhausts its steps counts as non-terminating, not as a disagreement.

- motivated_by:: [[decisions#Translations are checked against the reference evaluators inside Lean]] {weight: primary}

Mutation checks show what the tests can fail on. `scripts/mutation-check.sh` applies a one-edit mutant to a Lean source, turns the Lean `#guard`s into printed `#eval`s so the mutant reaches Rust, rebuilds the library and runs a cargo test. Naming auxiliary predicates by position fails the storing property, and removing relationship uniqueness fails the Cypher differential. Stripping the flag guards of filters survived the random differentials and the old scenarios, and `two_unbound_variables_are_not_equal` now kills it: two unbound values would otherwise compare equal. Emptying `guards` for joins is an equivalent mutant, since a well-designed pattern never joins on a possibly unbound variable (ADR 0069).

The reference replays the view's commit through the Lean kernel and takes about 4 seconds a case, so the default is 50 cases and `DIFF_CASES` raises it. The generators are interpreters over random choices, as the M0 commit generator is, so a failing case shrinks with its choices. Compilation of 1,000 generated queries per language is checked in Rust alone, which is fast. The slicing and storing properties of task 8.4 need no reference and run 1,000 cases.

The generators add `ORDER BY` over selected columns with `LIMIT`, `OFFSET` or `SKIP`, and the differential then compares the whole row sequence with the reference's `refSeq`, so order, offset and limit all count; without `ORDER BY` it compares row sets. The scenario tests (task 8.3) run fixed queries on one fixed view and require both the reference and the engine to return written-down rows, which also catches a bug the two implementations share.

A scenario whose GIVEN differs from that fixture builds a small view of its own with the builder `B` of `frontend_scenarios.rs` and runs through the same reference-and-engine check. An `ASK` there is one empty row when true and none when false. Each scenario test carries a `verifies` edge to its scenario (add-query-frontends 10), and `tg trace frontends --gaps` lists the scenarios still without one.

The scenario with a filter inside `EXISTS` found that `Sparql.Ref` ignored that filter, and the one with an optional part inside `EXISTS` found that the translator kept the part, which ADR 0069 says to drop when no filter reads it. Both are fixed (`dropOptionals` in `Sparql/Translate.lean`). The generators never put a filter inside `EXISTS`, so only a scenario written from the spec text caught them.

## A judging view is a Frame without transaction times

A Frame lists the live Elements an external predicate may read, each with its valid interval and without its transaction interval, sorted by id.

`Check/Frame.lean` defines `frame` over the Meta and Schema Layers, the Members and Links of the obligation's Context, and the Members of the homes `ruleHomes` finds through M4's `ruleBaseV`. Its canonical bytes are `encElement` with the transaction interval fixed at `frameTx`, so a digest ignores transaction times and compaction. `encodeFrame_injective` holds for Elements within the encoding bounds (`FrameOk`), by `element_roundTrip` and prefix-freeness.

- motivated_by:: [[adr/0062-external-rules-read-a-judging-view]]
- motivated_by:: [[adr/0070-verdict-currency-by-frame-digest]]

A rule base that does not decode gives `ruleHomes` only the predicate's own home; that solve ends `error` anyway.

## Verdict currency compares frame digests and reads the live set

A Verdict is current when the digest of its obligation's Frame at the last commit equals the digest it stores; currency reads the live set only, so compaction cannot change it.

`Check/Ledger.lean` defines `Verdict`, `verdictOps`, `Current`, `current.check`, `liveVerdicts`, `liveObligations` and `pending`. `current_sound` needs `NoCollision` and `FrameOk` for both Frames. `current_compact` holds because `frame` reads `liveSet`, which `compact` leaves unchanged. Link ids are counter-kind hashes of (Verdict, link type), since the kernel's `id-kind` rule keeps hashed ids for content-addressed Elements.

- motivated_by:: [[adr/0070-verdict-currency-by-frame-digest]]
- motivated_by:: [[adr/0061-offline-verdicts-are-data]]

`pending` ranges over the obligations M1's `contextObligations` finds; task 1.5 adds the Element obligations to them. Only a Verdict that is current and complete settles its obligation (2026-12-24): `drain` retracts an incomplete one, so without that condition one drain left its obligation without a Verdict.

## The Ledger stays isolated through the client rule and fresh Ledger asserts

`ledger_isolated` proves that no live Link outside chk:Ledger names a Ledger-homed Element, for graphs reached by client commits that clear `ledgerWrite` and by Ledger commits.

`Check/LedgerIsolation.lean` states the client rule `ledgerWrite` and the Ledger delta `LedgerDelta`. The proof (`iso_post`) uses the commit's membership lemma `mem_P'` and the referential integrity `RI`. A Ledger delta must assert fresh ids, because an old Link could otherwise name a retracted id that a new Ledger Element reuses. `ledger_commit_keeps_frames` is proved (`Check/LedgerFrames.lean`, 2026-12-24) for an obligation whose Context and predicate are live and outside the Ledger, as those of a stored obligation are.

A Ledger delta asserts only Verdict Atoms and a Verdict's own Links, on a subject homed in the Ledger (`ledgerShape`, 2026-12-24). The home alone is not enough: a Type homed in the Ledger is in the Schema Layer, and a Ledger-homed Link can be a Membership in, or a Link on, a client Context, so each changes a judging view there. The guard rule `ledger-scope` rejects them in Lean and in Rust (`Check/LedgerCommitTests.lean` pins the cases). The other choice, to state the theorem only for the delta of `drain`, would leave the rule unenforced for any other writer. Because of that rule and `ledgerWrite`, every live Ledger-homed Element has this form (`ledger_shaped`), so a retract cannot remove a Type or a Membership either.

A stored rule decodes the same before and after a Ledger commit although the decoder's fuel is the number of live Elements: `Check/DecodeSame.lean` proves that this fuel is always enough.

Typing does not read the Ledger: every typing function gives the same list on a live set as on that set without its Ledger-homed Elements (`Check/LedgerTyping.lean`), so a Ledger commit keeps the graph typed-well-formed and its obligations the same (`ledger_step`). A new typing rule that reads all live Elements needs a lemma there.

- motivated_by:: [[adr/0061-offline-verdicts-are-data]]

The composed `txCheck` of task 1.3 supplies the hypothesis that its guard clears `ledgerWrite`.

## The drain retracts every Verdict it does not keep and judges what is pending

`drain J g t` is one Ledger delta: it retracts each live Verdict Atom that is not kept and asserts one new Verdict per pending obligation, judged by `J` in the judging view of `g`.

`Check/Drain.lean` keeps a Verdict that is complete (`VerdictComplete`), current, offline, for a live obligation and the first of its obligation; every other Verdict Atom, orphans and duplicates included, is retracted and its Links cascade. `drain_quiescent` is proved (`Check/DrainProof.lean`, 2026-12-24): after one drain commit nothing is pending, every live Verdict is complete and has a live obligation, and each offline obligation has exactly one Verdict. The `#guard`s run a drain through a stand-in `applyDelta` on hand-built graphs.

- motivated_by:: [[adr/0061-offline-verdicts-are-data]]

A new Verdict's id hashes the obligation and the drain time, so distinct drains give distinct ids.

## Certificates are encoded by one codec framework with its laws proved once

`Cert/Base.lean` builds the Certificate encoding from `Cd`, a parser with its round trip and canonicity, and combinators for pairs, lists and bijections, so each field costs one line.

The encoding is canonical: ids are 16 bytes, integers 8 bytes, byte strings and lists carry a four-byte length or count, a fact has a tag byte. `decode_encode_cert` and `encode_decode_cert` hold for Certificates whose fields are within the bounds of M0's encodings (`CertOk`). The comparison operators of a fact are M3's `eq`, `ne`, `lt` and `le`.

- motivated_by:: [[adr/0063-certificates-state-derivability-from-listed-facts]]

`Cert/Base.lean` imports `Check/Frame.lean`, so the Certificate environment of task 4.4 carries those modules besides `Init`.

## A Certificate's statement is built from its listed facts alone

`mkEdb` builds the declaration of `inductive Edb : Fact → Prop` with one constructor per listed fact, and `mkStatement` the Prop `Holds_p Edb M s`; both are total, in `Cert/Edb.lean`.

`mkEdb_ctors` states their one semantic property, that the constructors are the facts in order, and `factsIn_iff` that `factsIn` decides `Holds` in the Frame (a fact about an Element outside the Frame fails). Golden vectors in `testvectors/v1/certified-checking/cert-base/golden.json` pin the exact output, and `metastrudel-ref gen` reproduces them. The name `Holds_p` is a placeholder in `holdsConst` until lean-elpi's LF export fixes it (task 4.3).

- motivated_by:: [[adr/0063-certificates-state-derivability-from-listed-facts]]

The vector loaders skip the `cert-base` directory, since it holds golden data and no request vectors.

## An LF checking predicate answers its facts from the Frame and cites them as leaves

A checking predicate is an LF signature that starts with the shipped prelude; its fact judgment `edb` is given, so the proof's leaves are the facts it relied on.

`Elpi/LF.lean` holds the prelude (`lfPrelude`, bridged types and fact constructors, `#given edb = Metastrudel.Cert.Edb`), the host function `frameHostFn` (a fully bound fact is decided by `holdsB`, a partly bound one is matched against the Frame's Elements and Memberships) and `buildCertificate`, which turns the leaves into the sorted, duplicate-free fact list, the exported source into `decls` and the printed proof into `proof`. The statement the export gives equals `mkStatement`; the checking predicate takes `(ctx : id) (subject : term)`. Only the Value kind Int is in the prelude; other kinds need bridged constructors.

- motivated_by:: [[adr/0063-certificates-state-derivability-from-listed-facts]]

The build needs lean-elpi's `add-given-judgment-families`, so `lean/lakefile.lean` points at the development copy until that change is released.

## A checking predicate's LF source is stored on its own Atom

The re-export step of a Certificate check reads the LF source from the predicate's Atom: a Str Link of type `chk:lfSource` (id 40976) whose subject is the predicate.

`Cert/Check.lean` prepends the shipped prelude to that source, exports it through `Elpi.Host` and compares the bytes with the Certificate's `decls`. The Link is a Member of the predicate's home, so it is in the judging view and its digest. The check runs six steps and names the first that fails: frame, re-export, declarations, proof, axioms, facts; a Certificate below the compaction horizon is `unverifiable`. The other option, translating stored clauses into LF rules, was set aside as larger and less exact.

- motivated_by:: [[adr/0063-certificates-state-derivability-from-listed-facts]]

`chk:lfSource` joined the `chk:` table before that table shipped, so the base versions already published are unchanged.

## An Element of a refined atom type has its base, and the type when its predicates hold

A refined atom type classifies Elements: an Element has the terminal of its refines chain unconditionally and each refined type on the chain only when its bases are typed and its External predicates hold, as Obligations carried by the Element.

An Element of declared type R has Obligations for R and for every refined atom type on R's chain, in each closed Context it is a Member of ([[openspec:certified-checking#Element obligations]] cannot be linked from here; see add-certified-checking 1.5). `refined` for Values refuses a refined atom type, so a Value typed by the base through `sub_of` is not the refined type. The affected-set proof for this case is a tracked `sorry` (`tyD` in `FastCheck.lean`).

- motivated_by:: [[decisions#Affected contexts]]

## The composed Checker is sound against the obligations it judges

The composed Checker runs the tx guard, the FastChecker and the ElpiChecker in order and returns the first non-empty result; it is sound for every affected Context and not complete.

`deferred_cover` shows that a Context judged clean under `holdsAll` is clean under any judgment that holds its deferred obligations, so `txCheck_sound` follows from `fastcheck_sound` and `elpiViolations_nil_iff`. The cover needs the Context's refinements to be well formed and no bound Parameter to be a refined atom type, and it needs `termObligations` to list the predicates of every refined type on a source's chain. The store invariant `txCheck_invariant` is proved without `sorry` (2026-12-24).

- motivated_by:: [[decisions#An Element of a refined atom type has its base, and the type when its predicates hold]]

## The reference judge runs lean-elpi over the Frame and stops at its first answer

`refJudge` judges an obligation by running lean-elpi in Lean over the Frame of the obligation, with every clause on lean-elpi, a step limit of the obligation's budget, and the first answer ending the search.

The Frame's Elements are the whole graph, so a Member of another Context is invisible to the rule. The deterministic errors (a rule base that does not decode, an unknown predicate, a wrong arity) are `error`, an exhausted limit is `budget`, and `commit 0` is `budget` without reading the Frame. `metastrudel-ref serve` answers `obligations`, `judge`, `commit-tx`, `drain` and `cert` over the same graph builder as its other kinds.

- motivated_by:: [[decisions#The composed Checker is sound against the obligations it judges]]

## Conformance manifests follow from rules and change only by review

The W3C SPARQL and openCypher TCK suites are classified in manifests that a script derives from the design's rules; a contradicting run is a bug or a reviewed change, never an automatic update (add-query-frontends 9.1 to 9.3).

- motivated_by:: [[decisions#Front-end differentials run the engine against the reference on generated views]] {weight: secondary}

A normaliser (`tools/w3c_sparql_prep.py`, `tools/tck_cypher_prep.py`) turns the vendored files into one JSON corpus each, so the Rust job reads no Turtle, RDF/XML or Gherkin. What the front-end decides without evaluating, namely that the test-only loader cannot represent a test or that the compiler rejects its query, is written to `static.tsv`. A classifier (`tools/w3c_sparql_classify.py`, `tools/tck_cypher_classify.py`) applies the ordered rules of design D10 to the corpus and `static.tsv` and writes the manifest with its per-group pins. The classification of a test that a run contradicts is changed in `reviews.json`, with a note, and the classifier applies it. `scripts/frontend-conformance.sh` fails when a manifest differs from what the rules derive, and then runs both suites.

The loaders keep schema apart from data. For SPARQL the default graph is a Context that is the request scope, each named graph a Context homed in it, and types, link types, Attributes and names are homed in the same scope so that derived typing sees them. For Cypher the nodes, relationships and properties are homed in a data Context that is the request scope and the schema is homed in Root, so `MATCH (n)` returns nodes and no type atom. Typing still reaches across homes there.

Two deviation reasons were added to the closed list by the first runs: `nested-graph`, because a `GRAPH` inside a `GRAPH` reads Contexts that are members of the outer graph (ADR 0046), and `unknown-name`, because a name that no data holds is an error and not an empty answer.

## Shipped link types are in the Meta layer

A shipped link type has the Meta layer, like a prelude one, so a Link of it may sit on a Schema Element: the `chk:mode` Link on an `external` Link, whose subject is a Type, passes the layer rule.

Before this change only the 38 prelude ids were Meta. An `external` Link has a Type as its subject, so it is a Schema element, and a Link of type `chk:mode` on it needs a type above Schema; `chk:mode`, a shipped LinkType, was Schema too, so every commit of an External predicate with its mode was rejected with `layer`. The vectors of add-certified-checking 5.2 showed it.

The rule is by id: the `q:` link types and Attributes `[32800, 32825)` and the `chk:` link types `[40962, 40977)`. Shipped Atoms and Types (`q:Library`, `chk:Ledger`, `chk:Verdict`) keep the layer they had. The Lean function `isMetaId` and the Rust `is_meta_id` agree, and `isShippedLinkTypeId` is checked against the vocabularies.

- motivated_by:: [[decisions#Shipped vocabulary as the initial graph]]

## Certified-checking vectors are serve requests with the reference's reply

A certified-checking vector (format 3, under `testvectors/v1/certified-checking/`) holds a `serve` request of design D9 and the reference's reply, which the Rust ElpiChecker, `metastrudel-tx` and the offline checker replay and compare.

The request kinds are `obligations`, `judge`, `commit-tx`, `drain`, `cert` and `history`, a sequence of client commits, drains and listings over one graph, which the currency, replacement and Ledger scenarios need. The graph is committed through the kernel only, so a fixture may hold what the Checker would refuse. A `twin` request must give the same frame digests (or the same bytes, for a built Certificate).

`metastrudel-ref gen` writes the 54 vectors and reproduces them byte for byte; the Certificate corpus holds a passing Certificate and its tampered variants (proof, signature, axioms, facts, horizon). Scenarios that need a fault, a timing, a restart, the Rust API or a compaction have no vector and are listed in `ChkVectors.skipped` with the reason. The Rust walker of the v1 corpus skips this directory.

- motivated_by:: [[decisions#The reference judge runs lean-elpi over the Frame and stops at its first answer]]

## The ElpiChecker judges each commit-mode obligation over its own Frame on the reserved lane

`ElpiChecker` (in `metastrudel-reason-elpi`) sums the commit budgets, applies the 50,000,000-step cap, then judges each obligation on lean-elpi over a `FrameView` with exactly N steps and an answer limit of one, mapping the result by a total table.

The obligation, mode, outcome, report and `FrameView` are the core's (`metastrudel-core::check`), so the reasoner crate still depends on the core, the codec and `lean-sys` only. `metastrudel-types` re-exports `Obligation` and `ExtMode`, and its `parse_mode` is now the strict grammar of design D1. The `Rule` enum gains the `tx` rule ids; infrastructure faults are the store's `CheckError`, not outcomes.

Judging runs forced on lean-elpi, as the reference does, on `Lane::Reserved`, with a thread per obligation up to the available parallelism; the report is normalised, so order and parallelism cannot show. A `commit 0` obligation is `budget` without a solve. A checking predicate that Calls `of` or another engine's relation needs a `CallHandler`, given by `with_calls`; `TxChecker::with_calls` hands it on (task 7.1).

The vectors check both halves against the reference: the Rust `FrameView` digest, the outcome and the steps of every `judge` vector equal the Lean ones.

- motivated_by:: [[decisions#The reference judge runs lean-elpi over the Frame and stops at its first answer]]

## The TxChecker runs the guard, the FastChecker and the ElpiChecker in order

`metastrudel-tx::TxChecker`, named `tx`, returns the first non-empty result of the tx guard, the FastChecker and the ElpiChecker, so a checking predicate never runs on data that breaks a typing rule.

The guard has the writer's Ledger rule (`ledger-write` for a client, `ledger-scope` for the offline checker), the shape rule of touched `external` Links and the loading rule: an asserted `external` Link names a predicate with a `q:arity` Link of 2 whose rule base collects, else `external-predicate`; with no reasoner each is `external-unavailable`, and so is every commit-mode obligation. The LF checks of lean-elpi are not run yet, as the reference has none (a known gap).

`commitObligations` is computed by comparing Frames: the obligations the FastChecker defers, plus every live commit-mode obligation of the post-delta view whose Frame encoding differs before and after, once for each (Context, predicate). This is exact, not the design's shortcut by Layer and rule-base homes, and costs two Frame builds per pair; a clause change, a Schema change or a Member change of a predicate's home all show as a changed Frame. The FastChecker is built with `FastChecker::within("tx")`, so its affected set is enough after a `tx` commit (ADR 0080). The Element case of derived typing (`elemTypes`, `elementObligations`, `memberObligations`) is ported to `metastrudel-types`, and `refinedStep` skips refined atom types, as the Lean judgment does.

An infrastructure fault reaches `kernel::commit` as `CheckError` and aborts the commit; the infallible `check_delta` panics on one rather than accept. The 25 `commit-tx` and commit-only `history` vectors and the `obligations` vectors give the Lean reply; two unit tests count rule-base reads to show a guard or FastChecker violation stops the later parts.

- motivated_by:: [[decisions#The ElpiChecker judges each commit-mode obligation over its own Frame on the reserved lane]]
- motivated_by:: [[tg.md/adr/0083-commit-mode-guarantee-covers-changed-frames]]

## The Ledger module mirrors verdictOps and drain, and lists Verdicts over a live view

`metastrudel-tx::ledger` encodes a Verdict as an Atom homed in `chk:Ledger` with one Link per field, reads it back, decides currency by frame digest, computes `pending` and `drain`, and lists Verdicts and pending obligations with age.

Ids follow the reference byte for byte: a Link's id is `blake3(encId v ++ encId t)` and a Verdict's id `blake3` of the predicate, Context, carrier, refined type and `[t, ∞)`, each folded into the counter-kind range. `drain` takes the judge as a closure, so the offline checker (task 7.3) chooses where and when to judge; it records the steps the judge used, where the reference records 0, so the vector comparison runs the judge with steps zeroed.

`list_verdicts` filters by Context, carrier, predicate and outcome and marks each Verdict current or stale; `pending_with_age` gives the last commit minus the latest Verdict's `chk:judgedAt`, else minus the carrier's transaction start. `TxChecker::last_judged` reports each commit-mode obligation the last commit judged with its outcome and steps; the store's `CommitResult` has no such field yet, which differs from the spec's wording.

- motivated_by:: [[tg.md/adr/0070-verdict-currency-by-frame-digest]]
- motivated_by:: [[decisions#The TxChecker runs the guard, the FastChecker and the ElpiChecker in order]]

## The offline checker judges outside the write transaction and keeps no state

`metastrudel-tx::OfflineChecker` judges pending offline obligations in batches against the last commit and records each batch in one Ledger commit, with no state outside the graph, so a restart loses nothing and repeats nothing.

A pass reads a snapshot, takes up to 16 pending obligations, judges each with its own `offline N` limit outside any write transaction, and builds the Ledger delta (`ledger_delta`: retract every Verdict not kept, assert each result whose obligation is still pending). A result stale on arrival is recorded and the obligation stays pending, so the next iteration judges it again and its stale Verdict is retracted; a result whose obligation died is dropped. An infrastructure fault records nothing for that obligation and the pass skips it for the rest of the pass.

The delta is built on the snapshot and used if no commit came between, else rebuilt; after three misses it is built inside the write transaction. A Ledger commit the kernel rejects is rebuilt, up to eight times. Cancellation is checked between obligations and batches: a solve already running ends by its own step limit, since the reasoner has no cancel hook here. Frame digests are shared per (Context, predicate) inside one computation, which made a pass ten times faster.

- motivated_by:: [[tg.md/adr/0061-offline-verdicts-are-data]]
- motivated_by:: [[decisions#The Ledger module mirrors verdictOps and drain, and lists Verdicts over a live view]]

## Rust builds and checks Certificates through two ABI entries, and records the outcome by the Lean check

`ElpiChecker::build_certificate` and `check_certificate` call `metastrudel_cert_build` and `metastrudel_cert_check`, and the offline checker records `certified`, `cert-rejected` or `holds` with a size note for LF predicates.

An obligation whose predicate has a `chk:lfSource` Link (homed with the predicate, so the Frame holds it) is judged by building its Certificate for the goal `holds_<pred> ctx (tref s)`, not by the plain solve. No proof is `fails`; a build failure is `error` with lean-elpi's message; a Certificate over 1,048,576 bytes is `holds` with the note `certificate-too-large` and no stored bytes; otherwise the Lean kernel checks it at once, and a pass stores the bytes as `certified`, a failure stores `cert-rejected` with the failing step as the note. A Value subject has no goal syntax yet and falls back to the plain judge (a known gap).

`recheck` re-checks a stored Certificate over the live set plus the versions visible as of its time, and the compaction horizon, so a Certificate below the horizon is `unverifiable`. The Rust results equal the reference's byte for byte on every `cert` vector. The Lean side imports `Metastrudel.Cert.Base` in a fresh environment, so a deployment must put the Lean libraries on `LEAN_PATH`; without it the entry answers status 4. Offline judging uses the pool's offline lane, so it never holds the worker a commit waits for. A non-UTF-8 proof now ends the check at the proof step, where it used to panic. Certificate calls run one at a time in a process, behind a lock: two fresh-environment imports on different workers at once fail in Lean with `must be run before calling importModules`, found when the end-to-end tests ran in parallel.

- motivated_by:: [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]]
- motivated_by:: [[decisions#The offline checker judges outside the write transaction and keeps no state]]

## The certified-checking differential generates history sequences over the corpus graphs

A generated case seeds a store from a corpus graph, runs random commit, Ledger, drain, compaction and listing steps, and compares each reply of the Rust checkers with the Lean reference, in three slice and worker configurations.

The reference's `history` request gains `compact`, `ledger` (a Ledger-writer commit), `judge` (each live obligation with outcome, steps and digest) and `frames` (each Frame's elements and digest). Seeds are the base graph of every vector, and for `commit-tx` vectors also the graph with their commit kernel-checked in, so looping and erroring predicates are present. Moves include member, mode, `external`-Link, clause and Schema edits, Links aimed at Verdicts and Ledger-homed asserts.

Each case runs on slice 1 with one worker, slice 64 with four and slice 99,991 with one; the replies must be equal, so neither changes an outcome or a step count. Scans of the `FrameView` in the All scope and in the obligation's Context are checked against the reference's Frame elements (8.1a). A divergence prints the sequence as a vector.

The default run is light, 100 cases on one configuration; `CHK_FULL=1` runs the 1,000 cases on all three and asserts that every checking rule id is hit, which takes about half an hour because each judgment of a looping predicate spends its whole step budget.

- motivated_by:: [[decisions#Certified-checking vectors are serve requests with the reference's reply]]

## A Verdict id hashes the whole obligation, so a drain never asserts one id twice

A Verdict's id is a counter-kind hash of the obligation's predicate, Context, carrier, refined type, subject and mode, and of the time judged; the subject and the mode were left out at first.

The generated replay found it: a `domain` and a `range` obligation of one Link have the same carrier, predicate and refined type and differ in the subject, so they got one id, and the drain that asserted both was rejected as a `duplicate-id` on every attempt. The Ledger then never reached quiescence, in Lean and in Rust alike, which is why the first 1,000-case differential did not see it. `verdictId` in `Check/Drain.lean` and `ledger::verdict_id` now encode the subject and the mode; the fifteen vectors whose drain delta holds a Verdict id were regenerated.

The replay test runs one sequence of client commits three ways (a drain after every commit with slice 1, one drain at the end with slice 64 and four workers, a drain after every other commit with a large slice), drains each to quiescence, and requires equal live Verdicts with `judgedAt` removed; it draws only seeds that have an offline obligation, so the Ledgers it compares are not empty.

- motivated_by:: [[decisions#The drain retracts every Verdict it does not keep and judges what is pending]]


## Faults are injected at the Checker and judge boundaries, not into a solve

The 8.4 fault tests make the checker fail with a storage fault, a host panic or a missing compiled object by wrapping the real composition or the judge, because a Frame is a materialised view and cannot fault by itself.

At commit, a `Checker` runs the real `TxChecker` and then returns `CheckError::Store` or `Internal`; `kernel::commit` must answer `CommitError::Check`, leave `last_commit` and every live Element unchanged, and give no violation set. Offline, a judge function that returns the same errors must leave both obligations pending, with no Verdict and no Ledger commit. The step from a solve's own outcome (`failed`, `cancelled`, `truncated`, `host`, `runtime`) to these errors is the total table of `map_result`, tested in `elpi_checker.rs`; a panicking view is tested in the reasoner's `concurrency.rs`.

A missing compiled object is only simulated as an `Internal` error: no test removes the object from a Lean pool.

- motivated_by:: [[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]]

## The reference's typed query can judge External predicates as not holding

The `typed` query of a reference request takes an optional `ext: "none"`, which judges every External predicate as not holding, as `of` does, instead of as holding, as the FastChecker does (add-certified-checking 8.5).

Before this the reference had `typedB` under `holdsAll` only, so no Lean answer existed for ADR 0071's fail-closed rule. The `TypedQ` structure has a `none` field defaulting to false, so every earlier vector reads the same. The differential `of_fail_closed.rs` takes the corpus graphs that raise obligations, lets the offline checker write their Ledger, sends the Ledger Elements to the reference as one kernel commit, and requires the Rust `ViewTyper` under `HoldsNone` to answer every (Context, Element, type) question as the reference does. The default run covers 3 graphs; `CHK_FULL=1` covers every one (12 graphs, 897,720 questions, 189 s).

- motivated_by:: [[tg.md/adr/0071-of-is-fail-closed-after-m6]]

## A commit judges the obligations its delta can change, and offline ones pass through

The commit adds every live commit-mode Obligation whose judging view the delta changes to those the FastChecker defers, and the ElpiChecker judges them; offline Obligations pass through at commit and are judged later (add-certified-checking D2).

`Obligation` and `ExtJudge` are M1's. `elpiViolations` takes the judge as a parameter, so the law does not depend on lean-elpi; the outcomes `holds`, `fails`, `budget` and `error` map to `external-fails`, `external-budget` and `external-error`, with one violation per obligation and the carrier as primary element.

<option id="changed-frames" outcome="chosen">

Re-judge every live commit-mode obligation whose Frame the delta changes, whether or not the delta touches its carrier.

</option>

<option id="carrier-only" outcome="rejected">

Judge only obligations on carriers the delta touches. A predicate that reads other Elements of the Context could then stop holding with no check.

</option>

- motivated_by:: [[tg.md/adr/0083-commit-mode-guarantee-covers-changed-frames]] {weight: primary}
- motivated_by:: [[tg.md/adr/0060-commit-mode-fails-closed]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0039-external-refinements-fail-closed]]
- motivated_by:: [[decisions#The ElpiChecker judges each commit-mode obligation over its own Frame on the reserved lane]] {weight: secondary, note: "the implementation section this decision frames"}

## The checker runs the guard, the FastChecker and the ElpiChecker, and the first non-empty result wins

`txCheck guard fast elpi` returns the first non-empty violation set and does not run later parts, so a commit that fails cheaply never pays for a solve (add-certified-checking D5).

The guard holds the writer rule (a client may not touch the Ledger; a Ledger commit may not leave it, and asserts there only Verdict Atoms and their own Links), the `external` shape rule and the predicate-loads rule. The Element case of a refined atom type is added to M1's `Typed` judgment: an Element of such a type has it when every Obligation of its `external` Links holds, and the Obligation's carrier is the Element itself, which keeps `typed_carrier_irrel`. `txCheck_nil_iff` says the composition is empty exactly when all three parts are.

<option id="first-nonempty" outcome="chosen">

Ordered, first non-empty wins; the rule ids of each part are documented in the typing rules, category tx.

</option>

<option id="union-all" outcome="rejected">

Run all three and union the violations. The set would then depend on the solver for a commit the guard already refuses, and a Ledger write would cost a solve.

</option>

- motivated_by:: [[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]] {weight: secondary}
- motivated_by:: [[tg.md/adr/0064-external-predicates-are-prelude-links]] {weight: secondary}
- motivated_by:: [[decisions#The TxChecker runs the guard, the FastChecker and the ElpiChecker in order]] {weight: secondary, note: "the implementation section this decision frames"}

## The offline checker judges outside the write transaction and records Verdicts in batches of 16

The offline checker recomputes `pending` from the last commit, judges outside the write transaction, then asserts Verdicts in one Ledger commit per batch; the default batch is 16 (add-certified-checking D7).

A pass over 42 pending obligations took 4.3 s at batch 1, 3.1 s at 4, 2.8 s at 16 and 2.7 s at 64, almost all of it judging, so 16 is within 5% of the best and loses at most one batch to a crash. The step limit is the `N` of the obligation's mode and is recorded as `chk:stepLimit`; there is no `offline_limit` setting. A result whose obligation went stale while it was judged is still recorded, with the digest of its judging view, so it is stale on arrival and the obligation stays pending. There is no durable queue: `pending` is a function of the graph.

<option id="batch-16" outcome="chosen">

A batch of 16 Verdicts per Ledger commit, judged against one snapshot.

</option>

<option id="durable-queue" outcome="rejected">

A queue written in the client's commit. The Checker cannot write, and a second write path inside `kernel::commit` would change the kernel-owned commit order.

</option>

<option id="batch-1" outcome="rejected">

One Verdict per Ledger commit. It was 60% slower on the vector corpus for no gain in crash loss.

</option>

- motivated_by:: [[tg.md/adr/0061-offline-verdicts-are-data]] {weight: primary}
- motivated_by:: [[tg.md/adr/0070-verdict-currency-by-frame-digest]] {weight: secondary}
- motivated_by:: [[decisions#The offline checker judges outside the write transaction and keeps no state]] {weight: secondary, note: "the implementation section this decision frames"}

## Rust and Lean run the same engine, and the differential tests everything around it

The reference gains the request kinds `obligations`, `judge`, `commit-tx`, `drain`, `history` and `cert`, and Rust is tested against it on generated histories over the corpus graphs (add-certified-checking D9).

Both call the same lean-elpi engine, so the differentials exercise obligation sets, the `FrameView` and its digest, outcome mapping, violation sets, composition, Verdict encoding, currency and `drain`. Each case runs with slice sizes 1, 64 and N and with 1 and 4 Lean workers. Replay holds only for stores never compacted: it drains both stores to quiescence and compares live Verdicts with ids and `judgedAt` removed.

<option id="differential" outcome="chosen">

Generated differential against the Lean reference, with vectors under `testvectors/v1/certified-checking/`.

</option>

<option id="hand-written" outcome="rejected">

Hand-written expectations only. The outcome mapping and Frame clipping are exactly where Rust and Lean could drift.

</option>

- motivated_by:: [[constraints#lean-elpi trust boundary]] {weight: secondary, note: "the engine is shared, so the differential cannot check the solver"}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: primary}
- motivated_by:: [[decisions#Certified-checking vectors are serve requests with the reference's reply]] {weight: secondary, note: "the implementation section this decision frames"}

## `of` keeps judging External predicates as not holding after External predicates are stored

From M6 an Element may carry an External predicate, and `of` still judges every one as not holding whatever Verdicts exist; a query that needs judgments reads the Ledger (add-certified-checking D11).

The fail-closed guarantee is stated for positive occurrences only, and the reasoning router refuses an SCC in which `not` reaches an `of` whose type has an External refinement (`external-under-negation`). Rust `Typer::typed` takes the judgment explicitly: `of` passes `holdsNone`, the FastChecker passes `holdsAll` and defers.

<option id="holds-none" outcome="chosen">

`of` uses `holdsNone`; queries read Verdicts from the Ledger.

</option>

<option id="read-verdicts" outcome="rejected">

`of` accepts a current `holds` or `certified` Verdict. A query would depend on the offline checker's progress, and currency needs two times in one solve.

</option>

- motivated_by:: [[tg.md/adr/0071-of-is-fail-closed-after-m6]] {weight: primary}
- motivated_by:: [[decisions#The reference's typed query can judge External predicates as not holding]] {weight: secondary, note: "the implementation section this decision frames"}

## A checking predicate declared in LF does not load if its source uses `not`

The tx guard refuses an `external` Link to a checking predicate whose `chk:lfSource` text contains the word `not`, with `external-predicate`, in both the Rust guard and the Lean reference (add-certified-checking 9.2).

The LF fragment excludes `not`, cut and CHR so that a derivation stays valid in any larger fact set. The check is a token scan, `lf_uses_not` in `guard.rs` and `usesNot` in `RefServe.lean`: identifier characters are ASCII letters, digits, `_` and `'`, and any word equal to `not` fails. A predicate with no `chk:lfSource`, such as one written as ordinary rules, may still use `not`. Two vectors cover it: "LF predicate with negation" and its twin without negation, which loads.

<option id="token-scan" outcome="chosen">

Scan the stored source for the word `not` at commit, before any solve.

</option>

<option id="lf-parser" outcome="deferred">

Ask lean-elpi's LF checker to reject negation. The shipped LF check does not do it, and the reference has no LF check to run, so the two sides could not be compared.

</option>

- motivated_by:: [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]] {weight: primary}
- motivated_by:: [[decisions#A checking predicate's LF source is stored on its own Atom]] {weight: secondary}

## An obligation outside the affected Contexts is judged because its Frame changed

`obligations_affected` assumes that the Frame of the obligation is the same before and after the commit; without that hypothesis it is false.

Replacing the `chk:mode` Link of an `external` Link (`offline` to `commit`) gives a new obligation in a Context that is not in `affected c`, so `deferred` does not hold it. The composed Checker still judges it: the mode Link is in the Frame, the Frame changes, and `commitObligations` adds every live commit-mode obligation whose Frame changed. `chk_step` uses the lemma only in the case where the Frame is unchanged. `Check/LedgerCommitTests.lean` pins the example. The lemma is proved (`Check/ObligationsKept.lean`, 2026-12-24): a Frame holds the whole Schema Layer, so an equal Frame means that typing in an unaffected Context reads the same Links. Widening the affected set was rejected, because the FastChecker would re-type Contexts whose typing did not change.

- motivated_by:: [[adr/0083-commit-mode-guarantee-covers-changed-frames]]

## The mode of an External predicate is read from its one chk:mode Link

`modeOf` reads only the `chk:mode` Link on an `external` Link; with none, several or an unparsable one the mode is `commit 0`, which fails closed.

It once read the first Link whose text parses. Then a `chk:note` could become the mode when the mode Link was asserted again unchanged: the Frame stayed equal, so no judge saw the new commit-mode obligation (found by the proof of `obligations_affected`, 2026-12-24). A mode must be a function of the Frame, so it cannot depend on the order of the live set.

- motivated_by:: [[adr/0064-external-predicates-are-prelude-links]]
- motivated_by:: [[adr/0083-commit-mode-guarantee-covers-changed-frames]]

## The offline drain loop is model-checked in TLA+, with a rejected Ledger commit rebuilt

`specs/tla/OfflineDrain.tla` models a client writer, the offline checker, the cascade and compaction, and TLC finds no violation for 3 Contexts and 4 obligations (add-certified-checking 8.6).

The checker judges a batch of at most two obligations against a snapshot, then proposes a Ledger commit; a client commit in between makes the kernel reject it, and the checker rebuilds it from the newest snapshot. The checked properties are that no obligation ever has two live Verdicts, that once client commits stop (at most 3) the Ledger reaches quiescence and stays there, and that a proposed commit is eventually accepted. 196,508 distinct states are explored in 11 s. Two planted bugs are caught: a commit that does not retract the previous Verdict breaks the first property, and a checker that never rebuilds a rejected commit breaks the other two. `scripts/check-drain-model.sh` runs it and needs Java.

The model abstracts the judge to a frame version and omits Certificates, so it shows the loop and not the solver.

<option id="tla" outcome="chosen">

TLA+ with TLC: a jar and Java are enough, and both fairness and liveness are checked.

</option>

<option id="quint" outcome="rejected">

Quint. It was not installed, and TLC needed only a download.

</option>

- motivated_by:: [[decisions#The offline checker judges outside the write transaction and keeps no state]] {weight: primary}
- motivated_by:: [[decisions#A Verdict id hashes the whole obligation, so a drain never asserts one id twice]] {weight: secondary}

## The scopes a goal reads include those only a Match reads

`scopesReached` is a predicate: `ctx m`, the scope of each clause reached through Calls, and every scope a reached body reads through `M |- G` or `of S X T`; `answers_scope_local` is proved over it (add-reasoning-proofs 1.1).

The first statement built the set from the Calls alone, so `ctx2 |- el X _ _` in a clause body read `ctx2` without it being reached, and the theorem was false. The proof lives in `Datalog/ScopeLocal.lean` because it needs the demand and permutation lemmas that come after `answers` in `Semantics.lean`. It shows the demanded pairs are the least set closed under demands, equal in both views, and that `naive` over them is the same list.

<option id="predicate" outcome="chosen">

A predicate `scopesReached`, with the clauses reached as an inductive, so there is no fuel to show adequate.

</option>

<option id="list-closure" outcome="rejected">

A list built by `demandClose` with every scope allowed. It needs a fuel proof and a monotonicity proof across views, and it still misses the scopes no Call names.

</option>

- motivated_by:: [[decisions#Scope-indexed perfect model]] {weight: primary}

## SCC-wise evaluation is proved equal to the perfect model component by component

`sccwise_eq_perfect` is proved in `Datalog/SccWise.lean`: the facts of each component are the least set closed under its clauses, and together they are the perfect model (add-reasoning-proofs 4.1).

The proof orders the components with a `Pairwise` fact: in `S.flatten` no component has an edge to a later one, so a component reads only finished facts positively and lower strata under `not`. A locality lemma compares two environments by predicate and polarity, which the pair-based `LocalProof` could not. The theorem assumes one arity per predicate and no clause headed by `of`.

<option id="invariant" outcome="chosen">

One invariant per prefix of a stratum: the facts so far are closed under the clauses of the components done and below every set closed under the whole stratum.

</option>

<option id="pair-locality" outcome="rejected">

Reuse `LocalProof` over demanded pairs. It lumps positive and negative reads, so a negation of a lower stratum would need the facts of the same stratum to agree.

</option>

- motivated_by:: [[decisions#The scopes a goal reads include those only a Match reads]] {weight: secondary}

## The Call-free Datalog answers equal M3's eval

`answers_noCall_eq_eval` proves the equality for Matches, comparisons, `not` and `M |- G` in `Datalog/NoCallAll.lean`; `answers_noCall_eq_eval_nf` is the negation-free step (add-reasoning-proofs 2.0, 2.4 and 2.5).

The statement needs four hypotheses, three pinned by a `#guard` in `Datalog/Tests.lean`: `q.here` not under `M |- G`, a view that is `ViewOk`, a Match in every scoped body, and no `here |- G` (which `ofGoal` flattens into the goals around it). `not` is proved by the simulation of its body in both directions, with invariants that tie the locals `annotate` computes to the variables the ordered walk has bound. The proof recurses on the one `Query.Goal` list that `lowerGoals` and `ofGoals` both read, carries which variables the ordered walk has bound, and shows soundness and completeness of the left-to-right evaluator against the any-order semantics.

<option id="simulation" outcome="chosen">

One simulation over the goal list, with a bound-variable invariant, instead of a relation between the lowered and the query goals.

</option>

<option id="relation" outcome="rejected">

A relation between each lowered literal and its goal. The two sides differ in how `here` and scoped goals read, so the relation would carry the same cases and a second induction.

</option>

- motivated_by:: [[decisions#The scopes a goal reads include those only a Match reads]] {weight: secondary}

## A Call in a query carries its scope, and Interp is scope-indexed

`Goal.call` has a `ScopeRef` like `Match`, `Goal.flatten` sets it from the enclosing `M |- G`, and `Interp` is `Scope → Id → List Term → Prop` (add-reasoning-proofs 3.1).

Before, `Goal.flatten` dropped the enclosing scope of a Call, which made `flatten_sat` false for one. A Call now reads its facts in the scope it is judged in, as the Datalog `ScopedInterp` does, so one `toInterp` fits both. A Call with scope `all` serialises as before, so no vector changed.

<option id="scoperef" outcome="chosen">

A `ScopeRef` field on the Call, set by `flatten` as for a Match.

</option>

<option id="scope-in-args" outcome="rejected">

The scope as an extra argument slot. It would make every Call's arity depend on lowering and hide the scope from `flatten`.

</option>

- motivated_by:: [[decisions#A Call in a query runs as one solve per Call and scope]] {weight: primary}

## A planned Call reads finite facts

`Step.call` binds a Call's arguments to each tuple of a finite `Facts` list, so `runWith F` is M3's `run` with Calls, and `plan_preserves_answers_calls` holds for every `F` (add-reasoning-proofs 3.2, 3.3).

A Call cannot enumerate a Prop, so a plan runs it over the tuples a reasoner already solved, one finite list per scope and predicate, as the executor's one solve per Call and scope gives. `I := factsI F` is the Interp it reads. A Call needs its scope variables bound and binds its argument variables, as a Match does; `SafeGoal`, `Goal.safeB`, `eligible`, `runBinds` and `greedy` treat it so. After binding, a step checks that every argument reads back as the tuple, so a `_` argument has no answer, as `SatGoal` says. `run` is `runWith noFacts`, so `plan_preserves_answers` and the vectors are unchanged, and `Query.prepare` still refuses a Call (`call-needs-reasoner`) before safety.

- motivated_by:: [[decisions#A Call in a query carries its scope, and Interp is scope-indexed]] {weight: primary}
- motivated_by:: [[decisions#A Call in a query runs as one solve per Call and scope]] {weight: secondary}

## encode_commits is proved for a new program and needs hypotheses beyond Good

`encode_commits` holds for a program none of whose ids is live, under hypotheses on the library, the vocabulary and the locals; re-committing a stored program is left to the differential tests (add-query-codec 3.6).

The proof found that `WF g` does not fix what a commit would: no shipped `q:` type is a Membership type, the shipped types carry only their shipped key marks and cardinalities, the library is a Context whose home chain reaches Root, the locals' Values are in bounds, and clause lengths are below `2^32`. Each is true of every graph a store reaches and is an explicit hypothesis of the theorem. The candidate of an assert-only delta has no retract and no cascade, `post = g ++ N`, and every emitted type is a shipped `q:` type; the other rules read the encoding through its closure (every object a Link names is another emitted element, a program reference, a local or a shape) and through its key entries over the post-delta graph. A stored program needs one more fact, that no key Link was added to an Atom after its transaction (`KeyTimed g`), so `isNoop` and `CollisionFreeIn` read the same entries.

- motivated_by:: [[decisions#Canonical programs are generated by construction]] {weight: secondary, note: "the same codec change"}

## retractProgram_commits is proved for programs whose walk fits and whose refs survive

The retraction of a stored program commits, and every other live program of its home decodes as before, under `RetractHyp` and two hypotheses on that program: its walk fits the shorter list, and its refs survive (add-query-codec 3.7).

`unpinned` leaves a fixpoint (`unpinned_fix`), so no live Element outside the retracted set names, homes or types a retracted node; with `HomeClosed` for other homes and `RootUnreferenced` for the root, no Link of a surviving id is cascaded (`survive`). The commit rules then follow from that, the closure of the cascade and the empty set of asserts. The decoders read through `readNode` and `findEl`, which see the same data after the cascade at every id outside it (`decAgree_retract`), so the walk is unchanged at equal fuel; the shorter list gives less fuel, which `hfit` covers. `RetractHyp` and the two fuel and refs hypotheses are facts of every graph a store reaches, kept as explicit hypotheses.

- motivated_by:: [[decisions#Retracting a stored program]] {weight: primary}

Stage 5c (2026-12-22) starts the coverage proofs. `TrPathOk.lean` proves what the builders emit: `GOk_call` (an ordinary Call, a placeholder `ph j` included, binds its arguments' variables), `GOk_linkGoal`, `GOk_elGoal` and `GOk_ofGoal`; and a Hoare-style triple `Hoare m Q` over `TM` that keeps `DefsOk` (every definition clause lowers, passes `GOk` and binds its head variables). `hoare_trPath` shows `trPath` binds both ends whatever is bound before it, including the literal-endpoint case, and that the definitions it makes satisfy `DefsOk`.

Stage 5c goes on (2026-12-23) with `Cover.lean` and `CoverFilter.lean`. `Cover P gs` says the goals are fine wherever `P` is bound; it is closed under `++`, `orderGoals` and `within`, and `ClauseOk.closeWith` turns it into the invariant for any definition closed over outside goals. `HoareI.kform` proves that the goals of a filter need only the variables of the environment, given that the state knows each of them (`EnvOk`), that the variable table has no duplicate (`TableOk`) and that each atom is a Call over them (`AtomOk`). `finishFilter_ok` (`CoverEnv.lean`) covers a group's goals with its filter, and `trElt_triple` (`CoverTriple.lean`) covers a triple with any verb and path, and `optionalCore_ok` (`CoverOptional.lean`) an optional part, by `HoareS.forIn`, the rule for the translator's loops. `Grows` now also says that the variable table never gets a duplicate, so the walk of `TMGrows.lean` proves `TableOk` for the whole translator. A literal subject with a variable verb, and a variable class, which the parser never produces, still bind their other variables (`failWith`), so the invariant holds for every AST.

The fragment theorem is proved (2026-12-23, add-query-frontends-proofs 1.1). `unionCore_ok` (`CoverUnion.lean`) covers a union, and `translator_ok` (`CoverAll.lean`) ties the cases together by induction on the fuel, so every definition of every AST is covered, not only of those the parser makes. `sparql_translate_fragment` (`Fragment.lean`) concludes that each clause of a successful translation is in the Datalog fragment. `unionCore` was split into `unionArgs`, `unionHead` and `unionClauses`, one per loop, and `EXISTS` and `MINUS` take only the shared variables their group binds; neither changes the output for a query within the depth limit.

Non-recursion is proved too (`sparql_translate_nonrecursive`, `NonRec.lean`), and needs no collision-freeness hypothesis, unlike what stage 4b above expected: `nameDefs` adds the clauses of a definition only when its id is new, so a body calls ids given before its own. For this `GOk` also says that a body calls only placeholders and builtins (`CallsOk`), which no definition's id can equal.

Renaming is proved (`sparql_translate_rename`, `Rename.lean`, 1.3). Value variables are numbered by first use, so the translator runs through the same states on a query and on its renaming, up to the names in the state (`Com`, `RenameRun.lean`). The renamed query has the same program, entry, modifiers and locals, and only its column names differ. The renaming must be injective and keep blank nodes blank, since a blank node is never projected.

`translate_guarded` is stated as a check on the output, `guardedProgram` (`Guarded.lean`, 1.4). It finds, bottom-up, the argument positions that may hold a filler and the flag that covers each, and requires that a filler reaches a Match, a typing atom, a comparison or a real-value position only with its flag tested, or in a Call that joins on that flag as well. The tests run it on the golden queries and the corpus.

`translate_guarded` is proved for every query (`GuardQuery.lean`, 2026-12-23) in a form that needs no search. A layout says of each argument of a predicate that it is real, the flag of a column, or the column that flag covers. The theorem gives layouts that every clause of the program keeps (`GuardedBy`), with the entry laid out as a flag beside each projected column. `GuardLoop.lean` holds the induction over filters, elements and groups, and `GuardName.lean` carries the layouts through naming. It has two hypotheses. The query is `WellDesigned`, which is what the checker tests: the proof uses that a maybe-unbound variable never reaches `EXISTS`, `MINUS` or a path predicate. And no two different definitions of the program share a hashed id (`NoClash`), a decidable condition on that one program; collision-freeness of the hash on all inputs could never hold. `GuardTests.lean` checks both hypotheses on the corpora and shows that a program without the flag test keeps no layouts at all.

The naming half of `sparql_translate_sound` is proved (`query_model`, `SemDefs.lean`, 2026-12-23, add-query-frontends-proofs 4.1). `GSat` (`Sem.lean`) is the meaning of a goal given what each predicate holds of. `DefEq` says that a predicate holds of exactly what its clauses derive. For a well-designed query without a hash clash, the named program is stratified and its perfect model satisfies `DefEq` for every definition the translator wrote. The rest of the proof can therefore work on the translator's own definitions and forget hashing, renumbering and strata. `Datalog/Sat.lean` proves that the engine's evaluation of a clause finds exactly its satisfying valuations, which needed `of` with an unbound variable to count as unsafe in `Lit.okAfter`. The operators so far (2026-12-23): `GS` (`SemRep.lean`) says that goals and a list of solutions mean the same, and it is proved for triple patterns (`GS.triple`), for filters given their `EXISTS` atoms (`finishFilter_sem`) and for what `unionCore` builds (`UShape.sem`), which `UNION`, `OPTIONAL` and `GRAPH` share. Since 2026-12-24 the translator's own output for a triple pattern and a `UNION` is proved (`triple_sem`, `union_sem`, `SemElt.lean`). This uses that groups translated apart share only source variables both bind (`Sep.later`), which follows from an invariant of the whole translator (`translator_low`, `Low.lean`). `MINUS` is proved too (`minus_sem`, `SemMinus.lean`), from the shape its guard lemma returns and from the fact that the reference binds only variables in scope (`eval_dom`). `OPTIONAL` is proved (`optional_sem`, `SemOptElt.lean`), given that a smaller group started from any solutions means what the reference says (`GroupSem`). It uses that evaluation depends only on the variables an element mentions (`eval_agree`) and that fuel past what the syntax needs changes nothing (`eval_fuel`, `SemFuel.lean`). `EXISTS` (`expr_sem`), `GRAPH` (`graph_sem`) and the loop over a group (`elts_sem`) close the induction (`translator_sem`, `SemGroup.lean`).

`sparql_translate_sound` is proved, without `sorry` (`SemQuery.lean`, 2026-12-24): the answers of the translated program over a view, decoded as rows, are as a set the rows of `Sparql.Ref` on the RDF projection of the scope. `sparql_translate_ordered` (`SemOrder.lean`) adds that the sequences after `ORDER BY`, `OFFSET` and `LIMIT` are equal when the Values of the view are inside the kernel bounds. The query must be well designed, its names must resolve, no two of its definitions may share a hashed id, and no `GRAPH` may stand inside another (the deviation `nested-graph`). The view must give every member Context the derived type `meta.context`; a Context declared with a refined atom type can fail this, and there the theorem says nothing. The fuel of the reference evaluator now depends on the query (`evalFuel`): the fixed 4096 lost all rows of a group with more patterns than that.

The open proofs, and printing back beyond flat SPARQL queries, moved to the change `add-query-frontends-proofs` on 2026-12-23, when `add-query-frontends` was archived.

Task 3.4 stage 1 (2026-12-22): `lift` (`Frontend/Sparql/Lift.lean`) reads back the flat image of `translate`: a single entry clause of link patterns, typing pairs, variable predicates and comparisons with certain flags. Ids print as literal id IRIs, which `resolveIri` reads back to the same Element, and variables take the shape's column names. `renderFor` prints a lifted query; everything else stays `not-expressible` until later stages. `LiftTests.lean` checks `translate (lift c) = c` over the corpus.

## A long requirement is split by behaviour, and a partial implementation is marked

A `frontends` requirement over OpenSpec's 500 characters keeps its name for its main behaviour, and each other behaviour becomes a requirement of its own (`tighten-frontends-requirements`, 2026-12-25).

- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {weight: secondary}

A link to a requirement with several behaviours does not say which one the code implements. Splitting showed three that the front-end run met only in part: a request had no deadline and no cancellation token, `run_compiled` collected its rows instead of using `RowStream`, and no run attached the `multi-valued-property` note. The spec kept these sentences, and the `implements` edges carried `confidence: partial` with a note, so `tg cypher` listed them. [[decisions#A front-end run streams its rows and looks for the note last]] closes them.

Rejected: moving the rules into scenarios, which are examples and would leave no normative sentence; and fenced prose, which the length check does not count.

## A front-end run streams its rows and looks for the note last

`stream_compiled` hands each row to a sink as its Answer arrives, and `run_compiled` collects them; the `multi-valued-property` note comes from a scan after the last row, on the budget the run left (`complete-frontend-runs`, 2026-12-26).

- motivated_by:: [[tg.md/adr/0074-budgets-across-engines]] {weight: primary, note: "the scan for the note draws on the run's version limit, deadline and token"}
- motivated_by:: [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]] {weight: primary, note: "rows a sink got before a run error are not a result"}

The accessed keys are read from the Compiled program (`accessed_keys`): in a Cypher query, a Match of constant type k whose object K is compared by `K =< K` and is not a node. A list of keys in `Compiled` would change the Lean type and the wire format for facts the program already holds. A property map and a SPARQL query access no key.

A front-end query is one Call of its entry predicate, and the executor solves a Call in full before its first Answer, so streaming saves the memory of the rows and not the time to the first one. The scenario "Rows stream without ORDER BY" was reworded to say so; an early first row would need engines that give the Answers of a Call as they derive them.

## Crates are published with their outside files linked in

The workspace's library and command-line crates go to crates.io from 0.2.1; files a crate needs from outside its folder are symbolic links inside it, which cargo packages as files (2026-12-26). `PUBLISHING.md` has the routine.

- motivated_by:: [[constraints#Constraints#lean-elpi platform]]

`metastrudel-core/data/` links three vocabulary tables of `testvectors/v1`, and `metastrudel-lean-sys/lean/` links the Lean package, with the query corpora its `#guard` tests embed in `testvectors/` beside it. In a published crate the build script copies those sources to `OUT_DIR` and runs Lake there, because a build may not write to its own crate. Internal dev-dependencies have a path and no version, so cargo drops them and the crates do not depend on each other in a circle. The conformance suites, the reference bridge and `xtask` stay unpublished: they read this repository's test vectors. Sixteen crates were published up to 0.3.0; `metastrudel-store-kv` is the seventeenth, and must go up before the redb and SQLite stores.

On Linux the build script links the static `libc++` and `libc++abi` of the Lean toolchain, because Lean's runtime there is built with them; `libstdc++` lacks their symbols, and every front-end conformance job failed to link with it.

Rejected: copying the files into the crates, which could drift from their source; and shipping a prebuilt Lean library, one per platform and over the 10 MB limit of crates.io.

## The metastrudel command line creates stores and reads both engines

`metastrudel create --engine redb|sqlite --store PATH` makes an empty durable store, and `metastrudel query` reads either engine without being told which (2026-12-26).

- motivated_by:: [[tg.md/adr/0047-query-time-is-a-run-parameter]]

A query looks at the first 16 bytes of the file: SQLite's fixed header selects the SQLite store, and anything else goes to redb, whose open reports a file that is not a store. The file's name decides nothing. `create` has no default engine, because the choice is permanent for that file, and it refuses a path that exists, whatever it holds. Creating is a separate command, so a mistyped path in a query still never makes a store.

The engine reads a view from several threads, so it takes a `Sync` one. The SQLite view was not, and no front-end query compiled against that store; its connection is now behind a lock held for one read at a time. Reads of one view therefore take turns, while separate views still read in parallel.

`metastrudel import` fills a store ([[decisions#Decisions#An import file is JSON lines with names]]). `crates/metastrudel-cli/tests/cli.rs` creates, fills and queries a store on each engine.

## An import file is JSON lines with names

`metastrudel import` reads one JSON object per line, each with a `kind`; lines refer to each other by name and never by id (add-cli-import D1, D2, 2026-12-26).

- motivated_by:: [[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]]
- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]]
- motivated_by:: [[tg.md/adr/0030-id-kinds-are-tagged]]

A name is the library's element or a fresh ULID, and is stored as a `q:Name` of the library, so queries find it at once. Unknown fields, repeated fields and inexact numbers are errors, which leaves room to extend the format. An element is homed in the library unless `in` names a context (D4).

Rejected: the Metastrudel DSL, which has no form for data; CSV, which needs a file and a mapping per type; RDF, which has no contexts as homes; Cypher `CREATE`, since front ends are read-only; ids in the file, which collide between stores; and ids hashed from names, which the top bit keeps for content-addressed atoms.

## Repeating an import is found by reading

A declared name the library has stands for its element, and a link is left out when a live one has the same type, subject, object and home (add-cli-import D3, 2026-12-26).

- motivated_by:: [[tg.md/adr/0018-versions-and-reassertion]]

Only subjects that were there before are read, so a first import reads nothing. Two equal links in one home therefore cannot be imported; queries could not tell them apart, since answers are sets. A property test imports generated files twice. Without `--home` each import makes a new library, so repeating one then adds a second copy.

## An import is one commit under the TxChecker

An import asserts everything in one client commit that the TxChecker judges, with no option to skip it or to split the file (add-cli-import D5, 2026-12-26; act-on-architecture-review, 2026-12-27).

- motivated_by:: [[tg.md/adr/0080-checker-lifetime-per-store]]

The FastChecker judged imports at first. It takes every External predicate to hold and knows no Ledger, so an import could store what a client commit may not. The TxChecker adds up to 0.2 s and 50 MB in the measured imports; the times below are those of the FastChecker.

Splitting would give up all or nothing. The price is memory and one long commit: the kernel holds the whole delta and the whole graph. In release mode on an Apple silicon laptop, 10,000 links between 1,000 atoms take 0.3 s on redb and 0.6 s on SQLite, and 100,000 between 10,000 take 3.9 s and 6.3 s, with 590 MB and 362 MB (2026-12-27). Until [[decisions#Decisions#The kernel looks Links up by subject]] a commit cost the square of its size, and the larger file took 90 s and 101 s.

## The kernel looks Links up by subject

`Cand` indexes the versions of the graph before and after a delta by id and by subject, so each kernel rule reads the versions of the Elements it judges and not the whole graph (cut-physical-costs, 2026-12-27).

- motivated_by:: [[constraints#Constraints#Decidable write-time checking]]

The lists keep the graph's order, so key entries, content ids and violations are the same as before. This holds for a commit that is judged on the whole store; most are judged on less ([[decisions#Decisions#A commit reads what its delta reaches]]).

## The member index sees types made in the same commit

A commit's `sub_of` Links are indexed before its other versions, so a Link of a Membership subtype made in the same commit gets its member-index row (cut-physical-costs D1, 2026-12-27).

- motivated_by:: [[tg.md/adr/0022-membership-by-subtype]] {weight: primary}
- motivated_by:: [[tg.md/adr/0059-on-disk-format-versioning]] {weight: secondary, note: "index set 2 rebuilds databases that may miss rows"}

A commit's versions are in id order. Before this, a Link whose id was below its type's `sub_of` Link got no row, and a member-of scan missed the Member in all three stores. The index-set version is now 2: a database of set 1 rebuilds its indexes at its next open, and a binary older than that then refuses it.

## A scan counts its indexes under a growing cap

A scan reads the index with the fewest entries for its pattern; it counts all of them up to 64 entries, then 512 and so on, until one is below the cap (cut-physical-costs D2, 2026-12-27).

- motivated_by:: [[tg.md/adr/0048-statistics-are-advisory]]

The estimate is still the exact smallest count, and choosing costs in proportion to it instead of to the largest index. Rejected: stored counts per key, which add writes to every commit, and samples, which could break the bound of an estimate on its scan.

## A database draws its identity at random

A durable store's identity is 62 random bits drawn at create, at least 2^62; it was a per-process counter, so the first database of every process had identity 1 (cut-physical-costs D3, 2026-12-27).

- motivated_by:: [[tg.md/adr/0080-checker-lifetime-per-store]] {weight: primary, note: "the FastChecker's cache tells stores apart by identity"}

`metastrudel-core` has no randomness, so the stores draw it, from the standard library's `RandomState`. In-memory stores keep the counter, which stays below 2^62. Databases made earlier keep the identity they have, and a copied file shares its original's.

## Calls join through an index on their bound arguments

The Datalog engine and the query executor find the tuples of a relation that agree with a Call's bound arguments in a hash index, made on first use (cut-physical-costs, 2026-12-27).

- motivated_by:: [[decisions#Decisions#Semi-naive Datalog engine returns no partial relation]]

Positions stay in insertion order, so answers come in the same order and use the same steps. Relations of fewer than 16 tuples are read whole in the Datalog engine. The Datalog differential passed with that limit at 16 and with it at 0, where every Call with a bound argument uses an index.

## Certificate requests carry the Frame

`OfflineChecker` sends the Lean side the obligation's Frame, not the live graph, so a request grows with the judging view and the 64 MiB request limit no longer bounds the store (cut-physical-costs D4, 2026-12-27).

- motivated_by:: [[tg.md/adr/0062-external-rules-read-a-judging-view]] {weight: primary}
- motivated_by:: [[tg.md/adr/0070-verdict-currency-by-frame-digest]] {weight: secondary, note: "the digest must come out the same"}

The Lean side computes the Frame again from what it gets. A Member of a rule home may be one through a Link outside the Frame, and the Frame of the Frame then lacks it. Rust checks for that, and sends the whole view in that case. Checking a stale Certificate again sends the current Frame and the one as of its time.

## A pool worker runs its own nested calls

A call into the Lean pool from one of its own workers runs at once on that worker, whatever lane it names (act-on-architecture-review D1, 2026-12-27).

- motivated_by:: [[tg.md/adr/0088-lean-pool-ownership-and-priority]] {weight: primary, note: "the reserved lane has one worker, which would wait for itself"}

A host callback runs on the worker of its solve. A Call handler that needs the codec there queued a job behind the solve that waited for it. The handler of `metastrudel-engine` uses no codec, so only an embedder's own handler could meet this.

## A typer keeps its reading for one solve

`ViewTyper` keeps the Elements it read and typing's memo tables until `Typer::begin_solve` says that another solve starts (act-on-architecture-review D2, 2026-12-27).

- motivated_by:: [[tg.md/adr/0071-of-is-fail-closed-after-m6]]

It tells views apart by address and as-of, which is sound only while a solve borrows the view: a later view at the same address got the answers of the earlier one. The memo tables hold facts of the present set and no External judgment, so they serve both judgments.

The check for External predicates under negation reads the view only if a rule negates a typing goal. Before, every solve read the whole view for it.

## Durable stores share what does not touch their storage

`metastrudel-store-kv` holds the keys, header check, view registry, writer slot, derived entries, index choice and retention policy of the redb and SQLite stores (act-on-architecture-review D3, 2026-12-27).

- motivated_by:: [[tg.md/adr/0059-on-disk-format-versioning]] {weight: primary, note: "both stores write the same keys and header"}

The copies had drifted: an export of a compacted database verified on SQLite and not on redb. Each store keeps its own transactions, crash handling and table reads. Rejected for now: one store over a key-value trait, because the transactions are where redb and SQLite differ, and the crash tests cover each as it is.

The policy thread asks its `Timer` how long it may sleep. The system's timer answers with the time to the next check; a scripted one is looked at every 5 ms.

## A commit reads what its delta reaches

`kernel::commit` fetches the schema and the versions near the delta through `WriteTx::index`, and judges the delta on them with the kernel rules and Checker it uses on a whole graph (act-on-architecture-review D5, 2026-12-27).

- motivated_by:: [[tg.md/adr/0092-commits-read-what-they-judge]] {weight: primary}

`Nearby` (`metastrudel-core/src/nearby.rs`) takes every version of a schema kind, the versions of the ids the delta names with their type, home and subject chains, the key Links of what it asserts, and the cascade of what it retracts. It declines a delta of the schema, a retracted Context, and a fetch above a quarter of the store (at least 4,096 versions), where one pass is cheaper.

`Checker::reads` says what the Checker needs beyond that. The default is the whole graph, so a Checker written before it stays right. The FastChecker needs the Members of the closed Contexts the delta affects, and the whole graph after another Checker's commit or for a Signature or a refinement. The TxChecker needs the whole graph while an `external` Link is live, because a Frame can reach anywhere.

`dry_run` still reads the whole store: its view is for queries.
