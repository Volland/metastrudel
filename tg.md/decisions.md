---
type: Decision
status: accepted
date: 2026-12-01
openspec: [kernel, store, typing, query-codec]
---
# Decisions

Local design decisions of the M0 kernel (add-kernel D1, D6–D10), M1 typing (add-typing D1, D2, D5, D7, D9) and M2 codec (add-query-codec D1, D2, D4, D6, D7, D9). The other design decisions are ADRs and are not copied here.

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

`affected_complete` says a Context outside the affected set keeps its violations, so `fastcheck_preserves_typedwf` holds on a typed-well-formed graph. The downward closure of clause 5 fixes review round 3, TY-01.

In Lean (`lean/Metastrudel/FastCheck.lean`) the touched Elements are `c.N` and the live versions of `c.C`, and the laws hold for candidates shaped as `mkCand` builds them (`Cand.Shaped`). `affected_complete` is a tracked exception there, checked on every affected-set and FastChecker scenario; the other laws are proved.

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

The `q:` vocabulary is 141 shipped Elements with fixed ids in `[2^15, 2^16)`, and every store starts from `base := prelude ++ qVocab` (add-query-codec D1).

- motivated_by:: [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]] {weight: primary}
- motivated_by:: [[tg.md/adr/0078-hypothetical-clauses-are-not-rules]] {weight: secondary, note: "q:HypClause takes a free id: the table is append-only"}
- motivated_by:: [[constraints#lean-elpi platform]] {weight: secondary, note: "base_wf by decide +kernel, as prelude_wf"}

`WF` accepts a reserved id only for an Element of `qVocab`, which must still pass the shape, content-id and key checks; the `prelude` rule rejects a retract of any reserved id. Layers are unchanged: `q:Match` is Schema and a builtin is Data.

In Rust, `metastrudel_core::vocab::base` is the one seed of every store and of every test graph that stands for a fresh store; `prelude::prelude` alone is the prelude table and nothing more. `vocab::base_version` hashes the base tables (the prelude, then `q`), each length-prefixed, for the database header of [[tg.md/adr/0072-base-version-on-disk]].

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
