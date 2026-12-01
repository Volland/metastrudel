# Design

## Context

This is a greenfield repository: there is no code yet. The concept model is in ADRs 0002–0013, and ADRs 0017–0034 (added by this change, after the spec reviews in `docs/review/SPEC_REVIEW-r1.md` and `docs/review/SPEC_REVIEW.md`) settle what the kernel needed before it could be written. The kernel rules are in `tg.md/kernel-invariants.md`, and the vocabulary is in `CONTEXT.md`. Source precedence is [[tg.md/adr/0027-proof-first-and-source-precedence]]: Lean source, then these specs, then the kernel invariants; `docs/predesign.md` is history wherever a spec covers the topic. Two constraints shape every decision:

- **The toolchain.** Lean 4.35.0 with no Mathlib (`tg.md/constraints.md`, lean-elpi platform).
- **The proof-first policy** ([[tg.md/adr/0027-proof-first-and-source-precedence]]). Lean comes first, then Rust, then differential tests against the Lean reference.

Motivation: see proposal.md (Why). Requirements: see `specs/kernel` and `specs/store`.

## Goals / Non-Goals

**Goals:**

- One Lean model that is both the specification and the executable reference (`metastrudel-ref`), with every kernel rule proved in the agreement form `check = true ↔ Prop`, and one theorem that commits keep graphs well-formed.
- Kernel rules and commit ordering implemented once in Rust (`metastrudel-core`), so that every store reuses them and none can skip them.
- A conformance suite that a future store (redb, sqlite at M5) adopts with one call.

**Non-Goals:**

- Signature conformance, `Typed` and the FastChecker (M1). Commit takes a `Checker`, but M0 ships only a no-op checker and a test checker. The kernel does know the prelude ids of `domain`, `range`, `key`, `sub_of` and Membership, because rules in `kernel-invariants` name them.
- Persistence, durability, crash recovery and compaction (M5).
- Time-range scans and the transaction-time index (M3). M0 has six logical indexes.
- lean-elpi and the query codec (M2). The Lean package does not depend on lean-elpi yet, but it pins the same toolchain.

## Decisions

### D1. Lean: one list-based model, used for both spec and reference

`Graph := List Element`, where an `Element` value is one version. `Delta := List Op` with `Op := assert NewElement | retract Id`, read as a set (`[[kernel-invariants#^delta-set]]`): `commit` normalises the delta by deduplication and sorting before anything else, and `commit_perm` proves that the input order does not matter.

`commit : Graph → Delta → Timestamp → Except (List Violation) (Graph × CommitResult)`. The violation list is the sorted, duplicate-free set of every kernel violation, at the granularity of `[[kernel-invariants#^violations]]`. `Violation := { source : Source, rule : RuleId, elements : List Id, context : Option Id }` with `Source := kernel | checker (name : String)` ([[tg.md/adr/0033-violation-model-and-post-delta-view]]); the Lean model only produces `kernel` violations, and the Rust `Checker` adds `checker` ones. As-of is a filter. Every rule `I` has `I : Graph → Delta → Prop`, `I.check : Graph → Delta → Bool` and `I.check_iff`. `WF : Graph → Prop` is the conjunction of all state rules, with `prelude_wf` and `commit_preserves_wf`. `metastrudel-ref` runs the same definitions, so the spec is the reference and nothing has to be proved about a second implementation.

- *Alternative:* `Std.HashMap`-based executables proved to refine the list model. Rejected for M0: vectors are small, and refinement proofs add cost without adding assurance yet.
- *Alternative:* return only the first violation. Rejected: "first" depends on iteration order, which the Rust store would then have to copy.

### D2. Time, versions and liveness ([[tg.md/adr/0023-bitemporal-time-model]])

Time is an `Int64` count of microseconds since the Unix epoch, UTC. Intervals are half-open `[start, end)`, where `end : Option Timestamp` and `none` means open (∞). An empty or reversed interval is `malformed`.

- **Transaction time** is `max(clock, previous + 1)`, one per non-empty commit. The store takes a `Clock` when it is opened; tests and the differential bridge pass a scripted clock so that Rust and `metastrudel-ref` use the same times. The Lean `commit` takes the timestamp as an argument and requires it to exceed every transaction time in the graph.
- **Valid time** is supplied by the client and defaults to `[commit time, ∞)`. It is fixed per version. A content-addressed Atom and its key links are timeless: always `[min Timestamp, ∞)` ([[tg.md/adr/0029-content-addressed-elements-are-timeless]]).
- **Value units.** A `Time` value counts microseconds since 1970-01-01T00:00:00Z (UTC), like transaction and valid time; a `Duration` value counts microseconds.
- **`NewElement`** is what a client asserts: id, home, declared type, link, optional valid interval. It has no transaction interval. `Element` is the stored version.
- **Live** means: has a version whose transaction interval is open. Valid time plays no part.
- **Views.** `AsOf::Tx(t)` shows every version recorded at `t`, at any valid time. `AsOf::Bitemporal { valid, tx }` also filters on valid time. `AsOf::Now` resolves, when the view opens, to `Bitemporal { tx: last commit, valid: max(clock, last commit) }`, so valid time follows the store clock between commits; vectors and the bridge only ever carry the resolved form. A transaction time after the last commit is refused.

The predesign's `retract(id, at)` becomes `retract(id)`, because tx end is the commit time. A valid-time correction is a retract and an assert of the same id in one delta ([[tg.md/adr/0018-versions-and-reassertion]]), which keeps identity; the cascade still retracts the links, and the client asserts them again. Correcting a context also re-asserts everything homed in it (`home-in-use`), and correcting an element that key links point at also re-asserts the values keyed on it (`key-stable`). An `amend-valid` operation is planned for M3.

### D3. Ids ([[tg.md/adr/0019-key-marks-and-recursive-content-ids]], [[tg.md/adr/0020-identifier-space]], [[tg.md/adr/0030-id-kinds-are-tagged]])

`Id = u128`. Bit 127 tags the kind: set for hash-derived ids (content ids and key-link ids), clear for every other id (`id-kind`).

- **Reserved ids** are `[0, 2^16)`: the prelude uses `[1, 2^15)` and shipped vocabularies use `[2^15, 2^16)` ([[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]]); 0 is never an id. **Prelude ids** are listed in `[[kernel-invariants#^prelude-table]]`. `Prelude.lean` is the source: `metastrudel-ref` writes `testvectors/v1/prelude.json` from it, and the `metastrudel-core` table is generated from that file, so the two cannot drift.
- **Fresh ids** come from the caller's `IdGen`. `metastrudel-id` ships `UlidGen`, a monotonic ULID generator: within one millisecond it increments the random part, so ids from one generator strictly increase. Their 48-bit time prefix keeps them far above the reserved range, and keeps bit 127 clear until the millisecond count reaches `2^47`, about 4,400 years from now. The kernel does not trust uniqueness; `duplicate-id` enforces it.
- **Key entries.** `KeyEntry := (type : Id, object : Term, subs : List KeyEntry)`, with `subs` sorted by identity bytes. A link's key entry lists the key entries of the key links on it, recursively, so position links on argument links are part of the identity.
- **Content ids** are the first 16 bytes of `BLAKE3("metastrudel/v1/el" ‖ home ‖ type ‖ sorted key entries)` with bit 127 set. **Key link ids** are the first 16 bytes of `BLAKE3("metastrudel/v1/kl" ‖ subject ‖ key entry)` with bit 127 set. Setting the bit keeps hash-derived ids out of the reserved range by construction.
- **Collisions.** On assert of a content id that already has a version, the kernel compares key content and reports `id-collision` on a mismatch. Key marks never change once their type has an instance in any version ([[tg.md/adr/0034-key-marks-are-permanent-and-complete]]), so the key content of every version of an id is computed under the same marks.

### D4. BLAKE3 in pure Lean, with no axiom

`Metastrudel/Blake3.lean` is a portable BLAKE3 (the hash only, no keyed or XOF modes), tested against the official BLAKE3 test vectors with `#guard`. The spec does not assume the hash is injective, because a 128-bit function of unbounded input is not. Instead `NoCollision g` (distinct key contents in `g` have distinct ids) is a decidable part of `WF`, the `id-collision` check maintains it, and `contentId_perm` is proved from sorting alone. `Metastrudel/Axioms.lean` exists and is empty.

The kernel functions take the hash as a parameter (`H : ByteArray → Id`), so a Rust unit test can inject an 8-bit hash and exercise the collision path.

- *Alternative:* an injectivity axiom. Rejected: it contradicts the concrete definition, so every theorem using it would rest on an inconsistent assumption.
- *Alternative:* `@[extern]` to C BLAKE3. Rejected: it would put foreign code inside the reference.

### D5. Two encodings: identity and storage ([[tg.md/adr/0025-identity-and-storage-encodings]])

**Identity encoding `metastrudel/v1`** fixes the bytes that are hashed: an id as 16 big-endian bytes; a Value as a primitive tag (0–7 in rank order Bool, Int, Dec, Str, Bytes, Time, Duration, Iri) followed by its payload; a Term as a tag plus an id or a Value; a key entry as type, object, a `u32` count and the sub-entries. It never changes; a different rule would be `metastrudel/v2` with new domain tags.

**Storage encoding `0x01`** is the canonical encoding of a stored version: version byte, shape tag, ids, each interval as `i64` start then a presence byte plus `i64` end, and the link fields. It embeds Values in their identity bytes today, but it may change without changing any id.

Primitive payloads, each fixed-width or with a big-endian `u32` length prefix:

- **Bool:** one byte, `0` or `1`.
- **Int, Time, Duration:** `i64` (Time in µs since the Unix epoch, UTC; Duration in µs).
- **Dec:** `(mantissa : i128, scale : u8)`, with `|m| < 2^96` and `scale ≤ 28`, normalised so the mantissa has no trailing decimal zeros, and zero is `(0, 0)`.
- **Str, Iri:** valid UTF-8, as given, at most 1,048,576 bytes; an Iri is non-empty. Not normalised; equality is bytewise.
- **Bytes:** at most 1,048,576 bytes.

Canonicity follows from the fixed layout, which keeps `decode_encode_bytes` and its converse short structural proofs. Values outside these bounds are `malformed`. The same layout makes the identity encoding prefix-free, so `identityBytes_injective` holds: two different (home, type, key entries) inputs never give the same hashed bytes, and an equal id is always a true hash collision.

The storage encoding is part of the store API: every store produces the canonical bytes for a version (vectors carry them), while its physical layout is its own choice.

- *Alternative:* LEB128 varints. Rejected: minimality has to be checked and proved.

### D6. One commit driver in `metastrudel-core`

`metastrudel-core::kernel` holds pure functions over `&dyn ReadView` and a `Delta`: `cascade` and one `check_*` per rule id, each mirroring its Lean `check` (the Bool function, not the Prop), plus `check_delta`, which returns the violation set.

Commit ordering has one owner. `metastrudel-core::kernel::commit(tx, checker)` normalises the delta, computes the cascade, builds one read-only `PostDeltaView` (the last commit overlaid with the normalised delta and its cascade, [[tg.md/adr/0033-violation-model-and-post-delta-view]]), runs `check_delta` over it, runs the supplied `Checker` over the same view, and then calls the store's `apply(CheckedDelta, Timestamp)`. The `Checker` signature is `check_delta(&self, view: &PostDeltaView, delta: &Delta) -> Vec<Violation>`, and an empty result accepts. `CheckedDelta` has a private constructor, so only the kernel can produce one and a store cannot apply an unchecked delta. Stores therefore only store and index.

The predesign's `metastrudel-tx` is not part of M0. At M1 it becomes the place that composes the FastChecker and the ElpiChecker into the one `Checker` handed to commit; it never orders or repeats the kernel checks.

- *Alternative:* each store's `commit` calls `check_delta` by convention. Rejected: one forgotten call removes every invariant, and only a test would notice.

### D7. Crate layout

- `metastrudel-core`: types, both codecs, the traits (`Store`, `ReadView`, `WriteTx`, `Checker`, `IdGen`, `Clock`), and `kernel`. No I/O, no clock and no randomness. `Element` and `NewElement` hold `link: Option<(Id, Term)>`, so a subject without an object cannot be built.
- `metastrudel-id`: `UlidGen` and `SystemClock`, the only M0 code that reads a clock or a random source.
- `metastrudel-store-conformance`: a **library** exposing `run_all<S: Store>(make: impl Fn(Arc<dyn Clock>) -> S)` and one function per requirement.
- `metastrudel-store-mem`: the in-memory store. Its `tests/` call `run_all`.
- `metastrudel-ref-bridge` (dev-only): talks to `metastrudel-ref`.

This deviates from the predesign's `metastrudel-store/tests/conformance.rs`, because a suite under `tests/` cannot be reused by other crates.

### D8. In-memory store concurrency

State is one struct behind an `RwLock`: versions in a `BTreeMap<(Id, Timestamp), Row>` keyed by id and transaction start, six index `BTreeSet`s of key tuples, and the last commit time. There is one write transaction at a time, guarded by a separate `Mutex`; a second `write()` returns `WriteBusy`. The write guard is released when the `WriteTx` is committed or dropped, so an abandoned transaction writes nothing and does not block the next writer.

A read view pins its timestamp when opened and takes the read lock for each call. Commit runs every check on the read side, then takes the write lock once to insert rows and index entries, close transaction ends and advance the last commit time. A reader therefore never sees a half-applied commit, and a failed commit never takes the write lock. Views at a timestamp after the last commit are refused, so nothing a later commit writes can appear in an open view.

A `loom` test model-checks the interleavings of one commit against two readers.

- *Alternative:* lock-free reads decided by interval containment alone. Rejected: it needs unsynchronised access to maps under mutation, and it lets a view at a future time observe a commit in progress.

### D9. The Lean–Rust bridge

`metastrudel-ref` has two modes:

- `metastrudel-ref gen --seed N --count K --out testvectors/v1/`: writes vectors.
- `metastrudel-ref serve`: line-delimited JSON over stdin/stdout.

A request is a sequence of commits, each a delta and a transaction time, replayed from the prelude, plus named scans to run after each commit. A reply holds, per commit, the commit result or the violation set, and the scan results as sets. Starting from the prelude means every graph the tests see is reachable; behaviour on ill-formed graphs is not defined and not tested.

Proptest keeps one `serve` process per test binary. The JSON carries ids as 32-hex strings, bytes as base64 and 64-bit integers as decimal strings; every version appears with its storage bytes, so the codec is checked on every vector. Vector files carry `"format": 1`, and an unknown format fails the harness.

### D10. Scan semantics for subtype closure

`TyFilter::WithSubtypes(t)` expands to the `sub_of` closure, found by walking the by-object index on `sub_of` Links. `sub_of` is global ([[tg.md/adr/0013-rules-scoped-by-home]]), so the closure depends only on the view's time, not on a Context, and `sub-cycle` guarantees the walk terminates. The member index uses the same closure under Membership ([[tg.md/adr/0022-membership-by-subtype]]); `member-type` keeps that set of link types stable while links exist, and `context-type` does the same for the subtypes of Context that the `home` check walks ([[tg.md/adr/0031-meta-link-shapes-and-frozen-families]]).

### D11. Verification mapping

Proofs (Lean, no `sorry`, no axiom):

| Theorem | Verifies |
|---|---|
| `decode_encode_bytes`, `encode_decode_bytes` | Canonical byte encoding |
| `Value.lt_of_prim_lt`, `Value.ne_of_prim_ne` | Primitive values |
| `contentId_perm` | Content-addressed identity |
| `layer_some_of_wf`, `universe_strict`, `layer_check_iff` | Layers, Layer rule |
| `prelude_wf` | Prelude |
| `member_of_home`, `member_check_iff` | Membership |
| `home_reaches_root` | Home |
| one `check_iff` per rule id (20 ids) | the matching requirement |
| `identityBytes_injective` | Identity encoding is versioned apart from storage, Content id collisions are detected |
| `cascade_preserves_containment`, `cascade_closed` | Cascading retract |
| `apply_preserves_fields` | Immutability, Re-assertion creates a version |
| `commit_monotone_time` | Commits preserve the past |
| `commit_perm` | Delta semantics |
| `commit_preserves_wf` | Well-formed graphs, Versions and liveness, Id uniqueness |

Not proofs: Atomic commit and Isolation are about the Rust store under concurrency, so they are integration tests with a `loom` model check. Every other store requirement is differential or integration, as stated in the specs. `cargo-mutants` runs on `metastrudel-core::kernel`; a surviving mutant means a missing vector.

## Risks / Trade-offs

- **[A pure-Lean BLAKE3 bug]** → Check it against the official test vectors at build time (`#guard`). Rust uses the `blake3` crate, so any disagreement shows up in the first differential vector.
- **[127-bit content ids]** → About 63.5 bits of collision resistance after the kind bit ([[tg.md/adr/0030-id-kinds-are-tagged]]). A collision is detected and rejected, never merged ([[tg.md/adr/0020-identifier-space]]). Widening `Id` would be `metastrudel/v2`.
- **[The list-based `metastrudel-ref` is slow on long sequences]** → Bound the proptest size (≤ 200 Elements, ≤ 10 commits of ≤ 20 ops), and cover large-graph index behaviour with Rust-only integration tests. Before the proofs land, `metastrudel-ref check-small` enumerates every graph reachable from the prelude with ≤ 6 client elements and every delta of ≤ 3 ops, and checks that each successful commit keeps every rule true (a small-scope model check).
- **[`commit_preserves_wf` and the `cascade_*` proofs take longer than planned]** → They may land as tracked `sorry`s that are reported in tasks. The statements, the per-commit `check` in differential tests and the `sorry` baseline still land, and the count may not grow afterwards.
- **[Cascade on a valid-time correction is heavy]** → Correcting one atom re-asserts its links. Accepted for M0; a "replace" operation would need its own containment proof.
- **[Dec bounds tie the model to `rust_decimal`]** → The bounds are part of `metastrudel/v1`. Widening them is `metastrudel/v2`.
- **[One writer at a time]** → Enough for v1, which has no distributed storage ([[tg.md/adr/0026-store-isolation]]).

## Migration Plan

Greenfield: there is nothing to migrate. Rollback means reverting the change.

## Open Questions

- The exact shape of the `Stats` trait that the planner will need (M3). For M0 it holds element counts per index and a "versions touched" counter, which the index requirement test uses.
- ADRs 0017–0034 are `proposed`. Each records a default chosen in the review; the author accepts or changes them before the Lean work starts.
