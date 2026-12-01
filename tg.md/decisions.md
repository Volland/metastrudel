---
type: Decision
status: accepted
date: 2026-12-01
openspec: [kernel, store]
---
# Decisions

Local design decisions of the M0 kernel (add-kernel design D1, D6–D10). D2–D5 are ADRs 0023, 0019, 0020 and 0025 and are not copied here.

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

Ids are 32-hex strings, bytes base64, 64-bit integers decimal strings; vector files carry `"format": 1`.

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
