---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# After compaction, the kernel judges only retained versions

Kernel rules that read retracted versions see only the versions compaction kept, so an id or a type whose every version was removed is judged as if it never existed.

## Context and Problem Statement

Three kernel rules read retracted versions, not only live ones: `no-update`, `id-collision` and `key-mark`.

`no-update` requires a new version to agree with every earlier version, `id-collision` rejects a content id that has a version of different key content, and `key-mark` freezes marks while the type has an instance in any version ([ADR 0034](0034-key-marks-are-permanent-and-complete.md)).

Compaction ([ADR 0055](0055-compaction-horizon.md)) removes retracted versions. Either the store keeps enough of them to answer those three rules exactly as before, or those rules change meaning on a compacted store.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="retained-history" outcome="chosen">

The kernel's input on a compacted store is the retained versions, as on any other store, and every kernel rule keeps its text. An id whose every version was removed has no earlier version, so `no-update` and `id-collision` do not constrain its next assert. A type whose every instance was removed has no instance, so `key-mark` lets its marks change. Every delta accepted before compaction is accepted after it with the same commit result, and for every rule other than these three the violation set is unchanged (Lean `compact_commit_accepts`, `compact_violations_agree`).

</option>

<option id="id-ledger" outcome="rejected">

Keep, for every removed id, its home, declared type, subject, object and a digest of its key content, plus a per-type "has had instances" flag, so that compaction never changes a verdict. A link's ledger entry is most of its stored bytes, so compaction would reclaim little beyond the secondary indexes, and the kernel would read a second structure beside the graph, with its own Lean model and proofs.

</option>

<option id="keep-last-version" outcome="rejected">

Never remove the last version of an id. Fresh-id Links are asserted once and retracted once, which is the common history, so compaction would reclaim almost nothing.

</option>

## Decision Outcome

Chosen option: "retained-history". Compaction is a forgetting operation: below the horizon nothing remains, not even the fact that an id was used. The kernel and its Lean model stay as they are; only the graph they are given is smaller.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

No kernel rule, Lean definition or Rust check changes. The compaction laws are stated over the existing `commit` and `WF`.

</consequence>

<consequence kind="bad">

After compaction, a fresh id that was used before the horizon can be asserted again with a different home, declared type, subject or object, and a key-marked type whose instances were all removed can change its marks, which then gives the same content a different id. Ids held outside the store across a compaction may name something else afterwards.

</consequence>

<consequence kind="risk">

A client that relied on `no-update` to detect reuse of an old id loses that check below the horizon. Fresh ids from `UlidGen` never repeat, so this needs a client that reuses ids on purpose.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0018-versions-and-reassertion]] {since: "2026-12-01", note: "a new version agrees with every retained earlier version"}
- amends:: [[tg.md/adr/0034-key-marks-are-permanent-and-complete]] {since: "2026-12-01", note: "marks are frozen while the type has a retained instance"}
- amends:: [[tg.md/adr/0020-identifier-space]] {since: "2026-12-01", note: "collisions are detected against retained versions"}
- motivated_by:: [[tg.md/adr/0055-compaction-horizon]] {weight: primary}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: secondary}
