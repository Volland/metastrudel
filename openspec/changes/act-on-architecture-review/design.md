# Design

## Decisions

### D1. A worker runs its own nested calls

A thread-local names the pool a worker belongs to. `run` and `run_until` run the job in place when the caller is such a worker, on either lane: an offline worker that waited for an offline worker could fill the pool the same way.

### D2. `begin_solve` ends a Typer's reading

The address and as-of of a view name it only while a solve borrows it. `Typer::begin_solve`, a method with an empty default, tells an implementation that a new solve starts. The memo tables of `Ps` are kept with the Elements, because they are facts of the present set alone.

Rejected: a lifetime on `Typer`. It states the rule in the type, but breaks every implementation and every place that keeps an `Arc<dyn Typer>`.

### D3. The stores share code, not a storage trait

The new crate holds the keys, the header check, the view registry, the writer slot, the derived entries, the choice of an index and the retention policy. A store gives the policy its reads and its compaction through `Maintained`.

Rejected for now: one store over an 8-method key-value trait. The transactions are where the two differ: redb needs a reopen after a failed write, SQLite a log and a reader pool, and the crash tests cover each as it is. A trait over them would have to be proved again by those tests for about 600 more shared lines.

### D4. The rest of the roadmap

| Item | Verdict | Needs |
|---|---|---|
| Commits that read only what a delta reaches | Done (D5) | |
| Compaction from `by_tx` | Done (D5) | |
| Frame digests by dependency | Later: saves offline judging when a shared library changes | Changes to ADR 0062 and 0070 and their Lean proofs |
| `frame(frame g) = frame g` | Later: removes the whole-view fallback of Certificates | A change to the Lean Frame and its proofs |
| `refines` only between atom types | Later | A Lean rule change; it can refuse data accepted today |
| Reading typing's Schema by type, not the whole view | Next: it needs no decision | A measurement on a large store |
| One Lean parse per front-end query, `accessed_keys` in the wire format | Later: a constant cost per query | A wire format change |
| Early first row for `LIMIT` | Later | Engines that give Answers of a Call as they find them |
| Remove `metastrudel-id` and `metastrudel-dsl-elpi` | Not advised | Both are published; removing them breaks users and saves about 200 lines |
| A `metastrudel-agent` crate | Optional | Moves public items of `metastrudel-types` |
| One `Database` interface | Worth doing after the commit path is settled | A design of its own |

### D5. The kernel judges a smaller graph, with the same code

The review asked for an overlay view in place of `snapshot()`. Every rule and both Checkers take a graph, so the change fetches a smaller one and leaves them alone. The Lean differentials then test the path that commits take.

What decides is that the fetched graph holds everything a rule looks up, and all of the schema. A test commits generated histories twice, with the indexes and without; removing any part of the fetch made it fail. One guard stays that no test fails without: a delta that touches a refined instance is judged on the whole store.

Compaction reads the retract entries of `by_tx` between the old horizon and the new one. Every earlier end is gone already.
