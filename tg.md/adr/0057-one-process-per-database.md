---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A database is opened by one process at a time

A durable store holds an exclusive operating-system lock on its database for as long as it is open, so one process reads and writes it at a time.

## Context and Problem Statement

[ADR 0026](0026-store-isolation.md) gives a store one writer, and its views are bounded by the last commit. Within one process the store object enforces both.

A database on disk can be opened by several processes, each with its own store object, and nothing in M0 says whether they may. SQLite allows many processes; redb allows one.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="exclusive-open" outcome="chosen">

Opening a database takes an exclusive, non-blocking advisory lock held until the store is closed or the process ends. A second open, from any process or from the same process, fails at once with a locked error naming the path. The operating system releases the lock when the process dies, so a killed process never leaves a stale lock.

</option>

<option id="one-writer-many-reader-processes" outcome="rejected">

Allow reader processes beside one writer process. The compaction horizon is clamped by open views ([ADR 0055](0055-compaction-horizon.md)), so every process's views would have to be registered in shared state on disk, and a reader that dies would have to be detected. redb supports no such mode, so the two stores would differ.

</option>

<option id="writer-lock-only" outcome="rejected">

Lock only for the duration of a write transaction. Two processes could then commit alternately, each with its own clock, and each would have to reload the last commit's transaction time before every commit to keep transaction time increasing.

</option>

## Decision Outcome

Chosen option: "exclusive-open". It is the strictest choice, and can be relaxed later without breaking a client; the reverse would break clients that rely on sharing.

**Amendment (2026-12-01).** The lock is taken on the main database file itself, not on a `<path>.lock` file named by the path string. An advisory lock belongs to the file (its device and inode), so a symlink, a hard link or another spelling of the path reaches the same lock; a lock file named by the path did not, and two processes could then write one SQLite database. The redb store hands the locked file to redb through its storage backend, so the file is locked once. Open detects a network file system from the file-system type (`statfs` on Unix, the volume type on Windows) and refuses it with `OpenError::NetworkFileSystem`, instead of trusting a lock that may not hold there.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Single-writer isolation, the view registry and the last commit's transaction time are all in-process state, exactly as in the in-memory store.

</consequence>

<consequence kind="bad">

A second tool, such as a backup or a read-only inspector, cannot open a database while the server has it open. It must go through the owning process.

</consequence>

<consequence kind="risk">

Advisory locks are unreliable on some network file systems. Databases on network file systems are not supported in v1, and open refuses the file systems it can detect; one it cannot detect (an unusual FUSE mount) is still unprotected.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0026-store-isolation]] {since: "2026-12-01", note: "the single writer is enforced across processes by exclusive open"}
- motivated_by:: [[tg.md/adr/0023-bitemporal-time-model]] {weight: secondary}
