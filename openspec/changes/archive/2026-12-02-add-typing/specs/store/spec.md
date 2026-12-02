# Spec Delta

## ADDED Requirements

### Requirement: Checker sees the commits it builds on
The post-delta view SHALL name the store's identity, the transaction time of the last commit it builds on, and the candidate it judges (live sets before and after, resolved asserts, retract set with cascade). After a commit that changed a version, the kernel SHALL notify the checker with the store identity, the base transaction time and the commit result. A rejected commit, or one that changed no version, SHALL NOT be notified.
Verification: integration (a recording test checker).

#### Scenario: Checker is notified of applied commits only
- **WHEN** three commits are made with a recording checker: one accepted, one rejected by the checker, and one that only re-asserts a live content-addressed Element
- **THEN** the checker is notified once, with the first commit's store identity, base and result

#### Scenario: Post-delta view names its base
- **GIVEN** a last commit at transaction time t1
- **WHEN** the checker of the next commit reads the post-delta view
- **THEN** the view reports t1 as the last commit it builds on, and the store's identity

#### Scenario: Two stores have different identities
- **WHEN** two stores are created in one process and each replays the same commits with the same transaction times
- **THEN** their post-delta views report the same last commit and different store identities

### Requirement: Commits record their checker
Every applied commit SHALL record the name of the Checker that judged it (`none` for the no-op Checker), in its commit result. The post-delta view SHALL report the checker name of the last commit it builds on, or that it is unknown when the store does not know it ([[tg.md/adr/0080-checker-lifetime-per-store]]). A fresh store's last checker is unknown; a durable store (M5) persists it.
Verification: integration (a store that alternates checkers).

#### Scenario: Last checker is reported
- **GIVEN** a commit made with the no-op Checker, then a commit made with the FastChecker
- **WHEN** the checkers of the second and of a third commit read the post-delta view
- **THEN** the second sees the last checker `none`, and the third sees `fast`

#### Scenario: Fresh store has no last checker
- **WHEN** the checker of the first commit on a new store reads the post-delta view
- **THEN** the last checker is unknown

## MODIFIED Requirements

### Requirement: Lean reference and test vectors
metastrudel-ref SHALL produce versioned JSON test vectors ([[tg.md/adr/0073-test-vector-format-registry]]): commits replayed from a fresh store, each with its transaction time and checker name (`none` by default), and the expected commit result and scans, or violation set. Every store SHALL reproduce every vector whose checker is `none`; checker-named vectors are left to their checker. Storage bytes are part of the store API. The harness SHALL read formats 1 and 2.
Verification: differential.

#### Scenario: Vector replay
- **WHEN** a store replays a vector's commits from a fresh store with the vector's transaction times
- **THEN** every commit result, scan result and violation set equals the vector's

#### Scenario: Format version mismatch
- **WHEN** the test harness reads a vector file with an unknown format version
- **THEN** the harness exits with a failure that names the file and the version, and does not skip the file

#### Scenario: Checker-named vectors are left to their checker
- **WHEN** the store conformance suite meets a vector whose checker is `fast`
- **THEN** it does not replay it, and the FastChecker's tests replay it

#### Scenario: Format 1 vectors still replay
- **WHEN** the harness reads the format 1 corpus, regenerated for the M1 prelude
- **THEN** every vector replays with the checker `none`
