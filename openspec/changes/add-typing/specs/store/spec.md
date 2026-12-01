# Spec Delta

## ADDED Requirements

### Requirement: Checker sees the commits it builds on
The post-delta view SHALL name the transaction time of the last commit it builds on. After applying a commit that changed a version, the kernel SHALL notify the checker of the commit result (transaction time, asserted and retracted ids, cascade included). A rejected commit, or one that changed no version, SHALL NOT be notified.
Verification: integration (a recording test checker).

#### Scenario: Checker is notified of applied commits only
- **WHEN** three commits are made with a recording checker: one accepted, one rejected by the checker, and one that only re-asserts a live content-addressed Element
- **THEN** the checker is notified once, with the first commit's result

#### Scenario: Post-delta view names its base
- **GIVEN** a last commit at transaction time t1
- **WHEN** the checker of the next commit reads the post-delta view
- **THEN** the view reports t1 as the last commit it builds on

## MODIFIED Requirements

### Requirement: Lean reference and test vectors
metastrudel-ref SHALL produce versioned JSON test vectors: sequences of commits replayed from a fresh store, each with its transaction time and checker name (`none` by default), and the expected commit result and scans, or violation set. Every store SHALL reproduce every vector whose checker is `none`. Storage bytes are part of the store API. The harness SHALL read formats 1 and 2 (format 1 plus optional entries).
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
