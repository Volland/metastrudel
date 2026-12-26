# Design

## Decisions

### D1. The accessed keys are read from the Compiled program

A Compiled query does not list the property keys it reads. The Cypher translator writes an access `v.k` as `k V K, K =< K` in one clause (`access` in `Cypher/Translate.lean`). So a key is accessed when a clause has a link Match of constant type k, with subtypes, whose object is a variable K, and the goal `K =< K`, and no Atom Match on K. The last condition excludes `MATCH (a)-[:k]->(b) WHERE b <= b`, whose object is a node.

Rejected: a list of keys in `Compiled`. It changes the Lean type, the wire format and the vectors, for facts the program already holds.

### D2. Rows go to a sink

A `Run` borrows its plan, so an iterator that owns both would borrow from itself. `stream_compiled` takes a sink that gets each row and may stop the run. It returns the outcome and the notes at the end. Rows a sink got are provisional until `stream_compiled` returns `Ok`: a run error means the caller must discard them, as ADR 0075 requires.

With `ORDER BY` the rows are collected and sorted first, up to the `sorted-rows` limit. `run_compiled` collects the rows of the sink. Without `ORDER BY` it returns them in whole-row order, so that equal runs print alike.

### D3. The note draws on the run's budget

The scan for the note reads the versions of the accessed keys after the last row. It counts against the version limit and checks the deadline and the token, and a run that passes them there ends as any other. A free scan would let a request with a small budget read a whole key.
