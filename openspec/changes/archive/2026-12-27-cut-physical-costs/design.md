# Design

## Decisions

### D1. `sub_of` Links are indexed first

A commit's versions are in id order, and a Link's `members` row is made only if its type is in the Membership family at that moment. The durable stores now index the `sub_of` Links of a commit before the rest, as `create` already did. The in-memory store keeps its version order and adds the missing rows after the commit's versions are in.

### D2. Choosing an index counts under a growing cap

`source` needs the smallest count, not every count. All offered indexes are counted up to 64 entries, then 512, and so on, until one is below the cap. The estimate stays exact, so "Estimates bound scans" holds unchanged and nothing new is stored.

Rejected: stored counts per key, which add writes to every commit; sampled estimates, which could break the bound.

### D3. Database identity comes from the standard library's random keys

`metastrudel-core` has no randomness, so the stores draw the identity. `RandomState` is keyed from the operating system, which avoids a new dependency. The value has 62 random bits and is at least 2^62, above every value of the counter in-memory stores use, and fits the header's signed integer. Databases made before keep their identity, as the spec requires.

### D4. A Certificate request carries the Frame if the Frame gives itself back

The Lean side computes the Frame again from what it is sent. That gives the same Frame except when a Member of a rule home is one through a Link outside the Frame. Rust computes the Frame of the Frame, and sends the whole view when the two differ.
