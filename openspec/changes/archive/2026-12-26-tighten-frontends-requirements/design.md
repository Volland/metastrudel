# Design

## Context

OpenSpec counts the prose of a requirement up to its first scenario, with the `Verification:` line and without fenced blocks. The two grammars are fenced and stay where they were.

## Decisions

### D1. Split by behaviour, keep the names

A requirement that states one behaviour is reworded. One that states several keeps its name for the main one, and each other behaviour becomes a requirement. Names of existing requirements do not change, because code, tests and docs cite them.

Rejected: moving rules into scenarios only. A scenario is an example with one test, and a rule that holds for all inputs would lose its normative sentence.

Rejected: putting prose in fenced blocks, which the length check skips. It would pass the check and leave the text as hard to read.

### D2. Scenarios stay where they are

OpenSpec refuses a MODIFIED requirement that omits a scenario, also when the scenario moves to another requirement. So existing scenarios keep their place and their links, and a new requirement gets a scenario of its own.

### D3. A partial implementation is marked, not reworded

Where the code does less than the spec says, the spec keeps the sentence and the `implements` edge carries `{confidence: partial}` with a note. Closing the gaps changes behaviour and belongs to another change.
