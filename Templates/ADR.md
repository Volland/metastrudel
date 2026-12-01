---
type: [Decision, ADR]
status: proposed
date: YYYY-MM-DD
decision-makers: []
---
# {short title of the decision}

{The decision in one sentence, at most 250 characters. It is the record's summary in search and in the index.}

## Context and Problem Statement

{Describe the context and the problem in two or three sentences.}

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="{option-1}" outcome="chosen">

{option 1}: {why it won}

</option>

<option id="{option-2}" outcome="rejected">

{option 2}: {why it lost}

</option>

## Decision Outcome

Chosen option: "{option 1}", because {justification}.

### Consequences

<consequence kind="good">

{positive consequence}

</consequence>

<consequence kind="bad">

{negative consequence}

</consequence>

## More Information

Link code that realizes this decision with `// @tg: implements:: [[adr:NNNN]]`, or one of its options with `[[adr:NNNN#^option-id]]`, and earlier records it replaces with a line `Supersedes [NNNN. Title](NNNN-title.md)`. `tg ontology` says what each heading and element is for.
