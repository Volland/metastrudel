---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Home implies membership

An element is a member of its home context, and of every context that links it by a Membership link.

## Context and Problem Statement

An element relates to contexts in two ways.

Its **home** is the single context it is asserted in (provenance). It is a **member** of every context that groups it, and there can be many. Two meanings of "in" put a heavy cognitive load on users. Home cannot be dropped, though: a Membership link is itself an element and needs a home, or membership would regress without end.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="home-implies-member" outcome="chosen">

The members of M are the elements whose home is M, plus those linked from M by a Membership link. Users only ask "what is in M?". Home is used only for "who said this?".

</option>

<option id="independent" outcome="rejected">

Home and membership are independent. An element could be asserted in M without being part of M. This gives two questions for every scoped query and a class of "asserted here but invisible here" bugs.

</option>

<option id="home-only" outcome="rejected">

Every element lives in exactly one context. This loses many-to-many grouping (one person in two teams), which is the core of a metagraph.

</option>

## Decision Outcome

Chosen option: "home-implies-member". This also settles predesign open question 4: membership is an ordinary Link of the bootstrap type Membership, not a dedicated row kind.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Anything asserted inside a closed context must conform to its signature, so a typed context cannot be written into with junk.

</consequence>

<consequence kind="bad">

The `contains` index is a union of the home index and Membership links. Stores must keep both in step, and retracting either can break a cardinality.

</consequence>

## More Information

Amended by [ADR 0021](0021-root-context-and-home-integrity.md) (Root context, home check, home in use), [ADR 0022](0022-membership-by-subtype.md) (subtypes of Membership), [ADR 0028](0028-global-view-is-a-scope.md) (the global view is a scope) and [ADR 0031](0031-meta-link-shapes-and-frozen-families.md) (the Context family is frozen while in use).

- motivated_by:: [[concept-model#Concept model#Home and Member]] {weight: primary}
