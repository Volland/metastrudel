---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A Certificate proves derivability from its listed facts, checked by the Lean kernel with no new axiom

A Certificate states in Lean that an LF checking predicate's judgment is derivable from an explicit list of facts. The Lean kernel checks the proof term, and a verified Bool function checks that the facts are in the graph.

## Context and Problem Statement

An LF checking predicate on lean-elpi yields a proof term, and lean-elpi exports LF signatures and proof terms to Lean. What the exported term proves must be fixed, along with how it is tied to the stored graph and what trust it adds.

The graph is far too large to put into a Lean term, so a kernel-checked proof cannot quantify over the whole store. lean-elpi's interpreter and export are not verified (`tg.md/constraints.md`, lean-elpi trust boundary), and [ADR 0020](0020-identifier-space.md) keeps `Axioms.lean` empty.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="listed-facts" outcome="chosen">

A Certificate holds the obligation, its transaction time, the sorted list of facts the proof uses (EDB judgments and builtin comparisons on Values), the Lean declarations lean-elpi exports for the predicate's LF signature, and the proof term. Its statement is the exported judgment for the subject in Context M, with the EDB judgments interpreted as exactly the listed facts. Checking re-derives the declarations from the stored checking predicate and compares them byte for byte, has the Lean kernel accept the declarations and the proof, requires the proof's axioms to be among `propext`, `Quot.sound` and `Classical.choice`, and runs the verified `factsIn` (with `factsIn_iff`) against the judging view. LF checking predicates exclude negation, cut and CHR, so a derivation from listed facts stays valid in any larger fact set.

</option>

<option id="graph-in-term" outcome="rejected">

State the judgment over the whole graph and decide fact membership by kernel reduction. The term would embed the store, which is impossible beyond toy sizes.

</option>

<option id="own-lf-embedding" outcome="rejected">

A deep embedding of LF in Metastrudel's Lean, with its own export and a proof that the export is faithful. It would remove trust in lean-elpi's export, at the cost of re-implementing the LF layer that [ADR 0014](0014-rely-on-lean-elpi.md) chose to rely on. Deferred until a lean-elpi export theorem exists or is needed.

</option>

<option id="trust-solver" outcome="rejected">

No Certificates: trust lean-elpi's answer. That is what commit mode does, and it gives LF checking predicates no extra assurance.

</option>

## Decision Outcome

Chosen option: "listed-facts", because it is the only option that is both checkable at store scale and free of new trust in the solver.

A Certified Verdict no longer trusts lean-elpi's solver for its answer. It trusts exactly: the Lean kernel, which every proof already trusts; lean-elpi's export of the LF signature to Lean declarations, which defines what the statement means; the Lean compiler and runtime that run the compiled code below; the compiled `mkEdb` and `mkStatement` of `Cert/Base.lean`, total functions that build the inductive of fact judgments from the listed facts and the statement, pinned by golden vectors and `mkEdb_ctors`; the compiled `factsIn`, whose source is proved correct; the compiled decoding of `Codec.lean`, whose round trip is proved; the IO shell of `Cert/Check.lean` and Lean's axiom collector, which are not verified; and the identity hash, for collisions of frame digests. The exported declarations do not depend on the facts: the inductive of fact judgments is not part of them. The checking predicate is decoded from the Frame the Certificate is about, not from the store now. Nothing is added to `Axioms.lean`.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A Certified Verdict can be re-checked by a third party with Lean and `metastrudel-ref cert-check`, without lean-elpi's solver. A wrong answer from the solver shows up as `cert-rejected`, not as a false `holds`.

</consequence>

<consequence kind="bad">

The statement says "derivable in the exported families", so a defect in lean-elpi's export could make a Certificate prove something other than the predicate its author wrote. The claim is documented as stopping at the export.

</consequence>

<consequence kind="risk">

The Certificate environment needs Lean's `Init` and `Metastrudel.Cert.Base` compiled objects at run time, so the deployed engine ships them.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0070](0070-verdict-currency-by-frame-digest.md): a Certificate records the frame digest, its facts are checked against the Frame with that digest, and a stale Certificate whose `judgedAt` is below the compaction horizon is `unverifiable`. Round 3 (CC-05) lists the full trust base above and pins decoding to the judged Frame.

- motivated_by:: [[constraints#Constraints#lean-elpi trust boundary]] {weight: primary, note: "export and solver are not verified"}
- motivated_by:: [[tg.md/adr/0020-identifier-space]] {weight: primary, note: "no new axiom"}
- motivated_by:: [[tg.md/adr/0014-rely-on-lean-elpi]] {weight: secondary, note: "the LF layer and its export"}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: secondary, note: "what counts as proved"}
