---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Checking predicates read only the judging view of their context

A checking predicate sees only its Context's members, the Meta and Schema layers, and the links on the Context. A verdict is current while that view is unchanged.

## Context and Problem Statement

lean-elpi host predicates can scan any scope, including All, so what a checking predicate reads must be bounded.

If a checking predicate may read anything, any commit anywhere can change its answer, so an offline verdict would be stale after every commit, and incremental re-checking at commit would have no sound bound.

M1 already re-checks per affected Context, and [ADR 0013](0013-rules-scoped-by-home.md) scopes what is allowed to the conforming Context.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="judging-view" outcome="chosen">

The ElpiChecker gives the reasoner a read view clipped to the judging view of the obligation's Context M: the Meta and Schema layers, M's members, the Links whose subject is M or, transitively, such a Link (M's `conforms_to` Links and their Bindings), and the members of the home of every rule-defined predicate its rule base reaches, since those homes define its clauses ([[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]]). Every host predicate answers from it, in every scope. A Verdict is current exactly when the judging view as of its transaction time equals the judging view now. Because the judge is a function of the judging view, a current Verdict's outcome is the outcome a new judgment would give (`judge_frame_congr`, which is true by definition; that the Rust `FrameView` lists the judging view is tested differentially). This holds offline because the step limit is part of the mode, and only for the same lean-elpi version.

</option>

<option id="unrestricted" outcome="rejected">

Let checking predicates read the whole view and treat every Verdict as stale after any commit. Offline checking would never settle on a busy store.

</option>

<option id="members-only" outcome="rejected">

Clip to M's members only. They could not see `sub_of`, Bindings or `domain`/`range` Links, which typing rules need, so they would reimplement typing from incomplete data.

</option>

<option id="declared-read-set" outcome="rejected">

Let each checking predicate declare the scopes it reads. More precise, but the declaration is a second thing to keep correct, and a wrong one silently breaks currency.

</option>

## Decision Outcome

Chosen option: "judging-view". Including the whole Schema layer is conservative: any schema change makes every Verdict stale. Schema changes are rare, and the same change already invalidates the FastChecker's compiled rule table.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Currency has one decidable definition, which Lean states and Rust matches. Ledger commits leave every other Context's judging view unchanged, so recording Verdicts never re-triggers them. (2026-12-24: this needs the `ledger-scope` rule to limit Ledger commits to Verdict Atoms and their own Links; the proof, `ledger_commit_keeps_frames`, is still open.)

</consequence>

<consequence kind="bad">

A checking predicate that needs facts from another Context cannot see them. The facts must be linked into M by Membership, or the refinement moved to the Context that holds them.

</consequence>

<consequence kind="risk">

Clipping depends on every host-predicate path going through the clipped view. An integration test scans the scope All from a checking predicate and checks that nothing outside the judging view is returned.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0070](0070-verdict-currency-by-frame-digest.md): "current" now means that the digest of the judging view at the last commit equals the digest the Verdict records, so currency never reads a view as of `judgedAt` and survives compaction.

- motivated_by:: [[tg.md/adr/0013-rules-scoped-by-home]] {weight: primary, note: "rules bind a conforming Context"}
- motivated_by:: [[tg.md/adr/0010-negation-is-scoped-absence]] {weight: secondary, note: "a goal is judged in a scope"}
- motivated_by:: [[tg.md/adr/0005-parameterised-signatures]] {weight: secondary, note: "Bindings are part of what a rule needs"}
