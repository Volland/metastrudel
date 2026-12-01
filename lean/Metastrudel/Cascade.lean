import Metastrudel.Perm

/-!
# The cascade, and commit preserves well-formedness

Statements of the cascade laws and of `commit_preserves_wf`. Their proofs are
tracked exceptions (tasks 5.3 and 5.5): each needs the fixpoint argument that
`cascadeF` with fuel `|live| + 1` reaches its closure (every round adds at
least one new live id), and `commit_preserves_wf` additionally needs one
preservation lemma per rule. Until then they are checked on every commit of
every generated sequence (`metastrudel-ref check-small` and the differential
tests run every `check` after every commit). The baseline file in `lean/` counts them.
-/
namespace Metastrudel

-- @tg: verifies:: [[openspec:kernel#Cascading retract]] {level: proof}
/-- After a cascaded retract, no live link that survives touches a retracted
element, except a `domain` or `range` link whose object it is (which
`type-in-use` then rejects). -/
theorem cascade_closed (g : Graph) (R : List Id) :
    ∀ l ∈ g.liveSet, l.id ∉ cascade g R → ∀ s o, l.link = some (s, o) →
      s ∉ cascade g R ∧ ∀ x, o = .ref x → x ∈ cascade g R → (l.type = P.domain ∨ l.type = P.range) := by
  sorry

-- @tg: verifies:: [[openspec:kernel#Cascading retract]] {level: proof}
/-- Applying a cascaded retract keeps lifetime containment: a link that stays
live keeps a live subject. -/
theorem cascade_preserves_containment (g : Graph) (R : List Id) (t : Timestamp) :
    ∀ l ∈ Graph.liveSet (g.map (closeAt (cascade g R) t)), ∀ s o, l.link = some (s, o) →
      (∃ v ∈ g.liveSet, v.id = s) → ∃ v ∈ Graph.liveSet (g.map (closeAt (cascade g R) t)), v.id = s := by
  sorry

-- @tg: verifies:: [[openspec:kernel#Well-formed graphs]] {level: proof}
-- @tg: verifies:: [[openspec:kernel#Versions and liveness]] {level: proof}
-- @tg: verifies:: [[openspec:kernel#Id uniqueness]] {level: proof}
/-- A successful commit on a well-formed graph gives a well-formed graph. -/
theorem commit_preserves_wf {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (hw : WF H g) (h : commit H g d clock = .ok (g', r)) : WF H g' := by
  sorry

end Metastrudel
