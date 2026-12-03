import Metastrudel.Cascade
import Metastrudel.ScenarioTests

/-!
# Commit preserves well-formedness only on reachable graphs

`WF` checks closed versions only for disjoint transaction intervals and for
key-content agreement of content-addressed ids. A closed key-link version
whose subject is not live is not content-addressed, so two closed versions of
one key-link id may disagree. A commit that re-asserts the subject (with other
key links) passes every rule (`idCollision` looks only at the ids it asserts),
and afterwards the two versions are content-addressed and collide. So
`commit_preserves_wf` is stated for `Reachable` graphs.
-/
namespace Metastrudel.Sc

/-- `base` plus `moneySchema` committed at 1: Money key-marked with amount and
currency (reachable: the `#guard` below). -/
def cexG0 : Graph := base ++
  ([(70007, 2), (70008, 7), (70009, 7), (70011, 70012), (70012, 2), (70013, 10), (70014, 10)].map
    fun (i, t) => (⟨⟨i⟩, 1, ⟨t⟩, none, Interval.from_ 1, Interval.from_ 1⟩ : Element)) ++
  [⟨70100, 1, 17, some (70007, .ref 70008), Interval.from_ 1, Interval.from_ 1⟩,
   ⟨70101, 1, 17, some (70007, .ref 70009), Interval.from_ 1, Interval.from_ 1⟩]

#guard finalGraph [(moneySchema, 1)] == cexG0
/-- Two closed versions of one key-link id on the never-live `moneyId shop 5`, with different amounts. -/
def cexV1 : Element := ⟨⟨80000⟩, ⟨shop⟩, ⟨amount⟩, some (moneyId shop 5, .val (.dec 7 0)), Interval.always, ⟨2, some 3⟩⟩
def cexV2 : Element := ⟨⟨80000⟩, ⟨shop⟩, ⟨amount⟩, some (moneyId shop 5, .val (.dec 8 0)), Interval.always, ⟨4, some 5⟩⟩
/-- A `WF` graph that no store reaches. -/
def cexG : Graph := cexG0 ++ [cexV1, cexV2]

/-- `cexG` is well-formed, `money5` commits on it, and the result is not
well-formed (its `noCollisionB` fails). Checked by evaluation: the kernel
cannot reduce the commit's hashing and sorting within its limits. -/
def commit_preserves_wf_needs_reachability : Bool :=
  WF.check blake3 cexG &&
  match commit blake3 cexG money5 10 with
  | .ok (g', _) => !WF.check blake3 g' && !noCollisionB g' g'.liveSet
  | .error _ => false

#guard commit_preserves_wf_needs_reachability

end Metastrudel.Sc
