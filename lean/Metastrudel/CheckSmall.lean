import Metastrudel.Wf
import Metastrudel.Scenarios

/-!
# Small-scope model check (`metastrudel-ref check-small`)

Enumerate every graph reachable from the prelude with at most 6 client
elements, by deltas of at most 3 operations over a fixed vocabulary, and
check that every successful commit keeps `WF.check` true. The vocabulary
makes every rule reachable that guards `WF` within that size, including a
context type whose instance homes an element (for `context-type`).
-/
namespace Metastrudel.CheckSmall
open Metastrudel.Sc

def T := 80001
def P_ := 80005
def N_ := 80007

def vocabulary : List NewElement :=
  [⟨⟨T⟩, P.Root, P.Type_, none, none⟩,
   ⟨⟨80002⟩, P.Root, P.sub_of, some (⟨T⟩, .ref P.Context), none⟩,
   ⟨⟨80003⟩, P.Root, ⟨T⟩, none, none⟩,
   ⟨⟨80004⟩, ⟨80003⟩, ⟨T⟩, none, none⟩,
   ⟨⟨P_⟩, P.Root, P.Type_, none, none⟩,
   ⟨⟨80006⟩, P.Root, ⟨P_⟩, none, none⟩,
   ⟨⟨N_⟩, P.Root, P.Attribute, none, none⟩,
   ⟨⟨80008⟩, P.Root, ⟨N_⟩, some (⟨80006⟩, .val (.ofString "v")), none⟩]

def ops : List Op := vocabulary.map .assert ++ vocabulary.map (.retract ·.id)

/-- Subsets of at most `k` elements. -/
def subsets {α} : Nat → List α → List (List α)
  | _, [] => [[]]
  | 0, _ => [[]]
  | k + 1, x :: xs => (subsets k xs).map (x :: ·) ++ subsets (k + 1) xs

def clientCount (g : Graph) : Nat := (g.liveSet.filter fun e => !isPreludeId e.id).length

def stateKey (g : Graph) : List (Nat × Int) :=
  ((g.liveSet.filter fun e => !isPreludeId e.id).map fun e => (e.id.raw, e.valid.start)).mergeSort
    fun a b => a.1 ≤ b.1

structure Report where
  states : Nat
  commits : Nat
  accepted : Nat
  failure : Option String

/-- Breadth-first search to `depth` commits. -/
def run (disabled : List RuleId) (depth : Nat) : Report := Id.run do
  let deltas := (subsets 3 ops).filter (· ≠ [])
  let mut frontier : List Graph := [prelude]
  let mut seen : List (List (Nat × Int)) := [stateKey prelude]
  let mut commits := 0
  let mut accepted := 0
  for _ in [0:depth] do
    let mut next : List Graph := []
    for g in frontier do
      for d in deltas do
        commits := commits + 1
        match commitWith disabled blake3 g d (g.lastTx + 1) with
        | .error _ => pure ()
        | .ok (g', _) =>
          if clientCount g' ≤ 6 then
            accepted := accepted + 1
            if !WF.check blake3 g' then
              return ⟨seen.length, commits, accepted,
                some s!"WF broken after delta {repr d} on state {repr (stateKey g)}"⟩
            let key := stateKey g'
            if !seen.contains key then
              seen := key :: seen
              next := g' :: next
    frontier := next
  return ⟨seen.length, commits, accepted, none⟩

end Metastrudel.CheckSmall
