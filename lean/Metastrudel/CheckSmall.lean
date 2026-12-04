import Metastrudel.Wf
import Metastrudel.Scenarios
import Metastrudel.Compaction

/-!
# Small-scope model check (`metastrudel-ref check-small`)

Enumerate every graph reachable from the prelude with at most 6 client
elements, by deltas of at most 3 operations over a fixed vocabulary, and
check that every successful commit keeps `WF.check` true. The vocabulary
makes every rule reachable that guards `WF` within that size, including a
context type whose instance homes an element (for `context-type`).

Compaction (task 3.3 of `add-persistent-stores`): after each commit that
reaches a new state, compact it at every reachable horizon (each transaction
time of the graph, up to its last commit) where compaction removes a version,
and check that the compacted graph keeps `WF.check` and that every next commit
agrees (`compact_commit_accepts`): a delta accepted on the graph is accepted on
the compacted graph with the same result, giving the compacted successor.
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
  /-- Compactions checked, and commits compared after them. -/
  compactions : Nat := 0
  compared : Nat := 0

/-- The horizons worth checking on `g`: its transaction times up to the last
commit at which compaction removes a version. -/
def horizons (g : Graph) : List Timestamp :=
  let ts := (g.flatMap fun e => e.tx.start :: e.tx.stop.toList).eraseDups.filter (· ≤ g.lastTx)
  ts.filter fun h => (compact h g).length < g.length

/-- `compact_commit_accepts` and `WF` on one graph and horizon; the failure, if any. -/
def checkCompaction (disabled : List RuleId) (deltas : List Delta) (g : Graph) (h : Timestamp) :
    Nat × Option String := Id.run do
  let c := compact h g
  if !WF.check blake3 c then return (0, some s!"WF broken by compaction to {h} of state {repr (stateKey g)}")
  let mut n := 0
  for d in deltas do
    if let .ok (g2, r) := commitWith disabled blake3 g d (g.lastTx + 1) then
      n := n + 1
      match commitWith disabled blake3 c d (g.lastTx + 1) with
      | .ok (c2, r2) =>
        if r2 != r || c2 != compact h g2 then
          return (n, some s!"commit after compaction to {h} differs for delta {repr d} on state {repr (stateKey g)}")
      | .error _ =>
        return (n, some s!"commit after compaction to {h} rejected delta {repr d} on state {repr (stateKey g)}")
  return (n, none)

/-- Breadth-first search to `depth` commits. -/
def run (disabled : List RuleId) (depth : Nat) (compact : Bool := true) : Report := Id.run do
  let deltas := (subsets 3 ops).filter (· ≠ [])
  let mut frontier : List Graph := [prelude]
  let mut seen : List (List (Nat × Int)) := [stateKey prelude]
  let mut commits := 0
  let mut accepted := 0
  let mut compactions := 0
  let mut compared := 0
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
                some s!"WF broken after delta {repr d} on state {repr (stateKey g)}", compactions, compared⟩
            let key := stateKey g'
            if !seen.contains key then
              seen := key :: seen
              next := g' :: next
              if compact then
                for h in horizons g' do
                  compactions := compactions + 1
                  let (n, f) := checkCompaction disabled deltas g' h
                  compared := compared + n
                  if f.isSome then return ⟨seen.length, commits, accepted, f, compactions, compared⟩
    frontier := next
  return ⟨seen.length, commits, accepted, none, compactions, compared⟩

end Metastrudel.CheckSmall
