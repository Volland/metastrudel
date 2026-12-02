import Metastrudel.Graph
import Metastrudel.Vocab

/-!
# Scenario helpers

A small vocabulary for writing deltas, used by the scenario `#guard`s, the
named test vectors and `metastrudel-ref`.
-/
namespace Metastrudel
namespace Sc

def atom (id home type : Nat) (valid : Option Interval := none) : Op :=
  .assert ⟨⟨id⟩, ⟨home⟩, ⟨type⟩, none, valid⟩
def link (id home type s : Nat) (o : Term) (valid : Option Interval := none) : Op :=
  .assert ⟨⟨id⟩, ⟨home⟩, ⟨type⟩, some (⟨s⟩, o), valid⟩
def ref (n : Nat) : Term := .ref ⟨n⟩
def retract (id : Nat) : Op := .retract ⟨id⟩

/-- The outcome of one commit, as compared by tests. -/
inductive Outcome
  | ok (r : CommitResult)
  | err (vs : List Violation)
  deriving DecidableEq, Repr

/-- Replay commits from the initial graph `base`; a failed commit leaves the graph unchanged. -/
def replay (H : Bytes → Bytes) (steps : List (Delta × Timestamp)) : Graph × List Outcome :=
  steps.foldl (fun (g, outs) (d, clock) =>
    match commit H g d clock with
    | .ok (g', r) => (g', outs ++ [.ok r])
    | .error vs => (g, outs ++ [.err vs])) (base, [])

def run (steps : List (Delta × Timestamp)) : Graph × List Outcome := replay blake3 steps
def outcomes (steps : List (Delta × Timestamp)) : List Outcome := (run steps).2
def last (steps : List (Delta × Timestamp)) : Outcome := (outcomes steps).getLastD (.err [])

/-- The (rule, elements) pairs of the last outcome's violations. -/
def lastViols (steps : List (Delta × Timestamp)) : List (String × List Nat) :=
  match last steps with
  | .err vs => vs.map fun v => (v.rule.name, v.elements.map (·.raw))
  | .ok _ => []

def isOk : Outcome → Bool | .ok _ => true | .err _ => false

-- Common ids for examples
def person := 70000
def alice := 70001
def bob := 70002
def name := 70003
def team42 := 70004

/-- Person : Type, name : Attribute, alice : Person. -/
def basic : Delta :=
  [atom person 1 2, atom name 1 7, atom alice 1 person, link 70010 1 name alice (.val (.ofString "Alice"))]

end Sc
end Metastrudel
