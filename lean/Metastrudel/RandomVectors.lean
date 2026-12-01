import Metastrudel.Vectors
import Metastrudel.CheckSmall

/-!
# Seeded random vectors for `metastrudel-ref gen`

A deterministic linear congruential generator picks deltas from the
check-small vocabulary plus the Money vocabulary, so the same seed always
writes the same files.
-/
namespace Metastrudel.RandomVectors
open Metastrudel.Js

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def pick {α} [Inhabited α] (s : Nat) (l : List α) : α := l[(s / 65536) % l.length]!

def opsPool : List Op := CheckSmall.ops ++ Sc.moneySchema ++ Sc.money5 ++ [.retract (Sc.moneyId Sc.shop 5)]

/-- `count` commits of 1–4 operations each. -/
def sequence (seed : Nat) (count : Nat) : Request := Id.run do
  let mut s := lcg (seed + 1)
  let mut commits : List (Delta × Timestamp) := []
  for i in [0:count] do
    s := lcg s
    let n := 1 + (s / 65536) % 4
    let mut d : Delta := []
    for _ in [0:n] do
      s := lcg s
      d := d ++ [pick s opsPool]
    commits := commits ++ [(d, (100 * (i + 1) : Int))]
  return { commits, scans := [⟨"all", ⟨none, none⟩, {}⟩] }

end Metastrudel.RandomVectors
