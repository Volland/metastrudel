import Metastrudel.Datalog.Semantics

/-!
# `check-small --reasoning`: the small-scope check of the Datalog semantics

Task 3.3 of `add-reasoning`. Every rule base of at most 4 clauses drawn from
a fixed vocabulary of 16 clause templates over 3 unary predicates (Matches on
one link type, Calls, `not`, `;`, `=`, `!=` and `M |- G`), on every graph of
the 3 atoms a, b (members of the Context m) and c (in Root) with at most 3
`e` Links from a pool of 4 (so at most 6 client elements). For each
stratified rule base, with `M` the evaluator's model on every pair:

* `M` is closed under `tp` (Calls and `not` both reading `M`);
* stratum by stratum, with the lower strata fixed, `M`'s part is closed under
  the stratum's operator and is contained in every model the enumeration
  finds: every closed subset of it (all subsets when it holds at most
  `exhaustiveMax` facts, else every subset missing one fact). By `tp_monotone`
  that makes it the least one;
* `M` equals `evalSCCs`.

`--neg-reads-current` runs the same checks on a mutant evaluator whose `not`
reads the current stratum's facts instead of the lower strata; the check must
fail on it.

This is an executable shell (IO, partial loops are allowed here only).
-/
namespace Metastrudel.CheckSmallReasoning

open Metastrudel Metastrudel.Datalog
open Metastrudel.Eval (CmpOp)

/-! ## The vocabulary -/

def e : Id := 75000
def m : Id := 75001
def a : Id := 75010
def b : Id := 75011
def c : Id := 75012
def p0 : Id := 75020
def p1 : Id := 75021
def p2 : Id := 75022

def el (id home ty : Id) (link : Option (Id × Term) := none) : Element :=
  ⟨id, home, ty, link, ⟨0, none⟩, ⟨0, none⟩⟩

def now : AsOf := .tx 0

/-- The schema: the link type `e` and the Context m. -/
def schema : List Element := [el e P.Root P.LinkType, el m P.Root P.Context]

/-- The client atoms: a and b members of m, c in Root. -/
def atoms : List Element := [el a m P.Node, el b m P.Node, el c P.Root P.Node]

/-- The pool of `e` Links: a→b and b→c in m, c→a and a→a in Root. -/
def edgePool : List Element :=
  [el 75030 m e (some (a, .ref b)), el 75031 m e (some (b, .ref c)),
   el 75032 P.Root e (some (c, .ref a)), el 75033 P.Root e (some (a, .ref a))]

/-- The subsets of `l` with at most `n` members. -/
def subsetsUpTo {α : Type} : Nat → List α → List (List α)
  | _, [] => [[]]
  | 0, _ => [[]]
  | n + 1, x :: xs => subsetsUpTo (n + 1) xs ++ (subsetsUpTo n xs).map (x :: ·)

def graphs : List Graph := (subsetsUpTo 3 edgePool).map fun ls => schema ++ atoms ++ ls

def X : DTerm := .var 0
def Y : DTerm := .var 1

def eM (s o : DTerm) : Lit := .match_ ⟨none, none, some (.ref e), some s, some o, false, some .link⟩
def call (p : Id) (t : DTerm) : Lit := .call p [t]
def cl (p : Id) (body : List Lit) : DClause := ⟨p, [X], body, 0⟩

/-- The clause templates. -/
def templates : List DClause :=
  [cl p0 [eM X Y], cl p1 [eM Y X],
   cl p0 [eM X Y, call p0 Y], cl p0 [eM X Y, call p1 Y], cl p1 [eM X Y, call p0 Y], cl p1 [eM Y X, call p1 Y],
   cl p2 [call p0 X], cl p2 [call p1 X, call p0 X],
   cl p2 [eM X Y, .neg [call p0 Y]], cl p2 [eM X Y, .neg [call p1 X]],
   cl p1 [eM Y X, .neg [call p2 Y]], cl p0 [eM Y X, .neg [call p2 X]],
   cl p1 [.or [call p0 X] [eM X Y]], cl p0 [.cmp .eq X (.ref a)],
   cl p2 [eM X Y, .cmp .ne Y (.ref b)], cl p2 [.scoped (.ref m) [eM X Y]]]

/-- Rule bases of 1 to 4 distinct templates, as template indices. -/
def ruleBases : List (List Nat) :=
  (subsetsUpTo 4 (List.range templates.length)).filter (!·.isEmpty)

/-! ## The evaluator under check -/

/-- The mutant: `not` reads the current stratum's facts instead of the lower strata. -/
def naiveNegCurrent (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) : FactSet :=
  match stratify P with
  | .error _ => []
  | .ok S => S.foldl (fun lower st =>
      let ps := st.flatten
      normFacts (lower ++ iter (fun J => tpOn (clausesOn ps P) (view g a) (adom P (view g a)) (pairsOn ps D) J (lower ++ J))
        (naiveFuel P g a D) [])) []

def fsubB (I J : FactSet) : Bool := I.all (J.contains ·)

/-- Strata of `H` at most this size are checked against every subset. -/
def exhaustiveMax : Nat := 10

/-- Every subset of `l`. -/
def allSubsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := allSubsets xs; r ++ r.map (x :: ·)

structure Counts where
  cases : Nat := 0
  stratified : Nat := 0
  strata : Nat := 0
  exhaustive : Nat := 0
  models : Nat := 0
  facts : Nat := 0

/-- The first law the model `M` of `P` on `g` breaks, if any; and the counts. -/
def checkCase (ev : List DClause → Graph → AsOf → List (Scope × Id) → FactSet)
    (P : List DClause) (g : Graph) (n : Counts) : Option String × Counts := Id.run do
  let mut n := { n with cases := n.cases + 1 }
  match stratify P with
  | .error _ => return (none, n)
  | .ok S =>
    n := { n with stratified := n.stratified + 1 }
    let V := view g now
    let dom := adom P V
    let U := allPairs P V
    let M := ev P g now U
    n := { n with facts := n.facts + M.length }
    unless fsubB (tp P g now M M) M do return (some "the model is not closed under tp", n)
    for k in List.range S.length do
      let below := (S.take k).flatten.flatten
      let here := (S.getD k []).flatten
      let lower := onPreds below M
      let H := onPreds here M
      let step := fun K => tpOn (clausesOn here P) V dom (pairsOn here U) lower (lower ++ K)
      n := { n with strata := n.strata + 1 }
      unless fsubB (step H) H do return (some s!"stratum {k} is not closed under its operator", n)
      let cands := if H.length ≤ exhaustiveMax then allSubsets H else H.map fun f => H.erase f
      if H.length ≤ exhaustiveMax then n := { n with exhaustive := n.exhaustive + 1 }
      for K in cands do
        if fsubB (step K) K then
          n := { n with models := n.models + 1 }
          unless fsubB H K do return (some s!"stratum {k} is not contained in the model {repr K}", n)
    unless M == evalSCCs P g now do return (some "the model differs from evalSCCs", n)
    return (none, n)

structure Failure where
  rules : List Nat
  graph : Nat
  why : String

/-- Run every case, stopping at the first failure. -/
def run (mutant : Bool) : Option Failure × Counts := Id.run do
  let ev := if mutant then naiveNegCurrent else naive
  let mut n : Counts := {}
  for rs in ruleBases do
    let P := rs.map (templates.getD · default)
    for (g, gi) in graphs.zipIdx do
      let (f, n') := checkCase ev P g n
      n := n'
      if let some why := f then return (some ⟨rs, gi, why⟩, n)
  return (none, n)

-- @tg: verifies:: [[openspec:reasoning#Least-fixpoint semantics]] {level: unit}
-- @tg: verifies:: [[openspec:reasoning#Routing preserves answers#SCC-wise equals whole]] {level: unit}
def main (mutant : Bool) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let (f, n) := run mutant
  let t1 ← IO.monoMsNow
  IO.println s!"check-small --reasoning{if mutant then " --neg-reads-current" else ""}: {templates.length} clause templates, {ruleBases.length} rule bases of ≤ 4 clauses over 3 predicates, {graphs.length} graphs of ≤ 6 client elements"
  IO.println s!"{n.cases} cases, {n.stratified} stratified, {n.facts} facts derived, {n.strata} strata ({n.exhaustive} against every subset), {n.models} models found ({t1 - t0} ms)"
  match f, mutant with
  | none, false =>
    IO.println "every law held: naive is closed under tp, least in each stratum among the models found, and equals evalSCCs"
    return 0
  | some x, false =>
    IO.eprintln s!"FAILED: {x.why}\n  rule base {x.rules.map (templates.getD · default) |> repr}\n  graph {x.graph}"
    return 1
  | none, true => IO.eprintln "the mutation (not reads the current stratum) was not detected"; return 3
  | some x, true =>
    IO.eprintln s!"FAILED as expected with not reading the current stratum: {x.why}\n  rule base {x.rules.map (templates.getD · default) |> repr}\n  graph {x.graph}"
    return 1

end Metastrudel.CheckSmallReasoning
