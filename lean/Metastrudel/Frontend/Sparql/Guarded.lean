import Metastrudel.Frontend.Sparql.Translate

/-!
# A variable that may be unbound is guarded

`add-query-frontends-proofs` 1.4. An unbound variable is carried as the filler `false` beside
its flag. `fills` finds, bottom-up, the argument positions of each definition that may hold a
`false` the translator put there, and `guardedProgram` checks that such a value reaches a Match,
a typing atom, a comparison or any other position of a Call only under its guard `B = true`.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Query (Goal Clause Slot)

/-- The positive goals of a body, those in a scope included. -/
def flatPos : List Goal → List Goal
  | [] => []
  | .within s b :: gs => .within s [] :: flatPos b ++ flatPos gs
  | g :: gs => g :: flatPos gs

/-- The goals under a negation. -/
def negGoals (gs : List Goal) : List Goal := (flatPos gs).flatMap fun | .not b => flatPos b | _ => []

/-- What is known of a clause: its head, the variables of its body that may hold a filler, and
the pairs `(f, x)` such that `x` holds a real value whenever `f` is `true`. -/
structure ClauseFills where
  pred : Id
  args : List QTerm
  loose : List Nat
  covers : List (QTerm × Nat)

abbrev Fills := List ClauseFills

/-- Position `i` of `p` may hold a filler or a false flag. -/
def Fills.has (T : Fills) (p : Id) (i : Nat) : Bool :=
  T.any fun e => e.pred == p && match e.args[i]? with
    | some (.var x) => e.loose.contains x
    | some t => t == ff
    | none => false

/-- Position `i` of `p` holds a real value whenever position `a` is `true`. -/
def Fills.flag (T : Fills) (p : Id) (a i : Nat) : Bool :=
  T.all fun e => !(e.pred == p) || e.args[a]? == some ff || match e.args[a]?, e.args[i]? with
    | some f, some (.var x) => !e.loose.contains x || e.covers.contains (f, x)
    | _, some t => !(t == ff)
    | _, none => true

/-- The variables a Call may give a filler to. -/
def callFills (T : Fills) : Goal → List Nat
  | .call p args => args.zipIdx.flatMap fun (t, i) => if T.has p i then termVars t else []
  | _ => []

/-- The pairs `(f, x)` of arguments of a Call such that `x` is real whenever `f` is `true`. -/
def callCovers (T : Fills) : Goal → List (QTerm × Nat)
  | .call p args => args.zipIdx.flatMap fun (t, i) =>
      if T.has p i then (termVars t).flatMap fun x =>
        args.zipIdx.filterMap fun (f, a) => if a != i && T.flag p a i then some (f, x) else none
      else []
  | _ => []

/-- The variables of a body that may hold a filler, no flag of theirs tested for `true`. -/
def loose (T : Fills) (body : List Goal) : List Nat :=
  let gs := flatPos body
  let cs := gs.flatMap (callCovers T)
  (gs.flatMap (callFills T)).filter fun x =>
    !cs.any fun (f, y) => y == x && gs.contains (.call Eval.Builtin.eq [f, tt])

/-- A Call of a definition may take a filler `x` where the definition holds a real value when it
also takes the flag of `x` where the definition holds only `true`: the rows never join. A flag
may go anywhere in it. -/
def joinGuarded (T : Fills) (cs : List (QTerm × Nat)) (p : Id) (args : List QTerm) (x : Nat) : Bool :=
  T.any (·.pred == p) && (cs.any (·.1 == .var x) ||
    args.zipIdx.any fun (f, a) => cs.contains (f, x) && !T.has p a)

/-- A goal uses no variable of `bad`, but in a position that expects a filler, in a flag test, or
in a Call that joins on its flag as well. -/
def goalGuarded (T : Fills) (cs : List (QTerm × Nat)) (bad : List Nat) : Goal → Bool
  | .match_ m => (slotsVars [m.id, m.home, m.ty, m.subject, m.object]).all (!bad.contains ·)
  | .call p args =>
    if p == Eval.Builtin.eq && (args.getD 1 ff == tt || args.getD 1 tt == ff) then true
    else args.zipIdx.all fun (t, i) => T.has p i ||
      (termVars t).all fun x => !bad.contains x || joinGuarded T cs p args x
  | .within s _ => (slotVars s).all (!bad.contains ·)
  | _ => true

def bodyGuarded (T : Fills) (body : List Goal) : Bool :=
  (flatPos body ++ negGoals body).all
    (goalGuarded T ((flatPos body).flatMap (callCovers T)) (loose T body))

/-- The table of a program whose clauses call only earlier definitions. -/
def fills : List Clause → Fills → Fills
  | [], T => T
  | .mk p args body :: cs, T => fills cs (⟨p, args, loose T body, (flatPos body).flatMap (callCovers T)⟩ :: T)

def guardedProgram (cs : List Clause) : Bool :=
  let T := fills cs []
  cs.all fun | .mk _ _ body => bodyGuarded T body

end Metastrudel.Frontend.Sparql
