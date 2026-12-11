import Metastrudel.Elpi.Builtins
import Elpi.Host.LF

/-!
# lean-elpi solve sessions

Design D7 of `add-reasoning`: a solve on lean-elpi is a handle into a table of
`Elpi.Host.Query` values that lives on the worker. `start` compiles the rule base's
lean-elpi clauses (`toRunnable`), loads them with the host signatures and any extra units,
builds the goal and returns a handle. `slice` runs `runSliceIO` for at most `n` steps and
returns a solution, `paused`, `exhausted` or an error, with the fuel the slice used; the
fuel used by the slices of a solve is the same for any slice size, so the steps a solve
reports depend only on the rule base, the goal, the scope, the view and the limit
([[openspec:reasoning#Steps used are reported]]). `drop` frees the query.

The host predicates read a `HostFn` the caller passes at `start`: the Rust reasoner's reads
its view through the host, `metastrudel-ref`'s is `hostFn (refBackend …)`. Cancellation
needs nothing here: the caller stops asking for slices.

An executable shell: functions may be partial, and none panics.
-/
namespace Metastrudel.Elpi.Solve

open _root_.Elpi.Host (HostFn ResultTerm)
open Metastrudel.Datalog

/-- One running solve. -/
structure Session where
  /-- The query that continues the search. -/
  query : _root_.Elpi.Host.Query
  fn : HostFn
  /-- The goal's arguments: a bound one is its Term, an unbound one is an output. -/
  args : List (Option Term)
  /-- The fuel used by the slices so far. -/
  used : Nat := 0

/-- What a slice answers. -/
inductive Out
  /-- A solution: one Term per goal argument. -/
  | solution (answer : List Term)
  | paused
  | exhausted
  /-- The step budget of the solve itself ran out. -/
  | outOfFuel
  /-- A solution with an argument that is not a ground Term. -/
  | nonGround
  | error (msg : String)

/-- The handle table. -/
initialize table : IO.Ref (Array (Option Session)) ← IO.mkRef #[]

/-- The scope as the first argument of every compiled predicate. -/
def scopeResult : Scope → ResultTerm
  | .all => .const allConst
  | .ctx m => resultOfTerm (.ref m)

def outName (i : Nat) : String := s!"A{i}"

/-- The goal `pred scope args`: bound arguments are values, the others outputs. -/
def goalArgs (scope : Scope) (args : List (Option Term)) : Array _root_.Elpi.Host.GoalArg :=
  #[.value (scopeResult scope)] ++
    (args.mapIdx fun i a => match a with
      | some t => _root_.Elpi.Host.GoalArg.value (resultOfTerm t)
      | none => .out (outName i)).toArray

-- @tg: implements:: [[openspec:reasoning#lean-elpi runs in-process through Elpi.Host]]
-- @tg: implements:: [[openspec:reasoning#lean-elpi host API change]]
/-- Start a solve of `pred args` in `scope` over the lean-elpi part of `rb`, with a budget of
`budget` steps and the extra units `extra` loaded after the rules. `force` runs every clause on
lean-elpi. The answer is the handle. -/
def start (fn : HostFn) (rb : RuleBase) (scope : Scope) (pred : Id) (args : List (Option Term))
    (budget : Nat) (extra : List (String × String) := []) (force : Bool := false) :
    IO (Except String Nat) := do
  -- forced: every clause runs on lean-elpi, whatever the router says (the agreement law's other side)
  let prog := withDecls (if force then toRunnableWith (fun _ => false) rb else toRunnable rb)
  let units := [("metastrudel-host", hostSigUnit), ("metastrudel-rules", prog.print)] ++ extra
  match _root_.Elpi.Host.loadUnits units with
  | .error e => return .error s!"the compiled rule base does not load: {e}"
  | .ok pr =>
    match declareHosts pr with
    | .error e => return .error s!"the host predicates do not declare: {e}"
    | .ok pr =>
      match _root_.Elpi.Host.buildGoal pr (predName pred) (goalArgs scope args) budget with
      | .error e => return .error s!"the goal does not build: {e}"
      | .ok q =>
        -- one step, so concurrent solves on several workers get distinct handles
        let h ← table.modifyGet fun t => (t.size, t.push (some { query := q, fn, args }))
        return .ok h

/-- The answer of a solution: one Term per goal argument, or none when an output is not a
ground Term. -/
def answerOf (args : List (Option Term)) (bs : Array (String × ResultTerm)) : Option (List Term) :=
  (args.mapIdx fun i a => match a with
    | some t => some t
    | none => (bs.find? (·.1 == outName i)).bind fun (_, r) => termOfResult r).mapM id

-- @tg: implements:: [[openspec:reasoning#Steps used are reported]]
/-- Run one slice of at most `n` steps; the fuel it used comes with the answer. -/
def slice (h n : Nat) : IO (Out × Nat) := do
  let t ← table.get
  match t[h]? with
  | some (some s) =>
    let (r, used) ← _root_.Elpi.Host.runSliceIO s.fn s.query n
    -- the query to resume from; a finished search keeps the one it had
    let upd (q : _root_.Elpi.Host.Query) : IO Unit :=
      table.modify fun t => t.set! h (some { s with query := q, used := s.used + used })
    let charge : IO Unit :=
      table.modify fun t => t.set! h (some { s with used := s.used + used })
    match r with
    | .solution bs _ q' =>
      upd q'
      return (match answerOf s.args bs with | some a => .solution a | none => .nonGround, used)
    | .paused q' => upd q'; return (.paused, used)
    | .exhausted => charge; return (.exhausted, used)
    | .error .outOfFuel => charge; return (.outOfFuel, used)
    | .error e => charge; return (.error (toString e), used)
  | _ => return (.error s!"no solve with handle {h}", 0)

/-- The fuel a solve has used so far. -/
def usedOf (h : Nat) : IO Nat := do
  match (← table.get)[h]? with
  | some (some s) => return s.used
  | _ => return 0

/-- Free a solve; dropping a handle twice, or one never given, does nothing. -/
def drop (h : Nat) : IO Unit :=
  table.modify fun t => if h < t.size then t.set! h none else t

/-! ## LF sessions

`startLF` loads an LF signature with its host judgments and the facts that answer them; `solveLF`
solves a goal for its first answer, with the proof term and the host atoms the proof used (its
leaves), within a step budget and counted as any lean-elpi solve ([[openspec:reasoning#LF solve session]]).
The facts are what the caller lists out of its store (`fam a b …`, one row per fact, constants
named as the signature names them), so a certificate can state exactly the facts it relied on. -/

/-- A loaded LF signature and the facts of its host judgments. -/
structure LFSession where
  prog : _root_.Elpi.Host.LFProgram
  facts : List (String × List String)

/-- What an LF solve answers. -/
inductive LFOut
  /-- The first answer: the proof term and the leaves printed as `lean-elpi` prints a term, the
  bindings of the goal's variables, and the fuel used. -/
  | answer (proof : String) (leaves : List String) (bindings : List (String × String)) (used : Nat)
  | noAnswer
  | error (msg : String)

initialize lfTable : IO.Ref (Array (Option LFSession)) ← IO.mkRef #[]

/-- The host function of a fact table: the rows of a family that agree with the bound arguments. -/
def factsFn (facts : List (String × List String)) : _root_.Elpi.Host.LFHostFn := fun fam args => do
  let rows := facts.filterMap fun (f, cs) =>
    if f == fam && cs.length == args.size then some (cs.map ResultTerm.const).toArray else none
  let agree (r : Array ResultTerm) : Bool := (r.zip args).all fun (x, y) => y == .unbound || x == y
  return .ok (rows.filter agree).toArray

-- @tg: implements:: [[openspec:reasoning#LF solve session]]
/-- Load the signature `sigSrc` with the host judgments `hostFams` answered by `facts`. -/
def startLF (sigSrc : String) (hostFams : List String) (facts : List (String × List String)) :
    IO (Except String Nat) := do
  match _root_.Elpi.Host.lfLoad "metastrudel-lf" sigSrc hostFams with
  | .error e => return .error s!"the LF signature does not load: {e}"
  | .ok prog =>
    let h ← lfTable.modifyGet fun t => (t.size, t.push (some { prog, facts }))
    return .ok h

-- @tg: implements:: [[openspec:reasoning#LF solve session]]
-- @tg: implements:: [[openspec:reasoning#Steps used are reported]]
/-- Solve `goal` for its first answer within `budget` steps. -/
def solveLF (h : Nat) (goal : String) (budget : Nat) : IO LFOut := do
  match (← lfTable.get)[h]? with
  | some (some s) =>
    match ← _root_.Elpi.Host.lfSolveIO (factsFn s.facts) s.prog goal budget with
    | .error e => return .error (toString e)
    | .ok none => return .noAnswer
    | .ok (some r) =>
      return .answer (toString r.proof) (r.leaves.toList.map toString)
        (r.bindings.toList.map fun (n, t) => (n, toString t)) r.used
  | _ => return .error s!"no LF session with handle {h}"

def dropLF (h : Nat) : IO Unit :=
  lfTable.modify fun t => if h < t.size then t.set! h none else t

end Metastrudel.Elpi.Solve
