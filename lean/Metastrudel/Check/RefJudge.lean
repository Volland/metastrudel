import Metastrudel.Check.Tx
import Metastrudel.Datalog.Solve
import Metastrudel.Elpi.Solve

/-!
# The reference judge

Design D2 and D9 of `add-certified-checking` (task 5.1). `refJudgeIO` runs lean-elpi in Lean over
the Frame of an obligation: the Frame's Elements are the whole view, every clause of the checking
predicate's rule base runs on lean-elpi, the Lean host functions of `Elpi.Builtins` answer
`metastrudel.call` and `of`, and the solve draws its steps from the obligation's budget (the slice
size changes neither answer nor outcome). It is executable code, not part of the spec: the spec
theorems hold for every `Judge`.
-/
namespace Metastrudel
namespace Check

open Typing

/-- What the reference judge answers: the outcome and the steps the solve used. -/
structure JudgeResult where
  outcome : Outcome
  steps : Nat
  deriving Repr

/-- The graph a Frame is: every Element live from time 0. -/
def frameGraph (f : Frame) : Graph := f.map FrameEl.toElement

/-- The slices a reference judgment runs in. -/
def judgeSlice : Nat := 10000

def termOfSubject : Term → Query.Term
  | .ref x => .const x
  | .val v => .val v

/-- Judge `o` over `f`. `commit 0` answers `budget` without reading the Frame. A rule base that does
not decode, an unknown predicate, a wrong arity, a negation over an External refinement and a
program lean-elpi cannot load are `error`; the first answer is `holds`; no answer when the search
ends is `fails`; the step limit is `budget`. -/
def refJudgeIO (f : Frame) (o : Obligation) : IO JudgeResult := do
  match o.mode with
  | .commit 0 => return ⟨.budget, 0⟩
  | _ =>
  let n := budgetOf o
  let g := frameGraph f
  let a := AsOf.tx 0
  let args : List Query.Term := [.const o.ctx, termOfSubject o.subject]
  match Datalog.ruleBase g a (Datalog.Solve.goalClause o.pred args) with
  | .error _ => return ⟨.error, 0⟩
  | .ok rb =>
    match Datalog.Solve.solveError rb (Metastrudel.view g a) o.pred 2 with
    | some _ => return ⟨.error, 0⟩
    | none =>
      let fn := Elpi.hostFn (Elpi.refBackend rb.program g a)
      match ← Elpi.Solve.start fn rb (.ctx o.ctx) o.pred
          [some (.ref o.ctx), some o.subject] n (force := true) with
      | .error _ => return ⟨.error, 0⟩
      | .ok h =>
        let mut out : Outcome := .fails
        repeat
          let (r, _) ← Elpi.Solve.slice h judgeSlice
          match r with
          | .solution _ => out := .holds; break
          | .paused => pure ()
          | .exhausted => break
          | .outOfFuel => out := .budget; break
          | .nonGround => out := .error; break
          | .error _ => out := .error; break
        let used ← Elpi.Solve.usedOf h
        Elpi.Solve.drop h
        return ⟨out, used⟩

instance : Inhabited Outcome := ⟨.error⟩

/-- The pure shape of the reference judge, for `Judge Frame`. -/
unsafe def refJudgeImpl : Judge Frame := fun f o =>
  match unsafeIO (refJudgeIO f o) with
  | .ok r => r.outcome
  | .error _ => .error

-- @tg: implements:: [[openspec:certified-checking#Commit-mode judgment]]
@[implemented_by refJudgeImpl]
opaque refJudge : Judge Frame

-- `commit 0` is `budget` without the Frame
#guard refJudge [] ⟨⟨7⟩, .commit 0, ⟨8⟩, ⟨9⟩, .ref ⟨9⟩, ⟨6⟩⟩ == .budget

end Check
end Metastrudel
