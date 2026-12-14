import Metastrudel.Check.RefJudge
import Metastrudel.Export

/-!
# The reference judge over the C ABI

Task 5.1 of `add-certified-checking`: `metastrudel_elpi_judge` answers `refJudgeIO` for a Frame the
caller sends (a module of its own, because `Export` is imported by the vectors that `RefJudge`
needs).
-/
namespace Metastrudel.Export
open Metastrudel Metastrudel.Check Metastrudel.Cert Metastrudel.Typing

/- The reference judge (add-certified-checking D2, task 5.1). `elpiJudge`:
`[elements frame, ids [pred, ctx, carrier, refined, mode, n], text subjectHex]`, with `mode` 0 for
`commit n` and 1 for `offline n`; the reply is `[ids [outcome, steps]]` with the outcome 0 `holds`,
1 `fails`, 2 `budget`, 3 `error`. -/
def elpiJudgeReq (b : Bytes) : IO Bytes := do
  match decodeRequest b with
  | some [.elements es, .ids [p, ctx, carrier, refined, mode, n], .text subj] =>
    match hexBytes subj with
    | none => pure malformedReq
    | some sb =>
      match decTerm sb with
      | some (s, []) =>
        let o : Obligation :=
          ⟨p, (if mode.raw == 0 then .commit n.raw else .offline n.raw), ctx, carrier, s, refined⟩
        let r ← refJudgeIO (es.map FrameEl.ofElement) o
        let code : Nat := match r.outcome with | .holds => 0 | .fails => 1 | .budget => 2 | .error => 3
        pure (respond .ok [.ids [⟨code⟩, ⟨r.steps⟩]])
      | _ => pure malformedReq
  | _ => pure malformedReq

-- @tg: implements:: [[openspec:certified-checking#Commit-mode judgment]]
@[export metastrudel_elpi_judge_impl]
def elpiJudgeImpl (req : ByteArray) : IO ByteArray := guardedIO elpiJudgeReq req

end Metastrudel.Export
