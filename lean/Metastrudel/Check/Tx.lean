import Metastrudel.Check.LedgerFrames
import Metastrudel.Check.External
import Metastrudel.Check.Frame
import Metastrudel.FastCheck
import Metastrudel.Check.Cover

/-!
# The composed Checker

Design D5 of `add-certified-checking` (task 1.3). `txCheck` runs the tx guard, then the
FastChecker, then the ElpiChecker, and returns the first non-empty result. `extOf` is the
judgment of External predicates that a graph supplies: offline predicates hold, commit-mode ones
as the judge answers on their Frame.
-/
namespace Metastrudel
namespace Check

open Typing

/-- Who writes: a client, or the offline checker (a Ledger commit). -/
inductive Writer
  | client
  | ledger
  deriving DecidableEq, Repr

/-- The violation of an operation outside the Ledger in a Ledger commit. -/
def scopeViolation (id : Id) : Violation := ⟨txSource, .tx .ledgerScope, [id], none⟩

-- @tg: implements:: [[openspec:certified-checking#Ledger commits keep Verdicts current]]
/-- A Ledger commit asserts only Verdict Atoms and a Verdict's own Links, homed in `chk:Ledger` with
a subject homed there, and retracts only Elements homed there. -/
def ledgerScope (c : Cand) : List Violation :=
  (c.N.filter fun e => e.home != ledger || !ledgerShape (homedLedger c.P) e.type e.link).map (scopeViolation ·.id) ++
  (c.R.filter fun r => !(c.G.any fun e => e.id == r && e.home == ledger)).map scopeViolation

/-- The `external-shape` violations of the touched `external` Links. -/
def externalShapeViolations (c : Cand) (modeTy : Id) : List Violation :=
  ((externalsTouched c modeTy).filter fun l =>
    match modeLinks c.P modeTy l with
    | [m] => !modeOk m
    | _ => true).map fun l => ⟨txSource, .tx .externalShape, [l.id], none⟩

/-- The `external` Links asserted by the candidate. -/
def externalsAsserted (c : Cand) : List Element :=
  c.N.filter fun l => l.type == extLinkType && l.link.isSome

/-- The checking predicate a Link of type `external` names. -/
def predOfExt (l : Element) : Option Id :=
  match l.link with
  | some (_, .ref p) => some p
  | _ => none

/-- Each asserted `external` Link names a checking predicate that loads (`loads p`), or, with no
reasoner (`loads = none`), is reported unavailable (design D5, CC-10). -/
def externalPredicate (loads : Option (Id → Bool)) (c : Cand) : List Violation :=
  (externalsAsserted c).filterMap fun l =>
    match predOfExt l with
    | none => none
    | some p =>
      match loads with
      | none => some ⟨txSource, .tx .externalUnavailable, [l.id, p], none⟩
      | some f => if f p then none else some ⟨txSource, .tx .externalPredicate, [l.id, p], none⟩

/-- The tx guard: the writer's ledger rule, the shape rule and the loading rule. -/
def txGuard (loads : Option (Id → Bool)) (w : Writer) (c : Cand) : List Violation :=
  sortViolations
    ((match w with | .client => ledgerWrite c | .ledger => ledgerScope c) ++
     externalShapeViolations c Chk.mode ++ externalPredicate loads c)

/-- The composition: the first non-empty part, later parts not run. -/
def txCheck (guard fast : List Violation) (elpi : Unit → List Violation) : List Violation :=
  if !guard.isEmpty then guard else if !fast.isEmpty then fast else elpi ()

/-- The `external-unavailable` violation of a commit-mode obligation when there is no reasoner. -/
def unavailableViolation (o : Obligation) : Violation :=
  ⟨txSource, .tx .externalUnavailable, o.carrier :: sortIds [o.refined, o.pred], some o.ctx⟩

/-- The ElpiChecker's part without a reasoner: every commit-mode obligation is unavailable. -/
def unavailable (os : List Obligation) : List Violation :=
  sortViolations ((commitObs os).map unavailableViolation)

/-- The commit-mode obligations of a delta (ADR 0083): those the FastChecker defers for its
affected Contexts, and every live commit-mode obligation whose judging view the delta changes. -/
def commitObligations (c : Cand) : List Obligation :=
  (deferred c ++ (liveObligations c.post).filter fun o =>
    isCommit o && decide (frame c.g o ≠ frame c.post o)).eraseDups

/-- The judgment of External predicates a graph supplies: offline predicates hold at commit
(ADR 0039), commit-mode ones as the judge answers on their Frame. -/
def extOf {F : Type} (J : Judge F) (fr : Graph → Obligation → F) (g : Graph) : ExtJudge :=
  fun o => match o.mode with
    | .offline _ => true
    | .commit _ => judgeOn J fr g o == .holds

-- @tg: verifies:: [[openspec:certified-checking#Checker composition]] {level: proof}
theorem txCheck_first_nonempty {guard fast : List Violation} {elpi : Unit → List Violation}
    (h : guard ≠ []) : txCheck guard fast elpi = guard := by
  simp [txCheck, List.isEmpty_iff, h]

theorem txCheck_fast_nonempty {fast : List Violation} {elpi : Unit → List Violation}
    (h : fast ≠ []) : txCheck [] fast elpi = fast := by
  simp [txCheck, List.isEmpty_iff, h]

-- @tg: verifies:: [[openspec:certified-checking#Checker composition]] {level: proof}
-- @tg: verifies:: [[openspec:certified-checking#Missing ElpiChecker fails closed]] {level: proof}
theorem txCheck_nil_iff {guard fast : List Violation} {elpi : Unit → List Violation} :
    txCheck guard fast elpi = [] ↔ guard = [] ∧ fast = [] ∧ elpi () = [] := by
  unfold txCheck
  by_cases hg : guard = []
  · by_cases hf : fast = []
    · simp [hg, hf]
    · simp [hg, hf, List.isEmpty_iff]
  · simp [hg, List.isEmpty_iff]

/-! ## Soundness -/

open Typing Aff

/-- The judgment of `m` in `S` when External predicates are judged by `ext`. -/
def JudgedE (ext : ExtJudge) (S : List Element) (m : Id) : Prop :=
  ((if closedB S m then contextViolations ext S m else []) ++
    (if isSignatureB S m then sigViolations S m else [])) = []

theorem judgedE_holdsAll {S : List Element} {m : Id} : JudgedE holdsAll S m ↔ Judged S m := Iff.rfl

theorem mem_deferred {c : Cand} {m : Id} {o : Obligation} (hm : m ∈ affected c)
    (hc : closedB c.P m = true) (ho : o ∈ contextObligations c.P m) : o ∈ deferred c := by
  unfold deferred
  rw [CL.mem_dedupAdj_iff']
  refine (List.mergeSort_perm _ _).mem_iff.2 ?_
  simp only [List.mem_flatMap, List.mem_filter]
  exact ⟨m, ⟨hm, hc⟩, ho⟩

-- @tg: verifies:: [[openspec:certified-checking#Composition stays in the Checker step]] {level: proof}
/-- Deferral coverage: a Context that is judged clean under `holdsAll` is judged clean under any
`ext` that holds the deferred obligations of that Context. Two hypotheses are added to the
statement of design D5: `RefinementsOk` of the after view (the Element case of typing reads the
refinement chain) and that no bound Parameter is a refined atom type (a Binding would give an
Element that type without its predicates). -/
theorem deferred_cover {c : Cand} {ext : ExtJudge} {m : Id} (hR : RefinementsOk c.P)
    (hN : ∀ p a, Binds c.P m p a → refinedAtomB c.P p = false) (hm : m ∈ affected c)
    (h : Judged c.P m) (hd : ∀ o ∈ deferred c, o.ctx = m → ext o = true) : JudgedE ext c.P m := by
  unfold JudgedE
  unfold Judged judged at h
  rw [List.append_eq_nil_iff] at h ⊢
  refine ⟨?_, h.2⟩
  split
  · rename_i hcl
    rw [ite_eq_left hcl] at h
    have h1 : conformsB holdsAll c.P m = true := by rw [conformsB, List.isEmpty_iff]; exact h.1
    have h2 := conforms_cover hR hN (conforms_check_iff.1 h1) fun o ho =>
      hd o (mem_deferred hm hcl ho) (mem_contextObligations_ctx ho)
    have := conforms_check_iff.2 h2
    rwa [conformsB, List.isEmpty_iff] at this
  · rfl

theorem mem_commitObligations_deferred {c : Cand} {o : Obligation} (h : o ∈ deferred c) :
    o ∈ commitObligations c := by
  unfold commitObligations
  rw [List.mem_eraseDups, List.mem_append]
  exact .inl h

/-- The refinements of the after view are well formed when those of the before view are and the
FastChecker is clean. -/
theorem refinementsOk_post {c : Cand} (hc : c.Shaped) (hG : RefinementsOk c.G)
    (hf : fastCheck c = []) : RefinementsOk c.P := by
  obtain ⟨-, hr⟩ := fastcheck_sound hf
  cases ht : refTouched c
  · rw [refinementsOk_iff_nil, ← refinement_untouched hc (by simp [ht]), ← refinementsOk_iff_nil]; exact hG
  · exact hr ht

-- @tg: verifies:: [[openspec:certified-checking#Composition stays in the Checker step]] {level: proof}
/-- The composed Checker is sound: when it accepts, every affected Context is judged clean with
the commit-mode External predicates judged by the ElpiChecker (design D5). Over the design's
statement it assumes `RefinementsOk` of the before view and that no bound Parameter is a refined
atom type. -/
theorem txCheck_sound {F : Type} {J : Judge F} {fr : Graph → Obligation → F} {c : Cand}
    {loads : Option (Id → Bool)} {w : Writer} (hc : c.Shaped) (hG : RefinementsOk c.G)
    (hN : ∀ m p a, Binds c.P m p a → refinedAtomB c.P p = false)
    (h : txCheck (txGuard loads w c) (fastCheck c)
      (fun _ => elpiViolations J fr c.post (commitObligations c)) = []) :
    ∀ m ∈ affected c, JudgedE (extOf J fr c.post) c.P m := by
  obtain ⟨-, hf, he⟩ := txCheck_nil_iff.1 h
  have hR := refinementsOk_post hc hG hf
  have hj := (fastcheck_sound hf).1
  have hhold := (elpiViolations_nil_iff.1 he).2
  intro m hm
  refine deferred_cover hR (hN m) hm (hj m hm) fun o ho _ => ?_
  have hco := mem_commitObligations_deferred ho
  unfold extOf
  cases hmo : o.mode with
  | offline n => rfl
  | commit n =>
    have := hhold o hco (by simp [isCommit, hmo])
    simp [judgeOn, this]
    rfl

/-- Completeness of the composition against the obligations it judges: when the guard and the
FastChecker are clean, the commit-mode obligations are within the cap and all hold, it accepts.
It is not complete against `Judged (extOf J)`: it rejects when any deferred commit-mode
obligation fails (ADR 0039). -/
theorem txCheck_complete {F : Type} {J : Judge F} {fr : Graph → Obligation → F} {c : Cand}
    {loads : Option (Id → Bool)} {w : Writer} (hg : txGuard loads w c = []) (hf : fastCheck c = [])
    (hcap : commitSum (commitObligations c) ≤ maxCommitSteps)
    (hj : ∀ o ∈ commitObligations c, isCommit o = true → judgeOn J fr c.post o = .holds) :
    txCheck (txGuard loads w c) (fastCheck c)
      (fun _ => elpiViolations J fr c.post (commitObligations c)) = [] :=
  txCheck_nil_iff.2 ⟨hg, hf, elpiViolations_nil_iff.2 ⟨hcap, fun o ho hc => hj o ho hc⟩⟩

/-! ## The commit-mode guarantee is a store invariant (ADR 0083) -/

/-- The composed Checker of a client commit, with the judge `J` on Frames. -/
def chkTx (J : Judge Frame) (loads : Option (Id → Bool)) (c : Cand) : List Violation :=
  txCheck (txGuard loads .client c) (fastCheck c)
    (fun _ => elpiViolations J frame c.post (commitObligations c))

/-- The composed Checker of a Ledger commit (the offline checker's writer), with the judge `J`. -/
def chkTxLedger (J : Judge Frame) (loads : Option (Id → Bool)) (c : Cand) : List Violation :=
  txCheck (txGuard loads .ledger c) (fastCheck c)
    (fun _ => elpiViolations J frame c.post (commitObligations c))

/-- The composed Checker of a store opened without the lean-elpi reasoner: the tx guard (which
reports each `external` Link as unavailable) and the FastChecker, then every commit-mode obligation
as `external-unavailable` (design D5). -/
def chkTxNoReasoner (c : Cand) : List Violation :=
  txCheck (txGuard none .client c) (fastCheck c) (fun _ => unavailable (commitObligations c))

theorem chkTx_ledgerWrite {J : Judge Frame} {loads : Option (Id → Bool)} {c : Cand}
    (h : chkTx J loads c = []) : ledgerWrite c = [] := by
  obtain ⟨hg, -, -⟩ := txCheck_nil_iff.1 h
  unfold txGuard at hg
  rw [Rules.sortViolations_eq_nil, List.append_eq_nil_iff, List.append_eq_nil_iff] at hg
  exact hg.1.1

/-- The graphs reached from the empty store by commits that `chk` accepts and by Ledger commits. -/
inductive ReachableChk (H : Bytes → Bytes) (chk : Cand → List Violation) : Graph → Prop
  | init : ReachableChk H chk base
  | client {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult} :
      ReachableChk H chk g → commitChecked chk H g d clock = .ok (g', r) → ReachableChk H chk g'
  | ledger {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult} :
      ReachableChk H chk g → LedgerDelta g d → commit H g d clock = .ok (g', r) → ReachableChk H chk g'

theorem ReachableChk.toTx {H : Bytes → Bytes} {J : Judge Frame} {loads : Option (Id → Bool)} {g : Graph}
    (h : ReachableChk H (chkTx J loads) g) : ReachableTx H g := by
  induction h with
  | init => exact .init
  | client _ hc ih => exact .client (chkTx J loads) ih (fun _ hz => chkTx_ledgerWrite hz) hc
  | ledger _ hd hc ih => exact .ledger ih hd hc

-- @tg: verifies:: [[openspec:certified-checking#Commit-mode guarantee is a store invariant]] {level: proof}
/-- Tracked open proof: an obligation that is live after a commit, is not deferred and has the same
Frame before and after was live before, when the Context is typed-well-formed before. The Frame
hypothesis is needed: replacing the `chk:mode` Link of an `external` Link gives an obligation of a
Context that is not affected (`LedgerCommitTests`); its Frame changes, so `commitObligations` has
it. The proof needs, for an unaffected Context, that the obligation set (the type sets of
`valTypes` and `elemTypes` under `holdsAll`, the predicates and the Members) is the same before
and after: the analogue of `tyV` and `tyD` in the other direction. -/
theorem obligations_affected {c : Cand} (hk : Rules.all c = []) (hwf : WF c.H c.g) (hc : c.Shaped)
    (hm : ∃ H g d clock, c = mkCand H g d (txTime g clock)) (hG : TypedWF holdsAll c.G)
    {o : Obligation} (ho : o ∈ liveObligations c.post) (hnd : o ∉ deferred c)
    (hfr : frame c.g o = frame c.post o) : o ∈ liveObligations c.g := by
  sorry

-- @tg: verifies:: [[openspec:certified-checking#Ledger commits keep Verdicts current]] {level: proof}
/-- Tracked open proof (task 1.3), with `ledger_commit_keeps_frames`: a Ledger commit keeps the graph
typed-well-formed, adds no live obligation, and leaves the Frame of each unchanged. -/
theorem ledger_step {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult}
    (hr : Reachable H g) (hw : WF H g) (hi : LedgerIsolated g)
    (hs : LedgerShaped g) (hT : TypedWF holdsAll g.liveSet)
    (hd : LedgerDelta g d) (hc : commit H g d clock = .ok (g', r)) :
    TypedWF holdsAll g'.liveSet ∧ ∀ o ∈ liveObligations g', o ∈ liveObligations g ∧ frame g' o = frame g o := by
  sorry

theorem base_obligations : liveObligations base = [] := by decide +kernel

/-- One accepted client commit keeps the invariant. -/
theorem chk_step {H : Bytes → Bytes} {J : Judge Frame} {loads : Option (Id → Bool)} {g g' : Graph}
    {d : Delta} {clock : Timestamp} {r : CommitResult} (hR : Reachable H g) (hw : WF H g)
    (ihT : TypedWF holdsAll g.liveSet)
    (ihO : ∀ o ∈ liveObligations g, isCommit o = true → judgeOn J frame g o = .holds)
    (hc : commitChecked (chkTx J loads) H g d clock = .ok (g', r)) :
    TypedWF holdsAll g'.liveSet ∧
      ∀ o ∈ liveObligations g', isCommit o = true → judgeOn J frame g' o = .holds := by
  obtain ⟨hk, hchk, hcm, hlive⟩ := commitChecked_ok hc
  have hshaped := mkCand_shaped H g d (txTime g clock)
  have hmk : ∃ H' g0 d0 clock0, mkCand H g d (txTime g clock) = mkCand H' g0 d0 (txTime g0 clock0) :=
    ⟨_, _, _, _, rfl⟩
  generalize hcd : mkCand H g d (txTime g clock) = c at *
  have hf : fastCheck c = [] := (txCheck_nil_iff.1 hchk).2.1
  have he : elpiViolations J frame c.post (commitObligations c) = [] := (txCheck_nil_iff.1 hchk).2.2
  have hhold := (elpiViolations_nil_iff.1 he).2
  have hGc : c.G = g.liveSet := by rw [← hcd]; rfl
  have hTG : TypedWF holdsAll c.G := hGc ▸ ihT
  have hTP : TypedWF holdsAll g'.liveSet := by
    rw [hlive]
    exact (fastcheck_preserves_typedwf hk (hcd ▸ hw) hshaped hmk hTG).1 hf
  have hpost : g'.liveSet = c.post.liveSet := hlive
  have hlo : liveObligations g' = liveObligations c.post := by
    unfold liveObligations; rw [hpost]
  have hfr : ∀ o, frame g' o = frame c.post o := fun o => by unfold frame ruleHomes; rw [hpost]
  refine ⟨hTP, fun o ho hco => ?_⟩
  rw [hlo] at ho
  by_cases hd : o ∈ deferred c
  · have := hhold o (mem_commitObligations_deferred hd) hco
    simpa [judgeOn, hfr] using this
  · by_cases hfc : frame c.g o = frame c.post o
    · have hold := obligations_affected hk (hcd ▸ hw) hshaped hmk hTG ho hd hfc
      have hGg : c.g = g := by rw [← hcd]; rfl
      rw [hGg] at hold hfc
      have h0 := ihO o hold hco
      simpa [judgeOn, hfr, ← hfc] using h0
    · have hco' : o ∈ commitObligations c := by
        unfold commitObligations
        rw [List.mem_eraseDups, List.mem_append]
        exact .inr (List.mem_filter.2 ⟨ho, by simpa [hco] using hfc⟩)
      have := hhold o hco' hco
      simpa [judgeOn, hfr] using this

-- @tg: verifies:: [[openspec:certified-checking#Commit-mode guarantee is a store invariant]] {level: proof}
/-- Every graph reached through the composed Checker is typed-well-formed and satisfies every live
commit-mode obligation (ADR 0083). -/
theorem txCheck_invariant {H : Bytes → Bytes} {J : Judge Frame} {loads : Option (Id → Bool)} {g : Graph}
    (hr : ReachableChk H (chkTx J loads) g) :
    TypedWF holdsAll g.liveSet ∧
      ∀ o ∈ liveObligations g, isCommit o = true → judgeOn J frame g o = .holds := by
  induction hr with
  | init =>
    refine ⟨base_typedwf, fun o ho => ?_⟩
    rw [base_obligations] at ho; cases ho
  | @client g g' d clock r hg hc ih =>
    have hR := (ReachableChk.toTx hg).reachable
    exact chk_step hR (reachable_inv hR).1 ih.1 ih.2 hc
  | @ledger g g' d clock r hg hd hc ih =>
    have hR := (ReachableChk.toTx hg).reachable
    obtain ⟨hT, hl⟩ := ledger_step hR (reachable_inv hR).1 (ledger_isolated (ReachableChk.toTx hg))
      (ledger_shaped (ReachableChk.toTx hg)) ih.1 hd hc
    refine ⟨hT, fun o ho hco => ?_⟩
    obtain ⟨hol, hfr⟩ := hl o ho
    simpa [judgeOn, hfr] using ih.2 o hol hco

/-! ## Checks -/

-- @tg: verifies:: [[openspec:certified-checking#Checker composition#FastChecker violation short-circuits]] {level: unit}
#guard (txCheck [] [scopeViolation ⟨1⟩] (fun _ => panic! "not called")).length == 1

-- @tg: verifies:: [[openspec:certified-checking#Checker composition#Sources are kept]] {level: unit}
#guard (txCheck [] [] (fun _ => [obViolation .externalFails ⟨⟨7⟩, .commit 10, ⟨8⟩, ⟨9⟩, .ref ⟨9⟩, ⟨6⟩⟩])).map (·.source) ==
  [elpiSource]

-- the guard is returned alone, whatever the later parts hold
#guard (txCheck [scopeViolation ⟨2⟩] [scopeViolation ⟨1⟩] (fun _ => panic! "not called")).map (·.elements) == [[⟨2⟩]]

-- no reasoner: every commit-mode obligation is unavailable, offline ones are not reported
#guard (unavailable [⟨⟨7⟩, .commit 10, ⟨8⟩, ⟨9⟩, .ref ⟨9⟩, ⟨6⟩⟩, ⟨⟨7⟩, .offline 10, ⟨8⟩, ⟨10⟩, .ref ⟨10⟩, ⟨6⟩⟩]).map (·.rule) ==
  [.tx .externalUnavailable]

end Check
end Metastrudel
