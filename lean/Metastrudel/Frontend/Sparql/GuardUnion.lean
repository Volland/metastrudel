import Metastrudel.Frontend.Sparql.GuardWays

/-!
# A union is guarded

`add-query-frontends-proofs` 1.4. The definition of a union has the layout of its Call: the left
side when it goes into every branch, then each variable, with a flag when some branch leaves it
unbound. Every clause of a branch keeps it.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-! ## The arguments of the Call -/

/-- The variables of a union: name, value variable, and the flag variable if it has one. -/
abbrev UL := List (String × Nat × Option Nat)

def outZ (e : String × Nat × Option Nat) : List (Pos × QTerm) :=
  match e.2.2 with
  | some b => [(.flag b, .var b), (.opt b, .var e.2.1)]
  | none => [(.real, .var e.2.1)]

def flagT : Option Nat → QTerm
  | some b => .var b
  | none => tt

def outF (fe : FEnv) (e : String × Nat × Option Nat) : FEnv :=
  if fe.has e.1 then [] else [(e.1, flagT e.2.2)]

structure ULOk (w : W) (N : Nat) (fe : FEnv) (flagged : List String) (L : UL) : Prop where
  name : ∀ e ∈ L, Named w e.1 e.2.1
  flg : ∀ e ∈ L, ∀ b, e.2.2 = some b → flagged.contains e.1 = true ∧ Fr w b .flag ∧ N ≤ b ∧ List.lookup e.1 fe = none
  unf : ∀ e ∈ L, e.2.2 = none → flagged.contains e.1 = false
  lab : ∀ e ∈ L, ∀ e' ∈ L, ∀ b, e.2.2 = some b → e'.2.2 = some b → e.1 = e'.1

theorem ULOk.le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {N : Nat} {fe : FEnv} {flagged : List String} {L : UL}
    (u : ULOk w N fe flagged L) : ULOk w' N fe flagged L :=
  ⟨fun e he => (u.name e he).le h, fun e he b hb => by
    obtain ⟨h1, h2, h3⟩ := u.flg e he b hb; exact ⟨h1, h2.le hw hw' h, h3⟩, u.unf, u.lab⟩

theorem Run.unionArgs {w : W} (hw : w.Ok) (fe : FEnv) (flagged newVs : List String) (sArgs : List QTerm)
    (hc : ∀ v ∈ newVs, flagged.contains v = true → List.lookup v fe = none) :
    Run env w (unionArgs fe flagged newVs sArgs) fun w1 r => ∃ L : UL, L.map (·.1) = newVs ∧ ULOk w1 w.s.next fe flagged L ∧
      r.1 = sArgs ++ (L.flatMap outZ).map (·.2) ∧ r.2 = fe ++ L.flatMap (outF fe) := by
  unfold Sparql.unionArgs
  refine Run.bind (Q := fun w1 (r : FEnv × List QTerm) => ∃ L : UL, L.map (·.1) = newVs ∧ ULOk w1 w.s.next fe flagged L ∧
      r.2 = sArgs ++ (L.flatMap outZ).map (·.2) ∧ r.1 = fe ++ L.flatMap (outF fe)) ?_ fun w1 r h1 _ h => Run.pure h1 _ h
  refine Run.forIn _ (fun d w1 (r : FEnv × List QTerm) => ∃ L : UL, L.map (·.1) = d ∧ ULOk w1 w.s.next fe flagged L ∧
      r.2 = sArgs ++ (L.flatMap outZ).map (·.2) ∧ r.1 = fe ++ L.flatMap (outF fe)) newVs [] w _ hw
    ⟨[], rfl, ⟨by simp, by simp, by simp, by simp⟩, by simp, by simp⟩ ?_
  intro w1 d v r h1 le1 hd hi
  obtain ⟨L, rfl, hL, e1, e2⟩ := hi
  have hv : v ∈ newVs := by obtain ⟨tl, h⟩ := hd; rw [show newVs = [] ++ newVs from rfl, h]; simp
  obtain ⟨r1, r2⟩ := r
  dsimp only at e1 e2 ⊢
  subst e1 e2
  refine Run.bind (Run.varOf h1 v) fun w2 x h2 le2 n => ?_
  have hL2 := hL.le h1 h2 le2
  by_cases hf : flagged.contains v = true
  · have l0 := hc v hv hf
    have h0 : fe.has v = false := has_false.mpr l0
    simp only [hf, if_true, l0, h0, Bool.not_false]
    refine Run.bind (Run.fresh h2 .flag) fun w3 b h3 le3 fb => ?_
    simp only [pure_bind, h0, Bool.not_false, if_true]
    refine Run.pure h3 _ ⟨_, rfl, L ++ [(v, x, some b)], by simp, ?_, ?_, ?_⟩
    · have hL3 := hL2.le h2 h3 le3
      have nb : ∀ e ∈ L, ∀ b', e.2.2 = some b' → b' ≠ b := fun e he b' hb => by
        have := (hL2.flg e he b' hb).2.1.lt; have := fb.2; omega
      refine ⟨fun e he => ?_, fun e he b' hb => ?_, fun e he hb => ?_, fun e he e' he' b' hb hb' => ?_⟩
      · rcases List.mem_append.mp he with he | he
        · exact hL3.name e he
        · simp at he; subst he; exact n.le le3
      · rcases List.mem_append.mp he with he | he
        · exact hL3.flg e he b' hb
        · simp at he; subst he; cases hb
          exact ⟨hf, fb.1, Nat.le_trans (le1.trans le2).grows.next fb.2, l0⟩
      · rcases List.mem_append.mp he with he | he
        · exact hL3.unf e he hb
        · simp at he; subst he; cases hb
      · rcases List.mem_append.mp he with he | he <;> rcases List.mem_append.mp he' with he' | he'
        · exact hL3.lab e he e' he' b' hb hb'
        · simp at he'; subst he'; cases hb'; exact absurd rfl (nb e he _ hb)
        · simp at he; subst he; cases hb; exact absurd rfl (nb e' he' _ hb')
        · simp at he he'; subst he he'; rfl
    · simp [List.flatMap_append, outZ]
    · simp [List.flatMap_append, outF, flagT, h0]
  · have hf : flagged.contains v = false := by simpa using hf
    have hL3 : ULOk w2 w.s.next fe flagged (L ++ [(v, x, none)]) := by
      refine ⟨fun e he => ?_, fun e he b' hb => ?_, fun e he hb => ?_, fun e he e' he' b' hb hb' => ?_⟩
      · rcases List.mem_append.mp he with he | he
        · exact hL2.name e he
        · simp at he; subst he; exact n
      · rcases List.mem_append.mp he with he | he
        · exact hL2.flg e he b' hb
        · simp at he; subst he; cases hb
      · rcases List.mem_append.mp he with he | he
        · exact hL2.unf e he hb
        · simp at he; subst he; exact hf
      · rcases List.mem_append.mp he with he | he <;> rcases List.mem_append.mp he' with he' | he'
        · exact hL2.lab e he e' he' b' hb hb'
        · simp at he'; subst he'; cases hb'
        · simp at he; subst he; cases hb
        · simp at he he'; subst he he'; rfl
    simp only [hf, Bool.false_eq_true, if_false]
    cases h0 : fe.has v with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      exact Run.pure h2 _ ⟨_, rfl, _, by simp, hL3, by simp [List.flatMap_append, outZ], by simp [List.flatMap_append, outF, flagT, h0]⟩
    | false =>
      simp only [Bool.not_false, if_true]
      exact Run.pure h2 _ ⟨_, rfl, _, by simp, hL3, by simp [List.flatMap_append, outZ], by simp [List.flatMap_append, outF, flagT, h0]⟩

/-! ## The head of a branch -/

def hdZ (feR : FEnv) (e : String × Nat × Option Nat) : List (Pos × QTerm) :=
  match e.2.2 with
  | some b => match List.lookup e.1 feR with
    | some f => [(.flag b, if f == tt then tt else f), (.opt b, .var e.2.1)]
    | none => [(.flag b, ff), (.opt b, ff)]
  | none => [(.real, .var e.2.1)]

theorem hdZ_fst (feR : FEnv) (L : UL) : (L.flatMap (hdZ feR)).map (·.1) = (L.flatMap outZ).map (·.1) := by
  rw [List.map_flatMap, List.map_flatMap]
  congr 1; funext e
  obtain ⟨v, x, o⟩ := e
  cases o with
  | none => rfl
  | some b => unfold hdZ outZ; dsimp only; cases List.lookup v feR <;> rfl

theorem Run.unionHead {w : W} (hw : w.Ok) (feR : FEnv) {N : Nat} {fe : FEnv} {flagged : List String} {L : UL}
    (hL : ULOk w N fe flagged L) (sArgs : List QTerm) :
    Run env w (unionHead feR flagged (L.map (·.1)) sArgs) fun _ hd => hd = sArgs ++ (L.flatMap (hdZ feR)).map (·.2) := by
  unfold Sparql.unionHead
  refine Run.bind (Q := fun _ hd => hd = sArgs ++ (L.flatMap (hdZ feR)).map (·.2)) ?_ fun w1 r h1 _ h => Run.pure h1 _ h
  refine (Run.forIn _ (fun d _ (hd : List QTerm) => ∃ L1 L2, L = L1 ++ L2 ∧ d = L1.map (·.1) ∧
    hd = sArgs ++ (L1.flatMap (hdZ feR)).map (·.2)) (L.map (·.1)) [] w sArgs hw ⟨[], L, rfl, rfl, by simp⟩ ?_).post ?_
  · intro w1 d v r h1 le1 hd hi
    obtain ⟨L1, L2, e0, rfl, rfl⟩ := hi
    obtain ⟨tl, hd⟩ := hd
    rw [e0, List.map_append, List.nil_append] at hd
    have hd := List.append_cancel_left hd
    cases L2 with
    | nil => simp at hd
    | cons e L2 =>
      simp only [List.map_cons, List.cons.injEq] at hd
      obtain ⟨rfl, _⟩ := hd
      have he : e ∈ L := by rw [e0]; simp
      refine Run.bind (Run.varOf h1 e.1) fun w2 y h2 le2 n => ?_
      have ey : e.2.1 = y := by
        have := (hL.name e he).le (le1.trans le2); unfold Named at this n; rw [this] at n; exact Option.some.inj n
      obtain ⟨v, x, o⟩ := e
      dsimp only at ey n ⊢
      subst ey
      have fin : ∀ t : List QTerm, t = (hdZ feR (v, x, o)).map (·.2) →
          ∃ L1' L2', L = L1' ++ L2' ∧ L1.map (·.1) ++ [v] = L1'.map (·.1) ∧
            sArgs ++ (L1.flatMap (hdZ feR)).map (·.2) ++ t = sArgs ++ (L1'.flatMap (hdZ feR)).map (·.2) := fun t ht =>
        ⟨L1 ++ [(v, x, o)], L2, by rw [e0]; simp, by simp, by rw [ht]; simp [List.flatMap_append]⟩
      cases o with
      | none =>
        have hf : flagged.contains v = false := hL.unf _ he rfl
        simp only [hf, Bool.false_eq_true, if_false]
        exact Run.pure h2 _ ⟨_, rfl, fin _ rfl⟩
      | some b =>
        have hf : flagged.contains v = true := (hL.flg _ he b rfl).1
        simp only [hf, if_true]
        cases l : List.lookup v feR with
        | none => exact Run.pure h2 _ ⟨_, rfl, fin _ (by simp [hdZ, l])⟩
        | some f => exact Run.pure h2 _ ⟨_, rfl, fin _ (by simp [hdZ, l])⟩
  · intro w1 hd _ _ h
    obtain ⟨L1, L2, e0, e1, e2⟩ := h
    have : L2 = [] := by
      have := congrArg List.length e1
      rw [e0] at this; simp at this; exact this
    subst this; rw [e0, e2]; simp

/-! ## A clause of a branch -/

theorem closeWith_or (pre : List Goal) (hd : List QTerm) (X : List Goal) :
    (standsAlone hd X = true ∧ closeWith pre hd X = X) ∨ closeWith pre hd X = pre ++ X := by
  unfold closeWith
  split
  · rename_i h; exact Or.inl ⟨h, rfl⟩
  · exact Or.inr rfl

theorem branch_clause {w : W} (hw : w.Ok) {fe feR : FEnv} (hf : FeOk w fe) (hr : FeOk w feR) {N : Nat} {flagged : List String} {L : UL}
    (hL : ULOk w N fe flagged L) (hN : ∀ v b, List.lookup v fe = some (.var b) → b < N)
    (unf : ∀ e ∈ L, flagged.contains e.1 = false → List.lookup e.1 (fe ++ feR) = some tt)
    {pre X : List Goal} (op : On w.sig (kap w fe) pre pre) (vp : Vs w fe pre) (ox : On w.sig (kap w (fe ++ feR)) X X)
    (cr : ∀ e ∈ L, ∀ b, List.lookup e.1 fe = none → List.lookup e.1 feR = some (.var b) → Carries w.sig X b e.2.1)
    {z0 : List (Pos × QTerm)} (h0 : z0 = [] ∨ (z0 = pairs w.s fe ∧ ∀ v b x, List.lookup v fe = some (.var b) → Named w v x →
      (x ∈ gvars X → Carries w.sig X b x) ∧ (Carries w.sig X b x ∨ Carries w.sig pre b x))) {hd : List QTerm}
    (ehd : hd = z0.map (·.2) ++ (L.flatMap (hdZ feR)).map (·.2)) :
    ClauseG w.sig ((z0 ++ L.flatMap outZ).map (·.1)) hd (orderGoals (closeWith pre hd X)) := by
  have he : Ext fe (fe ++ feR) := Ext.append _ _
  have sx : ∀ y ∈ flatPos X, y ∈ flatPos (closeWith pre hd X) := by
    rcases closeWith_or pre hd X with ⟨_, e⟩ | e <;> rw [e]
    · exact fun _ h => h
    · exact sub_right _ _
  have ob : On w.sig (kap w (fe ++ feR)) (closeWith pre hd X) (closeWith pre hd X) := by
    rcases closeWith_or pre hd X with ⟨_, e⟩ | e <;> rw [e]
    · exact ox
    · exact (op.up hw hw (W.Le.refl w) he vp (sub_left _ _)).append (ox.mono (fun _ _ h => h) (sub_right _ _) fun _ _ => rfl)
  have look : ∀ v, List.lookup v fe = none → List.lookup v (fe ++ feR) = List.lookup v feR := fun v h => by
    rw [lookup_append', h]; rfl
  have ofL : ∀ l t, (Pos.flag l, t) ∈ L.flatMap (hdZ feR) → ∃ e ∈ L, e.2.2 = some l ∧
      t = (match List.lookup e.1 feR with | some f => if f == tt then tt else f | none => ff) := by
    intro l t h
    obtain ⟨⟨v, x, o⟩, he, h⟩ := List.mem_flatMap.mp h
    cases o with
    | none => simp [hdZ] at h
    | some b =>
      refine ⟨_, he, ?_⟩
      cases e : List.lookup v feR with
      | none => simp [hdZ, e] at h; obtain ⟨rfl, rfl⟩ := h; simp [e]
      | some f => simp only [hdZ, e, List.mem_cons, Prod.mk.injEq, Pos.flag.injEq, reduceCtorEq, false_and, or_false, List.not_mem_nil] at h; obtain ⟨rfl, rfl⟩ := h; simp [e]
  have f0 : ∀ l t, (Pos.flag l, t) ∈ z0 → l < N := by
    intro l t h
    rcases h0 with rfl | ⟨rfl, _⟩
    · simp at h
    · obtain ⟨_, v, e⟩ := pairs_flag hf h; exact hN v l e
  have uniq : ∀ e ∈ L, ∀ b, e.2.2 = some b → ∀ t, (Pos.flag b, t) ∈ z0 ++ L.flatMap (hdZ feR) →
      t = (match List.lookup e.1 feR with | some f => if f == tt then tt else f | none => ff) := by
    intro e he b hb t ht
    rcases List.mem_append.mp ht with ht | ht
    · have := f0 b t ht; have := (hL.flg e he b hb).2.2.1; omega
    · obtain ⟨e', he', hb', rfl⟩ := ofL b t ht
      rw [hL.lab e he e' he' b hb hb']
  have main : ClauseG w.sig ((z0 ++ L.flatMap outZ).map (·.1)) ((z0 ++ L.flatMap (hdZ feR)).map (·.2)) (orderGoals (closeWith pre hd X)) := by
    refine ClauseG.of' (kap w (fe ++ feR)) _ _ (by rw [List.map_append, List.map_append, hdZ_fst]) (fun z hz => ?_) ob.order
    refine HeadArg.mono (a := closeWith pre hd X) (fun _ _ h => h) (fun y hy => (flatPos_order _ y).mpr hy) ?_
    rcases List.mem_append.mp hz with hz | hz
    · rcases h0 with rfl | ⟨rfl, cv⟩
      · simp at hz
      · refine pairs_head hw hf he.keep (fun v b x l n => ?_) (fun l t h v e => ?_) z hz
        · obtain ⟨c1, c2⟩ := cv v b x l n
          rcases closeWith_or pre hd X with ⟨a, e⟩ | e <;> rw [e]
          · refine c1 (standsAlone_vars a x ?_)
            rw [ehd]
            exact List.mem_flatMap.mpr ⟨.var x, List.mem_append_left _ (List.mem_map.mpr ⟨_, (mem_pairs l n).2, rfl⟩), by simp [termVars]⟩
          · exact c2.elim (·.mono (fun _ _ h => h) (sub_right _ _)) (·.mono (fun _ _ h => h) (sub_left _ _))
        · obtain ⟨e', he', hb', _⟩ := ofL l t h
          have := hN v l e; have := (hL.flg e' he' l hb').2.2.1; omega
    · obtain ⟨e, he', hz⟩ := List.mem_flatMap.mp hz
      have n := hL.name e he'
      have uq := uniq e he'
      cases ho : e.2.2 with
      | none =>
        simp only [hdZ, ho, List.mem_singleton] at hz; subst hz
        exact ⟨by simp [ff], Or.inl (kap_tt hw n (unf e he' (hL.unf e he' ho)))⟩
      | some b =>
        obtain ⟨_, _, _, ln⟩ := hL.flg e he' b ho
        have uq := uq b ho
        have lk := look e.1 ln
        cases l : List.lookup e.1 feR with
        | none =>
          simp only [hdZ, ho, l, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · intro t' ht'; have := uq t' ht'; rw [l] at this; exact Or.inr (Or.inl this)
        | some f =>
          simp only [hdZ, ho, l, List.mem_cons, List.not_mem_nil, or_false] at hz
          obtain ⟨_, _, rfl | ⟨c, rfl, k⟩⟩ := hr.look l
          · rcases hz with rfl | rfl
            · exact Or.inl (by simp)
            · intro t' ht'; have := uq t' ht'; rw [l] at this
              exact Or.inl ⟨by simpa using this, Or.inl (kap_tt hw n (lk.trans l))⟩
          · simp only [var_ne_tt, Bool.false_eq_true, if_false] at hz
            rcases hz with rfl | rfl
            · exact Or.inr (Or.inr ⟨c, rfl, kap_fr k⟩)
            · intro t' ht'; have := uq t' ht'; rw [l] at this
              simp only [var_ne_tt, Bool.false_eq_true, if_false] at this
              exact Or.inr (Or.inr ⟨c, e.2.1, this, rfl, kap_opt hw n (lk.trans l), (cr e he' c ln l).mono (fun _ _ h => h) sx⟩)
  rwa [List.map_append (f := fun z : Pos × QTerm => z.2), ← ehd] at main

theorem closeWith_nil (args : List QTerm) (gs : List Goal) : closeWith [] args gs = gs := by unfold closeWith; split <;> rfl

theorem GI.closeNil {w : W} (hw : w.Ok) {acc : List Goal} {fe : FEnv} (g : GI w [] acc fe) {zs : List (Pos × QTerm)}
    (hz : Fits w fe zs) : ClauseG w.sig (zs.map (·.1)) (zs.map (·.2)) (orderGoals acc) := by
  have := g.close hw hz; rwa [closeWith_nil] at this

/-- `branch_clause` of a body that stands alone. -/
theorem branch_clause' {w : W} (hw : w.Ok) {fe feR : FEnv} (hf : FeOk w fe) (hr : FeOk w feR) {N : Nat} {flagged : List String} {L : UL}
    (hL : ULOk w N fe flagged L) (hN : ∀ v b, List.lookup v fe = some (.var b) → b < N)
    (unf : ∀ e ∈ L, flagged.contains e.1 = false → List.lookup e.1 (fe ++ feR) = some tt)
    {X : List Goal} (op : On w.sig (kap w fe) [] []) (vp : Vs w fe []) (ox : On w.sig (kap w (fe ++ feR)) X X)
    (cr : ∀ e ∈ L, ∀ b, List.lookup e.1 fe = none → List.lookup e.1 feR = some (.var b) → Carries w.sig X b e.2.1)
    {z0 : List (Pos × QTerm)} (h0 : z0 = [] ∨ (z0 = pairs w.s fe ∧ ∀ v b x, List.lookup v fe = some (.var b) → Named w v x →
      (x ∈ gvars X → Carries w.sig X b x) ∧ (Carries w.sig X b x ∨ Carries w.sig [] b x))) {hd : List QTerm}
    (ehd : hd = z0.map (·.2) ++ (L.flatMap (hdZ feR)).map (·.2)) :
    ClauseG w.sig ((z0 ++ L.flatMap outZ).map (·.1)) hd (orderGoals X) := by
  have := branch_clause hw hf hr hL hN unf op vp ox cr h0 ehd; rwa [closeWith_nil] at this

end Metastrudel.Frontend.Sparql
