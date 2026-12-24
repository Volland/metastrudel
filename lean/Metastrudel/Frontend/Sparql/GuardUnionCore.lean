import Metastrudel.Frontend.Sparql.GuardUnion

/-!
# A whole union is guarded

`add-query-frontends-proofs` 1.4. `unionCore_guard`: from guarded branches and a guarded group,
`unionCore` makes a guarded group.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-! ## A scope around a branch -/

/-- `wrap` adds at most scopes whose name is a constant or always bound in `fe`. -/
def ScopeOk (w : W) (fe : FEnv) (wrap : List Goal → List Goal) : Prop := ∀ gs,
  (∀ g ∈ flatPos gs, g ∈ flatPos (wrap gs)) ∧
  ∀ g ∈ flatPos (wrap gs), g ∈ flatPos gs ∨ ∃ s, g = .within s [] ∧ ∀ x ∈ slotVars s, kap w fe x = .real ∧ VarIn w fe x

theorem ScopeOk.id {w : W} {fe : FEnv} : ScopeOk w fe id := fun _ => ⟨fun _ h => h, fun _ h => Or.inl h⟩

theorem ScopeOk.le {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {fe : FEnv} {wrap : List Goal → List Goal} (o : ScopeOk w fe wrap) :
    ScopeOk w' fe wrap := fun gs => ⟨(o gs).1, fun g hg => ((o gs).2 g hg).imp (fun h => h) fun ⟨s, e, k⟩ =>
      ⟨s, e, fun x hx => ⟨(kap_le hw hw' h fe (k x hx).2.1).trans (k x hx).1, (k x hx).2.le h⟩⟩⟩

theorem ScopeOk.on {w : W} (hw : w.Ok) {fe T : FEnv} (he : Ext fe T) {wrap : List Goal → List Goal} (o : ScopeOk w fe wrap)
    {base Y : List Goal} (h : On w.sig (kap w T) base Y) : On w.sig (kap w T) base (wrap Y) := by
  intro g hg
  rcases (o Y).2 g hg with hg | ⟨s, rfl, k⟩
  · exact h g hg
  · exact fun x hx => Or.inl ((kap_ext hw he (k x hx).2).trans (k x hx).1)

/-- No goal uses a variable `fe` may leave unbound. -/
def NoMb (w : W) (fe : FEnv) (Y : List Goal) : Prop := ∀ x ∈ gvars Y, ∀ v b, Named w v x → List.lookup v fe ≠ some (.var b)

theorem NoMb.append {w : W} {fe : FEnv} {a b : List Goal} (ha : NoMb w fe a) (hb : NoMb w fe b) : NoMb w fe (a ++ b) := fun x hx => by
  rw [gvars_append] at hx; exact (List.mem_append.mp hx).elim (ha x) (hb x)

theorem NoMb.wrap {w : W} (hw : w.Ok) {fe : FEnv} {wrap : List Goal → List Goal} (o : ScopeOk w fe wrap) {Y : List Goal} (h : NoMb w fe Y) :
    NoMb w fe (wrap Y) := by
  intro x hx v b n l
  obtain ⟨g, hg, hx⟩ := mem_gvars.mp hx
  rcases (o Y).2 g hg with hg | ⟨s, rfl, k⟩
  · exact h x (mem_gvars.mpr ⟨g, hg, hx⟩) v b n l
  · have := (k x hx).1; rw [kap_opt hw n l] at this; cases this

theorem NoMb.of {w : W} {fe feR : FEnv} (hc : ∀ v f, feR.has v = true → List.lookup v fe = some f → f = tt) {Y : List Goal}
    (h : Vs w feR Y) : NoMb w fe Y := fun x hx v b n l => by
  have := hc v _ ((h x hx).2 v n) l; simp [tt] at this


theorem Fits.head {w : W} (hw : w.Ok) {gs : List Goal} {fe : FEnv} (r : GR w [] gs fe) :
    ClauseG w.sig ((pairs w.s fe).map (·.1)) ((pairs w.s fe).map (·.2)) (orderGoals gs) :=
  ClauseG.head hw (pairs_fits r.eo r.eo.self) r.nilOn.order fun v b x h1 h2 _ => (r.cov v b x h1 h2).order

/-! ## The shape of what is built

The semantic proofs (`SemUnion.lean`) start from these: what the clauses are, not only that they
are guarded. -/

inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | snoc {as bs a b} : All2 R as bs → R a b → All2 R (as ++ [a]) (bs ++ [b])

theorem All2.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) {as : List α} {bs : List β} (r : All2 R as bs) : All2 S as bs := by
  induction r with
  | nil => exact .nil
  | snoc _ k ih => exact .snoc ih (h _ _ k)

theorem All2.impMem {α β : Type} {R S : α → β → Prop} {as : List α} {bs : List β} (h : ∀ a b, a ∈ as → R a b → S a b) (r : All2 R as bs) : All2 S as bs := by
  induction r with
  | nil => exact .nil
  | snoc _ k ih => exact .snoc (ih fun a b ha => h a b (List.mem_append_left _ ha)) (h _ _ (by simp) k)

theorem All2.right {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (r : All2 R as bs) : ∀ b ∈ bs, ∃ a ∈ as, R a b := by
  induction r with
  | nil => intro b h; simp at h
  | snoc _ k ih =>
    intro b h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a, ha, k⟩ := ih b h; exact ⟨a, List.mem_append_left _ ha, k⟩
    · rw [List.mem_singleton] at h; subst h; exact ⟨_, by simp, k⟩

theorem All2.snoc_inv {α β : Type} {R : α → β → Prop} {as : List α} {a : α} {l : List β} (r : All2 R (as ++ [a]) l) :
    ∃ bs b, l = bs ++ [b] ∧ All2 R as bs ∧ R a b := by
  generalize h : as ++ [a] = l' at r
  cases r with
  | nil => simp at h
  | snoc r k =>
    obtain ⟨rfl, e⟩ := List.append_inj' h rfl
    cases e
    exact ⟨_, _, rfl, r, k⟩

theorem All2.zip {α β γ : Type} {R : α → β → Prop} {T : α → γ → Prop} {as : List α} {bs : List β} (r : All2 R as bs) :
    ∀ {cs : List γ}, All2 T as cs → All2 (fun b c => ∃ a ∈ as, R a b ∧ T a c) bs cs := by
  induction r with
  | nil =>
    intro cs h
    generalize e : ([] : List α) = l at h
    cases h with
    | nil => exact .nil
    | snoc _ _ => simp at e
  | snoc _ k ih =>
    intro cs h
    obtain ⟨cs', c, rfl, h, k'⟩ := h.snoc_inv
    exact .snoc ((ih h).imp fun _ _ ⟨a, ha, q⟩ => ⟨a, List.mem_append_left _ ha, q⟩) ⟨_, by simp, k, k'⟩

theorem defs_le {w w' : W} (h : W.Le w w') {j : Nat} {d : PDef} (hj : w.s.defs[j]? = some d) : w'.s.defs[j]? = some d := by
  rw [← Array.getElem?_toList] at hj ⊢
  obtain ⟨t, e⟩ := h.grows.defs
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj

theorem Run.newDefIs {w : W} (hw : w.Ok) (σ : Sig) (hσ : σ.Wf) (cs : List (List QTerm × List Goal)) (n : Nat)
    (h : ∀ c ∈ cs, ClauseG w.sig σ c.1 c.2) : Run env w (Sparql.newDef cs n) fun w1 j => Def w1 j σ ∧ w1.s.defs[j]? = some ⟨cs, n⟩ := by
  obtain ⟨U, Sg, h1, h2, h3⟩ := Run.newDef (env := env) hw σ hσ cs n h
  exact ⟨U, Sg, h1, h2, h3, by show (w.s.defs.push ⟨cs, n⟩)[w.s.defs.size]? = _; simp⟩

theorem Run.withFreshNew {w : W} (hw : w.Ok) (fe : FEnv) : Run env w (Sparql.withFresh fe) fun w1 ps => FreshOf w1 fe ps ∧ ∀ p ∈ ps, w.s.next ≤ p.2.1 := by
  unfold Sparql.withFresh
  have := Run.mapM (env := env) (fun (p : String × QTerm) => (do return (p.1, (← Sparql.fresh), p.2) : TM (String × Nat × QTerm)))
    (fun d w1 ps => w1.Ok ∧ FreshOf w1 d ps ∧ ∀ p ∈ ps, w.s.next ≤ p.2.1) fe [] w [] hw ⟨hw, ⟨by simp, by simp⟩, by simp⟩ (by
      intro w1 d a bs h1 le1 _ hi
      refine Run.bind (Run.fresh h1 .opt) fun w2 x h2 le2 fx => Run.pure h2 _ ⟨h2, ⟨?_, fun p hp => ?_⟩, fun p hp => ?_⟩
      · simp [hi.2.1.ent]
      · rcases List.mem_append.mp hp with hp | hp
        · exact (hi.2.1.le h1 h2 le2).fr p hp
        · simp at hp; subst hp; exact fx.1
      · rcases List.mem_append.mp hp with hp | hp
        · exact hi.2.2 p hp
        · simp at hp; subst hp; exact Nat.le_trans le1.grows.next fx.2)
  exact this.post fun w1 a _ _ h => by simpa using h.2

theorem subPairs_le {w w' : W} (h : W.Le w w') {fe : FEnv} (hf : FeOk w fe) (sub : List (String × Nat)) : subPairs w'.s sub fe = subPairs w.s sub fe := by
  unfold subPairs
  have : ∀ l : FEnv, (∀ p ∈ l, p ∈ fe) → l.flatMap (subOf w'.s sub) = l.flatMap (subOf w.s sub) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro hl
      rw [List.flatMap_cons, List.flatMap_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      obtain ⟨x, n, _⟩ := hf.ent p (hl p (by simp))
      simp only [subOf, n.val, (n.le h).val]
  exact this fe fun _ h => h

/-- The variables of the left side a branch may leave unbound. -/
def maybeOf (d : Bool) (fe feR : FEnv) : FEnv := if d = true then feR.filter (fun p => fe.has p.1 && !(p.2 == tt)) else []

/-- The clauses of a branch: one, or one per way. -/
def ClausesAre (N : Nat) (w1 : W) (wrap : List Goal → List Goal) (d : Bool) (fe : FEnv) (acc : List Goal) (hd : List QTerm) (r : List Goal × FEnv)
    (cs : List (List QTerm × List Goal)) : Prop :=
  (maybeOf d fe r.2 = [] ∧ cs = [(hd, orderGoals (if d then acc ++ wrap r.1 else wrap r.1))]) ∨
  (d = true ∧ ∃ rj n ps, FreshOf w1 (maybeOf d fe r.2) ps ∧ (∀ p ∈ ps, N ≤ p.2.1) ∧
    w1.s.defs[rj]? = some ⟨[((pairs w1.s r.2).map (·.2), orderGoals r.1)], n⟩ ∧
    cs = (presence ps).map fun y => (hd, orderGoals (acc ++ wrap [callDef rj ((subPairs w1.s y.1 r.2).map (·.2))] ++ y.2)))

theorem ClausesAre.le {N : Nat} {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (h : W.Le w w') {wrap : List Goal → List Goal} {d : Bool} {fe : FEnv} {acc : List Goal}
    {hd : List QTerm} {r : List Goal × FEnv} (hr : FeOk w r.2) {cs : List (List QTerm × List Goal)} (c : ClausesAre N w wrap d fe acc hd r cs) :
    ClausesAre N w' wrap d fe acc hd r cs := by
  refine c.imp id fun ⟨e, rj, n, ps, h1, h2, h3, h4⟩ => ⟨e, rj, n, ps, h1.le hw hw' h, h2, ?_, ?_⟩
  · rw [pairs_le h hr]; exact defs_le h h3
  · simp only [subPairs_le h hr]; exact h4

theorem ClausesAre.low {N N' : Nat} (hN : N ≤ N') {w : W} {wrap : List Goal → List Goal} {d : Bool} {fe : FEnv} {acc : List Goal}
    {hd : List QTerm} {r : List Goal × FEnv} {cs : List (List QTerm × List Goal)} (c : ClausesAre N' w wrap d fe acc hd r cs) :
    ClausesAre N w wrap d fe acc hd r cs :=
  c.imp id fun ⟨e, rj, n, ps, h1, h2, h3⟩ => ⟨e, rj, n, ps, h1, fun p hp => Nat.le_trans hN (h2 p hp), h3⟩

/-! ## The clauses of a branch -/

theorem Run.unionClauses {w : W} (hw : w.Ok) {wrap : List Goal → List Goal} {d : Bool} {fe : FEnv} {acc : List Goal}
    {r : List Goal × FEnv} (g : GI w [] acc fe) (gr : GR w [] r.1 r.2) (hwr : ScopeOk w fe wrap) {N : Nat} {flagged : List String} {L : UL}
    (hL : ULOk w N fe flagged L) (hN : ∀ v b, List.lookup v fe = some (.var b) → b < N)
    (hc : ∀ v f, r.2.has v = true → List.lookup v fe = some f → f = tt)
    (hd0 : d = false → ∀ v, fe.has v = true → r.2.has v = true → List.lookup v r.2 = some tt)
    (unf : ∀ e ∈ L, flagged.contains e.1 = false → List.lookup e.1 (fe ++ r.2) = some tt)
    {z0 : List (Pos × QTerm)} (h0 : z0 = if d then pairs w.s fe else []) {hd : List QTerm}
    (ehd : hd = z0.map (·.2) ++ (L.flatMap (hdZ r.2)).map (·.2)) :
    Run env w (unionClauses wrap d fe acc hd r) fun w1 cs => (∀ c ∈ cs, ClauseG w1.sig ((z0 ++ L.flatMap outZ).map (·.1)) c.1 c.2) ∧
      ClausesAre w.s.next w1 wrap d fe acc hd r cs := by
  have he : Ext fe (fe ++ r.2) := Ext.append _ _
  have hr := gr.eo
  -- the goals of the left side in a body `acc ++ Y`
  have cv : ∀ w1, w1.Ok → W.Le w w1 → ∀ Y, NoMb w1 fe Y → ∀ v b x, List.lookup v fe = some (.var b) → Named w1 v x →
      (x ∈ gvars (acc ++ Y) → Carries w1.sig (acc ++ Y) b x) ∧ (Carries w1.sig (acc ++ Y) b x ∨ Carries w1.sig [] b x) := by
    intro w1 h1 le1 Y hY v b x l n
    obtain ⟨c1, c2⟩ := (g.le hw h1 le1).cov v b x l n
    refine ⟨fun m => ?_, c2.imp (·.mono (fun _ _ h => h) (sub_left _ _)) (fun h => h)⟩
    rw [gvars_append] at m
    rcases List.mem_append.mp m with m | m
    · exact (c1 m).mono (fun _ _ h => h) (sub_left _ _)
    · exact absurd l (hY x m v b n)
  unfold Sparql.unionClauses
  dsimp only
  generalize hmb : (if d = true then r.2.filter (fun p => fe.has p.1 && !(p.2 == tt)) else []) = mb
  by_cases hm : mb.isEmpty = true
  · -- one clause
    rw [if_pos hm]
    refine Run.pure hw _ ⟨fun c hcm => ?_, Or.inl ⟨by unfold maybeOf; rw [hmb]; exact List.isEmpty_iff.mp hm, rfl⟩⟩
    rw [List.mem_singleton] at hcm; subst hcm
    dsimp only
    have agree : Ext r.2 (fe ++ r.2) := by
      intro v f l
      rw [lookup_append']
      cases l' : List.lookup v fe with
      | none => exact l
      | some f' =>
        have hv : fe.has v = true := has_iff.mpr ⟨_, l'⟩
        have hv' : r.2.has v = true := has_iff.mpr ⟨_, l⟩
        have e1 := hc v f' hv' l'
        subst e1
        cases hd1 : d with
        | false => rw [hd0 hd1 v hv hv'] at l; exact l
        | true =>
          rw [← hmb, hd1] at hm
          simp only [if_true, List.isEmpty_iff, List.filter_eq_nil_iff] at hm
          have := hm _ (lookup_mem _ _ _ l)
          simp only [hv, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq] at this
          show some tt = some f
          rw [this]
    have oY : On w.sig (kap w (fe ++ r.2)) r.1 r.1 := gr.nilOn.up hw hw (W.Le.refl w) agree gr.vs fun _ h => h
    have sw := (hwr r.1).1
    have oW : On w.sig (kap w (fe ++ r.2)) (wrap r.1) (wrap r.1) := hwr.on hw he (oY.mono (fun _ _ h => h) sw fun _ _ => rfl)
    have cW : ∀ v b x, List.lookup v r.2 = some (.var b) → Named w v x → Carries w.sig (wrap r.1) b x := fun v b x l n =>
      (gr.cov v b x l n).mono (fun _ _ h => h) sw
    have nW : NoMb w fe (wrap r.1) := NoMb.wrap hw hwr (NoMb.of hc gr.vs)
    cases d with
    | false =>
      exact branch_clause' hw g.eo hr hL hN unf g.onp g.vsp oW (fun e he b _ l => cW _ _ _ l (hL.name e he)) (Or.inl h0) ehd
    | true =>
      refine branch_clause' hw g.eo hr hL hN unf g.onp g.vsp ?_ (fun e he b _ l => (cW _ _ _ l (hL.name e he)).mono (fun _ _ h => h) (sub_right _ _))
        (Or.inr ⟨h0, cv w hw (W.Le.refl w) _ nW⟩) ehd
      exact (g.on.up hw hw (W.Le.refl w) he g.vs (sub_left _ _)).append (oW.mono (fun _ _ h => h) (sub_right _ _) fun _ _ => rfl)
  · -- a clause per way
    rw [if_neg hm]
    have hd1 : d = true := by
      cases d with
      | true => rfl
      | false => rw [← hmb] at hm; simp at hm
    subst hd1
    simp only [if_true] at hmb h0
    have inMb : ∀ v f, (v, f) ∈ mb → List.lookup v r.2 = some f ∧ fe.has v = true ∧ ∃ b, f = .var b ∧ Fr w b .flag := by
      intro v f h
      rw [← hmb, List.mem_filter] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have l := hr.self _ h.1
      obtain ⟨_, b, _, e, k⟩ := hr.not_tt l h.2.2
      exact ⟨l, h.2.1, b, e, k⟩
    refine Run.bind (Run.envArgs hw hr) fun w0 l _ _ q0 => ?_
    obtain ⟨rfl, rfl⟩ := q0
    refine Run.bind (Run.newDefIs hw _ (pairs_fits hr hr.self).wf _ _ fun c hcm => ?_) fun w1 rj h1 le1 dj' => ?_
    · rw [List.mem_singleton] at hcm; subst hcm; exact Fits.head hw gr
    obtain ⟨dj, dj'⟩ := dj'
    refine Run.bind (Run.withFreshNew h1 mb) fun w2 ps h2 le2 hps' => ?_
    obtain ⟨hps, hnew⟩ := hps'
    have le02 := le1.trans le2
    refine (Run.mapM _ (fun dn w3 cs => (∀ c ∈ cs, ClauseG w3.sig ((z0 ++ L.flatMap outZ).map (·.1)) c.1 c.2) ∧
      cs = dn.map fun y => (hd, orderGoals (acc ++ wrap [callDef rj ((subPairs w0.s y.1 r.2).map (·.2))] ++ y.2))) _ [] w2 [] h2 (by simp) ?_).post
      fun w3 cs h3 le3 h => ?_
    rotate_left
    · simp only [List.nil_append] at h
      have le03 := le02.trans le3
      refine ⟨h.1, Or.inr ⟨rfl, rj, ((pairs w0.s r.2).map (·.2)).length, ps, ?_, fun p hp => Nat.le_trans le1.grows.next (hnew p hp), ?_, ?_⟩⟩
      · unfold maybeOf; rw [if_pos rfl, hmb]; exact hps.le h2 h3 le3
      · rw [pairs_le le03 hr]; exact defs_le (le2.trans le3) dj'
      · simp only [subPairs_le le03 hr]; exact h.2
    intro w3 dn y bs h3 le3 hy hi'
    obtain ⟨hi, hbs⟩ := hi'
    have le03 := le02.trans le3
    have hy := presence_way ps y hy
    have hps3 := hps.le h2 h3 le3
    have hr3 := hr.le hw h3 le03
    obtain ⟨sub, gs⟩ := y
    refine Run.bind (Run.envArgsSub h3 sub hr3) fun w4 args h4 le4 ea => Run.pure h4 _ ⟨fun c hcm => ?_, ?_⟩
    rotate_left
    · rw [hbs, ea, subPairs_le le03 hr]; simp
    rcases List.mem_append.mp hcm with hcm | hcm
    · exact (hi c hcm).mono le4.sig
    rw [List.mem_singleton] at hcm; subst hcm
    refine ClauseG.mono le4.sig ?_
    subst ea
    dsimp only
    have ep := pairs_le le03 hr
    have dj3 : Def w3 rj ((pairs w3.s r.2).map (·.1)) := by rw [ep]; exact dj.le (le2.trans le3)
    have g3 := g.le hw h3 le03
    have hL3 := hL.le hw h3 le03
    have hwr3 := hwr.le hw h3 le03
    have subMb : ∀ v x, List.lookup v sub = some x → ∃ f, (v, f) ∈ mb ∧ Fr w3 x .opt := fun v x h => by
      obtain ⟨f, h⟩ := hy.sub v x h
      exact ⟨f, hps3.mem h, hps3.fr _ h⟩
    have noSub : ∀ v, fe.has v = false → List.lookup v sub = none := fun v h => by
      cases e : List.lookup v sub with
      | none => rfl
      | some x => obtain ⟨f, hm, _⟩ := subMb v x e; rw [(inMb v f hm).2.1] at h; cases h
    generalize hX : acc ++ wrap [callDef rj ((subPairs w3.s sub r.2).map (·.2))] ++ gs = X
    have sG : ∀ y ∈ flatPos gs, y ∈ flatPos X := by rw [← hX]; exact sub_right _ _
    have sC : ∀ y ∈ flatPos [callDef rj ((subPairs w3.s sub r.2).map (·.2))], y ∈ flatPos X := fun y hy => by
      rw [← hX, List.append_assoc]
      exact sub_right _ _ y (sub_left _ _ y ((hwr3 _).1 y hy))
    have ok : SubOk w3 r.2 (fe ++ r.2) sub X := by
      constructor
      · intro v l
        constructor
        · cases e : List.lookup v sub with
          | none => rfl
          | some x =>
            obtain ⟨f, hm, _⟩ := subMb v x e
            obtain ⟨l', _, b, e', _⟩ := inMb v f hm
            rw [l, e'] at l'; simp [tt] at l'
        · rw [lookup_append']
          cases l' : List.lookup v fe with
          | none => exact l
          | some f => rw [hc v f (has_iff.mpr ⟨_, l⟩) l']; rfl
      · intro v b l
        cases l' : List.lookup v fe with
        | none =>
          exact Or.inr (Or.inr ⟨noSub v (has_false.mpr l'), b, by rw [lookup_append', l']; exact l⟩)
        | some f =>
          have ht := hc v f (has_iff.mpr ⟨_, l⟩) l'
          subst ht
          have hm : (v, (.var b : QTerm)) ∈ mb := by
            rw [← hmb, List.mem_filter]
            exact ⟨lookup_mem _ _ _ l, by simp [has_iff.mpr ⟨_, l'⟩, tt]⟩
          obtain ⟨x, hx⟩ := hps3.ex hm
          rcases way_tested hy hx with ⟨x', e, f, h⟩ | ⟨e, t⟩
          · exact Or.inl ⟨x', e, hps3.fr _ h⟩
          · exact Or.inr (Or.inl ⟨e, by rw [lookup_append', l']; rfl, t.mono sG⟩)
    have oc := (ok.call h3 hr3 dj3).1
    have vc : Vs w3 r.2 [callDef rj ((subPairs w3.s sub r.2).map (·.2))] := sub_vs h3 hr3 fun v x h => by
      obtain ⟨_, _, k⟩ := subMb v x h; exact k
    have wt : ∀ T, On w3.sig (kap w3 T) X gs ∧ Vs w3 T gs := fun T => way_tests h3 (mb := mb) (fun p hp => by
      obtain ⟨_, _, b, e, k⟩ := inMb p.1 p.2 hp; exact ⟨b, e, k.le hw h3 le03⟩) hps3 hy X
    have nY : NoMb w3 fe (wrap [callDef rj ((subPairs w3.s sub r.2).map (·.2))] ++ gs) :=
      (NoMb.wrap h3 hwr3 (NoMb.of hc vc)).append (NoMb.of hc (wt r.2).2)
    refine branch_clause' h3 g3.eo hr3 hL3 hN unf g3.onp g3.vsp ?_ (fun e he b l0 l => ?_)
      (Or.inr ⟨by rw [h0, pairs_le le03 g.eo], ?_⟩) ehd
    · have o1 := g3.on.up h3 h3 (W.Le.refl _) he g3.vs (b := X) (by rw [← hX, List.append_assoc]; exact sub_left _ _)
      have := (o1.append (hwr3.on h3 he oc)).append (wt (fe ++ r.2)).1
      rwa [hX] at this
    · exact (sub_carries dj3 l (hL3.name e he) (noSub _ (has_false.mpr l0))).mono (fun _ _ h => h) sC
    · rw [← hX, List.append_assoc]; exact cv w3 h3 le03 _ nY

/-! ## The union -/

theorem Run.ite_bind {α β : Type} {w : W} {c : Prop} [Decidable c] {m m' : TM α} {K : α → TM β} {R : W → β → Prop}
    (h : Run env w ((if c then m else m') >>= K) R) : Run env w (if c then m >>= K else m' >>= K) R := by
  split at h <;> (rename_i hc; simpa only [hc, if_true, if_false] using h)

theorem eraseDups_nodup : ∀ (n : Nat) (l : List String), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, eraseDups_nodup n _ ?_⟩
    · have := List.mem_eraseDups.mp hm; simp at this
    · have := List.length_filter_le (fun b => !b == a) l
      simp only [List.length_cons] at h; omega

theorem flagged_iff {rs : List (List Goal × FEnv)} {vs : List String} {v : String} (hv : v ∈ vs) :
    (unionFlagged rs vs).contains v = false ↔ ∀ r ∈ rs, List.lookup v r.2 = some tt := by
  have : (unionFlagged rs vs).contains v = true ↔ ∃ r ∈ rs, List.lookup v r.2 ≠ some tt := by
    simp only [unionFlagged, List.contains_iff_mem, List.mem_filter, hv, true_and, List.any_eq_true]
    constructor
    · rintro ⟨r, hr, h⟩
      refine ⟨r, hr, fun e => ?_⟩
      rw [e] at h; simp at h
    · rintro ⟨r, hr, h⟩
      refine ⟨r, hr, ?_⟩
      cases e : List.lookup v r.2 with
      | none => rfl
      | some f =>
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        rintro rfl; exact h e
  constructor
  · intro h r hr
    exact Classical.byContradiction fun hn => by rw [this.mpr ⟨r, hr, hn⟩] at h; cases h
  · intro h
    exact (Bool.eq_false_iff).mpr fun h' => by obtain ⟨r, hr, hn⟩ := this.mp h'; exact hn (h r hr)

theorem outF_nd (fe : FEnv) : ∀ L : UL, (L.map (·.1)).Nodup → ((L.flatMap (outF fe)).map (·.1)).Nodup
  | [], _ => by simp
  | e :: L, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨by unfold outF; split <;> simp, outF_nd fe L h.2, ?_⟩
    rintro a ha b hb rfl
    have ea : a = e.1 := by unfold outF at ha; split at ha <;> simp at ha; exact ha
    obtain ⟨p, hp, e'⟩ := List.mem_map.mp hb
    obtain ⟨u, hu, hp⟩ := List.mem_flatMap.mp hp
    have : p.1 = u.1 := by unfold outF at hp; split at hp <;> simp at hp; rw [hp]
    exact h.1 (List.mem_map.mpr ⟨u, hu, by rw [← this, e', ea]⟩)

theorem of_mem_outF {fe : FEnv} {L : UL} {p : String × QTerm} (h : p ∈ L.flatMap (outF fe)) :
    ∃ e ∈ L, fe.has e.1 = false ∧ p = (e.1, flagT e.2.2) := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
  unfold outF at h
  split at h
  · simp at h
  · rename_i hh
    refine ⟨e, he, by simpa using hh, ?_⟩
    simpa using h

/-- The environment of the variables of a union. -/
def ulEnv (L : UL) : FEnv := L.map fun e => (e.1, flagT e.2.2)

/-- What a union builds. `d`: the left side `acc` is in every clause. -/
structure UShape (w w4 : W) (wrap : List Goal → List Goal) (fe : FEnv) (acc : List Goal) (rs : List (List Goal × FEnv)) (d : Bool) (L : UL)
    (flagged : List String) (cls : List (List QTerm × List Goal)) (j n : Nat) (q : List Goal × FEnv) : Prop where
  ul : ULOk w4 w.s.next fe flagged L
  nd : (L.map (·.1)).Nodup
  def_ : w4.s.defs[j]? = some ⟨cls, n⟩
  cls : ∃ css, cls = css.flatten ∧ All2 (fun r cs => ClausesAre w.s.next w4 wrap d fe acc
    ((if d then pairs w4.s fe else []).map (·.2) ++ (L.flatMap (hdZ r.2)).map (·.2)) r cs) rs css
  goals : q.1 = (if d then [] else acc) ++ [callDef j ((if d then pairs w4.s fe else []).map (·.2) ++ (L.flatMap outZ).map (·.2))]
  env : q.2 = fe ++ L.flatMap (outF fe)
  off : d = true → ∀ e ∈ L, fe.has e.1 = false
  all : ∀ r ∈ rs, ∀ v, r.2.has v = true → (d = true ∧ fe.has v = true) ∨ ∃ e ∈ L, e.1 = v
  from_ : ∀ e ∈ L, ∃ r ∈ rs, r.2.has e.1 = true
  unf : ∀ e ∈ L, e.2.2 = none → ∀ r ∈ rs, List.lookup e.1 r.2 = some tt
  sure : d = false → ∀ e ∈ L, fe.has e.1 = true → e.2.2 = none

/-- What a union promises: an element's promise, and which variables may be unbound after it. -/
structure UP (w0 w : W) (pre : List Goal) (fe : FEnv) (rs : List (List Goal × FEnv)) (cert scope : List String) (q : List Goal × FEnv) :
    Prop extends EP w0 w pre fe cert scope q where
  tot : ∀ r ∈ rs, ∀ v, r.2.has v = true → q.2.has v = true
  back : ∀ v, List.lookup v q.2 = some tt → List.lookup v fe = some tt ∨ ∀ r ∈ rs, List.lookup v r.2 = some tt

theorem unionCore_shape {w0 w : W} (hw : w.Ok) (h00 : w0.s.next ≤ w.s.next) {wrap : List Goal → List Goal} {fe : FEnv} {acc : List Goal}
    {rs : List (List Goal × FEnv)} (g : GI w [] acc fe) (gr : ∀ r ∈ rs, GR w [] r.1 r.2) (hwr : ScopeOk w fe wrap)
    {cert scope : List String} (hne : ∀ v ∈ cert, rs ≠ []) (hs : ∀ r ∈ rs, ∀ v, r.2.has v = true → v ∈ scope) (hc : Clear fe scope)
    (hcert : ∀ v ∈ cert, ∀ r ∈ rs, List.lookup v r.2 = some tt) :
    Run env w (unionCore wrap fe acc rs) fun w1 q => UP w0 w1 [] fe rs cert scope q ∧
      ∃ d L flagged cls j n, UShape w w1 wrap fe acc rs d L flagged cls j n q := by
  unfold Sparql.unionCore
  dsimp only
  generalize hvs : (rs.flatMap fun r => r.2.map (·.1)).eraseDups = vs
  have inVs : ∀ v, v ∈ vs ↔ ∃ r ∈ rs, r.2.has v = true := by
    intro v
    rw [← hvs, List.mem_eraseDups, List.mem_flatMap]
    constructor
    · rintro ⟨r, hr, h⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨r, hr, List.any_eq_true.mpr ⟨p, hp, by simp⟩⟩
    · rintro ⟨r, hr, h⟩
      obtain ⟨f, l⟩ := has_iff.mp h
      exact ⟨r, hr, List.mem_map.mpr ⟨_, lookup_mem _ _ _ l, rfl⟩⟩
  have ndVs : vs.Nodup := hvs ▸ eraseDups_nodup _ _ (Nat.le_refl _)
  have cl : ∀ v ∈ vs, ∀ f, List.lookup v fe = some f → f = tt := fun v hv f l => by
    obtain ⟨r, hr, h⟩ := (inVs v).mp hv; exact hc v (hs r hr v h) f l
  generalize hfl : unionFlagged rs vs = flagged
  have unfl : ∀ v ∈ vs, (flagged.contains v = false ↔ ∀ r ∈ rs, List.lookup v r.2 = some tt) := fun v hv => by
    rw [← hfl]; exact flagged_iff hv
  generalize hd : (vs.any fun v => fe.has v && flagged.contains v) = d
  generalize hnv : (if d = true then vs.filter fun v => !fe.has v else vs) = newVs
  have nvSub : ∀ v ∈ newVs, v ∈ vs := fun v hv => by
    rw [← hnv] at hv; split at hv
    · exact (List.mem_filter.mp hv).1
    · exact hv
  have nvNd : newVs.Nodup := by rw [← hnv]; split; exact ndVs.filter _; exact ndVs
  have nvIn : ∀ v ∈ vs, fe.has v = false → v ∈ newVs := fun v hv h => by
    rw [← hnv]; split
    · exact List.mem_filter.mpr ⟨hv, by simp [h]⟩
    · exact hv
  have noD : d = false → ∀ v ∈ vs, fe.has v = true → flagged.contains v = false := fun e v hv h => by
    rw [e] at hd
    have := List.any_eq_false.mp hd v hv
    simpa [h] using this
  have hcF : ∀ v ∈ newVs, flagged.contains v = true → List.lookup v fe = none := fun v hv hf => by
    refine has_false.mp ?_
    cases h : fe.has v with
    | false => rfl
    | true =>
      cases hd' : d with
      | false => have := noD hd' v (nvSub v hv) h; rw [hf] at this; cases this
      | true =>
        rw [← hnv, hd', if_pos rfl] at hv
        have := (List.mem_filter.mp hv).2; simp [h] at this
  refine Run.ite_bind (Run.bind (Q := fun w1 a => w1 = w ∧ a = (if d then pairs w.s fe else []).map (·.2)) ?_ fun w1 sArgs _ _ q0 => ?_)
  · cases d with
    | true => simp only [if_true]; exact Run.envArgs hw g.eo
    | false => exact Run.pure hw _ ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := q0
  generalize hz0 : (if d then pairs w1.s fe else []) = z0
  refine Run.bind (Run.unionArgs hw fe flagged newVs _ hcF) fun w2 oq h2 le2 hq => ?_
  obtain ⟨oa, outFe⟩ := oq
  obtain ⟨L, hLn, hL, rfl, rfl⟩ := hq
  dsimp only
  have hf := g.eo
  have hN : ∀ v b, List.lookup v fe = some (.var b) → b < w1.s.next := fun v b l => by
    obtain ⟨_, _, e | ⟨b', e, k⟩⟩ := hf.look l
    · simp [tt] at e
    · cases e; exact k.lt
  have inL : ∀ e ∈ L, e.1 ∈ newVs := fun e he => by rw [← hLn]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  have z0le : ∀ w3, W.Le w1 w3 → z0 = if d then pairs w3.s fe else [] := fun w3 le => by rw [← hz0, pairs_le le hf]
  refine Run.bind (Q := fun w3 (cls : List (List QTerm × List Goal)) => (∀ c ∈ cls, ClauseG w3.sig ((z0 ++ L.flatMap outZ).map (·.1)) c.1 c.2) ∧
    ∃ css, cls = css.flatten ∧ All2 (fun r cs => ClausesAre w1.s.next w3 wrap d fe acc (z0.map (·.2) ++ (L.flatMap (hdZ r.2)).map (·.2)) r cs) rs css) ?_ fun w3 cls h3 le3 hcls' => ?_
  · refine Run.forIn _ (fun dn w3 (cls : List (List QTerm × List Goal)) => (∀ c ∈ cls, ClauseG w3.sig ((z0 ++ L.flatMap outZ).map (·.1)) c.1 c.2) ∧
      ∃ css, cls = css.flatten ∧ All2 (fun r cs => ClausesAre w1.s.next w3 wrap d fe acc (z0.map (·.2) ++ (L.flatMap (hdZ r.2)).map (·.2)) r cs) dn css) rs [] w2 [] h2
      ⟨by simp, [], rfl, .nil⟩ ?_
    intro w3 dn r cls h3 le3 hdn hi'
    obtain ⟨hi, css, ecss, hcss⟩ := hi'
    have dnIn : ∀ r' ∈ dn, r' ∈ rs := fun r' h => by obtain ⟨tl, e⟩ := hdn; rw [show rs = [] ++ rs from rfl, e]; simp [h]
    have hr : r ∈ rs := by obtain ⟨tl, h⟩ := hdn; rw [show rs = [] ++ rs from rfl, h]; simp
    rw [← hLn]
    refine Run.bind (Run.unionHead h3 r.2 (hL.le h2 h3 le3) _) fun w4 hd' h4 le4 ehd => ?_
    have le14 := (le2.trans le3).trans le4
    refine Run.bind (Run.unionClauses h4 (g.le hw h4 le14) ((gr r hr).le hw h4 le14) (hwr.le hw h4 le14)
      ((hL.le h2 h3 le3).le h3 h4 le4) hN (fun v f h l => cl v ((inVs v).mpr ⟨r, hr, h⟩) f l)
      (fun e v h h' => (unfl v ((inVs v).mpr ⟨r, hr, h'⟩)).mp (noD e v ((inVs v).mpr ⟨r, hr, h'⟩) h) r hr)
      (fun e he hu => ?_) (z0le w4 le14) ehd) fun w5 cs h5 le5 hcs' => Run.pure h5 _ ⟨_, rfl, fun c hcm => ?_, css ++ [cs], ?_, ?_⟩
    · have hv := nvSub _ (inL e he)
      rw [lookup_append']
      cases l : List.lookup e.1 fe with
      | some f => rw [cl _ hv f l]; rfl
      | none => exact (unfl _ hv).mp hu r hr
    · rcases List.mem_append.mp hcm with h | h
      · exact (hi c h).mono (le4.trans le5).sig
      · exact hcs'.1 c h
    · rw [ecss]; simp
    · refine .snoc ?_ ?_
      · refine All2.impMem (fun r' cs' hr' k => k.le h3 h5 (le4.trans le5) ((gr r' (dnIn r' hr')).eo.le hw h3 (le2.trans le3))) hcss
      · have := hcs'.2
        rw [ehd] at this
        exact ClausesAre.low le14.grows.next this
  obtain ⟨hcls, hcss⟩ := hcls'
  -- the environment after the Call
  have hL3 := hL.le h2 h3 le3
  have le13 := le2.trans le3
  have hf3 := hf.le hw h3 le13
  have ndF := outF_nd fe L (by rw [hLn]; exact nvNd)
  have fresh : ∀ p ∈ L.flatMap (outF fe), fe.has p.1 = false := fun p hp => by
    obtain ⟨e, _, h, rfl⟩ := of_mem_outF hp; exact h
  have out : ∀ e ∈ L, fe.has e.1 = false → List.lookup e.1 (fe ++ L.flatMap (outF fe)) =
      some (flagT e.2.2) := fun e he h => by
    rw [lookup_append', has_false.mp h, Option.none_or]
    exact lookup_of_mem' _ _ _ ndF (List.mem_flatMap.mpr ⟨e, he, by simp [outF, h]⟩)
  have outOf : ∀ v f, List.lookup v (fe ++ L.flatMap (outF fe)) = some f → List.lookup v fe = some f ∨
      (List.lookup v fe = none ∧ ∃ e ∈ L, e.1 = v ∧ f = flagT e.2.2) := fun v f l => by
    rw [lookup_append'] at l
    cases l' : List.lookup v fe with
    | some f' => rw [l'] at l; exact Or.inl l
    | none =>
      rw [l', Option.none_or] at l
      obtain ⟨e, he, _, h⟩ := of_mem_outF (lookup_mem _ _ _ l)
      simp only [Prod.mk.injEq] at h
      exact Or.inr ⟨rfl, e, he, h.1.symm, h.2⟩
  have hsf : ∀ e ∈ L, ∀ b, e.2.2 = some b → fe.has e.1 = false := fun e he b hb => has_false.mpr (hL.flg e he b hb).2.2.2
  have hout : FeOk w3 (fe ++ L.flatMap (outF fe)) := by
    refine hf3.append ⟨ndF, fun p hp => ?_⟩ fresh
    obtain ⟨e, he, _, rfl⟩ := of_mem_outF hp
    refine ⟨e.2.1, hL3.name e he, ?_⟩
    cases ho : e.2.2 with
    | none => exact Or.inl rfl
    | some b => exact Or.inr ⟨b, rfl, (hL3.flg e he b ho).2.1⟩
  have fit : ∀ w4, w4.Ok → W.Le w3 w4 → Fits w4 (fe ++ L.flatMap (outF fe)) (z0 ++ L.flatMap outZ) := by
    intro w4 h4 le4 z hz
    rcases List.mem_append.mp hz with hz | hz
    · rw [z0le w4 (le13.trans le4)] at hz
      cases d with
      | false => simp at hz
      | true =>
        simp only [if_true] at hz
        have := pairs_fits (fe' := fe ++ L.flatMap (outF fe)) (hf3.le h3 h4 le4) (fun p hp => Ext.append _ _ _ _ (hf.self p hp)) z hz
        obtain ⟨k, t⟩ := z
        cases k with
        | real => exact this
        | flag l => exact this
        | opt l =>
          refine ⟨List.mem_append_left _ ?_, this.2⟩
          rw [z0le w4 (le13.trans le4)]; exact this.1
    · obtain ⟨e, he, hz⟩ := List.mem_flatMap.mp hz
      have n := (hL3.name e he).le le4
      cases ho : e.2.2 with
      | none =>
        simp only [outZ, ho, List.mem_singleton] at hz; subst hz
        refine ⟨e.1, e.2.1, rfl, n, ?_⟩
        cases h : fe.has e.1 with
        | false => rw [out e he h, ho]; rfl
        | true =>
          obtain ⟨f, l⟩ := has_iff.mp h
          rw [lookup_append', l, cl _ (nvSub _ (inL e he)) f l]; rfl
      | some b =>
        have lk := out e he (hsf e he b ho)
        rw [ho] at lk; dsimp only [flagT] at lk
        have hm : (Pos.flag b, (.var b : QTerm)) ∈ z0 ++ L.flatMap outZ :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, by simp [outZ, ho]⟩)
        simp only [outZ, ho, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨rfl, (hL3.flg e he b ho).2.1.le h3 h4 le4⟩
        · exact ⟨hm, e.1, e.2.1, rfl, n, lk⟩
  rw [← List.map_append]
  refine Run.bind (Run.newDefIs h3 _ (fit w3 h3 (W.Le.refl _)).wf _ _ hcls) fun w4 j h4 le4 dj' => Run.pure h4 _ ?_
  obtain ⟨dj, dj'⟩ := dj'
  have le14 := le13.trans le4
  have g4 := g.le hw h4 le14
  have ft := fit w4 h4 le4
  have he : Ext fe (fe ++ L.flatMap (outF fe)) := Ext.append _ _
  have hout4 := hout.le h3 h4 le4
  have inZ : ∀ e ∈ L, e.2.1 ∈ ((z0 ++ L.flatMap outZ).map (·.2)).flatMap termVars := fun e he => by
    refine List.mem_flatMap.mpr ⟨.var e.2.1, List.mem_map.mpr ?_, by simp [termVars]⟩
    cases ho : e.2.2 with
    | none => exact ⟨(.real, .var e.2.1), List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, by simp [outZ, ho]⟩), rfl⟩
    | some b => exact ⟨(.opt b, .var e.2.1), List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, by simp [outZ, ho]⟩), rfl⟩
  have newN : ∀ v b, List.lookup v (fe ++ L.flatMap (outF fe)) = some (.var b) → List.lookup v fe = some (.var b) ∨
      ∃ x, Named w4 v x ∧ x ∈ ((z0 ++ L.flatMap outZ).map (·.2)).flatMap termVars := fun v b l => by
    rcases outOf v _ l with l | ⟨_, e, he, rfl, _⟩
    · exact Or.inl l
    · exact Or.inr ⟨e.2.1, (hL3.name e he).le le4, inZ e he⟩
  have z0' := z0le w4 le14
  refine ⟨?_, d, L, flagged, cls, j, _, {
    ul := hL3.le h3 h4 le4
    nd := by rw [hLn]; exact nvNd
    def_ := dj'
    cls := by
      obtain ⟨css, e, h⟩ := hcss
      refine ⟨css, e, ?_⟩
      rw [← z0']
      exact All2.impMem (fun r cs hr k => k.le h3 h4 le4 ((gr r hr).eo.le hw h3 le13)) h
    goals := by rw [← z0', List.map_append]
    env := rfl
    off := fun e x hx => by
      have := inL x hx
      rw [← hnv, e, if_pos rfl] at this
      simpa using (List.mem_filter.mp this).2
    all := fun r hr v h => by
      have hv := (inVs v).mpr ⟨r, hr, h⟩
      by_cases hn : v ∈ newVs
      · rw [← hLn] at hn; exact Or.inr (List.mem_map.mp hn)
      · left
        rw [← hnv] at hn
        split at hn
        · rename_i e
          refine ⟨e, ?_⟩
          cases h' : fe.has v with
          | true => rfl
          | false => exact absurd (List.mem_filter.mpr ⟨hv, by simp [h']⟩) hn
        · exact absurd hv hn
    from_ := fun e he => (inVs _).mp (nvSub _ (inL e he))
    unf := fun e he ho => (unfl _ (nvSub _ (inL e he))).mp (hL.unf e he ho)
    sure := fun e x hx h => by
      cases ho : x.2.2 with
      | none => rfl
      | some b => have := hsf x hx b ho; rw [h] at this; cases this }⟩
  exact {
    gi := by
      cases hd' : d with
      | false => simp only [Bool.false_eq_true, if_false]; exact g4.call h4 he hout4 ft dj newN
      | true =>
        have cov : Cov w4 (fe ++ L.flatMap (outF fe)) [callDef j ((z0 ++ L.flatMap outZ).map (·.2))] := fun v b x l n => by
          refine ft.carries h4 dj l n ?_
          rcases outOf v _ l with l' | ⟨_, e, he, rfl, _⟩
          · rw [List.map_append, List.flatMap_append, z0le w4 le14, hd', if_pos rfl]
            exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨.var x, List.mem_map.mpr ⟨_, (mem_pairs l' n).2, rfl⟩, by simp [termVars]⟩)
          · have : e.2.1 = x := by
              have := (hL3.name e he).le le4; unfold Named at this n; rw [this] at n; exact Option.some.inj n
            rw [← this]; exact inZ e he
        simp only [if_true, List.nil_append]
        exact {
          eo := hout4
          on := ft.on h4 dj _
          onp := g4.onp.up h4 h4 (W.Le.refl _) he g4.vsp fun _ h => h
          vs := fun x hx => ft.vars h4 x (by rwa [gvars_callDef] at hx)
          vsp := fun x hx => (g4.vsp x hx).ext he
          cov := fun v b x l n => ⟨fun _ => cov v b x l n, Or.inl (cov v b x l n)⟩ }
    ext := he
    cert := fun v hv => by
      have all := hcert v hv
      have hv' : v ∈ vs := by
        cases rs with
        | nil => exact absurd rfl (hne v hv)
        | cons r rs => exact (inVs v).mpr ⟨r, by simp, has_iff.mpr ⟨_, all r (by simp)⟩⟩
      cases h : fe.has v with
      | true =>
        obtain ⟨f, l⟩ := has_iff.mp h
        rw [cl v hv' f l] at l; exact he _ _ l
      | false =>
        have := nvIn v hv' h
        rw [← hLn] at this
        obtain ⟨e, he', rfl⟩ := List.mem_map.mp this
        dsimp only
        rw [out e he' h]
        cases ho : e.2.2 with
        | none => rfl
        | some b => have := (hL.flg e he' b ho).1; rw [(unfl _ hv').mpr all] at this; cases this
    new := fun v h => by
      obtain ⟨f, l⟩ := has_iff.mp h
      rcases outOf v f l with l | ⟨_, e, he', rfl, _⟩
      · exact Or.inl (has_iff.mpr ⟨_, l⟩)
      · obtain ⟨r, hr, h⟩ := (inVs _).mp (nvSub _ (inL e he')); exact Or.inr (hs r hr _ h)
    fl := fun v b l l0 => by
      rcases outOf v _ l with l | ⟨_, e, he', rfl, h⟩
      · rw [l0] at l; cases l
      · cases ho : e.2.2 with
        | none => rw [ho] at h; simp [tt, flagT] at h
        | some b' => rw [ho] at h; cases h; exact Nat.le_trans h00 (hL.flg e he' b ho).2.2.1
    tot := fun r hr v h => by
      have hv := (inVs v).mpr ⟨r, hr, h⟩
      cases h' : fe.has v with
      | true => exact he.has h'
      | false =>
        have := nvIn v hv h'
        rw [← hLn] at this
        obtain ⟨e, he', rfl⟩ := List.mem_map.mp this
        exact has_iff.mpr ⟨_, out e he' h'⟩
    back := fun v l => by
      rcases outOf v _ l with l | ⟨_, e, he', rfl, h⟩
      · exact Or.inl l
      · cases ho : e.2.2 with
        | none => exact Or.inr ((unfl _ (nvSub _ (inL e he'))).mp (hL.unf e he' ho))
        | some b => rw [ho] at h; simp [tt, flagT] at h }

theorem unionCore_guard {w0 w : W} (hw : w.Ok) (h00 : w0.s.next ≤ w.s.next) {wrap : List Goal → List Goal} {fe : FEnv} {acc : List Goal}
    {rs : List (List Goal × FEnv)} (g : GI w [] acc fe) (gr : ∀ r ∈ rs, GR w [] r.1 r.2) (hwr : ScopeOk w fe wrap)
    {cert scope : List String} (hne : ∀ v ∈ cert, rs ≠ []) (hs : ∀ r ∈ rs, ∀ v, r.2.has v = true → v ∈ scope) (hc : Clear fe scope)
    (hcert : ∀ v ∈ cert, ∀ r ∈ rs, List.lookup v r.2 = some tt) :
    Run env w (unionCore wrap fe acc rs) fun w1 q => UP w0 w1 [] fe rs cert scope q :=
  (unionCore_shape hw h00 g gr hwr hne hs hc hcert).post fun _ _ _ _ h => h.1

end Metastrudel.Frontend.Sparql
