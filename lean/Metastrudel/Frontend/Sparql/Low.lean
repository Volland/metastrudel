import Metastrudel.Frontend.Sparql.SemCall
import Metastrudel.Frontend.Sparql.CoverEnv

/-!
# Where the variables of translated goals come from

Task 4.1 (add-query-frontends-proofs), part B. `Kn P s x`: `x` is in `P`, or the state `s` gives it
to a source variable. When `P` has every variable from some point on, the translator keeps it: the
goals and flags it returns use what its input used, source variables, and variables made on the way
(`translator_low`). So groups translated one after the other share source variables only.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend
open Metastrudel.Query (Goal Slot)

/-- `x` is allowed: from `P`, or a source variable's. -/
def Kn (P : Nat → Prop) (s : TS) (x : Nat) : Prop := P x ∨ ∃ v, (v, x) ∈ s.vars

def KT (P : Nat → Prop) (s : TS) (t : QTerm) : Prop := ∀ x ∈ termVars t, Kn P s x
def KA (P : Nat → Prop) (s : TS) (ts : List QTerm) : Prop := ∀ t ∈ ts, KT P s t
def KE (P : Nat → Prop) (s : TS) (fe : FEnv) : Prop := ∀ p ∈ fe, KT P s p.2
def KG (P : Nat → Prop) (s : TS) (gs : List Goal) : Prop := ∀ g ∈ gs, ∀ x ∈ goalV g, Kn P s x
def KR (P : Nat → Prop) (s : TS) (r : List Goal × FEnv) : Prop := KG P s r.1 ∧ KE P s r.2
/-- Atom `j` uses allowed variables only. -/
def KJ (P : Nat → Prop) (s : TS) (j : Nat) : Prop := ∃ g, s.atoms[j]? = some g ∧ ∀ x ∈ goalV g, Kn P s x

theorem mem_goalsV {x : Nat} : ∀ {gs : List Goal}, x ∈ goalsV gs ↔ ∃ g ∈ gs, x ∈ goalV g
  | [] => by simp [goalsV]
  | g :: gs => by simp [goalsV, mem_goalsV (gs := gs)]

section
variable {P : Nat → Prop} {s t : TS}

theorem Kn.up (h : Grows s t) {x : Nat} : Kn P s x → Kn P t x := Or.imp id fun ⟨v, hv⟩ => ⟨v, h.vars.subset hv⟩
theorem KT.up (h : Grows s t) {a : QTerm} (k : KT P s a) : KT P t a := fun x hx => (k x hx).up h
theorem KA.up (h : Grows s t) {a : List QTerm} (k : KA P s a) : KA P t a := fun x hx => (k x hx).up h
theorem KE.up (h : Grows s t) {fe : FEnv} (k : KE P s fe) : KE P t fe := fun x hx => (k x hx).up h
theorem KG.up (h : Grows s t) {gs : List Goal} (k : KG P s gs) : KG P t gs := fun g hg x hx => (k g hg x hx).up h
theorem KR.up (h : Grows s t) {r : List Goal × FEnv} (k : KR P s r) : KR P t r := ⟨k.1.up h, k.2.up h⟩
theorem KJ.up (h : Grows s t) {j : Nat} : KJ P s j → KJ P t j := fun ⟨g, e, k⟩ => by
  refine ⟨g, ?_, fun x hx => (k x hx).up h⟩
  obtain ⟨l, hl⟩ := h.atoms
  rw [← Array.getElem?_toList] at e ⊢
  rw [← hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e

theorem KT.tt : KT P s tt := by simp [KT, Sparql.tt, termVars]
theorem KT.ff : KT P s ff := by simp [KT, Sparql.ff, termVars]
theorem KT.var {x : Nat} (h : Kn P s x) : KT P s (.var x) := by intro y hy; simp only [termVars, List.mem_singleton] at hy; exact hy ▸ h
theorem KA.nil : KA P s [] := by simp [KA]
theorem KA.cons {a : QTerm} {l : List QTerm} (h : KT P s a) (k : KA P s l) : KA P s (a :: l) := List.forall_mem_cons.mpr ⟨h, k⟩
theorem KA.app {a b : List QTerm} (h : KA P s a) (k : KA P s b) : KA P s (a ++ b) := fun t ht => (List.mem_append.mp ht).elim (h t) (k t)
theorem KE.nil : KE P s [] := by simp [KE]
theorem KE.app {a b : FEnv} (h : KE P s a) (k : KE P s b) : KE P s (a ++ b) := fun t ht => (List.mem_append.mp ht).elim (h t) (k t)
theorem KE.one {v : String} {a : QTerm} (h : KT P s a) : KE P s [(v, a)] := by simpa [KE] using h
theorem KE.sub {a b : FEnv} (h : KE P s a) (k : ∀ p ∈ b, p ∈ a) : KE P s b := fun p hp => h p (k p hp)
theorem KE.look {fe : FEnv} (h : KE P s fe) {v : String} {f : QTerm} (l : List.lookup v fe = some f) : KT P s f := h _ (lookup_mem _ _ _ l)
theorem KG.nil : KG P s [] := by simp [KG]
theorem KG.app {a b : List Goal} (h : KG P s a) (k : KG P s b) : KG P s (a ++ b) := fun t ht => (List.mem_append.mp ht).elim (h t) (k t)
theorem KG.cons {g : Goal} {l : List Goal} (h : ∀ x ∈ goalV g, Kn P s x) (k : KG P s l) : KG P s (g :: l) := List.forall_mem_cons.mpr ⟨h, k⟩
theorem KG.one {g : Goal} (h : ∀ x ∈ goalV g, Kn P s x) : KG P s [g] := KG.cons h KG.nil
theorem KG.sub {a b : List Goal} (h : KG P s a) (k : ∀ p ∈ b, p ∈ a) : KG P s b := fun p hp => h p (k p hp)
theorem KG.order {a : List Goal} (h : KG P s a) : KG P s (orderGoals a) := h.sub fun g hg => (orderGoals_mem a g).mp hg
theorem KG.vars {gs : List Goal} (h : KG P s gs) {x : Nat} (hx : x ∈ goalsV gs) : Kn P s x := by
  obtain ⟨g, hg, k⟩ := mem_goalsV.mp hx; exact h g hg x k
theorem KG.of {gs : List Goal} (h : ∀ x ∈ goalsV gs, Kn P s x) : KG P s gs := fun g hg x hx => h x (mem_goalsV.mpr ⟨g, hg, hx⟩)

theorem kcall {p : Id} {as : List QTerm} (h : KA P s as) : ∀ x ∈ goalV (.call p as), Kn P s x := fun x hx => by
  simp only [goalV, List.mem_flatMap] at hx
  obtain ⟨t, ht, k⟩ := hx; exact h t ht x k
theorem kcallDef {j : Nat} {as : List QTerm} (h : KA P s as) : ∀ x ∈ goalV (callDef j as), Kn P s x := kcall h
theorem knot {gs : List Goal} (h : KG P s gs) : ∀ x ∈ goalV (.not gs), Kn P s x := fun x hx => h.vars (by simpa [goalV] using hx)
theorem kfail : ∀ x ∈ goalV failG, Kn P s x := by simp [failG, goalV]
theorem kslot {t : QTerm} (h : KT P s t) : ∀ x ∈ slotVars (slotOf t), Kn P s x := by
  cases t <;> simp_all [slotOf, slotVars, KT, termVars]
theorem kel {t : QTerm} (h : KT P s t) : ∀ x ∈ goalV (elGoal t), Kn P s x := by
  unfold elGoal; split
  · exact kfail
  · simpa [goalV, slotsVars] using kslot h
theorem klink {p : Id} {a b : QTerm} (h : KT P s a) (k : KT P s b) : KG P s [linkGoal p a b] :=
  KG.of fun x hx => (goalsV_link' x hx).elim (h x) (k x)
where goalsV_link' : ∀ x ∈ goalsV [linkGoal p a b], x ∈ termVars a ∨ x ∈ termVars b := by
        intro v hv
        unfold linkGoal at hv
        split at hv
        · simp [failG, goalsV, goalV] at hv
        · cases a <;> cases b <;> simp_all [goalsV, goalV, slotsVars, slotVars, slotOf, termVars]
theorem kvarPred {p a b : QTerm} (h0 : KT P s p) (h : KT P s a) (k : KT P s b) : ∀ x ∈ goalV (varPredGoal p a b), Kn P s x := by
  unfold varPredGoal; split
  · exact kfail
  · intro x hx
    simp only [goalV, slotsVars, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact kslot h0 x hx
    · exact kslot h x hx
    · exact kslot k x hx
theorem kfailWith {ts : List QTerm} (h : KA P s ts) : KG P s (failWith ts) := by
  refine KG.cons kfail fun g hg => ?_
  obtain ⟨t, ht, k⟩ := List.mem_flatMap.mp hg
  cases t with
  | var i => simp only [List.mem_singleton] at k; subst k; exact kel (h _ ht)
  | _ => simp at k
theorem kguards {fe : FEnv} (h : KE P s fe) (vs : List String) : KG P s (guards fe vs) := by
  intro g hg
  obtain ⟨v, _, k⟩ := List.mem_filterMap.mp hg
  split at k
  · rename_i f l
    split at k
    · cases k
    · cases k; exact kcall (KA.cons (h.look l) (KA.cons KT.tt KA.nil))
  · cases k
theorem kaddCertain {fe : FEnv} : ∀ (vs : List String) {fe : FEnv}, KE P s fe → KE P s (addCertain fe vs)
  | [], _, h => h
  | v :: vs, fe, h => by
    unfold addCertain; rw [List.foldl_cons]
    refine kaddCertain (fe := fe) vs ?_
    split
    · exact h
    · exact h.app (KE.one KT.tt)
end

/-! ## The logic -/

/-- Run from `s`, `m` grows the state and returns a `Q`. -/
def Lo {α : Type} (s : TS) (m : TM α) (Q : TS → α → Prop) : Prop :=
  ∀ env, Grows s ((m.run env).run s).2 ∧ Q ((m.run env).run s).2 ((m.run env).run s).1

section
variable {s : TS}

theorem Lo.pure {α : Type} {a : α} {Q : TS → α → Prop} (h : Q s a) : Lo s (pure a : TM α) Q := fun _ => ⟨Grows.refl s, h⟩

theorem Lo.bind {α β : Type} {m : TM α} {f : α → TM β} {Q : TS → α → Prop} {R : TS → β → Prop} (hm : Lo s m Q)
    (hf : ∀ t a, Grows s t → Q t a → Lo t (f a) R) : Lo s (m >>= f) R := fun env => by
  rw [run_bind]
  obtain ⟨g, q⟩ := hm env
  obtain ⟨g', r⟩ := hf _ _ g q env
  exact ⟨g.trans g', r⟩

theorem Lo.post {α : Type} {m : TM α} {Q R : TS → α → Prop} (hm : Lo s m Q) (h : ∀ t a, Grows s t → Q t a → R t a) : Lo s m R :=
  fun env => ⟨(hm env).1, h _ _ (hm env).1 (hm env).2⟩

theorem Lo.of {α : Type} {m : TM α} (h : Preserves m) : Lo s m fun _ _ => True := fun env => ⟨h env s, trivial⟩

theorem Lo.forIn {α β : Type} {I : TS → β → Prop} (f : α → β → TM (ForInStep β)) :
    ∀ (xs : List α) (s : TS) (b : β), I s b →
      (∀ t a b, Grows s t → a ∈ xs → I t b → Lo t (f a b) fun t r => ∃ b', r = .yield b' ∧ I t b') → Lo s (ForIn.forIn xs b f) I
  | [], s, b, hi, _ => by rw [List.forIn_nil]; exact Lo.pure hi
  | a :: xs, s, b, hi, h => by
    rw [List.forIn_cons]
    refine Lo.bind (h s a b (Grows.refl s) (by simp) hi) fun t r g ⟨b', e, hb⟩ => ?_
    subst e
    exact Lo.forIn f xs t b' hb fun u x c g' hx hc => h u x c (g.trans g') (List.mem_cons_of_mem _ hx) hc

theorem Lo.mapM {α β : Type} {R : TS → β → Prop} (hR : ∀ s t b, Grows s t → R s b → R t b) (f : α → TM β) :
    ∀ (xs : List α) (s : TS), (∀ t, Grows s t → ∀ a ∈ xs, Lo t (f a) R) → Lo s (xs.mapM f) fun t bs => ∀ b ∈ bs, R t b
  | [], s, _ => by rw [List.mapM_nil]; exact Lo.pure (by simp)
  | a :: xs, s, h => by
    rw [List.mapM_cons]
    refine Lo.bind (h s (Grows.refl s) a (by simp)) fun t b g hb => ?_
    refine Lo.bind (Lo.mapM hR f xs t fun u g' x hx => h u (g.trans g') x (List.mem_cons_of_mem _ hx)) fun u bs g' hbs => ?_
    exact Lo.pure (List.forall_mem_cons.mpr ⟨hR _ _ _ g' hb, hbs⟩)

variable {P : Nat → Prop}

theorem Lo.varOf (v : String) : Lo s (varOf v) fun t x => Kn P t x := fun env =>
  ⟨pres_varOf v env s, Or.inr ⟨v, lookup_mem _ _ _ (varOf_run v env s).1⟩⟩

theorem Lo.fresh {n : Nat} (hn : n ≤ s.next) (hP : ∀ x, n ≤ x → P x) : Lo s fresh fun t x => Kn P t x :=
  fun env => ⟨Preserves.fresh env s, Or.inl (hP _ hn)⟩

theorem Lo.newDef (cs : List (List QTerm × List Goal)) (n : Nat) : Lo s (newDef cs n) fun _ _ => True := Lo.of (Preserves.newDef cs n)

theorem Lo.nodeTerm : ∀ n, Lo s (nodeTerm n) fun t a => KT P t a
  | .var v _ => by unfold Sparql.nodeTerm; exact Lo.bind (Lo.varOf v) fun t x _ h => Lo.pure (KT.var h)
  | .iri i _ => by unfold Sparql.nodeTerm; exact Lo.bind (Lo.of (pres_iriId i)) fun t x _ _ => Lo.pure (by simp [KT, termVars])
  | .lit l _ => by unfold Sparql.nodeTerm; exact Lo.pure (by simp [KT, termVars])

theorem Lo.valArgs (vs : List String) : Lo s (valArgs vs) fun t as => KA P t as := by
  unfold Sparql.valArgs
  exact Lo.mapM (fun _ _ _ g h => h.up g) _ vs s fun t _ v _ => Lo.bind (Lo.varOf v) fun _ x _ h => Lo.pure (KT.var h)

theorem Lo.trPath {n : Nat} (hP : ∀ x, n ≤ x → P x) : ∀ (p : Path) (s : TS) (a b : QTerm), n ≤ s.next → KT P s a → KT P s b →
    Lo s (trPath p a b) fun t gs => KG P t gs
  | .iri i _, s, a, b, _, ha, hb => by
    unfold Sparql.trPath
    refine Lo.bind (Lo.of (pres_iriId i)) fun t x g _ => Lo.pure ?_
    split
    · refine KG.cons kfail ?_
      cases b with
      | var i => exact KG.one (kel (hb.up g))
      | _ => exact KG.nil
    · exact klink (ha.up g) (hb.up g)
  | .inv p, s, a, b, hn, ha, hb => by unfold Sparql.trPath; exact Lo.trPath hP p s b a hn hb ha
  | .seq p q, s, a, b, hn, ha, hb => by
    unfold Sparql.trPath
    refine Lo.bind (Lo.fresh hn hP) fun t z g hz => ?_
    refine Lo.bind (Lo.trPath hP p t a _ (Nat.le_trans hn g.next) (ha.up g) (KT.var hz)) fun u g1 g' h1 => ?_
    refine Lo.bind (Lo.trPath hP q u _ b (Nat.le_trans hn (g.trans g').next) (KT.var (hz.up g')) (hb.up (g.trans g'))) fun w g2 g'' h2 => ?_
    exact Lo.pure ((h1.up g'').app h2)
  | .alt p q, s, a, b, hn, ha, hb => by
    unfold Sparql.trPath
    refine Lo.bind (Lo.of Preserves.fresh) fun t1 x k1 _ => ?_
    refine Lo.bind (Lo.of Preserves.fresh) fun t2 y k2 _ => ?_
    refine Lo.bind (Lo.of (pres_trPath p _ _)) fun t3 g1 k3 _ => ?_
    refine Lo.bind (Lo.of (pres_trPath q _ _)) fun t4 g2 k4 _ => ?_
    refine Lo.bind (Lo.newDef _ _) fun t5 j k5 _ => Lo.pure ?_
    have g := (((k1.trans k2).trans k3).trans k4).trans k5
    exact KG.one (kcallDef (KA.cons (ha.up g) (KA.cons (hb.up g) KA.nil)))

theorem kflag {t : TS} {f : QTerm} (h : KT P t f) : KA P t (if f == tt then [] else [f]) := by
  split
  · exact KA.nil
  · exact KA.cons h KA.nil

theorem Lo.envArgs {fe : FEnv} (h : KE P s fe) : Lo s (envArgs fe) fun t as => KA P t as := by
  unfold Sparql.envArgs
  refine Lo.bind (Lo.forIn (I := fun t as => KA P t as) _ fe s [] KA.nil fun t p b g hp hb => ?_) fun t r _ hr => Lo.pure hr
  exact Lo.bind (Lo.varOf (P := P) _) fun u x g' hx => Lo.pure ⟨_, rfl, ((hb.up g').app (kflag ((h p hp).up (g.trans g')))).app (KA.cons (KT.var hx) KA.nil)⟩

theorem Lo.envArgsOf {fe : FEnv} (h : KE P s fe) (vs : List String) : Lo s (envArgsOf fe vs) fun t as => KA P t as := by
  unfold Sparql.envArgsOf
  refine Lo.bind (Lo.forIn (I := fun t as => KA P t as) _ vs s [] KA.nil fun t p b g hp hb => ?_) fun t r _ hr => Lo.pure hr
  refine Lo.bind (Lo.varOf (P := P) _) fun u x g' hx => ?_
  split
  · rename_i f l
    exact Lo.pure ⟨_, rfl, ((hb.up g').app (kflag ((h.look l).up (g.trans g')))).app (KA.cons (KT.var hx) KA.nil)⟩
  · exact Lo.pure ⟨_, rfl, (hb.up g').app (KA.cons (KT.var hx) KA.nil)⟩

/-- The variables a way gives to the unbound ones are allowed. -/
def KS (P : Nat → Prop) (s : TS) (sub : List (String × Nat)) : Prop := ∀ p ∈ sub, Kn P s p.2

theorem Lo.envArgsSub {fe : FEnv} (h : KE P s fe) {sub : List (String × Nat)} (hs : KS P s sub) : Lo s (envArgsSub sub fe) fun t as => KA P t as := by
  unfold Sparql.envArgsSub
  refine Lo.bind (Lo.forIn (I := fun t as => KA P t as) _ fe s [] KA.nil fun t p b g hp hb => ?_) fun t r _ hr => Lo.pure hr
  refine Lo.bind (Lo.varOf (P := P) _) fun u x g' hx => Lo.pure ⟨_, rfl, ((hb.up g').app (kflag ((h p hp).up (g.trans g')))).app (KA.cons (KT.var ?_) KA.nil)⟩
  cases l : List.lookup p.1 sub with
  | none => simpa [l] using hx
  | some y => simpa [l] using (hs _ (lookup_mem _ _ _ l)).up (g.trans g')

theorem Lo.withFresh {n : Nat} (hn : n ≤ s.next) (hP : ∀ x, n ≤ x → P x) {fe : FEnv} (h : KE P s fe) :
    Lo s (withFresh fe) fun t ps => ∀ p ∈ ps, Kn P t p.2.1 ∧ KT P t p.2.2 := by
  unfold Sparql.withFresh
  refine Lo.mapM (R := fun t (p : String × Nat × QTerm) => Kn P t p.2.1 ∧ KT P t p.2.2) (fun _ _ _ g h => ⟨h.1.up g, h.2.up g⟩) _ fe s fun t g p hp => ?_
  exact Lo.bind (Lo.fresh (Nat.le_trans hn g.next) hP) fun u x g' hx => Lo.pure ⟨hx, (h p hp).up (g.trans g')⟩

theorem kpresence {t : TS} : ∀ {ps : List (String × Nat × QTerm)}, (∀ p ∈ ps, Kn P t p.2.1 ∧ KT P t p.2.2) →
    ∀ y ∈ presence ps, KS P t y.1 ∧ KG P t y.2
  | [], _, y, hy => by simp only [presence, List.mem_singleton] at hy; subst hy; exact ⟨by simp [KS], KG.nil⟩
  | (v, x', f) :: ps, h, y, hy => by
    simp only [presence, List.mem_flatMap] at hy
    obtain ⟨z, hz, k⟩ := hy
    obtain ⟨h1, h2⟩ := kpresence (fun p hp => h p (List.mem_cons_of_mem _ hp)) z hz
    obtain ⟨k1, k2⟩ := h (v, x', f) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl
    · exact ⟨h1, KG.cons (kcall (KA.cons k2 (KA.cons KT.tt KA.nil))) h2⟩
    · exact ⟨List.forall_mem_cons.mpr ⟨k1, h1⟩, KG.cons (kcall (KA.cons k2 (KA.cons KT.ff KA.nil))) h2⟩

/-! ## Filters -/

theorem Lo.get {Q : TS → TS → Prop} (h : Q s s) : Lo s (get : TM TS) Q := fun _ => ⟨Grows.refl s, h⟩

theorem Lo.flagOf {fe : FEnv} (h : KE P s fe) (i : Nat) :
    Lo s (flagOf fe i) fun t o => ∀ f, o = some f → KT P t f ∧ Kn P t i := by
  unfold Sparql.flagOf Sparql.nameOf
  refine Lo.bind (Q := fun t o => t = s ∧ ∀ v, o = some v → ∃ v, (v, i) ∈ s.vars) (Lo.bind (Q := fun t u => t = s ∧ u = s) (Lo.get ⟨rfl, rfl⟩) fun t u _ e => Lo.pure ⟨e.1, fun v hv => ?_⟩) fun t o _ ho => ?_
  · obtain ⟨_, rfl⟩ := e
    obtain ⟨p, hp, _⟩ := Option.map_eq_some_iff.mp hv
    have e := List.find?_some hp
    simp only [beq_iff_eq] at e
    exact ⟨p.1, by rw [← e]; exact List.mem_of_find?_eq_some hp⟩
  · obtain ⟨rfl, ho⟩ := ho
    split
    · rename_i v
      exact Lo.pure fun f l => ⟨h.look l, Or.inr (ho v rfl)⟩
    · exact Lo.pure (by simp)

theorem Lo.opTerm {fe : FEnv} (h : KE P s fe) : ∀ o, Lo s (opTerm fe o) fun t a => KT P t a
  | .var i => by
    unfold Sparql.opTerm
    refine Lo.bind (Lo.flagOf h i) fun t o _ ho => Lo.pure ?_
    cases o with
    | none => exact KT.ff
    | some f => exact KT.var (ho f rfl).2
  | .term (.ref x) => by unfold Sparql.opTerm; exact Lo.pure (by simp [KT, termVars])
  | .term (.val v) => by unfold Sparql.opTerm; exact Lo.pure (by simp [KT, termVars])

theorem KJ.goal {j : Nat} (h : KJ P s j) : ∀ x ∈ goalV (s.atoms.getD j failG), Kn P s x := by
  obtain ⟨g, e, k⟩ := h
  simpa [Array.getD_eq_getD_getElem?, e] using k

theorem Lo.kgoal {fe : FEnv} (h : KE P s fe) : ∀ g : KGoal, (KForm.goal g).atomsAll (KJ P s) → Lo s (kgoal fe g) fun t gs => KG P t gs
  | .flag i b, _ => by
    unfold Sparql.kgoal
    refine Lo.bind (Lo.flagOf h i) fun t o _ ho => ?_
    split
    · refine Lo.pure ?_; split
      · exact KG.one kfail
      · exact KG.nil
    · rename_i f
      split
      · refine Lo.pure ?_; split
        · exact KG.nil
        · exact KG.one kfail
      · exact Lo.pure (KG.one (kcall (KA.cons (ho f rfl).1 (KA.cons (by simp [KT, termVars]) KA.nil))))
  | .cmp op a b, _ => by
    unfold Sparql.kgoal
    refine Lo.bind (Lo.opTerm h a) fun t x g hx => ?_
    refine Lo.bind (Lo.opTerm (h.up g) b) fun u y g' hy => Lo.pure ?_
    exact KG.one (kcall (KA.cons (hx.up g') (KA.cons hy KA.nil)))
  | .call j, k => by
    unfold Sparql.kgoal
    refine Lo.bind (Q := fun t u => t = s ∧ u = s) (Lo.get ⟨rfl, rfl⟩) fun t u _ e => Lo.pure ?_
    obtain ⟨rfl, rfl⟩ := e; exact KG.one (KJ.goal k)
  | .ncall j, k => by
    unfold Sparql.kgoal
    refine Lo.bind (Q := fun t u => t = s ∧ u = s) (Lo.get ⟨rfl, rfl⟩) fun t u _ e => Lo.pure ?_
    obtain ⟨rfl, rfl⟩ := e; exact KG.one (knot (KG.one (KJ.goal k)))

theorem katoms_up {t : TS} (g : Grows s t) : ∀ {f : KForm}, f.atomsAll (KJ P s) → f.atomsAll (KJ P t)
  | .goal (.call _), h | .goal (.ncall _), h => KJ.up g h
  | .goal (.flag _ _), _ | .goal (.cmp _ _ _), _ | .top, _ | .bot, _ => trivial
  | .conj a b, h | .disj a b, h => ⟨katoms_up g (f := a) h.1, katoms_up g (f := b) h.2⟩

theorem Lo.kform {fe : FEnv} {bd : Option (Nat × List QTerm)} : ∀ (f : KForm) (s : TS), KE P s fe → (∀ b l, bd = some (b, l) → KA P s l) →
    f.atomsAll (KJ P s) → Lo s (kform fe bd f) fun t gs => KG P t gs
  | .goal g, s, h, _, k => by unfold Sparql.kform; exact Lo.kgoal h g k
  | .conj a b, s, h, hb, k => by
    unfold Sparql.kform
    refine Lo.bind (Lo.kform a s h hb k.1) fun t x g hx => ?_
    refine Lo.bind (Lo.kform b t (h.up g) (fun c l e => (hb c l e).up g) (katoms_up g k.2)) fun u y g' hy => Lo.pure ((hx.up g').app hy)
  | .disj a b, s, h, hb, k => by
    unfold Sparql.kform
    split
    · refine Lo.bind (Lo.of (pres_kform _ _ _)) fun t1 _ g1 _ => ?_
      refine Lo.bind (Lo.of (pres_kform _ _ _)) fun t2 _ g2 _ => ?_
      refine Lo.bind (Lo.newDef _ _) fun t3 _ g3 _ => Lo.pure ?_
      exact KG.one (kcallDef ((hb _ _ rfl).up ((g1.trans g2).trans g3)))
    · exact Lo.pure (KG.one kfail)
  | .top, s, _, _, _ => by unfold Sparql.kform; exact Lo.pure KG.nil
  | .bot, s, _, _, _ => by unfold Sparql.kform; exact Lo.pure (KG.one kfail)

theorem Lo.finishFilter {pre base : List Goal} {fe : FEnv} (hb : KG P s base) (h : KE P s fe) :
    ∀ φ : Option Frontend.Expr, (∀ e, φ = some e → e.atomsAll (KJ P s)) → Lo s (finishFilter pre base fe φ) fun t gs => KG P t gs
  | none, _ => by unfold Sparql.finishFilter; exact Lo.pure hb
  | some e, k => by
    unfold Sparql.finishFilter
    have kT := (atomsAll_TF _ e (k e rfl)).1
    dsimp only
    split
    · refine Lo.bind (Lo.envArgs h) fun t1 l g1 hl => ?_
      refine Lo.bind (Lo.newDef _ _) fun t2 b g2 _ => ?_
      have g := g1.trans g2
      refine Lo.bind (Lo.kform _ t2 (h.up g) (fun b' l' e => by cases e; exact hl.up g2) (katoms_up g kT)) fun t3 gs g3 hg => Lo.pure ?_
      exact KG.cons (kcallDef (hl.up (g2.trans g3))) hg
    · refine Lo.bind (Lo.kform _ s h (by simp) kT) fun t gs g hg => Lo.pure ((hb.up g).app hg)
/-! ## Optional parts and unions -/

theorem Lo.optionalCore {n : Nat} (hn : n ≤ s.next) (hP : ∀ x, n ≤ x → P x) {fe feQ : FEnv} {acc qg : List Goal} {sArgs : List QTerm}
    (ha : KG P s acc) (h : KE P s fe) (hs : KA P s sArgs) (hq : KE P s feQ) (left : Nat) (newVs : List String) :
    Lo s (optionalCore fe acc sArgs left newVs qg feQ) fun t r => KR P t r := by
  unfold Sparql.optionalCore
  refine Lo.bind (Lo.fresh hn hP) fun t1 bi g1 hb => ?_
  dsimp only
  refine Lo.bind (Q := fun t (r : List QTerm × List QTerm × FEnv) => KE P t r.2.2 ∧ KA P t r.1) (Lo.forIn _ newVs t1 ([], [], fe) ⟨h.up g1, KA.nil⟩ fun t v b g _ hi => ?_) fun t2 r g2 hr => ?_
  · refine Lo.bind (Lo.varOf (P := P) _) fun u x g' hx => ?_
    split
    · rename_i f l
      split
      · exact Lo.pure ⟨_, rfl, (hi.1.up g').app (KE.one (KT.var (hb.up (g.trans g')))), (hi.2.up g').app (KA.cons (KT.var hx) KA.nil)⟩
      · have hf := (hq.look l).up ((g1.trans g).trans g')
        exact Lo.pure ⟨_, rfl, (hi.1.up g').app (KE.one hf), (hi.2.up g').app (KA.cons hf (KA.cons (KT.var hx) KA.nil))⟩
    · exact Lo.pure ⟨_, rfl, hi.1.up g', hi.2.up g'⟩
  · refine Lo.bind (Lo.newDef _ _) fun t3 ex g3 _ => ?_
    refine Lo.bind (Lo.newDef _ _) fun t4 op g4 _ => Lo.pure ?_
    have g' := g3.trans g4
    have g := (g1.trans g2).trans g'
    exact ⟨(ha.up g).app (KG.one (kcallDef (((hs.up g).app (KA.cons (KT.var (hb.up (g2.trans g'))) KA.nil)).app (hr.2.up g')))), hr.1.up g'⟩

theorem Lo.unionArgs {n : Nat} (hn : n ≤ s.next) (hP : ∀ x, n ≤ x → P x) {fe : FEnv} (h : KE P s fe) {sArgs : List QTerm} (hs : KA P s sArgs)
    (flagged newVs : List String) : Lo s (unionArgs fe flagged newVs sArgs) fun t r => KA P t r.1 ∧ KE P t r.2 := by
  unfold Sparql.unionArgs
  dsimp only
  refine Lo.bind (Q := fun t (r : FEnv × List QTerm) => KE P t r.1 ∧ KA P t r.2) (Lo.forIn _ newVs s _ ⟨h, hs⟩ fun t v b g _ hi => ?_) fun t r _ hr => Lo.pure ⟨hr.2, hr.1⟩
  refine Lo.bind (Lo.varOf (P := P) _) fun u x g1 hx => ?_
  have gu := g.trans g1
  split
  · have go : ∀ (w : TS) (y : QTerm), Grows u w → KT P w y →
        Lo w (if (!fe.has v) = true then Pure.pure (ForInStep.yield (b.fst ++ [(v, y)], b.snd ++ [y, Query.Term.var x]))
          else Pure.pure (ForInStep.yield (b.fst, b.snd ++ [y, Query.Term.var x])) : TM (ForInStep (FEnv × List QTerm)))
          fun t r => ∃ b', r = ForInStep.yield b' ∧ KE P t b'.1 ∧ KA P t b'.2 := fun w y g2 hy => by
      have k := (hi.2.up (g1.trans g2)).app (KA.cons hy (KA.cons (KT.var (hx.up g2)) KA.nil))
      split
      · exact Lo.pure ⟨_, rfl, (hi.1.up (g1.trans g2)).app (KE.one hy), k⟩
      · exact Lo.pure ⟨_, rfl, hi.1.up (g1.trans g2), k⟩
    split
    · rename_i f l
      exact go u f (Grows.refl u) ((h.look l).up gu)
    · exact Lo.bind (Lo.fresh (Nat.le_trans hn gu.next) hP) fun w y g hy => go w _ g (KT.var hy)
  · have k := (hi.2.up g1).app (KA.cons (KT.var hx) KA.nil)
    split
    · exact Lo.pure ⟨_, rfl, (hi.1.up g1).app (KE.one KT.tt), k⟩
    · exact Lo.pure ⟨_, rfl, hi.1.up g1, k⟩

theorem Lo.unionCore {n : Nat} (hn : n ≤ s.next) (hP : ∀ x, n ≤ x → P x) {fe : FEnv} {acc : List Goal} (ha : KG P s acc) (h : KE P s fe)
    (wrap : List Goal → List Goal) (rs : List (List Goal × FEnv)) : Lo s (unionCore wrap fe acc rs) fun t r => KR P t r := by
  unfold Sparql.unionCore
  dsimp only
  split
  · refine Lo.bind (Lo.envArgs h) fun t1 sArgs g1 h1 => ?_
    refine Lo.bind (Lo.unionArgs (Nat.le_trans hn g1.next) hP (h.up g1) h1 _ _) fun t2 r g2 hr => ?_
    refine Lo.bind (Lo.of (Preserves.forIn _ (fun _ _ => ?_) _ _)) fun t3 cls g3 _ => ?_
    · exact Preserves.bind (pres_unionHead _ _ _ _) fun _ => Preserves.bind (pres_unionClauses _ _ _ _ _ _) fun _ => Preserves.pure _
    refine Lo.bind (Lo.newDef _ _) fun t4 j g4 _ => Lo.pure ⟨?_, hr.2.up (g3.trans g4)⟩
    exact KG.app KG.nil (KG.one (kcallDef (hr.1.up (g3.trans g4))))
  · refine Lo.bind (Lo.pure (Q := fun u a => u = s ∧ a = []) ⟨rfl, rfl⟩) fun u a _ e => ?_
    obtain ⟨rfl, rfl⟩ := e
    refine Lo.bind (Lo.unionArgs hn hP h KA.nil _ _) fun t2 r g2 hr => ?_
    refine Lo.bind (Lo.of (Preserves.forIn _ (fun _ _ => ?_) _ _)) fun t3 cls g3 _ => ?_
    · exact Preserves.bind (pres_unionHead _ _ _ _) fun _ => Preserves.bind (pres_unionClauses _ _ _ _ _ _) fun _ => Preserves.pure _
    refine Lo.bind (Lo.newDef _ _) fun t4 j g4 _ => Lo.pure ⟨?_, hr.2.up (g3.trans g4)⟩
    exact KG.app (ha.up ((g2.trans g3).trans g4)) (KG.one (kcallDef (hr.1.up (g3.trans g4))))

theorem Lo.joinLeft {n : Nat} (hn : n ≤ s.next) (hP : ∀ x, n ≤ x → P x) {fe : FEnv} {left : Goal} (hl : ∀ x ∈ goalV left, Kn P s x) (h : KE P s fe)
    {r : List Goal × FEnv} (hr : KR P s r) : Lo s (joinLeft fe left r) fun t r => KR P t r := by
  unfold Sparql.joinLeft
  split
  · exact Lo.pure ⟨KG.cons hl hr.1, h.app (hr.2.sub fun p hp => (List.mem_filter.mp hp).1)⟩
  · exact Lo.unionCore hn hP (KG.one hl) h _ _

theorem KG.start {c : Goal} {gs : List Goal} (hc : ∀ x ∈ goalV c, Kn P s x) (h : KG P s gs) : KG P s (startWith c gs) := by
  unfold startWith; split
  · exact h
  · exact KG.cons hc h

theorem KE.pick {fe : FEnv} (h : KE P s fe) (vs : List String) : KE P s (fe.pick vs) := by
  intro p hp
  obtain ⟨v, _, k⟩ := List.mem_filterMap.mp hp
  obtain ⟨f, l, rfl⟩ := Option.map_eq_some_iff.mp k
  exact h.look l

/-! ## The translator -/

theorem katomsE_up {t : TS} (g : Grows s t) : ∀ {f : Frontend.Expr}, f.atomsAll (KJ P s) → f.atomsAll (KJ P t)
  | .atom _, h => KJ.up g h
  | .lit _, _ | .cmp _ _ _, _ | .bound _, _ => trivial
  | .not a, h => katomsE_up g (f := a) h
  | .and a b, h | .or a b, h => ⟨katomsE_up g (f := a) h.1, katomsE_up g (f := b) h.2⟩

/-- **What the translator returns** uses only what it was given, source variables and new ones. -/
theorem translator_low {m : Nat} (hP : ∀ x, m ≤ x → P x) (n : Nat) :
    (∀ (s : TS) fe base e, m ≤ s.next → KE P s fe → Lo s (trExpr n fe base e) fun t φ => φ.atomsAll (KJ P t)) ∧
    (∀ (s : TS) fe acc e, m ≤ s.next → KE P s fe → KG P s acc → Lo s (trElt n fe acc e) fun t r => KR P t r) ∧
    (∀ (s : TS) fe acc es, m ≤ s.next → KE P s fe → KG P s acc → Lo s (trElts n fe acc es) fun t r => KR P t r) := by
  induction n with
  | zero =>
    refine ⟨fun s fe base e _ _ => ?_, fun s fe acc e _ h ha => ?_, fun s fe acc es _ h ha => ?_⟩
    · rw [trExpr]; exact Lo.pure trivial
    · rw [trElt]; exact Lo.pure ⟨ha.app (KG.one kfail), h⟩
    · rw [trElts]; exact Lo.pure ⟨ha.app (KG.one kfail), h⟩
  | succ n ih =>
    obtain ⟨hx, he, hs⟩ := ih
    refine ⟨fun s fe base e hm h => ?_, fun s fe acc e hm h ha => ?_, fun s fe acc es hm h ha => ?_⟩
    · cases e with
      | or a b | and a b =>
        simp only [trExpr]
        refine Lo.bind (hx s fe base a hm h) fun t x g k => ?_
        exact Lo.bind (hx t fe base b (Nat.le_trans hm g.next) (h.up g)) fun u y g' k' => Lo.pure ⟨katomsE_up g' k, k'⟩
      | not a => simp only [trExpr]; exact Lo.bind (hx s fe base a hm h) fun t x g k => Lo.pure k
      | cmp op a b _ =>
        simp only [trExpr]
        exact Lo.bind (Lo.of (pres_opOf _)) fun _ _ _ _ => Lo.bind (Lo.of (pres_opOf _)) fun _ _ _ _ => Lo.pure trivial
      | bound v _ => simp only [trExpr]; exact Lo.bind (Lo.of (pres_varOf _)) fun _ _ _ _ => Lo.pure trivial
      | «exists» neg g0 _ =>
        simp only [trExpr]
        have key : ∀ (t : TS) (c : Goal), (∀ x ∈ goalV c, Kn P t x) → Lo t (do
            let a ← modifyGet fun st => (st.atoms.size, { st with atoms := st.atoms.push c })
            return if neg then .not (.atom a) else .atom a : TM Frontend.Expr) fun t φ => φ.atomsAll (KJ P t) := fun t c hc => ?_
        · split
          · refine Lo.bind (Lo.envArgsOf h _) fun t1 as g1 k1 => ?_
            refine Lo.bind (Lo.newDef _ _) fun t2 l g2 _ => ?_
            refine Lo.bind (Lo.of ((pres_translator n).2.2 _ _ _)) fun t3 r g3 _ => ?_
            exact Lo.bind (Lo.newDef _ _) fun t4 j g4 _ => key _ _ (kcallDef (k1.up ((g2.trans g3).trans g4)))
          · refine Lo.bind (Lo.of ((pres_translator n).2.2 _ _ _)) fun t1 r g1 _ => ?_
            refine Lo.bind (Lo.valArgs (P := P) _) fun t2 as g2 k => ?_
            exact Lo.bind (Lo.newDef _ _) fun t4 j g4 _ => key _ _ (kcallDef (k.up g4))
        · refine Lo.bind (Q := fun u a => KJ P u a) (fun env => ⟨?_, c, ?_, fun x hx => ?_⟩) fun u a _ k => Lo.pure ?_
          · exact ⟨List.prefix_refl _, Nat.le_refl _, by show _ <+: (t.atoms.push c).toList; rw [Array.toList_push]; exact List.prefix_append _ _, List.prefix_refl _, id⟩
          · show (t.atoms.push c)[t.atoms.size]? = some c; simp
          · exact hc x hx
          · split <;> exact k
    · cases e with
      | filter x => simp only [trElt]; exact Lo.pure ⟨ha, h⟩
      | triple a p o =>
        simp only [trElt]
        refine Lo.bind (Lo.nodeTerm (P := P) a) fun t1 at_ g1 k1 => ?_
        refine Lo.bind (Lo.nodeTerm (P := P) o) fun t2 ot g2 k2 => ?_
        have k1 := k1.up g2
        have g12 := g1.trans g2
        have fin : ∀ t3 gs, Grows t2 t3 → KG P t3 gs → KR P t3
            (acc ++ guards fe (nodeVars a ++ verbVars p ++ nodeVars o) ++ gs, addCertain fe (nodeVars a ++ verbVars p ++ nodeVars o)) :=
          fun t3 gs g3 k3 => by
            have g := g12.trans g3
            exact ⟨((ha.up g).app (kguards (h.up g) _)).app k3, kaddCertain (fe := fe) _ (h.up g)⟩
        cases p with
        | a _ =>
          dsimp only
          split
          · exact Lo.bind (Lo.of (pres_iriId _)) fun u c g _ => Lo.pure (fin _ _ g (KG.cons (kel (k1.up g)) (KG.one (kcall
              (KA.cons (by simp [KT, termVars]) (KA.cons (k1.up g) (KA.cons (by simp [KT, termVars]) KA.nil)))))))
          · exact Lo.pure (fin _ _ (Grows.refl _) (kfailWith (KA.cons k1 (KA.cons k2 KA.nil))))
        | var v _ =>
          dsimp only
          refine Lo.bind (Lo.varOf (P := P) v) fun u x g hx => Lo.pure (fin _ _ g ?_)
          split
          · exact kfailWith (KA.cons (KT.var hx) (KA.cons (k2.up g) KA.nil))
          · exact KG.one (kvarPred (KT.var hx) (k1.up g) (k2.up g))
        | path pa => exact Lo.bind (Lo.trPath hP pa t2 _ _ (Nat.le_trans hm g12.next) k1 k2) fun t3 gs g3 k3 => Lo.pure (fin _ _ g3 k3)
      | union brs =>
        simp only [trElt]
        refine Lo.bind (Lo.of (Preserves.forIn _ (fun _ _ => Preserves.bind ((pres_translator n).2.2 _ _ _) fun _ => Preserves.pure _) _ _)) fun t rs g _ => ?_
        exact Lo.unionCore (Nat.le_trans hm g.next) hP (ha.up g) (h.up g) _ _
      | optional gp _ =>
        simp only [trElt]
        refine Lo.bind (Lo.envArgsOf h _) fun t1 as g1 k1 => ?_
        refine Lo.bind (Lo.newDef _ _) fun t2 l g2 _ => ?_
        refine Lo.bind (hs t2 _ _ _ (Nat.le_trans hm (g1.trans g2).next) KE.nil KG.nil) fun t3 r g3 k3 => ?_
        have g13 := (g1.trans g2).trans g3
        have ka3 := k1.up (g2.trans g3)
        refine Lo.bind (Lo.joinLeft (Nat.le_trans hm g13.next) hP (kcallDef ka3) ((h.up g13).pick _) k3) fun t4 q g4 k4 => ?_
        refine Lo.bind (hs t4 _ _ _ (Nat.le_trans hm (g13.trans g4).next) k4.2 k4.1) fun t5 q' g5 k5 => ?_
        have g := (g13.trans g4).trans g5
        exact Lo.optionalCore (Nat.le_trans hm g.next) hP (ha.up g) (h.up g) (ka3.up (g4.trans g5)) k5.2 _ _
      | minus gp _ =>
        simp only [trElt]
        split
        · exact Lo.pure ⟨ha, h⟩
        refine Lo.bind (Lo.valArgs (P := P) _) fun t1 as g1 k1 => ?_
        refine Lo.bind (hs t1 _ _ _ (Nat.le_trans hm g1.next) KE.nil KG.nil) fun t2 q g2 k2 => ?_
        have g12 := g1.trans g2
        refine Lo.bind (Lo.of (pres_withFresh _)) fun t3 ps g3 _ => ?_
        refine Lo.bind (Lo.mapM (R := fun t gs => KG P t gs) (fun _ _ _ g h => h.up g) _ _ t3 fun t4 g4 y _ => ?_) fun t5 ns g5 k5 => Lo.pure ?_
        · refine Lo.bind (Lo.valArgs (P := P) _) fun t6 bs g6 k6 => ?_
          split
          · exact Lo.pure KG.nil
          · exact Lo.bind (Lo.newDef _ _) fun t7 j g7 _ => Lo.pure (KG.one (knot (KG.one (kcallDef (k6.up g7)))))
        · have g := (g12.trans g3).trans g5
          refine ⟨(ha.up g).app fun x hx => ?_, h.up g⟩
          obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
          exact k5 l hl x hx
      | graph nd gp _ =>
        simp only [trElt]
        have key : ∀ (t1 : TS) (hd : List Goal) (slot : Slot) (extra : List String), Grows s t1 → KG P t1 hd → (∀ x ∈ slotVars slot, Kn P t1 x) →
            Lo t1 (do
              let (inner, feI) ← trElts n [] [] gp
              let feO := addCertain fe extra
              let outFe := addCertain (fe ++ feI.filter fun p => !feO.has p.1) extra
              let shared := feI.filter fun p => feO.has p.1
              let certain := (shared.filter (·.2 == tt)).map (·.1)
              let hd' := hd ++ guards fe certain
              let maybe := shared.filter fun p => !((List.lookup p.1 feI).all (· == tt))
              if maybe.isEmpty then return (hd' ++ [.within slot (orderGoals inner)], outFe)
              else Sparql.unionCore (fun gs => [.within slot (orderGoals gs)]) feO hd' [(inner, feI)] : TM (List Goal × FEnv)) fun t r => KR P t r := by
          intro t1 hd0 slot extra g1 k1 k2'
          refine Lo.bind (hs t1 _ _ _ (Nat.le_trans hm g1.next) KE.nil KG.nil) fun t2 q g2 k2 => ?_
          have g := g1.trans g2
          have hd := fun cs => (k1.up g2).app (kguards (h.up g) cs)
          dsimp only
          split
          · refine Lo.pure ⟨(hd _).app (KG.one fun x hx => ?_), kaddCertain (fe := fe) _ ((h.up g).app (k2.2.sub fun p hp => (List.mem_filter.mp hp).1))⟩
            simp only [goalV, List.mem_append] at hx
            exact hx.elim (fun hx => (k2' x hx).up g2) fun hx => k2.1.order.vars hx
          · exact Lo.unionCore (Nat.le_trans hm g.next) hP (hd _) (kaddCertain (fe := fe) extra (h.up g)) _ _
        refine Lo.bind (Q := fun t (r : List Goal × Slot × List String) => Grows s t ∧ KG P t r.1 ∧ ∀ x ∈ slotVars r.2.1, Kn P t x) ?_
          fun t r _ k => key t r.1 r.2.1 r.2.2 k.1 k.2.1 k.2.2
        cases nd with
        | iri i _ =>
          exact Lo.bind (Lo.of (pres_iriId _)) fun u c g _ => Lo.pure ⟨g, (ha.up g).app (KG.one (kel (by simp [KT, termVars]))), by simp [slotVars]⟩
        | var v _ =>
          refine Lo.bind (Lo.varOf (P := P) v) fun u x g hx => Lo.pure ⟨g, ((ha.up g).app (kguards (h.up g) _)).app ?_, by simpa [slotVars] using hx⟩
          exact KG.cons (kel (KT.var hx)) (KG.one (kcall
              (KA.cons (by simp [KT, termVars]) (KA.cons (KT.var hx) (KA.cons (by simp [KT, termVars]) KA.nil)))))
        | lit _ _ => exact Lo.pure ⟨Grows.refl s, ha.app (KG.one kfail), by simp [slotVars]⟩
    · simp only [trElts]
      refine Lo.bind (Q := fun t (r : List Goal × FEnv) => KR P t r) (Lo.forIn _ es s _ ⟨ha, h⟩ fun t e b g _ hi => ?_) fun t1 r g1 k1 => ?_
      · have hmt := Nat.le_trans hm g.next
        cases e with
        | filter x => exact Lo.pure ⟨_, rfl, hi⟩
        | _ =>
          dsimp only
          split
          · exact Lo.bind (he t _ _ _ hmt hi.2 hi.1) fun u q _ k => Lo.pure ⟨_, rfl, k⟩
          · refine Lo.bind (Lo.of (pres_envArgs _)) fun u1 as j1 _ => ?_
            refine Lo.bind (Lo.newDef _ _) fun u2 aj j2 _ => ?_
            refine Lo.bind (Lo.of (pres_withFresh _)) fun u3 ps j3 _ => ?_
            refine Lo.bind (Lo.of (Preserves.mapM _ (fun _ => Preserves.bind (pres_envArgsSub _ _) fun _ => (pres_translator n).2.1 _ _ _) _)) fun u4 rs j4 _ => ?_
            have j := ((j1.trans j2).trans j3).trans j4
            exact Lo.bind (Lo.unionCore (Nat.le_trans hmt j.next) hP KG.nil KE.nil _ _) fun u5 q _ k => Lo.pure ⟨_, rfl, k⟩
      · refine Lo.bind (Q := fun t (φ : Option Frontend.Expr) => ∀ e, φ = some e → e.atomsAll (KJ P t)) (Lo.forIn _ es t1 _ (by simp) fun t e φ g _ hi => ?_) fun t2 φ g2 k2 => ?_
        · cases e with
          | filter x =>
            refine Lo.bind (hx t _ _ x (Nat.le_trans hm (g1.trans g).next) (k1.2.up g)) fun u y g' ky => Lo.pure ⟨_, rfl, fun z hz => ?_⟩
            cases φ with
            | none => cases hz; exact ky
            | some p => cases hz; exact ⟨katomsE_up g' (hi p rfl), ky⟩
          | _ => exact Lo.pure ⟨_, rfl, hi⟩
        · exact Lo.bind (Lo.finishFilter (k1.1.up g2) (k1.2.up g2) φ k2) fun t3 gs g3 k3 => Lo.pure ⟨k3.order, (k1.2.up g2).up g3⟩
end
end Metastrudel.Frontend.Sparql
