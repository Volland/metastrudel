import Metastrudel.Frontend.Sparql.GuardExpr

/-!
# The translator is guarded

`add-query-frontends-proofs` 1.4. An element that binds a variable that may be unbound is
translated once per way to bind it, and the ways are united; every other element sees bound
variables only. With that, groups, elements and filters are guarded by induction on the fuel.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend
open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-! ## Elements -/

/-- What `AbsOk` says of an element: `M` are the variables that may be unbound before it. -/
def EltOk (mu M : List String) : Elt → Prop
  | .union gs => ∀ g ∈ gs, AbsOk mu (patG g)
  | .optional g _ => AbsOk M (patG g)
  | .minus g _ => (∀ v ∈ (patG g).allVars, v ∉ M) ∧ AbsOk M (patG g)
  | .graph _ g _ => AbsOk mu (patG g)
  | .triple _ _ _ | .filter _ => True

theorem eltOk_of {mu : List String} {l : List Elt} : ∀ {e : Elt}, AbsOk mu (patElt (patSeq .empty l) e) → EltOk mu (maybeSeq mu l) e
  | .union gs, h => patU_ok mu gs h.2
  | .optional _ _, h => h.2
  | .minus _ _, h => h.2
  | .graph _ _ _, h => h.2
  | .triple _ _ _, _ | .filter _, _ => trivial

def ESpec (env : Env) (n : Nat) : Prop := ∀ (w : W) (fe : FEnv) (own : List String) (pre acc : List Goal) (e : Elt) (mu M : List String),
  w.Ok → needElt e ≤ n → GI w pre acc fe → Clear fe (scopeE e) → FlagsIn fe M → EltOk mu M e →
    Run env w (trElt n fe own pre acc e) fun w1 r => EP w w1 pre fe (certE e) (scopeE e) r

theorem EP.refl {w : W} {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) (x : Sparql.Expr) :
    EP w w pre fe (certE (.filter x)) (scopeE (.filter x)) (acc, fe) :=
  ⟨g, Ext.refl _, by simp [certE, patElt, Pat.certain], fun _ h => Or.inl h, fun _ _ h h' => by rw [h] at h'; cases h'⟩

theorem elt_guard {n : Nat} (ih : TSpec env n) : ESpec env (n + 1) := by
  intro w fe own pre acc e mu M hw hn gi hc hM ho
  cases e with
  | filter x => simp only [trElt]; exact Run.pure hw _ (EP.refl gi x)
  | triple s p o =>
    have es : scopeE (.triple s p o) = nodeVars s ++ verbVars p ++ nodeVars o := by simp [scopeE, patElt, inScope]
    have ec : certE (.triple s p o) = nodeVars s ++ verbVars p ++ nodeVars o := by simp [certE, patElt, Pat.certain]
    rw [es] at hc
    rw [es, ec]
    exact trElt_triple_guard n own s p o hw gi hc
  | union brs => simp only [needElt] at hn; exact elt_union ih hw own (by omega) ho gi hc
  | optional g sp => simp only [needElt] at hn; exact elt_optional ih hw own (by omega) ho gi hc hM
  | minus g sp => simp only [needElt] at hn; exact elt_minus ih hw own (by omega) ho gi hM
  | graph nd g sp => simp only [needElt] at hn; exact elt_graph ih hw own (by omega) ho gi hc

/-! ## One way to bind the maybe-unbound variables -/

def wayEnv (mb : FEnv) (gone : List String) (fe : FEnv) : FEnv :=
  (fe.filter fun p => !gone.contains p.1).map fun p => if mb.has p.1 = true then (p.1, tt) else p

theorem lookup_mapTt (mb : FEnv) (v : String) : ∀ l : FEnv,
    List.lookup v (l.map fun p => if mb.has p.1 = true then (p.1, tt) else p) =
      if mb.has v = true then (List.lookup v l).map (fun _ => tt) else List.lookup v l
  | [] => by simp [List.lookup]
  | (u, f) :: l => by
    have ih := lookup_mapTt mb v l
    rw [List.map_cons]
    by_cases e : v = u
    · subst e; by_cases h : mb.has v = true <;> simp [List.lookup, h]
    · have : List.lookup v (((if mb.has u = true then (u, tt) else (u, f)) : String × QTerm) ::
          l.map fun p => if mb.has p.1 = true then (p.1, tt) else p) =
          List.lookup v (l.map fun p => if mb.has p.1 = true then (p.1, tt) else p) := by
        split <;> simp only [List.lookup, beq_false_of_ne e]
      dsimp only
      rw [this, ih]
      simp only [List.lookup, beq_false_of_ne e]

theorem lookup_way (mb : FEnv) (gone : List String) (fe : FEnv) (v : String) : List.lookup v (wayEnv mb gone fe) =
    if gone.contains v = true then none else if mb.has v = true then (List.lookup v fe).map (fun _ => tt) else List.lookup v fe := by
  unfold wayEnv
  rw [lookup_mapTt, lookup_filterKey (fun u => !gone.contains u)]
  cases gone.contains v <;> cases mb.has v <;> simp

theorem mem_maybe {w : W} {fe : FEnv} (hf : FeOk w fe) {e : Elt} {v : String} {f : QTerm} :
    (v, f) ∈ maybeBefore fe e ↔ (∃ b, f = .var b) ∧ List.lookup v fe = some f ∧ v ∈ scopeE e := by
  unfold maybeBefore
  simp only [List.mem_filter, ownVars_one, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have l := hf.self _ h1
    obtain ⟨_, b, _, e, _⟩ := hf.not_tt l h2
    exact ⟨⟨b, e⟩, l, h3⟩
  · rintro ⟨⟨b, rfl⟩, l, h3⟩
    exact ⟨lookup_mem _ _ _ l, var_ne_tt b, h3⟩

theorem has_maybe {w : W} {fe : FEnv} (hf : FeOk w fe) {e : Elt} {v : String} :
    (maybeBefore fe e).has v = true ↔ ∃ b, List.lookup v fe = some (.var b) ∧ v ∈ scopeE e := by
  constructor
  · intro h
    obtain ⟨f, l⟩ := has_iff.mp h
    obtain ⟨⟨b, rfl⟩, h1, h2⟩ := (mem_maybe hf).mp (lookup_mem _ _ _ l)
    exact ⟨b, h1, h2⟩
  · rintro ⟨b, l, h⟩
    exact has_of_mem (List.mem_map.mpr ⟨_, (mem_maybe hf).mpr ⟨⟨b, rfl⟩, l, h⟩, rfl⟩)

/-- What a way to translate an element gives. -/
structure WR (w : W) (fe : FEnv) (e : Elt) (r : List Goal × FEnv) : Prop where
  gr : GR w [] r.1 r.2
  keep : ∀ v f, (maybeBefore fe e).has v = false → List.lookup v fe = some f → List.lookup v r.2 = some f
  cert : ∀ v ∈ certE e, List.lookup v r.2 = some tt
  new : ∀ v, r.2.has v = true → fe.has v = true ∨ v ∈ scopeE e

theorem way_guard {n : Nat} (he : ESpec env n) {w : W} (hw : w.Ok) {fe : FEnv} (hf : FeOk w fe) (own : List String) {e : Elt} {mu M : List String}
    (hn : needElt e ≤ n) (hM : FlagsIn fe M) (ho : EltOk mu M e) {aj : Nat} (d : Def w aj ((pairs w.s fe).map (·.1)))
    {ps : List (String × Nat × QTerm)} (hp : FreshOf w (maybeBefore fe e) ps) {y : Way} (hy : WayOk ps y) :
    Run env w (do let a ← envArgsSub y.1 fe
                  trElt n (wayEnv (maybeBefore fe e) (y.1.map (·.1)) fe) own [] (callDef aj a :: y.2) e)
      fun w1 r => WR w1 fe e r := by
  obtain ⟨sub, gs⟩ := y
  dsimp only
  refine Run.bind (Run.envArgsSub hw sub hf) fun w1 a h1 le1 ea => ?_
  subst ea
  have hf1 := hf.le hw h1 le1
  have hp1 := hp.le hw h1 le1
  have d1 := d.le le1
  have es : subPairs w.s sub fe = subPairs w1.s sub fe := by
    unfold subPairs
    have : ∀ l : FEnv, (∀ p ∈ l, p ∈ fe) → l.flatMap (subOf w.s sub) = l.flatMap (subOf w1.s sub) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p l ihl =>
        intro h
        obtain ⟨x, n, _⟩ := hf.ent p (h p (by simp))
        rw [List.flatMap_cons, List.flatMap_cons, ihl fun q hq => h q (List.mem_cons_of_mem _ hq)]
        have : subOf w.s sub p = subOf w1.s sub p := by unfold subOf; rw [n.val, (n.le le1).val]
        rw [this]
    exact this fe fun _ h => h
  rw [← pairs_le le1 hf] at d1
  rw [es]
  have gone : ∀ v, (sub.map (·.1)).contains v = true → (maybeBefore fe e).has v = true ∧ ∃ x, List.lookup v sub = some x ∧ Fr w1 x .opt := by
    intro v hv
    cases l : List.lookup v sub with
    | none =>
      have := not_mem_of_lookup_none _ _ l
      simp only [List.contains_iff_mem] at hv; exact absurd hv this
    | some x =>
      obtain ⟨f, hm⟩ := hy.sub v x l
      exact ⟨has_of_mem (List.mem_map.mpr ⟨_, hp1.mem hm, rfl⟩), x, rfl, hp1.fr _ hm⟩
  have nogone : ∀ v, (maybeBefore fe e).has v = false → List.lookup v sub = none ∧ (sub.map (·.1)).contains v = false := by
    intro v hv
    have : (sub.map (·.1)).contains v = false := by
      cases h : (sub.map (·.1)).contains v with
      | false => rfl
      | true => rw [(gone v h).1] at hv; cases hv
    exact ⟨lookup_none_of_gone this, this⟩
  generalize hT : wayEnv (maybeBefore fe e) (sub.map (·.1)) fe = T
  have lT : ∀ v, List.lookup v T = if (sub.map (·.1)).contains v = true then none
      else if (maybeBefore fe e).has v = true then (List.lookup v fe).map (fun _ => tt) else List.lookup v fe := fun v => by
    rw [← hT, lookup_way]
  have keepT : ∀ v f, (maybeBefore fe e).has v = false → List.lookup v fe = some f → List.lookup v T = some f := fun v f h l => by
    rw [lT, (nogone v h).2, h]; simpa using l
  have flT : ∀ v b, List.lookup v T = some (.var b) → List.lookup v fe = some (.var b) ∧ List.lookup v sub = none ∧
      (maybeBefore fe e).has v = false := fun v b l => by
    rw [lT] at l
    split at l
    · cases l
    split at l
    · cases h : List.lookup v fe <;> rw [h] at l <;> simp [tt] at l
    · rename_i h; exact ⟨l, (nogone v (by simpa using h)).1, by simpa using h⟩
  have fT : FeOk w1 T := by
    rw [← hT]
    unfold wayEnv
    refine ⟨?_, fun p hp' => ?_⟩
    · have : ((fe.filter fun p => !(sub.map (·.1)).contains p.1).map fun p =>
          if (maybeBefore fe e).has p.1 = true then (p.1, tt) else p).map (·.1) =
          (fe.filter fun p => !(sub.map (·.1)).contains p.1).map (·.1) := by
        rw [List.map_map]
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp]; split <;> rfl
      rw [this]; exact hf1.nd.sublist (List.filter_sublist.map _)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨x, n, k⟩ := hf1.ent q (List.mem_filter.mp hq).1
      split
      · exact ⟨x, n, Or.inl rfl⟩
      · exact ⟨x, n, k⟩
  have sOk : SubOk w1 fe T sub gs := by
    refine ⟨fun v l => ?_, fun v b l => ?_⟩
    · have h : (maybeBefore fe e).has v = false := by
        cases h : (maybeBefore fe e).has v with
        | false => rfl
        | true => obtain ⟨b, l', _⟩ := (has_maybe hf).mp h; rw [l] at l'; simp [tt] at l'
      exact ⟨(nogone v h).1, keepT v _ h l⟩
    · cases h : (maybeBefore fe e).has v with
      | false => exact Or.inr (Or.inr ⟨(nogone v h).1, b, keepT v _ h l⟩)
      | true =>
        obtain ⟨b', l', hs⟩ := (has_maybe hf).mp h
        rw [l] at l'; cases l'
        obtain ⟨x, hx⟩ := hp1.ex ((mem_maybe hf).mpr ⟨⟨b, rfl⟩, l, hs⟩)
        rcases way_tested hy hx with ⟨x', e1, f, hm⟩ | ⟨e1, ts⟩
        · exact Or.inl ⟨x', e1, hp1.fr _ hm⟩
        · refine Or.inr (Or.inl ⟨e1, ?_, ts⟩)
          have hg : (sub.map (·.1)).contains v = false := by
            cases hg : (sub.map (·.1)).contains v with
            | false => rfl
            | true => obtain ⟨_, x, e2, _⟩ := gone v hg; dsimp only at e1; rw [e2] at e1; cases e1
          rw [lT, hg, h, l]; simp
  have wt := way_tests (T := T) h1 (fun p hp' => by
    obtain ⟨⟨b, eb⟩, l, _⟩ := (mem_maybe (v := p.1) (f := p.2) hf).mp hp'
    refine ⟨b, eb, ?_⟩
    rw [eb] at l
    obtain ⟨_, _, h | ⟨b', h, k⟩⟩ := hf1.look l
    · simp [tt] at h
    · cases h; exact k) hp1 hy
  obtain ⟨c1, c2⟩ := sOk.call h1 hf1 d1
  have e0 : ∀ c : Goal, c :: gs = [c] ++ gs := fun _ => rfl
  have gT : GI w1 [] (callDef aj ((subPairs w1.s sub fe).map (·.2)) :: gs) T := by
    rw [e0]
    refine ⟨fT, (c1.mono (fun _ _ h => h) (sub_right _ _) fun _ _ => rfl).append (wt _).1, On.nil, Vs.append c2 (wt []).2, Vs.nil,
      fun v b x l n => ?_⟩
    obtain ⟨l1, l2, _⟩ := flT v b l
    have c := (sub_carries d1 l1 n l2).mono (fun _ _ h => h) (sub_left _ gs)
    exact ⟨fun _ => c, Or.inl c⟩
  refine (he w1 T own [] _ e mu M h1 hn gT (fun v hv f l => ?_) (fun v b l => hM v b (flT v b l).1) ho).post fun w2 r _ _ p =>
    ⟨p.gi.done, fun v f h l => p.ext v f (keepT v f h l), p.cert, fun v hv => (p.new v hv).imp (fun h => ?_) id⟩
  · rcases fT.flag l with rfl | ⟨b, rfl⟩
    · rfl
    · obtain ⟨l1, _, h⟩ := flT v b l
      rw [(has_maybe hf).mpr ⟨b, l1, hv⟩] at h; cases h
  · obtain ⟨f, l⟩ := has_iff.mp h
    rw [lT] at l
    split at l
    · cases l
    split at l
    · cases h : List.lookup v fe with
      | none => rw [h] at l; cases l
      | some f => exact has_iff.mpr ⟨_, h⟩
    · exact has_iff.mpr ⟨_, l⟩

/-! ## The loop over the elements -/

/-- A group after the elements `done`: the goals, the environment, and the goals that bind the
outside variables. -/
structure EI (w0 w : W) (pre : List Goal) (fe0 : FEnv) (done : List Elt) (q : List Goal × FEnv × List Goal) : Prop where
  gi : GI w q.2.2 q.1 q.2.1
  pr : q.2.2 = pre ∨ q.2.2 = []
  sure : ∀ v, List.lookup v fe0 = some tt → List.lookup v q.2.1 = some tt
  flg : ∀ v b, List.lookup v fe0 = some (.var b) → v ∉ done.flatMap scopeE → ∃ b', List.lookup v q.2.1 = some (.var b')
  cert : ∀ v ∈ done.flatMap certE, List.lookup v q.2.1 = some tt
  new : ∀ v, q.2.1.has v = true → fe0.has v = true ∨ v ∈ done.flatMap scopeE
  lo : ∀ v b, List.lookup v q.2.1 = some (.var b) → List.lookup v fe0 = none → w0.s.next ≤ b

theorem mem_snoc {f : Elt → List String} {l : List Elt} {e : Elt} {v : String} :
    v ∈ (l ++ [e]).flatMap f ↔ v ∈ l.flatMap f ∨ v ∈ f e := by simp [List.flatMap_append]

theorem EI.flags {w0 w : W} {pre : List Goal} {fe0 : FEnv} {done : List Elt} {q : List Goal × FEnv × List Goal} (h : EI w0 w pre fe0 done q)
    {mu : List String} (hf0 : ∀ v f, List.lookup v fe0 = some f → f = tt ∨ ∃ b, f = .var b) (h0 : FlagsIn fe0 mu) :
    FlagsIn q.2.1 (maybeSeq mu done) := fun v b l => by
  rw [mem_maybeSeq]
  refine ⟨?_, fun hc => by have := h.cert v hc; rw [l] at this; simp [tt] at this⟩
  rcases h.new v (has_iff.mpr ⟨_, l⟩) with hh | hh
  · obtain ⟨f, l0⟩ := has_iff.mp hh
    rcases hf0 v f l0 with rfl | ⟨b', rfl⟩
    · have := h.sure v l0; rw [l] at this; simp [tt] at this
    · exact Or.inl (h0 v b' l0)
  · exact Or.inr hh

theorem EI.step {w0 w w' : W} (h0 : w0.s.next ≤ w.s.next) {pre : List Goal} {fe0 : FEnv} {done : List Elt} {acc pr : List Goal} {fe : FEnv}
    (h : EI w0 w pre fe0 done (acc, fe, pr)) {e : Elt} {r : List Goal × FEnv} (p : EP w w' pr fe (certE e) (scopeE e) r) :
    EI w0 w' pre fe0 (done ++ [e]) (r.1, r.2, pr) where
  gi := p.gi
  pr := h.pr
  sure v l := p.ext v _ (h.sure v l)
  flg v b l hn := by
    rw [mem_snoc] at hn
    obtain ⟨b', l'⟩ := h.flg v b l fun hh => hn (Or.inl hh)
    exact ⟨b', p.ext v _ l'⟩
  cert v hv := by
    rcases mem_snoc.mp hv with hv | hv
    · exact p.ext v _ (h.cert v hv)
    · exact p.cert v hv
  new v hv := by
    rw [mem_snoc]
    rcases p.new v hv with hv | hv
    · exact (h.new v hv).imp id Or.inl
    · exact Or.inr (Or.inr hv)
  lo v b l l0 := by
    cases e : List.lookup v fe with
    | none => exact Nat.le_trans h0 (p.fl v b l e)
    | some f => have := p.ext v f e; dsimp only at l; rw [l] at this; cases this; exact h.lo v b e l0

theorem EI.ways {w0 w w' : W} (h0 : w0.s.next ≤ w.s.next) {pre : List Goal} {fe0 : FEnv} {done : List Elt} {acc pr : List Goal} {fe : FEnv}
    (h : EI w0 w pre fe0 done (acc, fe, pr)) {e : Elt} {rs : List (List Goal × FEnv)} (hne : rs ≠ [])
    (hr : ∀ r ∈ rs, ∃ w1, WR w1 fe e r) {cert scope : List String} {q : List Goal × FEnv}
    (hc : ∀ v, v ∈ certE e ∨ List.lookup v fe = some tt → v ∈ cert) (hs : ∀ v ∈ scope, fe.has v = true ∨ v ∈ scopeE e)
    (u : UP w w' [] [] rs cert scope q) :
    EI w0 w' pre fe0 (done ++ [e]) (q.1, q.2, []) where
  gi := u.gi
  pr := Or.inr rfl
  sure v l := u.cert v (hc v (Or.inr (h.sure v l)))
  flg v b l hn := by
    rw [mem_snoc] at hn
    obtain ⟨b', l'⟩ := h.flg v b l fun hh => hn (Or.inl hh)
    have hm : (maybeBefore fe e).has v = false := by
      cases hm : (maybeBefore fe e).has v with
      | false => rfl
      | true => obtain ⟨_, _, hh⟩ := (has_maybe h.gi.eo).mp hm; exact absurd (Or.inr hh) hn
    obtain ⟨r, hr'⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, k⟩ := hr r hr'
    have lr := k.keep v _ hm l'
    obtain ⟨f, lq⟩ := has_iff.mp (u.tot r hr' v (has_iff.mpr ⟨_, lr⟩))
    rcases u.gi.eo.flag lq with rfl | ⟨b2, rfl⟩
    · rcases u.back v lq with hh | hh
      · simp at hh
      · have := hh r hr'; rw [lr] at this; simp [tt] at this
    · exact ⟨b2, lq⟩
  cert v hv := by
    rcases mem_snoc.mp hv with hv | hv
    · exact u.cert v (hc v (Or.inr (h.cert v hv)))
    · exact u.cert v (hc v (Or.inl hv))
  new v hv := by
    rw [mem_snoc]
    rcases u.new v hv with hv | hv
    · simp [FEnv.has] at hv
    · rcases hs v hv with hv | hv
      · exact (h.new v hv).imp id Or.inl
      · exact Or.inr (Or.inr hv)
  lo v b l _ := Nat.le_trans h0 (u.fl v b l rfl)

theorem GI.nil {w : W} : GI w [] [] [] := ⟨FeOk.nil w, On.nil, On.nil, Vs.nil, Vs.nil, by intro v b x h; simp at h⟩

theorem GR.finish {w : W} {pre pr gs : List Goal} {fe : FEnv} (h : GR w pr gs fe) (hp : pr = pre ∨ pr = []) : GR w pre (orderGoals gs) fe := by
  have sub : ∀ g ∈ flatPos (pr ++ gs), g ∈ flatPos (pre ++ orderGoals gs) := fun g hg => by
    rw [flatPos_append] at hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases hp with rfl | rfl
      · exact sub_left _ _ g hg
      · simp [flatPos] at hg
    · exact sub_right _ _ g ((flatPos_order gs g).mpr hg)
  refine ⟨h.eo, fun g hg => (h.on.mono (fun _ _ h => h) sub fun _ _ => rfl) g ((flatPos_order gs g).mp hg), fun x hx => h.vs x ?_,
    fun v b x l n => (h.cov v b x l n).mono (fun _ _ h => h) sub⟩
  obtain ⟨g, hg, hx⟩ := mem_gvars.mp hx
  exact mem_gvars.mpr ⟨g, (flatPos_order gs g).mp hg, hx⟩

theorem elts_guard {n : Nat} (he : ESpec env n) (hx : XSpec env n) : TSpec env (n + 1) := by
  intro w fe0 own pre es mu hw hn hf0 ho0 hv0 hc0 hm0 hab
  obtain ⟨okE, okX⟩ := group_ok hab
  have ne : ∀ e ∈ es, needElt e ≤ n := fun e h => by have := needG_mem h; omega
  have fl0 : ∀ v f, List.lookup v fe0 = some f → f = tt ∨ ∃ b, f = .var b := fun v f l => hf0.flag l
  simp only [trElts]
  refine Run.bind (Q := fun w1 q => EI w w1 pre fe0 es q) ?_ fun w1 q h1 le1 I => ?_
  · have start : EI w w pre fe0 [] ([], fe0, pre) := by
      refine ⟨⟨hf0, On.nil, ho0, Vs.nil, hv0, fun v b x l n => ⟨fun h => by simp [gvars, flatPos] at h, Or.inr (hc0 v b x l n)⟩⟩,
        Or.inl rfl, fun _ l => l, fun v b l _ => ⟨b, l⟩, by simp, fun v h => Or.inl h, fun v b l l0 => ?_⟩
      dsimp only at l; rw [l0] at l; cases l
    refine (Run.forIn _ (fun (d : List (Elt × Nat)) w1 (q : List Goal × FEnv × List Goal) => EI w w1 pre fe0 (d.map (·.1)) q)
      es.zipIdx [] w _ hw start ?_).post fun w1 q _ _ I => by simpa using I
    rintro w1 d ⟨e, i⟩ ⟨acc, fe, pr⟩ h1 le1 hd I
    obtain ⟨tl, hd⟩ := hd
    have hes : es = d.map (·.1) ++ e :: tl.map (·.1) := by
      have := congrArg (List.map (·.1)) hd
      simpa using this
    have heM : e ∈ es := by rw [hes]; simp
    have hM := I.flags fl0 hm0
    have oE := eltOk_of (okE _ _ _ hes)
    have hf := I.gi.eo
    dsimp only at hM hf
    simp only [List.map_append, List.map_cons, List.map_nil]
    generalize List.map (·.1) d = done at *
    have main : Run env w1
        (if List.isEmpty (maybeBefore fe e) = true then do
            let x ← trElt n fe (own ++ ownVars (List.take i es)) pr acc e
            pure (ForInStep.yield (x.fst, x.snd, pr))
          else do
            let args ← envArgs fe
            let aj ← newDef [(args, orderGoals (closeWith pr args acc))] args.length
            let ps ← withFresh (maybeBefore fe e)
            let rs ← List.mapM (fun (c : List (String × Nat) × List Goal) => do
                let a ← envArgsSub c.1 fe
                trElt n ((fe.filter fun p => !(c.1.map (·.1)).contains p.1).map fun p =>
                    if (maybeBefore fe e).has p.1 = true then (p.1, tt) else p)
                  ((own ++ ownVars (List.take i es)).filter fun x => !(c.1.map (·.1)).contains x) [] (callDef aj a :: c.2) e)
              (presence ps)
            let x ← unionCore id [] [] [] rs
            pure (ForInStep.yield (x.fst, x.snd, [])) : TM (ForInStep (List Goal × FEnv × List Goal)))
        (fun w2 r => ∃ b', r = .yield b' ∧ EI w w2 pre fe0 (done ++ [e]) b') := by
      split
      · rename_i hem
        refine Run.bind (he w1 fe _ pr acc e mu _ h1 (ne e heM) I.gi (fun v hv f l => ?_) hM oE) fun w2 r h2 _ p =>
          Run.pure h2 _ ⟨_, rfl, I.step le1.grows.next p⟩
        rcases hf.flag l with rfl | ⟨b, rfl⟩
        · rfl
        · have := (mem_maybe hf).mpr ⟨⟨b, rfl⟩, l, hv⟩
          rw [List.isEmpty_iff.mp hem] at this; simp at this
      · refine Run.bind (Run.envArgs h1 hf) fun w0 l _ _ q0 => ?_
        obtain ⟨rfl, rfl⟩ := q0
        have fit : Fits w0 fe (pairs w0.s fe) := pairs_fits hf hf.self
        refine Run.bind (Run.newDef h1 _ fit.wf _ _ fun c hc => ?_) fun w2 aj h2 le2 da => ?_
        · rw [List.mem_singleton] at hc; subst hc; exact I.gi.close h1 fit
        refine Run.bind (Run.withFresh h2 _) fun w3 ps h3 le3 hps => ?_
        refine Run.bind (Run.mapM (env := env) _ (fun d w4 (rs : List (List Goal × FEnv)) => W.Le w3 w4 ∧ (d ≠ [] → rs ≠ []) ∧ ∀ r ∈ rs, WR w4 fe e r)
          (presence ps) [] w3 [] h3 ⟨W.Le.refl _, by simp, by simp⟩ fun w4 d y rs h4 le4 hy hi => ?_) fun w4 rs h4 le4 hrs => ?_
        · have le04 := (le2.trans le3).trans le4
          have d4 := (da.le (le3.trans le4))
          rw [← pairs_le le04 hf] at d4
          refine (way_guard he h4 (hf.le h1 h4 le04) _ (ne e heM) hM oE d4 (hps.le h3 h4 le4) (presence_way ps y hy)).post
            fun w5 r h5 le5 k => ⟨le4.trans le5, by simp, fun r' hr' => ?_⟩
          rcases List.mem_append.mp hr' with hr' | hr'
          · have k' := hi.2.2 r' hr'; exact ⟨k'.gr.le h4 h5 le5, k'.keep, k'.cert, k'.new⟩
          · rw [List.mem_singleton] at hr'; subst hr'; exact k
        · obtain ⟨_, r1, r2⟩ := hrs
          simp only [List.nil_append] at r1 r2
          have rne := r1 (presence_ne ps)
          have le14 := (le2.trans le3).trans le4
          refine Run.bind (unionCore_guard (w0 := w0) (wrap := id) (fe := []) (pre := []) (acc := [])
            (cert := certE e ++ (fe.filter (·.2 == tt)).map (·.1)) (scope := fe.map (·.1) ++ scopeE e) h4 le14.grows.next GI.nil
            (fun r hr => (r2 r hr).gr) ScopeOk.id (fun _ _ => rne) (fun r hr v hv => ?_) (by intro v _ f l; simp at l)
            fun v hv r hr => ?_) fun w5 q h5 _ u => Run.pure h5 _ ⟨_, rfl, I.ways le1.grows.next rne (fun r hr => ⟨_, r2 r hr⟩)
              (fun v hv => ?_) (fun v hv => ?_) u⟩
          · rcases (r2 r hr).new v hv with hv | hv
            · obtain ⟨f, l⟩ := has_iff.mp hv
              exact List.mem_append_left _ (List.mem_map.mpr ⟨_, lookup_mem _ _ _ l, rfl⟩)
            · exact List.mem_append_right _ hv
          · rcases List.mem_append.mp hv with hv | hv
            · exact (r2 r hr).cert v hv
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
              obtain ⟨hp, hp2⟩ := List.mem_filter.mp hp
              have l := hf.self p hp
              rw [eq_of_beq hp2] at l
              refine (r2 r hr).keep _ _ ?_ l
              cases hm : (maybeBefore fe e).has p.1 with
              | false => rfl
              | true => obtain ⟨_, l', _⟩ := (has_maybe hf).mp hm; rw [l] at l'; simp [tt] at l'
          · rcases hv with hv | hv
            · exact List.mem_append_left _ hv
            · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨lookup_mem _ _ _ hv, by simp⟩, rfl⟩)
          · exact (List.mem_append.mp hv).imp has_of_mem id
    cases e with
    | filter x => exact Run.pure h1 _ ⟨_, rfl, I.step le1.grows.next (EP.refl I.gi x)⟩
    | triple s p o => exact main
    | union brs => exact main
    | optional g sp => exact main
    | minus g sp => exact main
    | graph nd g sp => exact main
  · obtain ⟨acc, fe, pr⟩ := q
    dsimp only
    have hM := I.flags fl0 hm0
    have gi := I.gi
    dsimp only at hM gi
    refine Run.bind (Q := fun w2 (φ : Option Frontend.Expr) => ∀ e, φ = some e → e.atomsAll (AtomG w2 fe)) ?_ fun w2 φ h2 le2 hφ => ?_
    · refine Run.forIn _ (fun _ w2 (φ : Option Frontend.Expr) => ∀ e, φ = some e → e.atomsAll (AtomG w2 fe)) es [] w1 none h1 (by simp) ?_
      intro w2 d e φ h2 le2 hd hφ
      have heM : e ∈ es := by obtain ⟨tl, hd⟩ := hd; rw [show es = [] ++ es from rfl, hd]; simp
      cases e with
      | filter x =>
        have nx := ne _ heM
        simp only [needElt] at nx
        refine Run.bind (hx w2 fe pr acc x _ h2 (by omega) (gi.le h1 h2 le2) hM (okX x heM)) fun w3 y h3 le3 hy =>
          Run.pure h3 _ ⟨_, rfl, fun z hz => ?_⟩
        cases φ with
        | none => cases hz; exact hy
        | some p => cases hz; exact ⟨atomsAll_mono' (fun j => AtomG.le le3) p (hφ p rfl), hy⟩
      | triple s p o => exact Run.pure h2 _ ⟨_, rfl, hφ⟩
      | union brs => exact Run.pure h2 _ ⟨_, rfl, hφ⟩
      | optional g sp => exact Run.pure h2 _ ⟨_, rfl, hφ⟩
      | minus g sp => exact Run.pure h2 _ ⟨_, rfl, hφ⟩
      | graph nd g sp => exact Run.pure h2 _ ⟨_, rfl, hφ⟩
    · refine Run.bind (finishFilter_guard h2 (gi.le h1 h2 le2) φ hφ) fun w3 gs h3 le3 r => Run.pure h3 _ ?_
      exact ⟨r.finish I.pr, I.sure, I.flg, I.cert, I.new, I.lo⟩

/-- Every filter, element and group the translator makes is guarded, given fuel for its depth. -/
theorem translator_guard (env : Env) : ∀ n, XSpec env n ∧ ESpec env n ∧ TSpec env n
  | 0 => by
    refine ⟨fun w fe pre base e M _ hn => ?_, fun w fe own pre acc e mu M _ hn => ?_, fun w fe own pre es mu _ hn => ?_⟩
    · cases e <;> simp [needE] at hn
    · cases e <;> simp [needElt] at hn
    · have := needG_pos es; omega
  | n + 1 =>
    have ⟨hx, he, ht⟩ := translator_guard env n
    ⟨expr_guard ht hx, elt_guard ht, elts_guard he hx⟩

end Metastrudel.Frontend.Sparql
