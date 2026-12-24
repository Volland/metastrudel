import Metastrudel.Frontend.Sparql.SemOptional

/-!
# `OPTIONAL` on the translator

Task 4.1 (add-query-frontends-proofs), part B. `GroupSem n`: the goals of a group started from
solutions `G` have the solutions the reference extends `G` to, filtered. From it and the shape of the
optional element, `optional_sem`: the translated element gives each solution its matches, or itself.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Slot)

/-! ## The reference on the patterns and on the filters of a group -/

theorem evElt_pos (e : Elt) : 1 ≤ evElt e := by cases e <;> simp [evElt]

theorem evL_filter (p : Elt → Bool) : ∀ g : List Elt, evL (g.filter p) ≤ evL g
  | [] => Nat.le_refl _
  | e :: g => by
    have := evL_filter p g
    rw [List.filter_cons]
    split <;> simp only [evL] <;> omega

theorem evalElts_pats (c : Ctx) (d : List Triple) : ∀ (g : List Elt) (m m' : Nat) (G : List Sol), evL g ≤ m → evL (g.filter (!·.isFilter)) ≤ m' →
    evalElts m c d G g = evalElts m' c d G (g.filter (!·.isFilter))
  | [], m, m', G, h, h' => by
    simp only [evL, List.filter_nil] at h h'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h; obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' h'
    simp [evalElts]
  | e :: g, m, m', G, h, h' => by
    simp only [evL] at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) h)
    simp only [evalElts]
    cases k : e.isFilter with
    | true =>
      have e1 : evalElt m c d G e = G := by
        have := evElt_pos e
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
        cases e <;> simp [Elt.isFilter] at k
        simp [evalElt]
      rw [List.filter_cons, ite_eq_right (by simp [k])] at h' ⊢
      rw [e1]; exact evalElts_pats c d g m m' G (by omega) h'
    | false =>
      rw [List.filter_cons, ite_eq_left (by simp [k])] at h' ⊢
      simp only [evL] at h'
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) h')
      simp only [evalElts]
      rw [(eval_fuel c m m').2.1 d G e (by omega) (by omega)]
      exact evalElts_pats c d g m m' _ (by omega) (by omega)

theorem evalElts_filters (c : Ctx) (d : List Triple) (g : List Elt) {m : Nat} (G : List Sol) (h : evL (g.filter (·.isFilter)) ≤ m) :
    evalElts m c d G (g.filter (·.isFilter)) = G := by
  have e : (g.filter (·.isFilter)).filter (!·.isFilter) = [] := by simp [List.filter_filter]
  rw [evalElts_pats c d _ m 1 G h (by rw [e]; simp [evL]), e]; simp [evalElts]

theorem filtersOf_filters (g : List Elt) : filtersOf (g.filter (·.isFilter)) = filtersOf g := by
  induction g with
  | nil => rfl
  | cons e g ih => cases e <;> simp_all [filtersOf, Elt.isFilter]

theorem filtersOf_pats (g : List Elt) : filtersOf (g.filter (!·.isFilter)) = [] := by
  induction g with
  | nil => rfl
  | cons e g ih => cases e <;> simp_all [filtersOf, Elt.isFilter]

theorem NmG.filter {nt : Query.NameTable} {cl : List Id} {inG : Bool} (p : Elt → Bool) : ∀ {g : List Elt}, NmG nt cl inG g → NmG nt cl inG (g.filter p)
  | [], h => h
  | e :: g, h => by
    unfold NmG at h
    rw [List.filter_cons]; split
    · unfold NmG; exact ⟨h.1, h.2.filter p⟩
    · exact h.2.filter p

section
variable {env : Sparql.Env} {V : List Element} {D : Den} {F : List PDef} {c : Ctx} {classes : List Id}

/-! ## Filters alone keep the environment -/

theorem forIn_skip {α β : Type} (f : α → β → TM (ForInStep β)) : ∀ (l : List α) (b : β), (∀ a ∈ l, ∀ b, f a b = pure (.yield b)) → forIn l b f = pure b
  | [], b, _ => rfl
  | a :: l, b, h => by
    rw [List.forIn_cons, h a (by simp)]
    simp only [pure_bind]
    exact forIn_skip f l b fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem filters_env (n : Nat) (fe : FEnv) (acc : List Goal) (es : List Elt) (h : ∀ e ∈ es, e.isFilter = true) (t : TS) :
    (((trElts n fe acc es).run env).run t).1.2 = fe := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [trElts]
    rw [forIn_skip _ es _ fun e he b => by have := h e he; cases e <;> simp [Elt.isFilter] at this; rfl]
    simp only [pure_bind, run_bind, run_pure]

/-! ## The join with the rows on the left -/

theorem joinLeft_sem (hD : DefEq V D F) {w0 w : W} (hw : w.Ok) {left : Goal} {fe : FEnv} {cert scope : List String}
    {r : List Goal × FEnv} (g : GI w [] [left] fe) (t : TP w0 w [] cert scope r) (hc : Clear fe scope) (sep : Sep w [left] fe r.1 r.2) :
    Run env w (joinLeft fe left r) fun w1 q => w1.s.defs.toList <+: F → ∀ s, isContextB V s = true → ∀ G B,
      GS V D s w [left] fe G → GS V D s w r.1 r.2 B → GS V D s w1 q.1 q.2 (joinS G B) := by
  have sI : ∀ v, r.2.has v = true → v ∈ scope := fun v hv => (t.new v hv).resolve_left (by simp [FEnv.has])
  unfold joinLeft
  split
  · rename_i he
    refine Run.pure hw _ fun _ s hs G B ha hb => ?_
    have lF : ∀ v, List.lookup v (fe ++ r.2.filter fun p => !fe.has p.1) =
        (List.lookup v fe).or (if (!fe.has v) = true then List.lookup v r.2 else none) := fun v => by
      rw [lookup_append', lookup_filterKey (fun u => !fe.has u)]
    rw [← joinD_const]
    refine GS.join (a := [left]) ha (WrapS.id hs) (fun _ _ => hb.inS hs) sep ⟨fun v h1 h2 => ?_, fun v f l => ?_, fun v h => ?_⟩
    · obtain ⟨f, l⟩ := has_iff.mp h1
      obtain ⟨f', l'⟩ := has_iff.mp h2
      have := hc v (sI v h2) f l; subst this
      have := List.all_eq_true.mp he _ (lookup_mem _ _ _ l')
      simp only [h1, Bool.not_true, Bool.or_false, beq_iff_eq] at this
      exact ⟨l, by rw [l', this]⟩
    · rw [lF] at l
      cases e : List.lookup v fe with
      | some f' => rw [e] at l; exact Or.inl l
      | none => rw [e, has_false.mpr e] at l; exact Or.inr ⟨has_false.mpr e, by simpa using l⟩
    · have := has_false.mp h
      rw [lF] at this
      cases e : List.lookup v fe with
      | some f' => rw [e] at this; cases this
      | none => rw [e, has_false.mpr e] at this; exact ⟨has_false.mpr e, has_false.mpr (by simpa using this)⟩
  · have gr : ∀ r' ∈ [r], GR w [] r'.1 r'.2 := by simpa using t.gr
    have sI' : ∀ r' ∈ [r], ∀ v, r'.2.has v = true → v ∈ scope := by simpa using sI
    refine (unionCore_shape (w0 := w) (cert := []) (scope := scope) hw (Nat.le_refl _) g (rs := [r]) gr ScopeOk.id (by simp)
      sI' hc (by simp)).post fun w1 q h1 le ⟨_, d, L, flagged, cls, j, n, sh⟩ hF s hs G B ha hb => ?_
    have := UShape.sem hD hs hw h1 le g gr (fun r' hr v f hv l => hc v (sI' r' hr v hv) f l) sh hF ha (WrapS.id hs) (fun _ => ⟨rfl, fun _ _ => rfl⟩)
      (Ts := [fun _ => B]) (All2.snoc (as := []) (bs := []) .nil fun _ _ => hb.inS hs) (by simpa using sep)
    rw [← joinD_const]
    simpa using this

/-! ## Groups -/

/-- A group started from solutions `G`: its goals have the solutions the reference gives. -/
def GroupSem (env : Sparql.Env) (V : List Element) (D : Den) (F : List PDef) (c : Ctx) (classes : List Id) (n : Nat) : Prop :=
  ∀ (w : W) (fe0 : FEnv) (acc0 : List Goal) (es : List Elt) (mu : List String) (inG : Bool), w.Ok → needG es ≤ n → GI w [] acc0 fe0 → FlagsIn fe0 mu →
    AbsOk mu (patG es) → NmG env.nt classes inG es →
    Run env w (trElts n fe0 acc0 es) fun w1 r => TP w w1 fe0 (es.flatMap certE) (es.flatMap scopeE) r ∧
      (w1.s.defs.toList <+: F → ∀ sc, ScOk V c classes inG sc → ∀ G, GS V D sc w acc0 fe0 G → ∀ m, evL es ≤ m →
        GS V D sc w1 r.1 r.2 ((evalElts m c (Metastrudel.Frontend.triples V sc classes) G es).filter fun μ =>
          (filtersOf es).all fun f => evalExpr m c (Metastrudel.Frontend.triples V sc classes) μ f == .true))

theorem GroupSem.alone {n : Nat} (h : GroupSem env V D F c classes n) : AloneSem env V D F c classes n :=
  fun w es mu inG hw hn ho nm => (h w [] [] es [] inG hw hn GI.nil (by intro v b h; simp at h) (AbsOk.anti _ (by simp) ho) nm).post
    fun w1 r _ _ ⟨t, s⟩ => ⟨t, fun hF sc hs m hm => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hm)
      simp only [evalGroup]
      exact s hF sc hs _ GS.nil m (by omega)⟩

theorem GroupSem.guard {n : Nat} (h : GroupSem env V D F c classes n) {w : W} {fe0 : FEnv} {acc0 : List Goal} {es : List Elt} {mu : List String} {inG : Bool}
    (hw : w.Ok) (hn : needG es ≤ n) (g : GI w [] acc0 fe0) (hM : FlagsIn fe0 mu) (ho : AbsOk mu (patG es)) (nm : NmG env.nt classes inG es) :
    Run env w (trElts n fe0 acc0 es) fun w1 r => TP w w1 fe0 (es.flatMap certE) (es.flatMap scopeE) r :=
  (h w fe0 acc0 es mu inG hw hn g hM ho nm).post fun _ _ _ _ k => k.1

/-! ## `OPTIONAL` -/

/-- A Call that every solution satisfies may be added to the goals. -/
theorem GS.startWith {s : Scope} {w : W} {l : Goal} {gs : List Goal} {fe : FEnv} {G : List Sol} (g : GS V D s w gs fe G)
    (h : ∀ μ ∈ G, ∀ ρ, Rep w fe ρ μ → GSat V D s ρ l) : GS V D s w (startWith l gs) fe G := by
  unfold Sparql.startWith
  split
  · exact g
  · exact ⟨fun ρ hρ => g.sound ρ hρ.2, fun μ hm => by obtain ⟨ρ, h1, r⟩ := g.compl μ hm; exact ⟨ρ, ⟨h μ hm ρ r, h1⟩, r⟩, g.func⟩

theorem optional_sem {n : Nat} (hD : DefEq V D F) (sp' : TSpec env n) (ih : GroupSem env V D F c classes n) {w : W} (hw : w.Ok) {g : List Elt} {sp : Span}
    {M : List String} {inG : Bool} (hn : needG g ≤ n) (ho : AbsOk M (patG g)) (nm : NmG env.nt classes inG g) {acc : List Goal} {fe : FEnv}
    (gi : GI w [] acc fe) (hc : Clear fe (scopeE (.optional g sp))) (hM : FlagsIn fe M) :
    Run env w (trElt (n + 1) fe acc (.optional g sp)) (ES V D F c classes inG w fe acc (.optional g sp)) := by
  refine (elt_optional_shape sp' hw hn ho gi hc hM).post fun w6 q h6 le6 ⟨ep, sh⟩ => ⟨ep, fun hF sc hs G hG m hm => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (evElt_pos _) hm)
  simp only [evElt] at hm
  have es : scopeE (.optional g sp) = inScope (patG g) := by simp [scopeE, patElt, inScope, patG]
  rw [es] at hc
  obtain ⟨w2, w3, w4, w5, left, k, r, jg, feJ, qg, feQ, ⟨h2, h3, h4, h5⟩, ⟨le2, le3, le4, le5, le6'⟩, dis, gl, x3, t, x4, u, mJ, x5, hQ, hi, sh⟩ := sh
  obtain ⟨o1, o2⟩ := split_ok ho
  have hf := gi.eo
  have sM : ∀ {v}, v ∈ sharedVars fe g ↔ fe.has v = true ∧ v ∈ lvG g := by intro v; rw [sharedVars_mem, mem_groupVars]
  have hPe : ∀ v f, List.lookup v (fe.pick (sharedVars fe g)) = some f → List.lookup v fe = some f := fun v f l => by
    rw [lookup_pick] at l; split at l
    · exact l
    · cases l
  have hPh : ∀ v, fe.has v = true → v ∈ lvG g → (fe.pick (sharedVars fe g)).has v = true := fun v h1 h2' => by
    obtain ⟨f, l⟩ := has_iff.mp h1
    exact has_iff.mpr ⟨f, by rw [lookup_pick, ite_eq_left (sM.mpr ⟨h1, h2'⟩)]; exact l⟩
  generalize hfP : fe.pick (sharedVars fe g) = feP at *
  have hP2 := gl.eo
  have hF5 := le6'.grows.defs.trans hF
  have hF4 := le5.grows.defs.trans hF5
  have hF3 := le4.grows.defs.trans hF4
  have hF2 := le3.grows.defs.trans hF3
  have cP : Clear feP (g.flatMap scopeE) := fun v hv f l => hc v (by rw [patG_scope']; exact hv) f (hPe v f l)
  have eQ : feQ = feJ := by
    have := filters_env (env := env) n feJ jg (g.filter (·.isFilter)) (fun e he => (List.mem_filter.mp he).2) w4.s
    rw [x5] at this; exact this
  -- the rows on the left, and what their Call means
  have G2 := hG.le le2
  have gsL := GS.left hD hs.ctx hP2 (W.Le.refl w2) hPe G2 (defs_look hF2 dis)
  have hl : ∀ ρ, ∀ args : List QTerm, (∀ t ∈ args, Arg t) → (GSat V D sc ρ (callDef left args) ↔ ∃ a ∈ G, args.map (tval ρ) = rowOf feP a) :=
    fun ρ args ha => close_sat hD hs.ctx hP2 hPe G2 (defs_look hF2 dis) ha
  -- the patterns alone
  obtain ⟨w3', e3, _, _, b3⟩ := (alone_br ih.alone h2 (Nat.le_trans (needG_sub fun e he => (List.mem_filter.mp he).1) hn) o1 (nm.filter _) (Nat.le_refl _)).at_ x3
  have gsB := (b3.sem (by rw [e3]; exact hF3) sc hs m (by have := evL_filter (!·.isFilter) g; omega)).world e3
  have low := b3.low
  rw [e3] at low
  have eB : evalGroup m c (Metastrudel.Frontend.triples V sc classes) (g.filter (!·.isFilter)) = evalElts m c (Metastrudel.Frontend.triples V sc classes) [[]] g := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    have := evL_filter (!·.isFilter) g
    simp only [evalGroup, filtersOf_pats, List.all_nil]
    rw [List.filter_eq_self.mpr fun _ _ => rfl]
    exact (evalElts_pats c _ g (m + 1) m [[]] (by omega) (by omega)).symm
  rw [eB] at gsB
  have domB : ∀ b ∈ evalElts m c (Metastrudel.Frontend.triples V sc classes) [[]] g, Dom (· ∈ g.flatMap scopeE) b :=
    (eval_dom c m).2.1 _ [[]] g _ (by simp [Dom.nil]) fun _ h => h
  -- joined with the left
  have sep : Sep w3 [callDef left ((pairs w2.s feP).map (·.2))] feP r.1 r.2 := Sep.later h2 h3 le3 hP2 (fun _ h => gl.uses h2 h) (Nat.le_refl _) t.gr low
  obtain ⟨w4', e4, _, _, j4⟩ := (joinLeft_sem (F := F) hD h3 (gl.le h2 h3 le3) t cP sep).at_ x4
  have gsJ := (j4 (by rw [e4]; exact hF4) sc hs.ctx _ _ (gsL.le le3) gsB).world e4
  -- the filters
  obtain ⟨w5', e5, _, _, _, f5⟩ := (ih w4 feJ jg (g.filter (·.isFilter)) (maybeSeq M g) inG h4 (Nat.le_trans (needG_sub fun e he => (List.mem_filter.mp he).1) hn)
    u.gi mJ o2 (nm.filter _)).at_ x5
  have ef := evL_filter (·.isFilter) g
  have gsQ := (f5 (by rw [e5]; exact hF5) sc hs _ gsJ m (by omega)).world e5
  rw [evalElts_filters c _ g _ (by omega), filtersOf_filters] at gsQ
  simp only [evalElt]
  have agr := (eval_agree c m).1
  generalize Metastrudel.Frontend.triples V sc classes = tr at *
  generalize hB : evalElts m c tr [[]] g = B at *
  -- the values of the joined solutions
  have clr : ∀ {a b v u}, a ∈ G → b ∈ B → fe.has v = true → at_ b v = some u → List.lookup v fe = some tt ∧ ∃ t, at_ a v = some t := by
    intro a b v u ha hb h1 h2'
    obtain ⟨f, l⟩ := has_iff.mp h1
    have := hc v (by rw [patG_scope']; exact domB b hb v u h2') f l
    subst this; exact ⟨l, hG.certain ha v l⟩
  have m1 : ∀ {a b v}, a ∈ G → b ∈ B → fe.has v = true → at_ (merge a b) v = at_ a v := by
    intro a b v ha hb h1
    rw [at_merge]
    cases e : at_ b v with
    | none => simp
    | some u => obtain ⟨_, t, e'⟩ := clr ha hb h1 e; rw [e']; rfl
  have m2 : ∀ {a b v}, a ∈ G → fe.has v = false → at_ (merge a b) v = at_ b v := by
    intro a b v ha h1; rw [at_merge, hG.out ha h1, Option.none_or]
  have hPf : ∀ {v}, feP.has v = true → fe.has v = true := fun h => by obtain ⟨f, l⟩ := has_iff.mp h; exact has_iff.mpr ⟨f, hPe _ f l⟩
  have q1 : ∀ {a b v}, a ∈ G → b ∈ B → feP.has v = true → at_ (merge (restr feP a) b) v = at_ a v := by
    intro a b v ha hb h1
    rw [at_merge, at_restr, ite_eq_left h1, ← at_merge]; exact m1 ha hb (hPf h1)
  have q2 : ∀ {a b v}, a ∈ G → fe.has v = false → at_ (merge (restr feP a) b) v = at_ b v := by
    intro a b v ha h1
    have : feP.has v = false := by
      cases e : feP.has v with
      | false => rfl
      | true => rw [hPf e] at h1; cases h1
    rw [at_merge, at_restr, this]; simp
  have fB : ∀ b ∈ B, Fun b := gsB.func
  have fG := hG.func
  -- the filter reads the same of the joined row and of the whole solution
  have flt : ∀ {a a' b}, a ∈ G → a' ∈ G → b ∈ B → (∀ v, feP.has v = true → at_ (merge (restr feP a') b) v = at_ a v) →
      ((filtersOf g).all fun f => evalExpr m c tr (merge (restr feP a') b) f == .true) = (filtersOf g).all fun f => evalExpr m c tr (merge a b) f == .true := by
    intro a a' b ha ha' hb he
    have ag : Ag (· ∈ lvG g) (merge (restr feP a') b) (merge a b) := ⟨((fG a' ha').restr feP).merge (fB b hb), (fG a ha).merge (fB b hb), fun v hv => by
      cases e : fe.has v with
      | true => rw [he v (hPh v e hv), m1 ha hb e]
      | false => rw [q2 ha' e, m2 ha e]⟩
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall_congr' fun f => imp_congr_right fun hf => by rw [agr _ tr _ _ f ag fun v k => lvE_filter hf k]
  have match_ : ∀ {a a' b}, a ∈ G → a' ∈ G → b ∈ B →
      Match (((inScope (patG g)).eraseDups).filter fun v => !fe.has v) a (merge (restr feP a') b) (merge a b) := by
    intro a a' b ha ha' hb
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have h : fe.has v = false := by simpa using (List.mem_filter.mp hv).2
      rw [q2 ha' h, m2 ha h]
    · cases e : fe.has v with
      | true => exact m1 ha hb e
      | false =>
        rw [m2 ha e, hG.out ha e]
        cases e' : at_ b v with
        | none => rfl
        | some x => exact absurd (List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (by rw [patG_scope']; exact domB b hb v x e'), by simp [e]⟩) hv
  have le25 := (le3.trans le4).trans le5
  have hP5 := hP2.le h2 h5 le25
  have hPQ : ∀ v f, List.lookup v feP = some f → List.lookup v feQ = some f := fun v f l => by rw [eQ]; exact u.ext v f l
  have memQ : ∀ {q}, q ∈ (joinS (G.map (restr feP)) B).filter (fun μ => (filtersOf g).all fun f => evalExpr m c tr μ f == .true) ↔
      ∃ a ∈ G, ∃ b ∈ B, compat (restr feP a) b = true ∧ q = merge (restr feP a) b ∧ ((filtersOf g).all fun f => evalExpr m c tr q f == .true) = true := by
    intro q
    rw [List.mem_filter, mem_joinS]
    constructor
    · rintro ⟨⟨a0, ha0, b, hb, k1, k2⟩, k3⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha0
      exact ⟨a, ha, b, hb, k1, k2, k3⟩
    · rintro ⟨a, ha, b, hb, k1, k2, k3⟩
      exact ⟨⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, b, hb, k1, k2⟩, k3⟩
  have gsS := gsQ.startWith (l := callDef left ((pairs w5.s feP).map (·.2))) fun μ hμ ρ rp => by
    obtain ⟨a, ha, b, hb, _, rfl, _⟩ := memQ.mp hμ
    refine (hl ρ _ (pairs_arg hP5)).mpr ⟨a, ha, ?_⟩
    rw [rep_row hP5 (rp.restr hPQ), rowOf_restr]
    exact rowOf_congr fun v hv => q1 ha hb hv
  refine optional_rows hD hs.ctx hw h5 h6 (le2.trans le25) le6' gi le2.grows.next le25.grows.next hP5 hPe hPQ hQ
    ((eraseDups_nodup _ _ (Nat.le_refl _)).filter _) (fun v hv => by simpa using (List.mem_filter.mp hv).2) hi hG gsS hl
    (T := fun a => ((B.filter (compat a)).map (merge a)).filter fun m' => (filtersOf g).all fun f => evalExpr m c tr m' f == .true)
    (fun a ha x hx => ?_) (fun a ha q hq he => ?_) (fun a ha x hx => ?_) sh hF
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
    exact (fG a ha).merge (fB b (List.mem_filter.mp hb).1)
  · obtain ⟨a', ha', b, hb, k1, rfl, k3⟩ := memQ.mp hq
    refine ⟨merge a b, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩, (flt ha ha' hb he) ▸ k3⟩, match_ ha ha' hb⟩
    refine (compat_iff (fG a ha)).mpr fun v x y e1 e2 => ?_
    have h1 : fe.has v = true := by
      cases e : fe.has v with
      | true => rfl
      | false => rw [hG.out ha e] at e1; cases e1
    have hv := hPh v h1 (scopeG_vars v g (domB b hb v y e2))
    obtain ⟨_, z, e3'⟩ := clr ha' hb h1 e2
    have k := (compat_iff ((fG a' ha').restr feP)).mp k1 v z y (by rw [at_restr, ite_eq_left hv]; exact e3') e2
    have := he v hv
    rw [q1 ha' hb hv, e3', e1] at this
    cases this; exact k
  · obtain ⟨hx, k3⟩ := List.mem_filter.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hb, k1⟩ := List.mem_filter.mp hb
    have he : ∀ v, feP.has v = true → at_ (merge (restr feP a) b) v = at_ a v := fun v hv => q1 ha hb hv
    refine ⟨merge (restr feP a) b, memQ.mpr ⟨a, ha, b, hb, ?_, rfl, (flt ha ha hb he).symm ▸ k3⟩, he, match_ ha ha hb⟩
    refine (compat_iff ((fG a ha).restr feP)).mpr fun v x y e1 e2 => ?_
    rw [at_restr] at e1
    split at e1
    · exact (compat_iff (fG a ha)).mp k1 v x y e1 e2
    · cases e1
end
end Metastrudel.Frontend.Sparql
