import Metastrudel.Frontend.Sparql.CoverUnion

/-!
# Coverage of the whole SPARQL translator

`add-query-frontends-proofs` 1.1. `translator_ok` ties the cases together by induction on the
fuel: every group, element and filter keeps every definition fine and its own goals covered.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal Slot)

theorem HoareS.mapM' {α β : Type} {F : TS → Prop} {R : TS → β → Prop} (hR : ∀ b s t, Grows s t → R s b → R t b)
    (f : α → TM β) (hp : ∀ a, Preserves (f a)) :
    ∀ xs : List α, (∀ a ∈ xs, HoareS F (f a) (fun s b => R s b ∧ F s)) →
      HoareS F (xs.mapM f) (fun s bs => (∀ b ∈ bs, R s b) ∧ F s)
  | [], _ => by rw [List.mapM_nil]; exact HoareS.pure _ fun s h => ⟨by simp, h⟩
  | a :: xs, h => by
    rw [List.mapM_cons]
    refine HoareS.bind (h a (by simp)) fun b => ?_
    have hm := (HoareS.mapM' hR f hp xs fun x hx => h x (List.mem_cons_of_mem _ hx)).frame
      (F := fun s => R s b) (Preserves.mapM f hp xs) fun s t hg h => hR b s t hg h
    refine HoareS.bind (hm.pre fun s h => ⟨h.2, h.1⟩) fun bs => HoareS.pure _ fun s h => ⟨fun c hc => ?_, h.1.2⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.2
    · exact h.1.1 c hc

theorem has_lookup : ∀ {fe : FEnv} {v : String}, fe.has v = true → ∃ f, List.lookup v fe = some f := by
  intro fe v h
  induction fe with
  | nil => simp [FEnv.has] at h
  | cons p fe ih =>
    obtain ⟨w, f⟩ := p
    by_cases e : v = w
    · subst e; exact ⟨f, by simp [List.lookup]⟩
    · have : FEnv.has fe v = true := by
        simp only [FEnv.has, List.any_cons, Bool.or_eq_true, beq_iff_eq] at h ⊢
        exact h.resolve_left fun h => e h.symm
      obtain ⟨g, hg⟩ := ih this
      exact ⟨g, by simp [List.lookup, beq_false_of_ne e, hg]⟩

theorem has_of_mem {fe : FEnv} {v : String} (h : v ∈ fe.map (·.1)) : fe.has v = true := by
  obtain ⟨p, hp, e⟩ := List.mem_map.mp h
  exact List.any_eq_true.mpr ⟨p, hp, by simp [e]⟩

theorem EnvOk.bound {s : TS} {fe : FEnv} {V : List Nat} (h : EnvOk s fe V) {v : String} (hv : fe.has v = true) :
    Bound s V v := by
  obtain ⟨f, hf⟩ := has_lookup hv
  exact (h _ (lookup_mem _ _ _ hf)).2.2

theorem EnvOk.sub {s : TS} {fe fe' : FEnv} {V : List Nat} (h : EnvOk s fe V) (hs : ∀ p ∈ fe', p ∈ fe) : EnvOk s fe' V :=
  fun p hp => h p (hs p hp)

theorem EnvOk.append {s : TS} {a b : FEnv} {V : List Nat} (h : EnvOk s a V) (h' : EnvOk s b V) : EnvOk s (a ++ b) V :=
  fun p hp => (List.mem_append.mp hp).elim (h p) (h' p)

theorem GroupOk.order {pre gs : List Goal} {fe : FEnv} {s : TS} (h : GroupOk pre s (gs, fe)) :
    GroupOk pre s (orderGoals gs, fe) :=
  ⟨h.cover.order, h.env.mono fun v hv => by
    simp only [List.mem_append] at hv ⊢
    exact hv.imp id (goalsBinds_order gs v).mpr⟩

/-- A group over the goals `[]` is one over any `pre`. -/
theorem GroupOk.weaken {pre : List Goal} {s : TS} {r : List Goal × FEnv} (h : GroupOk [] s r) : GroupOk pre s r :=
  ⟨h.cover.mono (by simp [goalsBinds]), h.env.mono (by simp [goalsBinds])⟩

/-- Adding goals that need only what is bound so far. -/
theorem GroupOk.add {pre acc gs : List Goal} {fe : FEnv} {s : TS} (h : GroupOk pre s (acc, fe))
    (hg : Cover (goalsBinds pre ++ goalsBinds acc) gs) : GroupOk pre s (acc ++ gs, fe) :=
  ⟨h.cover.append hg, h.env.mono fun v hv => by
    simp only [goalsBinds_append, List.mem_append] at hv ⊢; exact hv.imp id Or.inl⟩

/-! ## Arguments -/

theorem valArgs_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (vs : List String) (V : List Nat)
    (h : ∀ s, F s → ∀ v ∈ vs, Bound s V v) :
    HoareS F (valArgs vs) (fun _ a => (∀ t ∈ a, NoFn t) ∧ tvars a ⊆ V) := by
  unfold valArgs
  refine (HoareS.mapM (F := F) (R := fun _ t => NoFn t ∧ termVars t ⊆ V) _ vs fun v hv => ?_).post fun s a h => ⟨fun t ht => ?_, fun w hw => ?_⟩
  · refine HoareS.bind (HoareS.varOf' hF v) fun x => HoareS.pure _ fun s hs => ⟨⟨trivial, fun w hw => ?_⟩, hs.2⟩
    obtain ⟨y, h1, h2⟩ := h s hs.2 v hv
    rw [hs.1] at h1; cases h1
    simp [termVars] at hw; subst hw; exact h2
  · obtain ⟨_, _, h, _⟩ := h.1 t ht; exact h
  · obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨_, _, _, h⟩ := h.1 t ht; exact h hw

theorem envArgsOf_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) {fe : FEnv} {V : List Nat} (vs : List String)
    (he : ∀ s, F s → EnvOk s fe V) (hv : ∀ v ∈ vs, fe.has v = true) :
    HoareS F (envArgsOf fe vs) (fun s a => ((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ V ∧ EnvOk s (fe.pick vs) (tvars a)) ∧ F s) := by
  unfold envArgsOf
  refine HoareS.bind (Q := fun s a => ((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ V ∧ EnvOk s (fe.pick vs) (tvars a)) ∧ F s)
    ?_ fun a => HoareS.pure _ fun _ h => h
  refine HoareS.pre (HoareS.forInDone (Inv := fun d s a =>
    ((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ V ∧ EnvOk s (fe.pick d) (tvars a)) ∧ F s) _ vs [] [] ?_)
    fun s h => And.intro ⟨by simp, by simp [tvars], by simp [FEnv.pick, EnvOk]⟩ h
  intro v hvm d a
  refine HoareS.bind (HoareS.varOf' (F := fun s => ((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ V ∧ EnvOk s (fe.pick d) (tvars a)) ∧ F s)
    (fun s t hg h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.grows hg⟩, hF s t hg h.2⟩) v) fun x => ?_
  obtain ⟨f, hf⟩ := has_lookup (hv v hvm)
  rw [hf]
  dsimp only
  refine HoareS.pure _ fun s h => ⟨_, rfl, ⟨?_, ?_, ?_⟩, h.2.2⟩
  · obtain ⟨h1, _, _⟩ := he s h.2.2 _ (lookup_mem _ _ _ hf)
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact h.2.1.1 t ht
    · split at ht
      · simp at ht
      · simp at ht; subst ht; exact h1
    · simp at ht; subst ht; trivial
  · obtain ⟨_, h2, y, h3, h4⟩ := he s h.2.2 _ (lookup_mem _ _ _ hf)
    rw [h.1] at h3; cases h3
    rw [tvars_append, tvars_append]
    refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨h.2.1.2.1, ?_⟩, by simpa [tvars, termVars] using h4⟩
    split
    · simp [tvars]
    · simpa [tvars] using h2
  · obtain ⟨h1, _, _⟩ := he s h.2.2 _ (lookup_mem _ _ _ hf)
    have e : fe.pick (d ++ [v]) = fe.pick d ++ [(v, f)] := by simp [FEnv.pick, hf]
    rw [e]
    refine (h.2.1.2.2.mono fun w hw => ?_).append fun p hp => ?_
    · rw [tvars_append, tvars_append]; simp [hw]
    · simp at hp; subst hp
      refine ⟨h1, fun w hw => ?_, x, h.1, ?_⟩
      · rw [tvars_append, tvars_append]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        split
        · rename_i e; rw [eq_of_beq e] at hw; simp [tt, termVars] at hw
        · simpa [tvars] using hw
      · rw [tvars_append]; exact List.mem_append_right _ (by simp [tvars, termVars])

/-! ## The induction -/

theorem TableOk.grows {s t : TS} (h : TableOk s) (hg : Grows s t) : TableOk t := hg.table h

def SOk (n : Nat) : Prop := ∀ fe own pre es, Cover [] pre →
  HoareS (fun s => TableOk s ∧ EnvOk s fe (goalsBinds pre)) (trElts n fe own pre es) (GroupOk pre)

def EOk (n : Nat) : Prop := ∀ fe own pre acc e, Cover [] pre →
  HoareS (fun s => TableOk s ∧ GroupOk pre s (acc, fe)) (trElt n fe own pre acc e) (GroupOk pre)

def XOk (n : Nat) : Prop := ∀ fe pre base e, Cover [] pre →
  HoareS (fun s => TableOk s ∧ GroupOk pre s (base, fe)) (trExpr n fe pre base e)
    (fun s x => x.atomsAll (AtomEnv s fe))

/-- A group on its own, inside anything stable. -/
theorem SOk.alone {n : Nat} (h : SOk n) {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t)
    (hT : ∀ s, F s → TableOk s) (es : List Elt) :
    HoareS F (trElts n [] [] [] es) (fun s r => GroupOk [] s r ∧ F s) :=
  ((h [] [] [] es (Cover.nil _)).frame ((pres_translator n).2.2 _ _ _ _) hF).pre fun s hs =>
    ⟨⟨hT s hs, by simp [EnvOk]⟩, hs⟩

theorem baseGrows {pre acc : List Goal} {fe : FEnv} : ∀ s t, Grows s t →
    (TableOk s ∧ GroupOk pre s (acc, fe)) → (TableOk t ∧ GroupOk pre t (acc, fe)) :=
  fun s t hg h => ⟨h.1.grows hg, h.2.grows s t hg⟩

theorem trElt_union {n : Nat} (ih : SOk n) (fe : FEnv) (own : List String) (pre acc : List Goal) (brs : List (List Elt))
    (hp : Cover [] pre) :
    HoareS (fun s => TableOk s ∧ GroupOk pre s (acc, fe)) (trElt (n + 1) fe own pre acc (.union brs)) (GroupOk pre) := by
  simp only [trElt]
  refine HoareS.bind (Q := fun s rs => (∀ r ∈ rs, GroupOk [] s r) ∧ TableOk s ∧ GroupOk pre s (acc, fe)) ?_ fun rs => ?_
  · refine HoareS.pre (HoareS.forIn (Inv := fun s rs => (∀ r ∈ rs, GroupOk [] s r) ∧ TableOk s ∧ GroupOk pre s (acc, fe))
      _ brs [] ?_) fun s h => And.intro (by simp) h
    intro br _ rs
    refine HoareS.bind (ih.alone (F := fun s => (∀ r ∈ rs, GroupOk [] s r) ∧ TableOk s ∧ GroupOk pre s (acc, fe))
      (fun s t hg h => ⟨fun r hr => (h.1 r hr).grows s t hg, baseGrows s t hg h.2⟩) (fun s h => h.2.1) br) fun q =>
      HoareS.pure _ fun s h => ⟨fun r hr => ?_, h.2.2⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h.2.1 r hr
    · simp at hr; subst hr; exact h.1
  · exact (unionCore_ok (F := fun s => (∀ r ∈ rs, GroupOk [] s r) ∧ TableOk s ∧ GroupOk pre s (acc, fe))
      (fun s t hg h => ⟨fun r hr => (h.1 r hr).grows s t hg, baseGrows s t hg h.2⟩) id
      ⟨fun _ _ h => h, fun _ _ _ h => h⟩ hp (Or.inl fun _ h => h) (fun s h => h.2.2)
      (fun s h r hr => (h.1 r hr).weaken) (Or.inr fun s h => h.1)).post fun _ _ h => h.1

theorem mem_shared {fe : FEnv} {v : String} {q : String → Bool} (h : v ∈ (fe.map (·.1)).filter q) : fe.has v = true :=
  has_of_mem (List.mem_filter.mp h).1

theorem lookup_restrict (vs : List String) (v : String) : ∀ fe : FEnv,
    List.lookup v (fe.restrict vs) = if vs.contains v then List.lookup v fe else none
  | [] => by simp [FEnv.restrict]
  | (w, f) :: fe => by
    have ih := lookup_restrict vs v fe
    unfold FEnv.restrict at ih ⊢
    by_cases e : v = w
    · subst e
      by_cases c : vs.contains v = true
      · simp only [List.filter_cons, c, ite_true, List.lookup, beq_self_eq_true]
      · simp only [List.filter_cons, c, Bool.false_eq_true, ite_false] at ih ⊢; exact ih
    · by_cases c : vs.contains w = true
      · simp only [List.filter_cons, c, ite_true, List.lookup, beq_false_of_ne e]; exact ih
      · simp only [List.filter_cons, c, Bool.false_eq_true, ite_false, List.lookup, beq_false_of_ne e]; exact ih

theorem pick_restrict (vs own : List String) (fe : FEnv) : ∀ p ∈ (fe.restrict own).pick vs, p ∈ fe.pick vs := by
  intro p hp
  simp only [FEnv.pick, List.mem_filterMap] at hp ⊢
  obtain ⟨v, hv, e⟩ := hp
  refine ⟨v, hv, ?_⟩
  rw [lookup_restrict] at e
  split at e
  · exact e
  · simp at e

theorem has_restrict {fe : FEnv} {own : List String} {v : String} (h : (fe.restrict own).has v = true) : fe.has v = true := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨p, (List.mem_filter.mp hp).1, e⟩

theorem trElt_optional {n : Nat} (ih : SOk n) (fe : FEnv) (own : List String) (pre acc : List Goal) (g : List Elt) (sp : Span)
    (hp : Cover [] pre) :
    HoareS (fun s => TableOk s ∧ GroupOk pre s (acc, fe)) (trElt (n + 1) fe own pre acc (.optional g sp)) (GroupOk pre) := by
  simp only [trElt]
  generalize hs : sharedVars (fe.restrict own) g = vs
  have hsh : ∀ v ∈ vs, fe.has v = true := fun v hv => by rw [← hs] at hv; exact has_restrict (mem_shared hv)
  refine HoareS.bind (envArgsOf_ok baseGrows vs (fun s h => h.2.env) hsh) fun sArgs => ?_
  have hG : ∀ s t, Grows s t → (((∀ t ∈ sArgs, NoFn t) ∧ tvars sArgs ⊆ goalsBinds pre ++ goalsBinds acc ∧
      EnvOk s (fe.pick vs) (tvars sArgs)) ∧ TableOk s ∧ GroupOk pre s (acc, fe)) →
      (((∀ t ∈ sArgs, NoFn t) ∧ tvars sArgs ⊆ goalsBinds pre ++ goalsBinds acc ∧
      EnvOk t (fe.pick vs) (tvars sArgs)) ∧ TableOk t ∧ GroupOk pre t (acc, fe)) :=
    fun s t hg h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.grows hg⟩, baseGrows s t hg h.2⟩
  refine HoareS.bind (HoareS.newDef' hG _ _ fun s h c hc => ?_) fun left => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    exact ClauseOk.closeWith h.1.1 hp h.2.2.cover h.1.2.1
  refine HoareS.use fun s0 h0 => ?_
  have ha := h0.1.1
  have hb : goalsBinds [callDef left sArgs] = tvars sArgs := binds_callDef left sArgs
  refine HoareS.bind (((ih ((fe.restrict own).pick vs) [] [callDef left sArgs] g (Cover.callDef _ _ _ ha)).frame
    ((pres_translator n).2.2 _ _ _ _) hG).pre fun s h => ⟨⟨h.2.1, ?_⟩, h⟩) fun q => ?_
  · rw [hb]; exact h.1.2.2.sub (pick_restrict _ _ _)
  · obtain ⟨qg, feQ⟩ := q
    refine HoareS.use fun s1 h1 => ?_
    have hc := h1.1.cover
    rw [hb] at hc
    refine (optionalCore_ok left _ ha hc).pre fun s h => ⟨h.2.2.2, ?_⟩
    have := h.1.env
    rwa [hb] at this

theorem trElt_minus {n : Nat} (ih : SOk n) (fe : FEnv) (own : List String) (pre acc : List Goal) (g : List Elt) (sp : Span) :
    HoareS (fun s => TableOk s ∧ GroupOk pre s (acc, fe)) (trElt (n + 1) fe own pre acc (.minus g sp)) (GroupOk pre) := by
  have hsh : ∀ v ∈ sharedBound (fe.restrict own) g, fe.has v = true := fun v hv => by
    obtain ⟨p, hp, e⟩ := List.any_eq_true.mp (mem_shared hv)
    exact List.any_eq_true.mpr ⟨p, (List.mem_filter.mp hp).1, e⟩
  simp only [trElt]
  split
  · exact HoareS.pure _ fun s h => h.2
  · refine HoareS.bind (((valArgs_ok baseGrows _ _ fun s h v hv => h.2.env.bound (hsh v hv)).frame (pres_valArgs _) baseGrows).pre
      fun s h => ⟨h, h⟩) fun sArgs => ?_
    refine HoareS.bind ((ih.alone baseGrows (fun s h => h.1) g).pre fun s h => h.2) fun q => ?_
    obtain ⟨qg, feQ⟩ := q
    dsimp only
    have hG : ∀ s t, Grows s t → (GroupOk [] s (qg, feQ) ∧ TableOk s ∧ GroupOk pre s (acc, fe)) →
      (GroupOk [] t (qg, feQ) ∧ TableOk t ∧ GroupOk pre t (acc, fe)) := fun s t hg h => ⟨h.1.grows s t hg, baseGrows s t hg h.2⟩
    refine HoareS.bind (withFresh_ok hG _) fun ps => ?_
    refine HoareS.use fun s0 h0 => ?_
    have hps := h0.1
    refine HoareS.bind (HoareS.pre (HoareS.mapM (F := fun s => GroupOk [] s (qg, feQ) ∧ TableOk s ∧ GroupOk pre s (acc, fe))
      (R := fun _ gs => Cover (goalsBinds pre ++ goalsBinds acc) gs ∧ goalsBinds gs = []) _ (presence ps) fun c hc => ?_) fun s h => h.2)
      fun nots => HoareS.pure _ fun s h => h.2.2.2.add ?_
    · obtain ⟨_, h2⟩ := presence_ok ps c hc
      -- the arguments are bound by the group and by what is outside
      have ha := (valArgs_ok hG ((sharedBound (fe.restrict own) g).filter fun v => feQ.has v && (List.lookup v c.1).isNone)
        (goalsBinds qg) fun s h v hv => by
          have := (List.mem_filter.mp hv).2
          simp only [Bool.and_eq_true] at this
          simpa [goalsBinds] using h.1.env.bound this.1)
      have hb := (valArgs_ok hG ((sharedBound (fe.restrict own) g).filter fun v => feQ.has v && (List.lookup v c.1).isNone)
        (goalsBinds pre ++ goalsBinds acc) fun s h v hv => h.2.2.env.bound (hsh v (List.mem_filter.mp hv).1))
      have hab : HoareS (fun s => GroupOk [] s (qg, feQ) ∧ TableOk s ∧ GroupOk pre s (acc, fe)) (valArgs _)
          (fun s a => (((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ goalsBinds qg) ∧ tvars a ⊆ goalsBinds pre ++ goalsBinds acc) ∧
            GroupOk [] s (qg, feQ) ∧ TableOk s ∧ GroupOk pre s (acc, fe)) := fun env s hs h =>
        ⟨(ha env s hs h).1, ⟨(ha env s hs h).2, (hb env s hs h).2.2⟩, hG _ _ (pres_valArgs _ env s) h⟩
      refine HoareS.bind hab fun args => ?_
      split
      · exact HoareS.pure _ fun s h => ⟨⟨Cover.nil _, rfl⟩, h.2⟩
      · refine HoareS.bind (HoareS.newDef' (fun s t hg h => And.intro h.1 (hG s t hg h.2)) _ _ fun s h d hd => ?_) fun j =>
          HoareS.pure _ fun s h => ⟨⟨Cover.not_callDef j args h.1.1.1 h.1.2, by simp [goalsBinds, goalBinds]⟩, h.2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
        refine ClauseOk.of_cover h.1.1.1 (h.2.1.cover.append (Each.cover fun x hx => ?_)) fun w hw => by
          rw [goalsBinds_append]; exact List.mem_append_left _ (h.1.1.2 hw)
        obtain ⟨q, hq, b, hb, e⟩ := h2 x hx
        have hm := (List.mem_filter.mp (hps q hq)).1
        obtain ⟨n1, n2, _⟩ := h.2.1.env _ hm
        subst e
        have nb : NoFn b := by rcases hb with rfl | rfl <;> trivial
        have vb : termVars b = [] := by rcases hb with rfl | rfl <;> rfl
        refine Cover.cmp _ (by decide) q.2.2 b n1 nb ?_
        rw [vb, List.append_nil]; simpa [goalsBinds] using n2
    · have : ∀ l : List (List Goal), (∀ x ∈ l, Cover (goalsBinds pre ++ goalsBinds acc) x ∧ goalsBinds x = []) →
          Cover (goalsBinds pre ++ goalsBinds acc) l.flatten := by
        intro l
        induction l with
        | nil => intro _; exact Cover.nil _
        | cons x l ih =>
          intro hl
          rw [List.flatten_cons]
          exact (hl x (by simp)).1.append ((ih fun y hy => hl y (List.mem_cons_of_mem _ hy)).mono (by simp))
      exact this nots fun x hx => by obtain ⟨_, _, h⟩ := h.1 x hx; exact h

/-! ## `GRAPH` -/

/-- The part of the `GRAPH` case after its scope: `hd` binds the slot and the variables `extra`. -/
theorem graph_rest {n : Nat} (ih : SOk n) (fe : FEnv) (pre hd : List Goal) (slot : Slot) (extra : List String) (g : List Elt)
    (hp : Cover [] pre) (hsl : slotVars slot ⊆ goalsBinds hd) :
    HoareS (fun s => (TableOk s ∧ GroupOk pre s (hd, fe)) ∧ ∀ v ∈ extra, Bound s (goalsBinds hd) v)
      (do
        let (inner, feI) ← trElts n [] [] [] g
        let feO := addCertain fe extra
        let outFe := addCertain (fe ++ feI.filter fun p => !feO.has p.1) extra
        let shared := feI.filter fun p => feO.has p.1
        let certain := (shared.filter (·.2 == tt)).map (·.1)
        let hd' := hd ++ guards fe certain
        let maybe := shared.filter fun p => !((List.lookup p.1 feI).all (· == tt))
        if maybe.isEmpty then return (hd' ++ [.within slot (orderGoals inner)], outFe)
        else unionCore (fun gs => [.within slot (orderGoals gs)]) feO pre hd' [(inner, feI)] : TM (List Goal × FEnv))
      (GroupOk pre) := by
  have hG : ∀ s t, Grows s t → ((TableOk s ∧ GroupOk pre s (hd, fe)) ∧ ∀ v ∈ extra, Bound s (goalsBinds hd) v) →
      ((TableOk t ∧ GroupOk pre t (hd, fe)) ∧ ∀ v ∈ extra, Bound t (goalsBinds hd) v) :=
    fun s t hg h => ⟨baseGrows s t hg h.1, fun v hv => (h.2 v hv).grows hg⟩
  refine HoareS.bind (ih.alone hG (fun s h => h.1.1) g) fun q => ?_
  obtain ⟨inner, feI⟩ := q
  dsimp only
  generalize hgd : guards fe _ = gd
  have hdOk : ∀ s, GroupOk pre s (hd, fe) → GroupOk pre s (hd ++ gd, fe) := fun s h => by
    rw [← hgd]; exact h.add (guards_ok h.env _).cover
  have bw : ∀ gs, goalsBinds gs ⊆ goalsBinds [.within slot (orderGoals gs)] := fun gs v hv => by
    simp only [goalsBinds, goalBinds, List.append_nil, List.mem_append]
    exact Or.inr ((goalsBinds_order gs v).mpr hv)
  split
  · refine HoareS.pure _ fun s h => ?_
    have h1 := hdOk s h.2.1.2
    have hc : Cover (goalsBinds pre ++ goalsBinds (hd ++ gd)) [.within slot (orderGoals inner)] :=
      Cover.within slot inner (fun v hv => List.mem_append_right _ (by
        rw [goalsBinds_append]; exact List.mem_append_left _ (hsl hv))) (h.1.cover.mono (by simp [goalsBinds]))
    have h2 := h1.add hc
    refine ⟨h2.cover, addCertain_ok _ (h2.env.append ((h.1.env.sub fun p hp => (List.mem_filter.mp hp).1).mono ?_))
      fun v hv => (h.2.2 v hv).sub fun w hw => ?_⟩
    · intro w hw
      dsimp only
      rw [goalsBinds_append]
      exact List.mem_append_right _ (List.mem_append_right _ (bw inner (by simpa [goalsBinds] using hw)))
    · rw [goalsBinds_append, goalsBinds_append]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hw))
  · rename_i hne
    have hm : ∃ r ∈ [(inner, feI)], ∃ v f, List.lookup v r.2 = some f ∧ (f == tt) = false ∧
        (addCertain fe extra).has v = true := by
      rw [Bool.not_eq_true, List.isEmpty_eq_false_iff_exists_mem] at hne
      obtain ⟨p, hp⟩ := hne
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
      cases hl : List.lookup p.1 feI with
      | none => rw [hl] at h2; simp at h2
      | some f => rw [hl] at h2; exact ⟨_, List.mem_singleton.mpr rfl, p.1, f, hl, by simpa using h2, (List.mem_filter.mp h1).2⟩
    refine HoareS.post (unionCore_ok (F := fun s => GroupOk [] s (inner, feI) ∧ (TableOk s ∧ GroupOk pre s (hd, fe)) ∧
      ∀ v ∈ extra, Bound s (goalsBinds hd) v) (fun s t hg h => ⟨h.1.grows s t hg, hG s t hg h.2⟩) _ ⟨bw, fun P gs h1 h2 =>
        Cover.within slot gs (fun v hv => h1 (by rw [goalsBinds_append]; exact List.mem_append_left _ (hsl hv))) h2⟩ hp
      (Or.inr hm) (fun s h => ?_) (fun s h r hr => ?_) (Or.inr fun s h r hr => ?_)) fun _ _ h => h.1
    · have h1 := hdOk s h.2.1.2
      refine ⟨h1.cover, addCertain_ok _ h1.env fun v hv => (h.2.2 v hv).sub fun w hw => ?_⟩
      rw [goalsBinds_append]; exact List.mem_append_right _ (List.mem_append_left _ hw)
    · simp at hr; subst hr; exact h.1.weaken
    · simp at hr; subst hr; exact h.1

theorem trElt_graph {n : Nat} (ih : SOk n) (fe : FEnv) (own : List String) (pre acc : List Goal) (nd : Node) (g : List Elt)
    (sp : Span) (hp : Cover [] pre) :
    HoareS (fun s => TableOk s ∧ GroupOk pre s (acc, fe)) (trElt (n + 1) fe own pre acc (.graph nd g sp)) (GroupOk pre) := by
  simp only [trElt]
  refine HoareS.bind (Q := fun s (q : List Goal × Slot × List String) => (TableOk s ∧ GroupOk pre s (acc, fe)) ∧
      slotVars q.2.1 ⊆ goalsBinds q.1 ∧ GroupOk pre s (q.1, fe) ∧ ∀ v ∈ q.2.2, Bound s (goalsBinds q.1) v) ?_ fun q => ?_
  · cases nd with
    | lit l sp' => exact HoareS.pure _ fun s h => ⟨h, by simp [slotVars], h.2.add (Cover.failG _), by simp⟩
    | iri i sp' =>
      dsimp only
      refine HoareS.bind (((HoareS.of (Hoare.iriId i)).frame (pres_iriId i) baseGrows).pre fun s h => ⟨trivial, h⟩)
        fun c => HoareS.pure _ fun s h => ⟨h.2, ?_⟩
      exact ⟨by simp [slotVars], h.2.2.add (elGoal_cover _ (.const c) rfl).1, by simp⟩
    | var v sp' =>
      dsimp only
      refine HoareS.bind (HoareS.varOf' baseGrows v) fun x => HoareS.pure _ fun s h => ⟨h.2, ?_⟩
      have e : [elGoal (.var x), ofGoal (.var x) metaContext] = [elGoal (.var x)] ++ [ofGoal (.var x) metaContext] := rfl
      have hx : x ∈ goalsBinds (acc ++ guards fe [v] ++ [elGoal (.var x), ofGoal (.var x) metaContext]) := by
        rw [goalsBinds_append, e, goalsBinds_append]
        exact List.mem_append_right _ (List.mem_append_left _ ((elGoal_cover [] (.var x) rfl).2 (by simp [termVars])))
      refine ⟨fun w hw => ?_, ?_, fun w hw => ?_⟩
      · simp [slotVars] at hw; subst hw; exact hx
      · refine (h.2.2.add (guards_ok h.2.2.env _).cover).add ?_
        rw [e]
        exact (elGoal_cover _ (.var x) rfl).1.append (ofGoal_cover _ (.var x) metaContext trivial).1
      · simp at hw; subst hw; exact ⟨x, h.1, hx⟩
  · obtain ⟨hd, slot, extra⟩ := q
    refine HoareS.use fun s0 h0 => ?_
    exact (graph_rest ih fe pre hd slot extra g hp h0.2.1).pre fun s h => ⟨⟨h.1.1, h.2.2.1⟩, h.2.2.2⟩

theorem elt_step {n : Nat} (ih : SOk n) : EOk (n + 1) := by
  intro fe own pre acc e hp
  cases e with
  | filter x => simp only [trElt]; exact HoareS.pure _ fun s h => h.2
  | triple s p o => exact (trElt_triple n fe own pre acc s p o).pre fun s h => h.2
  | union brs => exact trElt_union ih fe own pre acc brs hp
  | optional g sp => exact trElt_optional ih fe own pre acc g sp hp
  | minus g sp => exact trElt_minus ih fe own pre acc g sp
  | graph nd g sp => exact trElt_graph ih fe own pre acc nd g sp hp

/-! ## Filters -/

theorem argOf_grows {s t : TS} {fe : FEnv} {V : List Nat} (hg : Grows s t) (h : EnvOk s fe V) :
    fe.flatMap (argOf t) = fe.flatMap (argOf s) := by
  have : ∀ l : FEnv, (∀ p ∈ l, p ∈ fe) → l.flatMap (argOf t) = l.flatMap (argOf s) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro hl
      obtain ⟨_, _, x, h3, _⟩ := h p (hl p (by simp))
      rw [List.flatMap_cons, List.flatMap_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      simp [argOf, h3, lookup_of_prefix _ hg.vars h3]
  exact this fe fun _ h => h

theorem AtomEnv.grows {s t : TS} {fe : FEnv} {V : List Nat} {j : Nat} (hg : Grows s t) (h : EnvOk s fe V)
    (ha : AtomEnv s fe j) : AtomEnv t fe j := by
  obtain ⟨k, args, h1, h2, h3⟩ := ha
  refine ⟨k, args, ?_, h2, by rw [argOf_grows hg h]; exact h3⟩
  obtain ⟨r, hr⟩ := hg.atoms
  rw [← Array.getElem?_toList] at h1 ⊢
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h1
  rw [← hr, List.getElem?_append_left hlt]; exact h1

theorem atomsAll_mono {A B : Nat → Prop} (h : ∀ j, A j → B j) : ∀ e : Frontend.Expr, e.atomsAll A → e.atomsAll B
  | .cmp .., _ | .bound _, _ | .lit _, _ => trivial
  | .atom j, hj => h j hj
  | .not e, he => atomsAll_mono h e he
  | .and a b, hab | .or a b, hab => ⟨atomsAll_mono h a hab.1, atomsAll_mono h b hab.2⟩

/-- A precondition strengthened by a fact of the first state that stays true. -/
theorem HoareS.useAt {α : Type} {P : TS → Prop} {m : TM α} {Q : TS → α → Prop}
    (h : ∀ s0, P s0 → ∃ G : TS → Prop, G s0 ∧ HoareS (fun s => P s ∧ G s) m Q) : HoareS P m Q := fun env s hs hp => by
  obtain ⟨G, g, h⟩ := h s hp; exact h env s hs ⟨hp, g⟩

theorem trExpr_exists {n : Nat} (ih : SOk n) (fe : FEnv) (pre base : List Goal) (neg : Bool) (g0 : List Elt) (sp : Span)
    (hp : Cover [] pre) :
    HoareS (fun s => TableOk s ∧ GroupOk pre s (base, fe)) (trExpr (n + 1) fe pre base (.exists neg g0 sp))
      (fun s x => x.atomsAll (AtomEnv s fe)) := by
  refine HoareS.useAt fun s0 h0 => ⟨fun s => fe.flatMap (argOf s) = fe.flatMap (argOf s0) ∧
    EnvOk s fe (tvars (fe.flatMap (argOf s0))), ⟨rfl, (envArgs_ok h0.2.env).2.2⟩, ?_⟩
  have hL := (envArgs_ok h0.2.env).2.1
  generalize fe.flatMap (argOf s0) = L at hL ⊢
  have hG : ∀ s t, Grows s t → ((TableOk s ∧ GroupOk pre s (base, fe)) ∧ fe.flatMap (argOf s) = L ∧ EnvOk s fe (tvars L)) →
      ((TableOk t ∧ GroupOk pre t (base, fe)) ∧ fe.flatMap (argOf t) = L ∧ EnvOk t fe (tvars L)) := fun s t hg h =>
    ⟨baseGrows s t hg h.1, by rw [argOf_grows hg h.2.2]; exact h.2.1, h.2.2.grows hg⟩
  simp only [trExpr]
  generalize dropOptionals g0 = g
  -- the atom that stands for a Call over the variables the environment carries
  have tail : ∀ call : Goal, HoareS (fun s => (∃ j a, call = callDef j a ∧ (∀ t ∈ a, NoFn t) ∧ tvars a ⊆ tvars L) ∧
        fe.flatMap (argOf s) = L)
      (do let a ← modifyGet fun st : TS => (st.atoms.size, { st with atoms := st.atoms.push call })
          pure (if neg = true then (Frontend.Expr.atom a).not else Frontend.Expr.atom a) : TM Frontend.Expr)
      (fun s x => x.atomsAll (AtomEnv s fe)) := by
    intro call
    refine HoareS.bind (Q := fun s j => AtomEnv s fe j) (fun env s hs h => ⟨hs, ?_⟩) fun j => HoareS.pure _ fun s h => ?_
    · obtain ⟨⟨k, a, e, h1, h2⟩, h3⟩ := h
      refine ⟨k, a, ?_, h1, ?_⟩
      · show (s.atoms.push call)[s.atoms.size]? = _
        rw [Array.getElem?_push_size, e]
      · show tvars a ⊆ tvars (fe.flatMap (argOf s))
        rw [h3]; exact h2
    · cases neg <;> exact h
  split
  · generalize hs : sharedVars fe g = vs
    have hsh : ∀ v ∈ vs, fe.has v = true := fun v hv => by rw [← hs] at hv; exact mem_shared hv
    refine HoareS.bind (envArgsOf_ok hG vs (fun s h => h.2.2) hsh) fun a => ?_
    have hK := fun s t hg (h : ((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ tvars L ∧ EnvOk s (fe.pick vs) (tvars a)) ∧
        (TableOk s ∧ GroupOk pre s (base, fe)) ∧ fe.flatMap (argOf s) = L ∧ EnvOk s fe (tvars L)) =>
      And.intro (And.intro h.1.1 (And.intro h.1.2.1 (h.1.2.2.grows hg))) (hG s t hg h.2)
    refine HoareS.bind (HoareS.newDef' hK _ _ fun s h c hc => ?_) fun left => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ClauseOk.closeWith h.1.1 hp h.2.1.2.cover fun w hw => hL (h.1.2.1 hw)
    refine HoareS.use fun s1 h1 => ?_
    have ha := h1.1.1
    have hb : goalsBinds [callDef left a] = tvars a := binds_callDef left a
    refine HoareS.bind (((ih (fe.pick vs) vs [callDef left a] g (Cover.callDef _ _ _ ha)).frame
      ((pres_translator n).2.2 _ _ _ _) hK).pre fun s h => ⟨⟨h.2.1.1, by rw [hb]; exact h.1.2.2⟩, h⟩) fun q => ?_
    refine HoareS.bind (HoareS.newDef' (fun s t hg h => And.intro (h.1.grows s t hg) (hK s t hg h.2)) _ _ fun s h c hc => ?_)
      fun j => HoareS.bind (HoareS.pure _ fun s h => ⟨⟨j, a, rfl, ha, h.2.1.2.1⟩, h.2.2.2.1⟩) tail
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have e : callDef left a :: q.1 = [callDef left a] ++ q.1 := rfl
    rw [e]
    exact ClauseOk.of_cover ha ((Cover.callDef _ _ _ ha).append (h.1.cover.mono (by simp))) fun w hw => by
      rw [goalsBinds_append, hb]; exact List.mem_append_left _ hw
  · refine HoareS.bind (ih.alone hG (fun s h => h.1.1) g) fun q => ?_
    have hK := fun s t hg (h : GroupOk [] s q ∧ (TableOk s ∧ GroupOk pre s (base, fe)) ∧ fe.flatMap (argOf s) = L ∧
      EnvOk s fe (tvars L)) => And.intro (h.1.grows s t hg) (hG s t hg h.2)
    have ha := valArgs_ok hK ((sharedBound fe g).filter q.2.has) (goalsBinds q.1) fun s h v hv => by
      simpa [goalsBinds] using h.1.env.bound (List.mem_filter.mp hv).2
    have hb := valArgs_ok hK ((sharedBound fe g).filter q.2.has) (tvars L) fun s h v hv =>
      h.2.2.2.bound (mem_shared (List.mem_filter.mp hv).1)
    have hab : HoareS (fun s => GroupOk [] s q ∧ (TableOk s ∧ GroupOk pre s (base, fe)) ∧ fe.flatMap (argOf s) = L ∧
        EnvOk s fe (tvars L)) (valArgs ((sharedBound fe g).filter q.2.has))
        (fun s a => (((∀ t ∈ a, NoFn t) ∧ tvars a ⊆ goalsBinds q.1) ∧ tvars a ⊆ tvars L) ∧
          GroupOk [] s q ∧ (TableOk s ∧ GroupOk pre s (base, fe)) ∧ fe.flatMap (argOf s) = L ∧ EnvOk s fe (tvars L)) :=
      fun env s hs h => ⟨(ha env s hs h).1, ⟨(ha env s hs h).2, (hb env s hs h).2.2⟩, hK _ _ (pres_valArgs _ env s) h⟩
    refine HoareS.bind hab fun a => ?_
    refine HoareS.bind (HoareS.newDef' (fun s t hg h => And.intro h.1 (hK s t hg h.2)) _ _ fun s h c hc => ?_)
      fun j => HoareS.bind (HoareS.pure _ fun s h => ⟨⟨j, a, rfl, h.1.1.1, h.1.2⟩, h.2.2.2.1⟩) tail
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    exact ClauseOk.of_cover h.1.1.1 h.2.1.cover h.1.1.2

theorem opOf_ok (F : TS → Prop) : ∀ nd : Node, HoareS F (opOf nd) (fun _ _ => True)
  | .var v _ => by
    unfold opOf
    exact HoareS.bind ((HoareS.varOf v).pre fun _ _ => trivial) fun x => HoareS.pure _ fun _ _ => trivial
  | .iri i _ => by
    unfold opOf
    exact HoareS.bind ((HoareS.of (Hoare.iriId i)).pre fun _ _ => trivial) fun x => HoareS.pure _ fun _ _ => trivial
  | .lit l _ => by unfold opOf; exact HoareS.pure _ fun _ _ => trivial

theorem expr_step {n : Nat} (ih : SOk n) (ihx : XOk n) : XOk (n + 1) := by
  intro fe pre base e hp
  have two : ∀ (a b : Sparql.Expr) (f : Frontend.Expr → Frontend.Expr → Frontend.Expr),
      (∀ A x y, x.atomsAll A → y.atomsAll A → (f x y).atomsAll A) →
      HoareS (fun s => TableOk s ∧ GroupOk pre s (base, fe))
      (do let x ← trExpr n fe pre base a; let y ← trExpr n fe pre base b; pure (f x y))
      (fun s q => q.atomsAll (AtomEnv s fe)) := by
    intro a b f hf
    refine HoareS.bind (((ihx fe pre base a hp).frame ((pres_translator n).1 _ _ _ _) baseGrows).pre fun s h => ⟨h, h⟩) fun x => ?_
    refine HoareS.bind (((ihx fe pre base b hp).frame ((pres_translator n).1 _ _ _ _)
      (F := fun s => x.atomsAll (AtomEnv s fe) ∧ TableOk s ∧ GroupOk pre s (base, fe)) fun s t hg h =>
        ⟨atomsAll_mono (fun j => AtomEnv.grows hg h.2.2.env) x h.1, baseGrows s t hg h.2⟩).pre fun s h => ⟨h.2, h⟩) fun y =>
      HoareS.pure _ fun s h => hf _ x y h.2.1 h.1
  cases e with
  | or a b => simp only [trExpr]; exact two a b .or fun _ _ _ h1 h2 => ⟨h1, h2⟩
  | and a b => simp only [trExpr]; exact two a b .and fun _ _ _ h1 h2 => ⟨h1, h2⟩
  | not e => simp only [trExpr]; exact HoareS.bind (ihx fe pre base e hp) fun x => HoareS.pure _ fun s h => h
  | cmp op a b sp =>
    simp only [trExpr]
    exact HoareS.bind (opOf_ok _ a) fun x => HoareS.bind (opOf_ok _ b) fun y => HoareS.pure _ fun s _ => trivial
  | bound v sp =>
    simp only [trExpr]
    exact HoareS.bind ((HoareS.varOf v).pre fun _ _ => trivial) fun x => HoareS.pure _ fun s _ => trivial
  | «exists» neg g sp => exact trExpr_exists ih fe pre base neg g sp hp

/-! ## Groups -/

theorem lookup_none_of_gone {sub : List (String × Nat)} {v : String} (h : (sub.map (·.1)).contains v = false) :
    List.lookup v sub = none := by
  cases hl : List.lookup v sub with
  | none => rfl
  | some x =>
    have : v ∈ sub.map (·.1) := List.mem_map.mpr ⟨_, lookup_mem _ _ _ hl, rfl⟩
    simp only [List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact absurd this h

/-- One way to bind the maybe-unbound variables of an element. -/
theorem way_ok {n : Nat} (ihe : EOk n) (fe : FEnv) (own : List String) (pre acc : List Goal) (e : Elt) (aj : Nat)
    (test : String → Bool) (c : List (String × Nat) × List Goal)
    (h2 : ∀ g ∈ c.2, ∃ f v b, (v, f) ∈ fe ∧ (f == tt) = false ∧ (b = tt ∨ b = ff) ∧ g = .call Eval.Builtin.eq [f, b]) :
    HoareS (fun s => TableOk s ∧ GroupOk pre s (acc, fe))
      (do let a ← envArgsSub c.1 fe
          trElt n ((fe.filter fun p => !(c.1.map (·.1)).contains p.1).map fun p => if test p.1 = true then (p.1, tt) else p)
            own [] (callDef aj a :: c.2) e)
      (fun s r => GroupOk [] s r ∧ TableOk s ∧ GroupOk pre s (acc, fe)) := by
  refine HoareS.use fun s0 h0 => ?_
  refine HoareS.bind (envArgsSub_ok baseGrows c.1 fe fun p hp => (h0.2.env p hp).1) fun a => ?_
  refine ((ihe _ own [] _ e (Cover.nil _)).frame ((pres_translator n).2.1 _ _ _ _ _) baseGrows).pre fun s h => ⟨⟨h.2.1, ?_⟩, h.2⟩
  obtain ⟨⟨a1, a2⟩, _, g⟩ := h
  have e0 : callDef aj a :: c.2 = [callDef aj a] ++ c.2 := rfl
  have hin : ∀ w ∈ tvars a, w ∈ goalsBinds [] ++ goalsBinds (callDef aj a :: c.2) := fun w hw => by
    rw [e0, goalsBinds_append, binds_callDef]; exact List.mem_append_right _ (List.mem_append_left _ hw)
  refine ⟨?_, fun p hp' => ?_⟩
  · dsimp only
    rw [e0]
    refine (Cover.callDef _ _ _ a1).append (Each.cover fun x hx => ?_)
    obtain ⟨f, v, b, m, hf, hb, rfl⟩ := h2 x hx
    have hfa := (a2 _ m).1 hf
    have nb : NoFn b := by rcases hb with rfl | rfl <;> trivial
    have vb : termVars b = [] := by rcases hb with rfl | rfl <;> rfl
    refine Cover.cmp _ (by decide) f b (a1 _ hfa) nb fun w hw => ?_
    rw [vb, List.append_nil] at hw
    rw [binds_callDef]; exact List.mem_append_right _ (mem_tvars hfa hw)
  · obtain ⟨q, hq, eq⟩ := List.mem_map.mp hp'
    obtain ⟨hq, hgone⟩ := List.mem_filter.mp hq
    obtain ⟨x, h3, h4⟩ := (a2 q hq).2 (lookup_none_of_gone (by simpa using hgone))
    have hx := hin x (mem_tvars h4 (by simp [termVars]))
    split at eq
    · subst eq; exact ⟨trivial, by simp [tt, termVars], x, h3, hx⟩
    · subst eq
      refine ⟨(g.env q hq).1, fun w hw => ?_, x, h3, hx⟩
      cases hf : (q.2 == tt) with
      | true => rw [eq_of_beq hf] at hw; simp [tt, termVars] at hw
      | false => exact hin w (mem_tvars ((a2 q hq).1 hf) hw)

theorem GroupOk.sub {pr pre : List Goal} {s : TS} {r : List Goal × FEnv} (h : GroupOk pr s r)
    (hs : goalsBinds pr ⊆ goalsBinds pre) : GroupOk pre s r :=
  ⟨h.cover.mono hs, h.env.mono fun v hv => by
    simp only [List.mem_append] at hv ⊢; exact hv.imp (hs ·) id⟩

/-- What the loop over the elements of a group keeps: the third component is the goals that
bind the outside variables, `pre` or nothing. -/
def EltsInv (pre : List Goal) (s : TS) (r : List Goal × FEnv × List Goal) : Prop :=
  (Cover [] r.2.2 ∧ goalsBinds r.2.2 ⊆ goalsBinds pre) ∧ TableOk s ∧ GroupOk r.2.2 s (r.1, r.2.1)

theorem elts_step {n : Nat} (ihe : EOk n) (ihx : XOk n) : SOk (n + 1) := by
  intro fe0 own pre es hp
  simp only [trElts]
  refine HoareS.bind (Q := EltsInv pre) ?_ fun r => ?_
  · refine HoareS.pre (HoareS.forIn (Inv := EltsInv pre) _ es.zipIdx ([], fe0, pre) ?_)
      fun s h => And.intro ⟨hp, fun _ h => h⟩ ⟨h.1, ⟨Cover.nil _, by simpa [goalsBinds] using h.2⟩⟩
    rintro ⟨e, i⟩ _ ⟨acc, fe, pr⟩
    dsimp only
    -- an element that is not a filter
    have main : HoareS (fun s => EltsInv pre s (acc, fe, pr))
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
        (fun s r => EltsInv pre s (stepVal r)) := by
      refine HoareS.use fun s00 h00 => ?_
      obtain ⟨hpr, hsub⟩ := h00.1
      refine HoareS.pre (P := fun s => TableOk s ∧ GroupOk pr s (acc, fe)) ?_ fun s h => h.2
      split
      · exact HoareS.bind (((ihe fe _ pr acc e hpr).frame ((pres_translator n).2.1 _ _ _ _ _) baseGrows).pre
          fun s h => ⟨h, h⟩) fun x => HoareS.pure _ fun s h => ⟨⟨hpr, hsub⟩, h.2.1, h.1⟩
      · refine HoareS.bind (envArgs_hoare baseGrows fun s h => h.2.env) fun args => ?_
        refine HoareS.bind (HoareS.newDef' (fun s t hg h => And.intro (And.intro h.1.1 (And.intro h.1.2.1 (h.1.2.2.grows hg)))
          (baseGrows s t hg h.2)) _ _ fun s h c hc => ?_) fun aj => ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          exact ClauseOk.closeWith h.1.1 hpr h.2.2.cover h.1.2.1
        refine HoareS.bind ((withFresh_ok baseGrows _).pre fun s h => h.2) fun ps => ?_
        refine HoareS.use fun s0 h0 => ?_
        have hps := h0.1
        refine HoareS.bind (HoareS.pre (HoareS.mapM' (R := GroupOk []) (F := fun s => TableOk s ∧ GroupOk pr s (acc, fe))
          (fun b s t hg h => h.grows s t hg) _ (fun c => Preserves.bind (pres_envArgsSub _ _) fun _ => (pres_translator n).2.1 _ _ _ _ _)
          (presence ps) fun c hc => ?_) fun s h => h.2) fun rs => ?_
        · refine way_ok ihe fe _ pr acc e aj _ c fun g hg => ?_
          obtain ⟨q, hq, b, hb, eq⟩ := (presence_ok ps c hc).2 g hg
          obtain ⟨m1, m2⟩ := List.mem_filter.mp (hps q hq)
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at m2
          exact ⟨_, _, b, m1, m2.1, hb, eq⟩
        · refine HoareS.bind (unionCore_ok (F := fun s => (∀ b ∈ rs, GroupOk [] s b) ∧ TableOk s ∧ GroupOk pr s (acc, fe))
            (fun s t hg h => ⟨fun b hb => (h.1 b hb).grows s t hg, baseGrows s t hg h.2⟩) id
            ⟨fun _ _ h => h, fun _ _ _ h => h⟩ (Cover.nil _) (Or.inl fun _ h => h) (fun s _ => ⟨Cover.nil _, by simp [EnvOk]⟩)
            (fun s h => h.1) (Or.inl rfl)) fun x => HoareS.pure _ fun s h => ⟨⟨Cover.nil _, List.nil_subset (goalsBinds pre)⟩, h.2.2.1, h.1⟩
    cases e with
    | filter x => exact HoareS.pure _ fun s h => h
    | triple s p o => exact main
    | union brs => exact main
    | optional g sp => exact main
    | minus g sp => exact main
    | graph nd g sp => exact main
  · obtain ⟨acc, fe, pr⟩ := r
    dsimp only
    refine HoareS.use fun s00 h00 => ?_
    obtain ⟨hpr, hsub⟩ := h00.1
    refine HoareS.pre (P := fun s => TableOk s ∧ GroupOk pr s (acc, fe)) ?_ fun s h => h.2
    refine HoareS.bind (Q := fun s (φ : Option Frontend.Expr) => (∀ e, φ = some e → e.atomsAll (AtomEnv s fe)) ∧
      TableOk s ∧ GroupOk pr s (acc, fe)) ?_ fun φ => ?_
    · refine HoareS.pre (HoareS.forIn (Inv := fun s (φ : Option Frontend.Expr) => (∀ e, φ = some e → e.atomsAll (AtomEnv s fe)) ∧
        TableOk s ∧ GroupOk pr s (acc, fe)) _ es none ?_) fun s h => And.intro (by simp) h
      intro e _ φ
      cases e with
      | filter x =>
        dsimp only
        refine HoareS.bind (((ihx fe pr acc x hpr).frame ((pres_translator n).1 _ _ _ _)
          (F := fun s => (∀ e, φ = some e → e.atomsAll (AtomEnv s fe)) ∧ TableOk s ∧ GroupOk pr s (acc, fe))
          fun s t hg h => ⟨fun e he => atomsAll_mono (fun j => AtomEnv.grows hg h.2.2.env) e (h.1 e he), baseGrows s t hg h.2⟩).pre
          fun s h => ⟨h.2, h⟩) fun y => HoareS.pure _ fun s h => ⟨fun e he => ?_, h.2.2⟩
        cases φ with
        | none => cases he; exact h.1
        | some p => cases he; exact ⟨h.2.1 p rfl, h.1⟩
      | triple s p o => exact HoareS.pure _ fun s h => h
      | union brs => exact HoareS.pure _ fun s h => h
      | optional g sp => exact HoareS.pure _ fun s h => h
      | minus g sp => exact HoareS.pure _ fun s h => h
      | graph nd g sp => exact HoareS.pure _ fun s h => h
    · refine HoareS.bind (Q := fun s gs => GroupOk pr s (gs, fe)) (fun env s hs h => ?_) fun gs => HoareS.pure _ fun s h => (h.sub hsub).order
      obtain ⟨h1, h2, h3⟩ := finishFilter_ok hpr h.2.2.cover φ env s hs h.2.2.env h.2.1 h.1
      exact ⟨h1, h2, h3⟩

/-! ## The translator -/

/-- Every filter, element and group the translator makes is covered, whatever the fuel. -/
theorem translator_ok : ∀ n, XOk n ∧ EOk n ∧ SOk n
  | 0 => by
    refine ⟨fun fe pre base e hp => ?_, fun fe own pre acc e hp => ?_, fun fe own pre es hp => ?_⟩
    · rw [trExpr]; exact HoareS.pure _ fun s _ => trivial
    · rw [trElt]; exact HoareS.pure _ fun s h => h.2.add (Cover.failG _)
    · rw [trElts]; exact HoareS.pure _ fun s h => ⟨Cover.failG _, h.2.mono (by simp)⟩
  | n + 1 =>
    have ⟨hx, he, hs⟩ := translator_ok n
    ⟨expr_step hs hx, elt_step hs, elts_step he hx⟩

/-- The definitions of a query's pattern are all fine: each head and body lowers, the body is
ordered safe and binds the head. -/
theorem trElts_query_ok (n : Nat) (env : Env) (es : List Elt) :
    DefsOk (((trElts n [] [] [] es).run env).run {}).2 ∧
    GroupOk [] (((trElts n [] [] [] es).run env).run {}).2 (((trElts n [] [] [] es).run env).run {}).1 :=
  (translator_ok n).2.2 [] [] [] es (Cover.nil _) env {} (by intro d hd; simp at hd) ⟨by simp [TableOk], by simp [EnvOk]⟩

end Metastrudel.Frontend.Sparql
