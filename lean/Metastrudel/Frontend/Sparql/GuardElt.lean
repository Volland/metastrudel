import Metastrudel.Frontend.Sparql.GuardUnionCore
import Metastrudel.Frontend.Sparql.GuardStatic

/-!
# Every element is guarded

`add-query-frontends-proofs` 1.4. `TSpec n`: a group translated with fuel `n` is guarded, and its
environment binds for certain what its pattern does. From it, each element keeps a group guarded.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend
open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-! ## What a group promises -/

structure TP (w0 w : W) (pre : List Goal) (fe0 : FEnv) (cert scope : List String) (r : List Goal × FEnv) : Prop where
  gr : GR w pre r.1 r.2
  sure : ∀ v, List.lookup v fe0 = some tt → List.lookup v r.2 = some tt
  flg : ∀ v b, List.lookup v fe0 = some (.var b) → v ∉ scope → ∃ b', List.lookup v r.2 = some (.var b')
  cert : ∀ v ∈ cert, List.lookup v r.2 = some tt
  new : ∀ v, r.2.has v = true → fe0.has v = true ∨ v ∈ scope
  lo : ∀ v b, List.lookup v r.2 = some (.var b) → List.lookup v fe0 = none → w0.s.next ≤ b

/-- The variables `fe` may leave unbound are in `M`. -/
def FlagsIn (fe : FEnv) (M : List String) : Prop := ∀ v b, List.lookup v fe = some (.var b) → v ∈ M

def TSpec (env : Env) (n : Nat) : Prop := ∀ (w : W) (fe0 : FEnv) (own : List String) (pre : List Goal) (es : List Elt) (mu : List String),
  w.Ok → needG es ≤ n → FeOk w fe0 → On w.sig (kap w fe0) pre pre → Vs w fe0 pre → Cov w fe0 pre → FlagsIn fe0 mu →
  AbsOk mu (patG es) →
    Run env w (trElts n fe0 own pre es) fun w1 r => TP w w1 pre fe0 (es.flatMap certE) (es.flatMap scopeE) r

theorem TSpec.alone {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) (own : List String) {g : List Elt} {mu : List String}
    (hn : needG g ≤ n) (ho : AbsOk mu (patG g)) :
    Run env w (trElts n [] own [] g) fun w1 r => TP w w1 [] [] (g.flatMap certE) (g.flatMap scopeE) r :=
  ih w [] own [] g [] hw hn (FeOk.nil w) On.nil Vs.nil (by intro v b x h; simp at h) (by intro v b h; simp at h)
    (AbsOk.anti _ (by simp) ho)

theorem needG_le : ∀ {gs : List (List Elt)} {g : List Elt}, g ∈ gs → needG g ≤ needGs gs
  | x :: gs, g, h => by
    unfold needGs
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (needG_le h) (Nat.le_max_right _ _)

theorem FeOk.flag {w : W} {fe : FEnv} (hf : FeOk w fe) {v : String} {f : QTerm} (l : List.lookup v fe = some f) :
    f = tt ∨ ∃ b, f = .var b := by
  obtain ⟨_, _, h | ⟨b, h, _⟩⟩ := hf.look l
  · exact Or.inl h
  · exact Or.inr ⟨b, h⟩

/-! ## Variable lists as arguments -/

theorem Run.valArgs {w : W} (hw : w.Ok) (vs : List String) : Run env w (valArgs vs) fun w1 a =>
    a = vs.map (fun v => .var (valOf w1.s v)) ∧ ∀ v ∈ vs, ∃ x, Named w1 v x := by
  unfold Sparql.valArgs
  have := Run.mapM (env := env) (fun v => (do return .var (← Sparql.varOf v) : TM QTerm))
    (fun d w1 bs => w1.Ok ∧ bs = d.map (fun v => .var (valOf w1.s v)) ∧ ∀ v ∈ d, ∃ x, Named w1 v x) vs [] w [] hw ⟨hw, by simp, by simp⟩ (by
      intro w1 d v bs h1 le1 _ hi
      refine Run.bind (Run.varOf h1 v) fun w2 x h2 le2 n => Run.pure h2 _ ⟨h2, ?_, fun u hu => ?_⟩
      · rw [hi.2.1, List.map_append]
        congr 1
        · refine List.map_congr_left fun u hu => ?_
          obtain ⟨y, m⟩ := hi.2.2 u hu
          rw [m.val, (m.le le2).val]
        · simp [n.val]
      · rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨y, m⟩ := hi.2.2 u hu; exact ⟨y, m.le le2⟩
        · simp at hu; subst hu; exact ⟨x, n⟩)
  exact this.post fun w1 a _ _ h => by simpa using h.2

theorem lookup_pick (fe : FEnv) (v : String) : ∀ s : List String, List.lookup v (fe.pick s) = if v ∈ s then List.lookup v fe else none
  | [] => by simp [FEnv.pick]
  | u :: s => by
    have ih := lookup_pick fe v s
    unfold FEnv.pick at ih ⊢
    rw [List.filterMap_cons]
    by_cases e : v = u
    · subst e
      cases l : List.lookup v fe with
      | none => simp only [Option.map_none]; rw [ih, l]; simp
      | some f => simp [List.lookup]
    · have : (if v ∈ u :: s then List.lookup v fe else none) = if v ∈ s then List.lookup v fe else none := by simp [e]
      rw [this]
      cases l : List.lookup u fe with
      | none => simp only [Option.map_none]; exact ih
      | some f => simp only [Option.map_some, List.lookup, beq_false_of_ne e]; exact ih

theorem pick_keys (fe : FEnv) : ∀ s : List String, (∀ v ∈ s, fe.has v = true) → (fe.pick s).map (·.1) = s
  | [], _ => rfl
  | u :: s, h => by
    have ih := pick_keys fe s fun v hv => h v (List.mem_cons_of_mem _ hv)
    obtain ⟨f, l⟩ := has_iff.mp (h u (by simp))
    unfold FEnv.pick at ih ⊢
    rw [List.filterMap_cons, l]; simp [ih]

theorem FeOk.pick {w : W} {fe : FEnv} (hf : FeOk w fe) {s : List String} (h : ∀ v ∈ s, fe.has v = true) (hs : s.Nodup) :
    FeOk w (fe.pick s) := by
  refine ⟨by rw [pick_keys fe s h]; exact hs, fun p hp => ?_⟩
  obtain ⟨v, hv, e⟩ := List.mem_filterMap.mp hp
  obtain ⟨f, l⟩ := has_iff.mp (h v hv)
  rw [l] at e; simp at e; subst e
  exact hf.ent _ (lookup_mem _ _ _ l)

theorem Run.envArgsOf {w : W} (hw : w.Ok) {fe : FEnv} (hf : FeOk w fe) (s : List String) (h : ∀ v ∈ s, fe.has v = true) :
    Run env w (envArgsOf fe s) fun _ a => a = (pairs w.s (fe.pick s)).map (·.2) := by
  unfold Sparql.envArgsOf
  refine Run.bind (Q := fun _ a => a = (pairs w.s (fe.pick s)).map (·.2)) ?_ fun w1 a h1 _ e => Run.pure h1 _ e
  refine Run.forIn _ (fun d _ (r : List QTerm) => r = (pairs w.s (fe.pick d)).map (·.2)) s [] w _ hw rfl ?_
  intro w1 d v r h1 le1 hd hi
  obtain ⟨tl, hd⟩ := hd
  obtain ⟨f, l⟩ := has_iff.mp (h v (by rw [show s = [] ++ s from rfl, hd]; simp))
  obtain ⟨x, n, k⟩ := hf.look l
  refine Run.bind (Run.varOf h1 v) fun w2 y h2 le2 n2 => ?_
  have e : valOf w.s v = y := by
    have := n.le (le1.trans le2); unfold Named at this n2; rw [this] at n2; cases n2; exact n.val
  subst hi
  rw [l]
  refine Run.pure h2 _ ⟨_, rfl, ?_⟩
  have : fe.pick (d ++ [v]) = fe.pick d ++ [(v, f)] := by unfold FEnv.pick; rw [List.filterMap_append]; simp [l]
  rw [this]
  rcases k with rfl | ⟨b, rfl, _⟩ <;> simp [pairs, pairOf, e, tt, List.flatMap_append]

/-- A definition whose head has always-real arguments. -/
theorem ClauseG.real {S : Sigs} (κ : Nat → VKind) {args : List QTerm} {body : List Goal}
    (h : ∀ t ∈ args, t ≠ ff ∧ Usable (RealIn S κ body) t) (o : On S κ body body) :
    ClauseG S ((realZs args).map (·.1)) args body := by
  have := ClauseG.of (S := S) κ (realZs args) (body := body) (fun z hz => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz; exact h t ht) o
  rwa [realZs_snd] at this

theorem realZs_wf (args : List QTerm) : Sig.Wf ((realZs args).map (·.1)) := by
  intro l hl; simp [realZs] at hl

theorem RG.not {w : W} {fe : FEnv} {j : Nat} {args : List QTerm} (d : Def w j ((realZs args).map (·.1)))
    (h : ∀ t ∈ args, RT w fe t) : RG w fe [.not [Sparql.callDef j args]] := by
  have r := RG.callDef d h
  refine ⟨fun g hg => ?_, fun x hx => r.vs x ?_⟩
  · simp only [flatPos, List.mem_singleton] at hg; subst hg
    intro g hg; rw [List.mem_singleton] at hg; subst hg
    exact ⟨_, _, rfl, r.on (Sparql.callDef j args) (by rw [flatPos_callDef]; simp)⟩
  · simpa [gvars, flatPos, goalVs, Sparql.callDef] using hx

/-! ## `UNION` -/

theorem elt_union {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) (own : List String) {brs : List (List Elt)} {mu : List String}
    (hn : needGs brs ≤ n) (ho : ∀ g ∈ brs, AbsOk mu (patG g)) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe)
    (hc : Clear fe (scopeE (.union brs))) :
    Run env w (trElt (n + 1) fe own pre acc (.union brs)) fun w1 r => EP w w1 pre fe (certE (.union brs)) (scopeE (.union brs)) r := by
  have ec : certE (.union brs) = (patU brs).certain := by simp [certE, patElt, Pat.certain]
  have es : scopeE (.union brs) = inScope (patU brs) := by simp [scopeE, patElt, inScope]
  rw [ec]
  simp only [trElt]
  refine Run.bind (Q := fun w1 (rs : List (List Goal × FEnv)) => (brs ≠ [] → rs ≠ []) ∧ ∀ r ∈ rs, GR w1 [] r.1 r.2 ∧
      (∀ v ∈ (patU brs).certain, List.lookup v r.2 = some tt) ∧ ∀ v, r.2.has v = true → v ∈ scopeE (.union brs)) ?_
    fun w1 rs h1 le1 q => ?_
  · refine Run.forIn _ (fun d w1 (rs : List (List Goal × FEnv)) => (d ≠ [] → rs ≠ []) ∧ ∀ r ∈ rs, GR w1 [] r.1 r.2 ∧
      (∀ v ∈ (patU brs).certain, List.lookup v r.2 = some tt) ∧ ∀ v, r.2.has v = true → v ∈ scopeE (.union brs)) brs [] w _ hw
      ⟨by simp, by simp⟩ ?_
    intro w1 d br rs h1 le1 hd hi
    have hb : br ∈ brs := by obtain ⟨tl, h⟩ := hd; rw [show brs = [] ++ brs from rfl, h]; simp
    refine Run.bind (ih.alone h1 [] (Nat.le_trans (needG_le hb) hn) (ho br hb)) fun w2 r h2 le2 t =>
      Run.pure h2 _ ⟨_, rfl, by simp, fun q hq => ?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨q1, q2⟩ := hi.2 q hq; exact ⟨q1.le h1 h2 le2, q2⟩
    · rw [List.mem_singleton] at hq; subst hq
      refine ⟨t.gr, fun v hv => t.cert v ?_, fun v hv => ?_⟩
      · rw [← patG_cert]; exact (mem_patU_cert v brs hv).2 br hb
      · rw [es, mem_patU_scope]
        refine ⟨br, hb, ?_⟩
        rw [patG_scope']
        exact (t.new v hv).resolve_left (by simp [FEnv.has])
  · exact (unionCore_guard (w0 := w) h1 le1.grows.next (g.le hw h1 le1) (fun r hr => (q.2 r hr).1) ScopeOk.id
      (fun v hv => q.1 (mem_patU_cert v brs hv).1) (fun r hr => (q.2 r hr).2.2) hc
      (fun v hv r hr => (q.2 r hr).2.1 v hv)).post fun _ _ _ _ u => u.toEP

/-! ## `MINUS` -/

theorem sharedBound_mem {fe : FEnv} {g : List Elt} {v : String} : v ∈ sharedBound fe g ↔ fe.has v = true ∧ v ∈ inScope (patG g) := by
  unfold sharedBound
  simp only [List.mem_filter, List.contains_iff_mem, List.mem_eraseDups]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact has_of_mem h
  · obtain ⟨f, l⟩ := has_iff.mp h; exact List.mem_map.mpr ⟨_, lookup_mem _ _ _ l, rfl⟩

theorem sharedVars_mem {fe : FEnv} {g : List Elt} {v : String} : v ∈ sharedVars fe g ↔ fe.has v = true ∧ v ∈ groupVars g := by
  unfold sharedVars
  simp only [List.mem_filter, List.contains_iff_mem]
  refine and_congr_left fun _ => ⟨fun h => has_of_mem h, fun h => ?_⟩
  obtain ⟨f, l⟩ := has_iff.mp h; exact List.mem_map.mpr ⟨_, lookup_mem _ _ _ l, rfl⟩

theorem restrict_sub (fe : FEnv) (own : List String) : (fe.restrict own).Sublist fe := List.filter_sublist

theorem lookup_sub {w : W} {fe fe' : FEnv} (hf : FeOk w fe) (h : fe'.Sublist fe) {v : String} {f : QTerm}
    (l : List.lookup v fe' = some f) : List.lookup v fe = some f := hf.self _ (h.subset (lookup_mem _ _ _ l))

theorem has_sub {fe fe' : FEnv} (h : fe'.Sublist fe) {v : String} (l : fe'.has v = true) : fe.has v = true := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp l; exact List.any_eq_true.mpr ⟨p, h.subset hp, e⟩

theorem RealIn.order {S : Sigs} {κ : Nat → VKind} {gs : List Goal} {x : Nat} (r : RealIn S κ gs x) : RealIn S κ (orderGoals gs) x :=
  r.mono (fun _ _ h => h) (fun g hg => (flatPos_order gs g).mpr hg) rfl

theorem elt_minus {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) (own : List String) {g : List Elt} {sp : Span} {M : List String}
    (hn : needG g ≤ n) (ho : (∀ v ∈ (patG g).allVars, v ∉ M) ∧ AbsOk M (patG g)) {pre acc : List Goal} {fe : FEnv} (gi : GI w pre acc fe)
    (hM : FlagsIn fe M) :
    Run env w (trElt (n + 1) fe own pre acc (.minus g sp)) fun w1 r => EP w w1 pre fe (certE (.minus g sp)) (scopeE (.minus g sp)) r := by
  have hf := gi.eo
  have ec : certE (.minus g sp) = [] := by simp [certE, patElt, Pat.certain]
  rw [ec]
  have triv : ∀ w1 acc', GI w1 pre acc' fe → EP w w1 pre fe [] (scopeE (.minus g sp)) (acc', fe) := fun w1 acc' h =>
    ⟨h, Ext.refl _, by simp, fun v h => Or.inl h, fun v b h h' => by rw [h] at h'; cases h'⟩
  simp only [trElt]
  generalize hs : sharedBound (fe.restrict own) g = s
  have sT : ∀ v ∈ s, List.lookup v fe = some tt := fun v hv => by
    rw [← hs, sharedBound_mem] at hv
    obtain ⟨f, l⟩ := has_iff.mp (has_sub (restrict_sub fe own) hv.1)
    rcases hf.flag l with rfl | ⟨b, rfl⟩
    · exact l
    · exact absurd (hM v b l) (ho.1 v (groupVars_all (scope_groupVars hv.2)))
  split
  · exact Run.pure hw _ (triv w acc gi)
  refine Run.bind (Run.valArgs hw s) fun w1 _ h1 le1 _ => ?_
  refine Run.bind (ih.alone h1 [] hn ho.2) fun w2 q h2 le2 t => ?_
  obtain ⟨qg, feQ⟩ := q
  dsimp only
  generalize hmb : (feQ.filter fun p => s.contains p.1 && !(p.2 == tt)) = mb
  have hQ := t.gr.eo
  have inMb : ∀ p ∈ mb, ∃ b, p.2 = .var b ∧ Fr w2 b .flag := fun p hp => by
    rw [← hmb, List.mem_filter] at hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨_, b, _, e, k⟩ := hQ.not_tt (hQ.self p hp.1) hp.2.2; exact ⟨b, e, k⟩
  refine Run.bind (Run.withFresh h2 mb) fun w3 ps h3 le3 hps => ?_
  refine Run.bind (Run.mapM (env := env) _ (fun _ w4 (nots : List (List Goal)) => w4.Ok ∧ W.Le w3 w4 ∧ ∀ gs ∈ nots, RG w4 fe gs)
    (presence ps) [] w3 [] h3 ⟨h3, W.Le.refl _, by simp⟩ (fun w4 d y bs h4 le4 hy hi => ?_))
    fun w4 ns h4 le4 hns => Run.pure h4 _ (triv w4 _ ?_)
  rotate_left
  · have le04 := ((le1.trans le2).trans le3).trans le4
    refine (gi.le hw h4 le04).add h4 (Ext.refl _) (hf.le hw h4 le04) (fun _ _ h => h) ?_
    have : ∀ l : List (List Goal), (∀ gs ∈ l, RG w4 fe gs) → RG w4 fe l.flatten := by
      intro l
      induction l with
      | nil => intro _; exact RG.nil
      | cons x l ihl => intro h; rw [List.flatten_cons]; exact (h x (by simp)).append (ihl fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact this ns fun gs hgs => hns.2.2 gs (by simpa using hgs)
  have hy := presence_way ps y hy
  obtain ⟨sub, gs⟩ := y
  dsimp only
  refine Run.bind (Run.valArgs h4 _) fun w5 args h5 le5 ha => ?_
  have old : ∀ gs' ∈ bs, RG w5 fe gs' := fun gs' h => (hi.2.2 gs' h).le h4 h5 le5
  split
  · refine Run.pure h5 _ ⟨h5, le4.trans le5, fun gs' h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact old gs' h
    · rw [List.mem_singleton] at h; subst h; exact RG.nil
  have le25 := (le3.trans le4).trans le5
  have q5 := t.gr.le h2 h5 le25
  have hp5 := (hps.le h3 h5 (le4.trans le5))
  have wt := way_tests (T := feQ) h5 (fun p hp => by obtain ⟨b, e, k⟩ := inMb p hp; exact ⟨b, e, k.le h2 h5 le25⟩) hp5 hy (qg ++ gs)
  have ofA : ∀ u ∈ args, ∃ v x, u = .var x ∧ Named w5 v x ∧ v ∈ s ∧ feQ.has v = true ∧ List.lookup v sub = none := fun u hu => by
    rw [ha.1] at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨x, n⟩ := ha.2 v hv
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hv
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h2
    exact ⟨v, x, by rw [n.val], n, h1, h2.1, h2.2⟩
  refine Run.bind (Run.newDef h5 _ (realZs_wf args) _ _ fun c hcm => ?_) fun w6 j h6 le6 dj => Run.pure h6 _ ⟨h6, (le4.trans le5).trans le6, fun gs' h => ?_⟩
  · rw [List.mem_singleton] at hcm; subst hcm
    refine ClauseG.real (kap w5 feQ) (fun u hu => ?_) ?_
    · obtain ⟨v, x, rfl, n, _, h2, h3⟩ := ofA u hu
      refine ⟨by simp [ff], RealIn.order ?_⟩
      obtain ⟨f, l⟩ := has_iff.mp h2
      rcases hQ.flag l with rfl | ⟨b, rfl⟩
      · exact Or.inl (kap_tt h5 n l)
      · have hm : (v, (.var b : QTerm)) ∈ mb := by
          rw [← hmb, List.mem_filter]
          exact ⟨lookup_mem _ _ _ l, by simp [List.contains_iff_mem, ‹v ∈ s›, tt]⟩
        obtain ⟨x', hx⟩ := hp5.ex hm
        rcases way_tested hy hx with ⟨_, e, _⟩ | ⟨_, ts⟩
        · rw [h3] at e; cases e
        · exact Or.inr ⟨kap_opt h5 n l, b, ts.mono (sub_right _ _), (q5.cov v b x l n).mono (fun _ _ h => h) (sub_left _ _)⟩
    · exact ((q5.nilOn.mono (fun _ _ h => h) (sub_left _ _) fun _ _ => rfl).append wt.1).order
  · rcases List.mem_append.mp h with h | h
    · exact (old gs' h).le h5 h6 le6
    · rw [List.mem_singleton] at h; subst h
      refine RG.not dj fun u hu => ?_
      obtain ⟨v, x, rfl, n, h1, _⟩ := ofA u hu
      exact RT.named h6 (n.le le6) (sT v h1)

/-! ## `OPTIONAL` -/

theorem filterMap_ext' {α β : Type} {f g : α → Option β} : ∀ l : List α, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp), filterMap_ext' l fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem elt_optional {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) (own : List String) {g : List Elt} {sp : Span} {M : List String}
    (hn : needG g ≤ n) (ho : AbsOk M (patG g)) {pre acc : List Goal} {fe : FEnv} (gi : GI w pre acc fe)
    (hc : Clear fe (scopeE (.optional g sp))) (hM : FlagsIn fe M) :
    Run env w (trElt (n + 1) fe own pre acc (.optional g sp)) fun w1 r =>
      EP w w1 pre fe (certE (.optional g sp)) (scopeE (.optional g sp)) r := by
  have hf := gi.eo
  have ec : certE (.optional g sp) = [] := by simp [certE, patElt, Pat.certain]
  have es : scopeE (.optional g sp) = inScope (patG g) := by simp [scopeE, patElt, inScope, patG]
  rw [ec]
  rw [es] at hc ⊢
  simp only [trElt]
  have hO := hf.sub (restrict_sub fe own)
  generalize hs : sharedVars (fe.restrict own) g = s
  have sO : ∀ v ∈ s, (fe.restrict own).has v = true := fun v hv => by rw [← hs, sharedVars_mem] at hv; exact hv.1
  have sF : ∀ v ∈ s, fe.has v = true := fun v hv => has_sub (restrict_sub fe own) (sO v hv)
  have nd : s.Nodup := by rw [← hs]; unfold sharedVars; exact hO.nd.filter _
  have eP : fe.pick s = (fe.restrict own).pick s := by
    unfold FEnv.pick
    refine filterMap_ext' s fun v hv => ?_
    obtain ⟨f, l⟩ := has_iff.mp (sO v hv)
    rw [l, lookup_sub hf (restrict_sub fe own) l]
  have hP := hf.pick sF nd
  have hPe : ∀ v f, List.lookup v (fe.pick s) = some f → List.lookup v fe = some f := fun v f l => by
    rw [lookup_pick] at l; split at l
    · exact l
    · cases l
  rw [← eP]
  refine Run.bind (Run.envArgsOf hw hf s sF) fun w1 sArgs h1 le1 e1 => ?_
  subst e1
  have hP1 := hP.le hw h1 le1
  have g1 := gi.le hw h1 le1
  have ep1 := pairs_le le1 hP
  have fit : Fits w1 fe (pairs w1.s (fe.pick s)) := pairs_fits hP1 fun p hp => hPe _ _ (hP.self p hp)
  rw [← ep1]
  refine Run.bind (Run.newDef h1 _ fit.wf _ _ fun c hcm => ?_) fun w2 left h2 le2 dl => ?_
  · rw [List.mem_singleton] at hcm; subst hcm; exact g1.close h1 fit
  have hP2 := hP1.le h1 h2 le2
  have ep2 := pairs_le le2 hP1
  rw [← ep2] at dl ⊢
  have fit2 : Fits w2 (fe.pick s) (pairs w2.s (fe.pick s)) := pairs_fits hP2 hP2.self
  refine Run.bind (ih w2 (fe.pick s) [] _ g M h2 hn hP2 (fit2.on h2 dl _) (fun x hx => fit2.vars h2 x (by rwa [gvars_callDef] at hx))
    (cov_pairs dl (by rw [flatPos_callDef]; simp)) (fun v b l => hM v b (hPe v _ l)) ho) fun w3 q h3 le3 t => ?_
  obtain ⟨qg, feQ⟩ := q
  dsimp only
  have hP3 := hP2.le h2 h3 le3
  have ep3 := pairs_le le3 hP2
  have le12 := le1.trans le2
  have gr := t.gr
  rw [← ep3] at gr ⊢
  refine optionalCore_guard (N := w2.s.next) h3 (gi.le hw h3 (le12.trans le3)) hP3 hPe (by rw [ep3]; exact dl.le le3) gr
    ⟨t.sure, fun v b l => t.flg v b l fun hv => ?_⟩ ((eraseDups_nodup _ _ (Nat.le_refl _)).filter _)
    (fun v hv => by simpa using (List.mem_filter.mp hv).2) (fun v hv => List.mem_eraseDups.mp (List.mem_filter.mp hv).1) (fun v b l => ?_)
    (fun v hv b l => t.lo v b l ?_) le3.grows.next le12.grows.next
  · have := hc v (by rw [patG_scope']; exact hv) _ (hPe v _ l); simp [tt] at this
  · obtain ⟨_, _, e | ⟨b', e, k⟩⟩ := hf.look l
    · simp [tt] at e
    · cases e; exact Nat.lt_of_lt_of_le k.lt le12.grows.next
  · cases e : List.lookup v (fe.pick s) with
    | none => rfl
    | some f =>
      have h : fe.has v = false := by simpa using (List.mem_filter.mp hv).2
      have := hPe v f e
      rw [has_false.mp h] at this; cases this

end Metastrudel.Frontend.Sparql
