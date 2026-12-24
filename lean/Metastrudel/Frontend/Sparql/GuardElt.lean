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

structure TP (w0 w : W) (fe0 : FEnv) (cert scope : List String) (r : List Goal × FEnv) : Prop where
  gr : GR w [] r.1 r.2
  sure : ∀ v, List.lookup v fe0 = some tt → List.lookup v r.2 = some tt
  flg : ∀ v b, List.lookup v fe0 = some (.var b) → v ∉ scope → ∃ b', List.lookup v r.2 = some (.var b')
  cert : ∀ v ∈ cert, List.lookup v r.2 = some tt
  new : ∀ v, r.2.has v = true → fe0.has v = true ∨ v ∈ scope
  lo : ∀ v b, List.lookup v r.2 = some (.var b) → List.lookup v fe0 = some (.var b) ∨ w0.s.next ≤ b

/-- The variables `fe` may leave unbound are in `M`. -/
def FlagsIn (fe : FEnv) (M : List String) : Prop := ∀ v b, List.lookup v fe = some (.var b) → v ∈ M

def TSpec (env : Env) (n : Nat) : Prop := ∀ (w : W) (fe0 : FEnv) (acc0 : List Goal) (es : List Elt) (mu : List String),
  w.Ok → needG es ≤ n → GI w [] acc0 fe0 → FlagsIn fe0 mu → AbsOk mu (patG es) →
    Run env w (trElts n fe0 acc0 es) fun w1 r => TP w w1 fe0 (es.flatMap certE) (es.flatMap scopeE) r

theorem TSpec.alone {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) {g : List Elt} {mu : List String}
    (hn : needG g ≤ n) (ho : AbsOk mu (patG g)) :
    Run env w (trElts n [] [] g) fun w1 r => TP w w1 [] (g.flatMap certE) (g.flatMap scopeE) r :=
  ih w [] [] g [] hw hn GI.nil (by intro v b h; simp at h) (AbsOk.anti _ (by simp) ho)

theorem needG_le : ∀ {gs : List (List Elt)} {g : List Elt}, g ∈ gs → needG g ≤ needGs gs
  | x :: gs, g, h => by
    unfold needGs
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (needG_le h) (Nat.le_max_right _ _)

theorem needG_mem {e : Elt} : ∀ {g : List Elt}, e ∈ g → needElt e + 1 ≤ needG g
  | x :: g, h => by
    unfold needG
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (needG_mem h) (Nat.le_max_right _ _)

theorem needG_pos : ∀ g : List Elt, 1 ≤ needG g
  | [] => by simp [needG]
  | e :: g => by unfold needG; exact Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_max_left _ _)

theorem needG_bound {m : Nat} (hm : 1 ≤ m) : ∀ g : List Elt, (∀ e ∈ g, needElt e + 1 ≤ m) → needG g ≤ m
  | [], _ => by simpa [needG] using hm
  | e :: g, h => by
    unfold needG
    exact Nat.max_le.mpr ⟨h e (by simp), needG_bound hm g fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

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

theorem elt_union {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) {brs : List (List Elt)} {mu : List String}
    (hn : needGs brs ≤ n) (ho : ∀ g ∈ brs, AbsOk mu (patG g)) {acc : List Goal} {fe : FEnv} (g : GI w [] acc fe)
    (hc : Clear fe (scopeE (.union brs))) :
    Run env w (trElt (n + 1) fe acc (.union brs)) fun w1 r => EP w w1 [] fe (certE (.union brs)) (scopeE (.union brs)) r := by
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
    refine Run.bind (ih.alone h1 (Nat.le_trans (needG_le hb) hn) (ho br hb)) fun w2 r h2 le2 t =>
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

theorem RealIn.order {S : Sigs} {κ : Nat → VKind} {gs : List Goal} {x : Nat} (r : RealIn S κ gs x) : RealIn S κ (orderGoals gs) x :=
  r.mono (fun _ _ h => h) (fun g hg => (flatPos_order gs g).mpr hg) rfl

/-- The variables a way of `MINUS` compares: shared, in the group, and bound in this way. -/
def minusVars (s : List String) (feQ : FEnv) (y : Way) : List String := s.filter fun v => feQ.has v && (List.lookup v y.1).isNone

/-- The definition of a way of `MINUS`. -/
structure MinusDef (w : W) (s : List String) (qg : List Goal) (feQ : FEnv) (y : Way) (j : Nat) (args : List QTerm) : Prop where
  args_ : args = (minusVars s feQ y).map fun v => .var (valOf w.s v)
  named : ∀ v ∈ minusVars s feQ y, ∃ x, Named w v x
  def_ : ∃ n, w.s.defs[j]? = some ⟨[(args, orderGoals (qg ++ y.2))], n⟩
  ne : minusVars s feQ y ≠ []

theorem MinusDef.le {w w' : W} (h : W.Le w w') {s : List String} {qg : List Goal} {feQ : FEnv} {y : Way} {j : Nat} {args : List QTerm}
    (m : MinusDef w s qg feQ y j args) : MinusDef w' s qg feQ y j args where
  args_ := m.args_.trans (List.map_congr_left fun v hv => by obtain ⟨x, n⟩ := m.named v hv; rw [n.val, (n.le h).val])
  named := fun v hv => by obtain ⟨x, n⟩ := m.named v hv; exact ⟨x, n.le h⟩
  ne := m.ne
  def_ := by
    obtain ⟨n, e⟩ := m.def_
    obtain ⟨l, hl⟩ := h.grows.defs
    refine ⟨n, ?_⟩
    rw [← Array.getElem?_toList] at e ⊢
    rw [← hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e

/-- The goals `nots` of the ways `d`. -/
def MinusAre (w : W) (s : List String) (qg : List Goal) (feQ : FEnv) (d : List Way) (nots : List (List Goal)) : Prop :=
  (∀ y ∈ d, minusVars s feQ y ≠ [] → ∃ j args, MinusDef w s qg feQ y j args ∧ [Goal.not [Sparql.callDef j args]] ∈ nots) ∧
  ∀ gs ∈ nots, gs = [] ∨ ∃ y ∈ d, ∃ j args, MinusDef w s qg feQ y j args ∧ gs = [Goal.not [Sparql.callDef j args]]

theorem MinusAre.le {w w' : W} (h : W.Le w w') {s : List String} {qg : List Goal} {feQ : FEnv} {d : List Way} {nots : List (List Goal)}
    (m : MinusAre w s qg feQ d nots) : MinusAre w' s qg feQ d nots :=
  ⟨fun y hy k => by obtain ⟨j, a, h1, h2⟩ := m.1 y hy k; exact ⟨j, a, h1.le h, h2⟩, fun gs hg => (m.2 gs hg).imp id fun ⟨y, hy, j, a, h1, h2⟩ => ⟨y, hy, j, a, h1.le h, h2⟩⟩

theorem MinusAre.snoc {w : W} {s : List String} {qg : List Goal} {feQ : FEnv} {d : List Way} {nots : List (List Goal)}
    (m : MinusAre w s qg feQ d nots) {y : Way} {gs : List Goal}
    (h : (minusVars s feQ y = [] ∧ gs = []) ∨ ∃ j args, MinusDef w s qg feQ y j args ∧ gs = [Goal.not [Sparql.callDef j args]]) :
    MinusAre w s qg feQ (d ++ [y]) (nots ++ [gs]) := by
  constructor
  · intro z hz k
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨j, a, h1, h2⟩ := m.1 z hz k; exact ⟨j, a, h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton] at hz; subst hz
      rcases h with ⟨h, _⟩ | ⟨j, a, h1, rfl⟩
      · exact absurd h k
      · exact ⟨j, a, h1, by simp⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact (m.2 g hg).imp id fun ⟨z, hz, k⟩ => ⟨z, List.mem_append_left _ hz, k⟩
    · rw [List.mem_singleton] at hg; subst hg
      exact h.imp And.right fun ⟨j, a, k⟩ => ⟨y, by simp, j, a, k⟩

/-- What `MINUS` adds to the goals of a group: nothing when no variable is shared, and otherwise a
negated Call for each way. `X` is what is known of the group's own goals. -/
def MinusShape (X : W → W → List Goal × FEnv → Prop) (w : W) (fe : FEnv) (g : List Elt) (acc : List Goal) (w4 : W) (r : List Goal × FEnv) : Prop :=
  (sharedBound fe g = [] ∧ r = (acc, fe)) ∨
  ∃ (w1 w2 : W) (q : List Goal × FEnv) (ps : List (String × Nat × QTerm)) (nots : List (List Goal)),
    W.Le w w1 ∧ w2.Ok ∧ W.Le w1 w2 ∧ W.Le w2 w4 ∧ X w1 w2 q ∧ GR w2 [] q.1 q.2 ∧
    ps.map (fun p => (p.1, p.2.2)) = (q.2.filter fun p => (sharedBound fe g).contains p.1 && !(p.2 == tt)) ∧
    MinusAre w4 (sharedBound fe g) q.1 q.2 (presence ps) nots ∧ r = (acc ++ nots.flatten, fe)

theorem elt_minus_shape {n : Nat} {w : W} (hw : w.Ok) {g : List Elt} {sp : Span} {M : List String}
    {X : W → W → List Goal × FEnv → Prop}
    (ih : ∀ w1 : W, w1.Ok → W.Le w w1 → Run env w1 (trElts n [] [] g) fun w2 r => TP w1 w2 [] (g.flatMap certE) (g.flatMap scopeE) r ∧ X w1 w2 r)
    (ho : ∀ v ∈ (patG g).allVars, v ∉ M) {acc : List Goal} {fe : FEnv} (gi : GI w [] acc fe)
    (hM : FlagsIn fe M) :
    Run env w (trElt (n + 1) fe acc (.minus g sp)) fun w1 r => EP w w1 [] fe (certE (.minus g sp)) (scopeE (.minus g sp)) r ∧ MinusShape X w fe g acc w1 r := by
  have hf := gi.eo
  have ec : certE (.minus g sp) = [] := by simp [certE, patElt, Pat.certain]
  rw [ec]
  have triv : ∀ w1 acc', GI w1 [] acc' fe → EP w w1 [] fe [] (scopeE (.minus g sp)) (acc', fe) := fun w1 acc' h =>
    ⟨h, Ext.refl _, by simp, fun v h => Or.inl h, fun v b h h' => by rw [h] at h'; cases h'⟩
  simp only [trElt]
  unfold MinusShape
  generalize hs : sharedBound (fe) g = s
  have sT : ∀ v ∈ s, List.lookup v fe = some tt := fun v hv => by
    rw [← hs, sharedBound_mem] at hv
    obtain ⟨f, l⟩ := has_iff.mp hv.1
    rcases hf.flag l with rfl | ⟨b, rfl⟩
    · exact l
    · exact absurd (hM v b l) (ho v (groupVars_all (scope_groupVars hv.2)))
  split
  · rename_i he; exact Run.pure hw _ ⟨triv w acc gi, Or.inl ⟨List.isEmpty_iff.mp he, rfl⟩⟩
  refine Run.bind (Run.valArgs hw s) fun w1 _ h1 le1 _ => ?_
  refine Run.bind (ih w1 h1 le1) fun w2 q h2 le2 tx => ?_
  obtain ⟨qg, feQ⟩ := q
  obtain ⟨t, hX⟩ := tx
  dsimp only
  generalize hmb : (feQ.filter fun p => s.contains p.1 && !(p.2 == tt)) = mb
  have hQ := t.gr.eo
  have inMb : ∀ p ∈ mb, ∃ b, p.2 = .var b ∧ Fr w2 b .flag := fun p hp => by
    rw [← hmb, List.mem_filter] at hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨_, b, _, e, k⟩ := hQ.not_tt (hQ.self p hp.1) hp.2.2; exact ⟨b, e, k⟩
  refine Run.bind (Run.withFresh h2 mb) fun w3 ps h3 le3 hps => ?_
  refine Run.bind (Run.mapM (env := env) _ (fun d w4 (nots : List (List Goal)) => w4.Ok ∧ W.Le w3 w4 ∧ (∀ gs ∈ nots, RG w4 fe gs) ∧ MinusAre w4 s qg feQ d nots)
    (presence ps) [] w3 [] h3 ⟨h3, W.Le.refl _, by simp, by simp [MinusAre]⟩ (fun w4 d y bs h4 le4 hy hi => ?_))
    fun w4 ns h4 le4 hns => Run.pure h4 _ ⟨triv w4 _ ?_, Or.inr ⟨w1, w2, (qg, feQ), ps, ns, le1, h2, le2, le3.trans le4, hX, t.gr, by rw [hps.ent, hmb], by simpa using hns.2.2.2, rfl⟩⟩
  rotate_left
  · have le04 := ((le1.trans le2).trans le3).trans le4
    refine (gi.le hw h4 le04).add h4 (Ext.refl _) (hf.le hw h4 le04) (fun _ _ h => h) ?_
    have : ∀ l : List (List Goal), (∀ gs ∈ l, RG w4 fe gs) → RG w4 fe l.flatten := by
      intro l
      induction l with
      | nil => intro _; exact RG.nil
      | cons x l ihl => intro h; rw [List.flatten_cons]; exact (h x (by simp)).append (ihl fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact this ns fun gs hgs => hns.2.2.1 gs (by simpa using hgs)
  have hy := presence_way ps y hy
  obtain ⟨sub, gs⟩ := y
  dsimp only
  refine Run.bind (Run.valArgs h4 _) fun w5 args h5 le5 ha => ?_
  have old : ∀ gs' ∈ bs, RG w5 fe gs' := fun gs' h => (hi.2.2.1 gs' h).le h4 h5 le5
  have are5 := hi.2.2.2.le le5
  split
  · rename_i emp
    refine Run.pure h5 _ ⟨h5, le4.trans le5, fun gs' h => ?_, are5.snoc (Or.inl ⟨?_, rfl⟩)⟩
    rotate_left
    · rw [ha.1] at emp; simpa [minusVars] using emp
    rcases List.mem_append.mp h with h | h
    · exact old gs' h
    · rw [List.mem_singleton] at h; subst h; exact RG.nil
  rename_i hne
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
  refine Run.bind (Run.newDefIs h5 _ (realZs_wf args) _ _ fun c hcm => ?_) fun w6 j h6 le6 dj => Run.pure h6 _ ⟨h6, (le4.trans le5).trans le6, fun gs' h => ?_,
    (are5.le le6).snoc (Or.inr ⟨j, args, ⟨?_, fun v hv => ?_, ⟨_, dj.2⟩, ?_⟩, rfl⟩)⟩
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
      refine RG.not dj.1 fun u hu => ?_
      obtain ⟨v, x, rfl, n, h1, _⟩ := ofA u hu
      exact RT.named h6 (n.le le6) (sT v h1)
  · rw [ha.1]
    exact List.map_congr_left fun v hv => by obtain ⟨x, n⟩ := ha.2 v hv; rw [n.val, (n.le le6).val]
  · obtain ⟨x, n⟩ := ha.2 v hv; exact ⟨x, n.le le6⟩
  · intro e; exact hne (by rw [ha.1]; simpa [minusVars] using e)

theorem elt_minus {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) {g : List Elt} {sp : Span} {M : List String}
    (hn : needG g ≤ n) (ho : (∀ v ∈ (patG g).allVars, v ∉ M) ∧ AbsOk M (patG g)) {acc : List Goal} {fe : FEnv} (gi : GI w [] acc fe)
    (hM : FlagsIn fe M) :
    Run env w (trElt (n + 1) fe acc (.minus g sp)) fun w1 r => EP w w1 [] fe (certE (.minus g sp)) (scopeE (.minus g sp)) r :=
  (elt_minus_shape (X := fun _ _ _ => True) hw (fun _ h1 _ => (ih.alone h1 hn ho.2).post fun _ _ _ _ t => ⟨t, trivial⟩) ho.1 gi hM).post fun _ _ _ _ h => h.1

/-! ## `OPTIONAL` -/

/-- A group joined with another one, evaluated alone and put in a scope. -/
theorem GI.join {w : W} (hw : w.Ok) {pre hd inner : List Goal} {feO feI F : FEnv} {wrap : List Goal → List Goal}
    (g : GI w pre hd feO) (r : GR w [] inner feI) (o : ScopeOk w feO wrap) (eO : Ext feO F) (eI : Ext feI F) (eo : FeOk w F)
    (hs : ∀ v b, List.lookup v F = some (.var b) →
      (List.lookup v feO = some (.var b) ∧ feI.has v = false) ∨ List.lookup v feI = some (.var b)) :
    GI w pre (hd ++ wrap inner) F := by
  have le := W.Le.refl w
  have vW : Vs w F (wrap inner) := fun x hx => by
    obtain ⟨g', hg, hx⟩ := mem_gvars.mp hx
    rcases (o inner).2 g' hg with hg | ⟨s, rfl, k⟩
    · exact (r.vs x (mem_gvars.mpr ⟨g', hg, hx⟩)).ext eI
    · exact (k x hx).2.ext eO
  have inW : ∀ y ∈ flatPos inner, y ∈ flatPos (hd ++ wrap inner) := fun y hy => sub_right _ _ y ((o inner).1 y hy)
  refine ⟨eo, (g.on.up hw hw le eO g.vs (sub_left _ _)).append (o.on hw eO (r.nilOn.up hw hw le eI r.vs inW)),
    g.onp.up hw hw le eO g.vsp fun _ h => h, Vs.append (fun x hx => (g.vs x hx).ext eO) vW, fun x hx => (g.vsp x hx).ext eO,
    fun v b x l n => ?_⟩
  rcases hs v b l with ⟨l', hn⟩ | l'
  · obtain ⟨c1, c2⟩ := g.cov v b x l' n
    refine ⟨fun m => ?_, c2.imp (·.mono (fun _ _ h => h) (sub_left _ _)) id⟩
    rw [gvars_append] at m
    rcases List.mem_append.mp m with m | m
    · exact (c1 m).mono (fun _ _ h => h) (sub_left _ _)
    · obtain ⟨g', hg, hx⟩ := mem_gvars.mp m
      rcases (o inner).2 g' hg with hg | ⟨s, rfl, k⟩
      · have := (r.vs x (mem_gvars.mpr ⟨g', hg, hx⟩)).2 v n
        rw [hn] at this; cases this
      · have := (k x hx).1; rw [kap_opt hw n l'] at this; cases this
  · have c : Carries w.sig (hd ++ wrap inner) b x := (r.cov v b x l' n).mono (fun _ _ h => h) (by simpa using inW)
    exact ⟨fun _ => c, Or.inl c⟩

theorem lookup_filterKey (q : String → Bool) (v : String) : ∀ fe : FEnv,
    List.lookup v (fe.filter fun p => q p.1) = if q v = true then List.lookup v fe else none
  | [] => by simp [List.lookup]
  | (u, f) :: fe => by
    have ih := lookup_filterKey q v fe
    rw [List.filter_cons]
    by_cases e : v = u
    · subst e
      split
      · simp [List.lookup, *]
      · rename_i h; dsimp only at h; rw [ih]; simp [h]
    · split
      · simp only [List.lookup, beq_false_of_ne e]; exact ih
      · simp only [List.lookup, beq_false_of_ne e]; exact ih

/-- The patterns of an optional part, translated alone, join the rows on the left. -/
theorem joinLeft_guard {w0 w : W} (hw : w.Ok) (h00 : w0.s.next ≤ w.s.next) {left : Goal} {fe : FEnv} {cert scope : List String}
    {r : List Goal × FEnv} (g : GI w [] [left] fe) (t : TP w0 w [] cert scope r) (hc : Clear fe scope) :
    Run env w (joinLeft fe left r) fun w1 q => EP w0 w1 [] fe cert scope q := by
  have sI : ∀ v, r.2.has v = true → v ∈ scope := fun v hv => (t.new v hv).resolve_left (by simp [FEnv.has])
  unfold joinLeft
  split
  · rename_i he
    refine Run.pure hw _ ?_
    have he' : ∀ v f, fe.has v = true → List.lookup v r.2 = some f → f = tt := fun v f h l => by
      have := List.all_eq_true.mp he _ (lookup_mem _ _ _ l)
      simpa [h] using this
    have lF : ∀ v, List.lookup v (fe ++ r.2.filter fun p => !fe.has p.1) =
        (List.lookup v fe).or (if (!fe.has v) = true then List.lookup v r.2 else none) := fun v => by
      rw [lookup_append', lookup_filterKey (fun u => !fe.has u)]
    have xO : Ext fe (fe ++ r.2.filter fun p => !fe.has p.1) := Ext.append _ _
    have xI : Ext r.2 (fe ++ r.2.filter fun p => !fe.has p.1) := fun v f l => by
      cases hh : fe.has v with
      | true =>
        obtain ⟨f', l'⟩ := has_iff.mp hh
        have := hc v (sI v (has_iff.mpr ⟨_, l⟩)) f' l'
        rw [he' v f hh l, xO v f' l', this]
      | false => rw [lF, has_false.mp hh, hh, l]; rfl
    have sF : ∀ v f, List.lookup v (fe ++ r.2.filter fun p => !fe.has p.1) = some f →
        List.lookup v fe = some f ∨ (List.lookup v fe = none ∧ List.lookup v r.2 = some f) := fun v f l => by
      rw [lF] at l
      cases e : List.lookup v fe with
      | some f' => rw [e] at l; exact Or.inl l
      | none => rw [e, has_false.mpr e] at l; exact Or.inr ⟨rfl, by simpa using l⟩
    have eo : FeOk w (fe ++ r.2.filter fun p => !fe.has p.1) :=
      FeOk.append g.eo (t.gr.eo.sub List.filter_sublist) fun p hp => by simpa using (List.mem_filter.mp hp).2
    refine ⟨GI.join (wrap := id) (hd := [left]) hw g t.gr ScopeOk.id xO xI eo fun v b l => ?_, xO, fun v hv => xI v _ (t.cert v hv),
      fun v hv => ?_, fun v b l l0 => ?_⟩
    · rcases sF v _ l with l' | ⟨_, l'⟩
      · refine Or.inl ⟨l', ?_⟩
        cases e : r.2.has v with
        | false => rfl
        | true => have := hc v (sI v e) _ l'; simp [tt] at this
      · exact Or.inr l'
    · obtain ⟨f, l⟩ := has_iff.mp hv
      rcases sF v f l with l' | ⟨_, l'⟩
      · exact Or.inl (has_iff.mpr ⟨_, l'⟩)
      · exact Or.inr (sI v (has_iff.mpr ⟨_, l'⟩))
    · rcases sF v _ l with l' | ⟨_, l'⟩
      · rw [l0] at l'; cases l'
      · exact (t.lo v b l').resolve_left (by simp)
  · exact (unionCore_guard (w0 := w0) (cert := cert) (scope := scope) hw h00 g (rs := [r]) (by simpa using t.gr) ScopeOk.id (by simp)
      (by simpa using sI) hc (by simpa using t.cert)).post fun _ _ _ _ u => u.toEP

/-- The Call that binds the rows a group starts from. -/
theorem GI.left {w : W} (hw : w.Ok) {feP : FEnv} (hP : FeOk w feP) {left : Nat} (d : Def w left ((pairs w.s feP).map (·.1))) :
    GI w [] [callDef left ((pairs w.s feP).map (·.2))] feP :=
  have fit := pairs_fits hP hP.self
  ⟨hP, fit.on hw d _, On.nil, fun x hx => fit.vars hw x (by rwa [gvars_callDef] at hx), Vs.nil, fun v b x l n =>
    have c := cov_pairs d (gs := [_]) (by rw [flatPos_callDef]; simp) v b x l n
    ⟨fun _ => c, Or.inl c⟩⟩

theorem needG_sub {g g' : List Elt} (h : ∀ e ∈ g', e ∈ g) : needG g' ≤ needG g :=
  needG_bound (needG_pos g) _ fun e he => needG_mem (h e he)

/-- What the translator builds for an optional part: the rows on the left (`left`), the patterns alone
(`r`), their join with the left (`jg`, `feJ`), the filters over it (`qg`, `feQ`) and `OptShape`. -/
def OptionalShape (env : Sparql.Env) (n : Nat) (w : W) (fe : FEnv) (g : List Elt) (M : List String) (acc : List Goal) (w6 : W) (q : List Goal × FEnv) : Prop :=
  ∃ (w2 w3 w4 w5 : W) (left k : Nat) (r : List Goal × FEnv) (jg : List Goal) (feJ : FEnv) (qg : List Goal) (feQ : FEnv),
    (w2.Ok ∧ w3.Ok ∧ w4.Ok ∧ w5.Ok) ∧ (W.Le w w2 ∧ W.Le w2 w3 ∧ W.Le w3 w4 ∧ W.Le w4 w5 ∧ W.Le w5 w6) ∧
    w2.s.defs[left]? = some ⟨[((pairs w2.s (fe.pick (sharedVars fe g))).map (·.2), orderGoals acc)], k⟩ ∧
    GI w2 [] [callDef left ((pairs w2.s (fe.pick (sharedVars fe g))).map (·.2))] (fe.pick (sharedVars fe g)) ∧
    (((trElts n [] [] (g.filter (!·.isFilter))).run env).run w2.s) = (r, w3.s) ∧
    TP w2 w3 [] (g.flatMap certE) (g.flatMap scopeE) r ∧
    (((joinLeft (fe.pick (sharedVars fe g)) (callDef left ((pairs w2.s (fe.pick (sharedVars fe g))).map (·.2))) r).run env).run w3.s) = ((jg, feJ), w4.s) ∧
    EP w2 w4 [] (fe.pick (sharedVars fe g)) (g.flatMap certE) (g.flatMap scopeE) (jg, feJ) ∧ FlagsIn feJ (maybeSeq M g) ∧
    (((trElts n feJ jg (g.filter (·.isFilter))).run env).run w4.s) = ((qg, feQ), w5.s) ∧ FeOk w5 feQ ∧
    (∀ v ∈ ((inScope (patG g)).eraseDups).filter (fun v => !fe.has v), ∀ b, List.lookup v feQ = some (.var b) → w2.s.next ≤ b) ∧
    OptShape w5 w6 fe feQ acc (startWith (callDef left ((pairs w5.s (fe.pick (sharedVars fe g))).map (·.2))) qg)
      ((pairs w5.s (fe.pick (sharedVars fe g))).map (·.2)) left (((inScope (patG g)).eraseDups).filter fun v => !fe.has v) q

theorem elt_optional_shape {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) {g : List Elt} {sp : Span} {M : List String}
    (hn : needG g ≤ n) (ho : AbsOk M (patG g)) {acc : List Goal} {fe : FEnv} (gi : GI w [] acc fe)
    (hc : Clear fe (scopeE (.optional g sp))) (hM : FlagsIn fe M) :
    Run env w (trElt (n + 1) fe acc (.optional g sp)) fun w1 r =>
      EP w w1 [] fe (certE (.optional g sp)) (scopeE (.optional g sp)) r ∧ OptionalShape env n w fe g M acc w1 r := by
  have hf := gi.eo
  have ec : certE (.optional g sp) = [] := by simp [certE, patElt, Pat.certain]
  have es : scopeE (.optional g sp) = inScope (patG g) := by simp [scopeE, patElt, inScope, patG]
  rw [ec]
  rw [es] at hc ⊢
  unfold OptionalShape
  simp only [trElt]
  generalize hs : sharedVars fe g = s
  have sF : ∀ v ∈ s, fe.has v = true := fun v hv => by rw [← hs, sharedVars_mem] at hv; exact hv.1
  have nd : s.Nodup := by rw [← hs]; unfold sharedVars; exact hf.nd.filter _
  have hP := hf.pick sF nd
  have hPe : ∀ v f, List.lookup v (fe.pick s) = some f → List.lookup v fe = some f := fun v f l => by
    rw [lookup_pick] at l; split at l
    · exact l
    · cases l
  refine Run.bind (Run.envArgsOf hw hf s sF) fun w1 sArgs h1 le1 e1 => ?_
  subst e1
  have hP1 := hP.le hw h1 le1
  have g1 := gi.le hw h1 le1
  have ep1 := pairs_le le1 hP
  have fit : Fits w1 fe (pairs w1.s (fe.pick s)) := pairs_fits hP1 fun p hp => hPe _ _ (hP.self p hp)
  rw [← ep1]
  refine Run.bind (Run.newDefIs h1 _ fit.wf _ _ fun c hcm => ?_) fun w2 left h2 le2 ⟨dl, dis⟩ => ?_
  · rw [List.mem_singleton] at hcm; subst hcm; exact g1.closeNil h1 fit
  have hP2 := hP1.le h1 h2 le2
  have ep2 := pairs_le le2 hP1
  rw [← ep2] at dl dis ⊢
  obtain ⟨o1, o2⟩ := split_ok ho
  have cP : Clear (fe.pick s) (g.flatMap scopeE) := fun v hv f l => hc v (by rw [patG_scope']; exact hv) f (hPe v f l)
  refine Run.bind (ih.alone h2 (Nat.le_trans (needG_sub fun e he => (List.mem_filter.mp he).1) hn) o1).exact fun w3 r h3 le3 ⟨t, x3⟩ => ?_
  rw [flatMap_pats _ (fun e h => (scope_filter e h).1), flatMap_pats _ (fun e h => (scope_filter e h).2)] at t
  refine Run.bind (joinLeft_guard h3 le3.grows.next ((GI.left h2 hP2 dl).le h2 h3 le3) t cP).exact fun w4 jq h4 le4 ⟨u, x4⟩ => ?_
  obtain ⟨jg, feJ⟩ := jq
  dsimp only
  have mJ : FlagsIn feJ (maybeSeq M g) := fun v b l => by
    rw [mem_maybeSeq]
    refine ⟨(u.new v (has_iff.mpr ⟨_, l⟩)).imp (fun h => ?_) id, fun hc' => by have := u.cert v hc'; dsimp only at this; rw [l] at this; simp [tt] at this⟩
    obtain ⟨f, l0⟩ := has_iff.mp h
    have := u.ext v f l0; dsimp only at this; rw [l] at this; cases this
    exact hM v b (hPe v _ l0)
  refine Run.bind (ih w4 feJ jg (g.filter (·.isFilter)) (maybeSeq M g) h4 (Nat.le_trans (needG_sub fun e he => (List.mem_filter.mp he).1) hn)
    u.gi mJ o2).exact fun w5 q h5 le5 ⟨t', x5⟩ => ?_
  obtain ⟨qg, feQ⟩ := q
  dsimp only
  have le25 := (le3.trans le4).trans le5
  have le12 := le1.trans le2
  have hP5 := hP2.le h2 h5 le25
  have ep5 := pairs_le le25 hP2
  have d5 := dl.le le25
  rw [← ep5] at d5 ⊢
  have kQ : Keep (fe.pick s) feQ := ⟨fun v l => t'.sure v (u.ext v _ l), fun v b l => t'.flg v b (u.ext v _ l) (scope_filters g v)⟩
  have eQ : ∀ v, (fe.pick s).has v = true → feQ.has v = true := fun v h => by
    obtain ⟨f, l⟩ := has_iff.mp h
    rcases hP.flag l with rfl | ⟨b, rfl⟩
    · exact has_iff.mpr ⟨_, kQ.tt v l⟩
    · obtain ⟨b', l'⟩ := kQ.fl v b l; exact has_iff.mpr ⟨_, l'⟩
  have hi : ∀ v ∈ ((inScope (patG g)).eraseDups).filter (fun v => !fe.has v), ∀ b, List.lookup v feQ = some (.var b) → w2.s.next ≤ b := ?_
  refine (optionalCore_shape (N := w2.s.next) h5 (gi.le hw h5 (le12.trans le25)) hP5 hPe d5 (GR.startWith h5 hP5 kQ eQ d5 t'.gr)
    (mem_startWith _ _) kQ ((eraseDups_nodup _ _ (Nat.le_refl _)).filter _)
    (fun v hv => by simpa using (List.mem_filter.mp hv).2) (fun v hv => List.mem_eraseDups.mp (List.mem_filter.mp hv).1) (fun v b l => ?_)
    hi le25.grows.next le12.grows.next).post fun w6 q h6 le6 ⟨ep, sh⟩ => ⟨ep, ?_⟩
  · obtain ⟨_, _, e | ⟨b', e, k⟩⟩ := hf.look l
    · simp [tt] at e
    · cases e; exact Nat.lt_of_lt_of_le k.lt le12.grows.next
  · rw [ep5] at sh
    exact ⟨w2, w3, w4, w5, left, _, r, jg, feJ, qg, feQ, ⟨h2, h3, h4, h5⟩, ⟨le12, le3, le4, le5, le6⟩, dis, GI.left h2 hP2 dl, x3, t, x4,
      u, mJ, x5, t'.gr.eo, hi, by rw [ep5]; exact sh⟩
  · intro v hv b l
    rcases t'.lo v b l with l' | h
    · refine u.fl v b l' ?_
      cases e : List.lookup v (fe.pick s) with
      | none => rfl
      | some f =>
        have h : fe.has v = false := by simpa using (List.mem_filter.mp hv).2
        have := hPe v f e
        rw [has_false.mp h] at this; cases this
    · exact Nat.le_trans (le3.trans le4).grows.next h

theorem elt_optional {n : Nat} (ih : TSpec env n) {w : W} (hw : w.Ok) {g : List Elt} {sp : Span} {M : List String}
    (hn : needG g ≤ n) (ho : AbsOk M (patG g)) {acc : List Goal} {fe : FEnv} (gi : GI w [] acc fe)
    (hc : Clear fe (scopeE (.optional g sp))) (hM : FlagsIn fe M) :
    Run env w (trElt (n + 1) fe acc (.optional g sp)) fun w1 r =>
      EP w w1 [] fe (certE (.optional g sp)) (scopeE (.optional g sp)) r :=
  (elt_optional_shape ih hw hn ho gi hc hM).post fun _ _ _ _ h => h.1

end Metastrudel.Frontend.Sparql
