import Metastrudel.Frontend.Sparql.SemExists
import Metastrudel.Frontend.Sparql.SemGraph

/-!
# A group means what the reference says

Task 4.1 (add-query-frontends-proofs), part B. The goals so far have the solutions the reference
reaches after the same elements. An element that meets a variable that may be unbound splits those
solutions by the variables they bind, one part per way (`start_sem`), and the union of the parts is
the whole. The filters then keep what the reference keeps (`elts_sem`), and with that groups,
elements and filters mean what the reference says for every fuel (`translator_sem`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Slot)

section
variable {V : List Element} {D : Den} {F : List PDef} {c : Ctx} {classes : List Id} {env : Sparql.Env}

/-! ## Elements -/

/-- What an element translated with fuel `n` means. -/
def EltSem (env : Sparql.Env) (V : List Element) (D : Den) (F : List PDef) (c : Ctx) (classes : List Id) (n : Nat) : Prop :=
  ∀ (w : W) (fe : FEnv) (acc : List Goal) (e : Elt) (mu M : List String) (inG : Bool), w.Ok → needElt e ≤ n → GI w [] acc fe → Clear fe (scopeE e) →
    FlagsIn fe M → EltOk mu M e → NmElt env.nt classes inG e → Run env w (trElt n fe acc e) (ES V D F c classes inG w fe acc e)

theorem elt_sem {n : Nat} (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V env c) (ht : TSpec env n)
    (ih : GroupSem env V D F c classes n) : EltSem env V D F c classes (n + 1) := by
  intro w fe acc e mu M inG hw hn gi cl hM ho nm
  cases e with
  | filter x =>
    simp only [trElt]
    refine Run.pure hw _ ⟨EP.refl gi x, fun _ sc _ G hG m hm => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (evElt_pos _) hm)
    simpa only [evalElt] using hG
  | triple s p o => exact triple_sem hD hf hc n hw gi nm cl
  | union brs => simp only [needElt] at hn; exact union_sem hD ih.alone hw (by omega) ho nm gi cl
  | optional g sp => simp only [needElt] at hn; exact optional_sem hD ht ih hw (by omega) ho nm gi cl hM
  | minus g sp => simp only [needElt] at hn; exact minus_sem hD ih.alone hw (by omega) ho nm gi hM
  | graph nd g sp => simp only [needElt] at hn; exact graph_sem hD hf hc ht ih.alone hw (by omega) ho nm gi cl

/-! ## One way -/

theorem Rep.back {w w' : W} {fe : FEnv} (hf : FeOk w fe) (le : W.Le w w') {ρ : Nat → Term} {μ : Sol} (r : Rep w' fe ρ μ) : Rep w fe ρ μ :=
  ⟨r.out, fun v f l => by obtain ⟨x, n, k⟩ := r.ent v f l; exact ⟨x, n.old' le hf (has_iff.mpr ⟨_, l⟩), k⟩⟩

/-- The solutions a way stands for: they bind the variables it keeps and no variable it replaces. -/
def wayP (ps : List (String × Nat × QTerm)) (y : Way) (μ : Sol) : Bool := ps.all fun p => (List.lookup p.1 y.1).isNone == (at_ μ p.1).isSome

theorem wayP_iff {ps : List (String × Nat × QTerm)} {y : Way} {μ : Sol} : wayP ps y μ = true ↔ ∀ p ∈ ps, (List.lookup p.1 y.1).isNone = (at_ μ p.1).isSome := by
  simp only [wayP, List.all_eq_true, beq_iff_eq]

/-- **A way starts from the solutions it stands for.** -/
theorem start_sem (hD : DefEq V D F) {s : Scope} (hs : isContextB V s = true) {w : W} (hw : w.Ok) {fe : FEnv} (hf : FeOk w fe) {acc : List Goal} {G : List Sol}
    (hG : GS V D s w acc fe G) {aj n : Nat} (hj : F[aj]? = some ⟨[((pairs w.s fe).map (·.2), orderGoals acc)], n⟩) {e : Elt}
    {ps : List (String × Nat × QTerm)} (hp : FreshOf w (maybeBefore fe e) ps) {y : Way} (hy : y ∈ presence ps) :
    GS V D s w (callDef aj ((subPairs w.s y.1 fe).map (·.2)) :: y.2) (wayEnv (maybeBefore fe e) (y.1.map (·.1)) fe) (G.filter (wayP ps y)) := by
  have kinds : ∀ p ∈ fe, p.2 = tt ∨ ∃ b, p.2 = .var b := fun p hp => by
    obtain ⟨_, _, e | ⟨b, e, _⟩⟩ := hf.ent p hp
    · exact Or.inl e
    · exact Or.inr ⟨b, e⟩
  have mbnd : (maybeBefore fe e).map (·.1) |>.Nodup := by unfold maybeBefore; exact hf.nd.sublist (List.filter_sublist.map _)
  have nd : (ps.map (·.1)).Nodup := by
    have : ps.map (·.1) = (maybeBefore fe e).map (·.1) := by rw [← hp.ent, List.map_map]; rfl
    rw [this]; exact mbnd
  have psIn : ∀ {v x f}, (v, x, f) ∈ ps → List.lookup v fe = some f ∧ (∃ b, f = .var b ∧ Fr w b .flag) ∧ (maybeBefore fe e).has v = true := fun {v x f} h => by
    have hm := hp.mem h
    obtain ⟨⟨b, eb⟩, l, _⟩ := (mem_maybe hf).mp hm
    obtain ⟨_, _, h' | ⟨b', h', k⟩⟩ := hf.look l
    · rw [eb] at h'; simp [tt] at h'
    · exact ⟨l, ⟨b', h', k⟩, has_of_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)⟩
  have mbIn : ∀ {v f}, (maybeBefore fe e).has v = true → List.lookup v fe = some f → ∃ x, (v, x, f) ∈ ps := fun {v f} h l => by
    obtain ⟨b, l', hs⟩ := (has_maybe hf).mp h
    rw [l] at l'; cases l'
    exact hp.ex ((mem_maybe hf).mpr ⟨⟨b, rfl⟩, l, hs⟩)
  have pa : ∀ p ∈ ps, Arg p.2.2 := fun p hp => by obtain ⟨_, ⟨b, e, _⟩, _⟩ := psIn (v := p.1) (x := p.2.1) (f := p.2.2) hp; rw [e]; trivial
  have subIn : ∀ {v x}, List.lookup v y.1 = some x → ∃ f, (v, x, f) ∈ ps := fun {v x} h => (presence_way ps y hy).sub v x h
  have gone : ∀ v, (y.1.map (·.1)).contains v = true ↔ ∃ x, List.lookup v y.1 = some x := fun v => by
    cases l : List.lookup v y.1 with
    | none =>
      have := not_mem_of_lookup_none _ _ l
      simp only [List.contains_iff_mem, reduceCtorEq, exists_false, iff_false]; exact this
    | some x => simp only [List.contains_iff_mem, Option.some.injEq, exists_eq', iff_true]; exact List.mem_map.mpr ⟨_, lookup_mem _ _ _ l, rfl⟩
  have sargs : ∀ t ∈ (subPairs w.s y.1 fe).map (·.2), Arg t := fun t ht => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
    obtain ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, _, _, rfl | rfl⟩⟩ := of_mem_subPairs hf hz <;> trivial
  have call : ∀ ρ, GSat V D s ρ (callDef aj ((subPairs w.s y.1 fe).map (·.2))) ↔
      ∃ μ ∈ G, ∀ p ∈ fe, ρ ((List.lookup p.1 y.1).getD (valOf w.s p.1)) = hold μ p.1 ∧ (p.2 ≠ tt → tval ρ p.2 = mark μ p.1) := fun ρ => by
    rw [close_sat hD hs hf (fun _ _ h => h) hG hj sargs]
    exact exists_congr fun μ => and_congr_right fun _ => sub_row kinds
  refine ⟨fun ρ hρ => ?_, fun μ hm => ?_, fun μ hm => hG.func μ (List.mem_filter.mp hm).1⟩
  · obtain ⟨μ, hμ, row⟩ := (call ρ).mp hρ.1
    have tests := (way_sem hy nd pa ρ).mp hρ.2
    have way : ∀ p ∈ ps, (List.lookup p.1 y.1).isNone = (at_ μ p.1).isSome := fun p hp => by
      obtain ⟨l, ⟨b, eb, _⟩, _⟩ := psIn (v := p.1) (x := p.2.1) (f := p.2.2) hp
      have k := (row _ (lookup_mem _ _ _ l)).2 (by dsimp only; rw [eb]; simp [tt])
      dsimp only at k
      rw [tests p hp] at k
      simpa [mark] using k
    refine ⟨μ, List.mem_filter.mpr ⟨hμ, wayP_iff.mpr way⟩, fun v h => ?_, fun v f l => ?_⟩
    · rw [has_false, lookup_way] at h
      split at h
      · rename_i hg
        obtain ⟨x, hx⟩ := (gone v).mp hg
        obtain ⟨f, hm⟩ := subIn hx
        have := way _ hm
        dsimp only at this
        rw [hx] at this
        simpa using this.symm
      · refine hG.out hμ (has_false.mpr ?_)
        split at h
        · simpa using h
        · exact h
    · rw [lookup_way] at l
      split at l
      · cases l
      rename_i hg
      have ln : List.lookup v y.1 = none := by
        cases h : List.lookup v y.1 with
        | none => rfl
        | some x => exact absurd ((gone v).mpr ⟨x, h⟩) hg
      have val : ∀ {f'}, List.lookup v fe = some f' → ∃ x, Named w v x ∧ ρ x = hold μ v := fun l' => by
        obtain ⟨x, n, _⟩ := hf.look l'
        have := (row _ (lookup_mem _ _ _ l')).1
        simp only [ln, Option.getD_none, n.val] at this
        exact ⟨x, n, this⟩
      split at l
      · rename_i hmb
        cases l' : List.lookup v fe with
        | none => rw [l'] at l; cases l
        | some f' =>
          rw [l'] at l; cases l
          obtain ⟨x, n, k⟩ := val l'
          obtain ⟨x', hx⟩ := mbIn hmb l'
          have := way _ hx
          dsimp only at this
          rw [ln] at this
          exact ⟨x, n, k, mark_tt.mpr (Option.isSome_iff_exists.mp this.symm)⟩
      · obtain ⟨x, n, k⟩ := val l
        refine ⟨x, n, k, ?_⟩
        by_cases ef : f = tt
        · subst ef; exact mark_tt.mpr (hG.certain hμ v l)
        · exact (row _ (lookup_mem _ _ _ l)).2 ef
  · obtain ⟨hμ, way⟩ := List.mem_filter.mp hm
    have way := wayP_iff.mp way
    obtain ⟨ρ0, _, r0⟩ := hG.compl μ hμ
    classical
    let ρ : Nat → Term := fun x => if ∃ p ∈ ps, p.2.1 = x then filler else ρ0 x
    have named : ∀ {v x}, Named w v x → ρ x = ρ0 x := fun {v x} n => by
      refine ite_eq_right fun ⟨p, hp', e⟩ => ?_
      have := (hp.fr p hp').un; rw [e, (nm_iff hw).mpr n] at this; cases this
    have flag : ∀ {b}, Fr w b .flag → ρ b = ρ0 b := fun {b} k => by
      refine ite_eq_right fun ⟨p, hp', e⟩ => ?_
      have := (hp.fr p hp').kd; rw [e, k.kd] at this; cases this
    have r : Rep w fe ρ μ := ⟨r0.out, fun v f l => by
      obtain ⟨x, n, k1, k2⟩ := r0.ent v f l
      refine ⟨x, n, by rw [named n, k1], ?_⟩
      obtain ⟨_, _, rfl | ⟨b, rfl, k⟩⟩ := hf.look l
      · exact k2
      · show ρ b = _; rw [flag k]; exact k2⟩
    have row : ∀ p ∈ fe, ρ ((List.lookup p.1 y.1).getD (valOf w.s p.1)) = hold μ p.1 ∧ (p.2 ≠ tt → tval ρ p.2 = mark μ p.1) := fun p hp' => by
      obtain ⟨x, n, _, k2⟩ := r.ent _ _ (hf.self _ hp')
      refine ⟨?_, fun _ => k2⟩
      cases h : List.lookup p.1 y.1 with
      | none => simp only [Option.getD_none, n.val]; exact r.val (has_iff.mpr ⟨_, hf.self _ hp'⟩) n
      | some x' =>
        obtain ⟨f, hx⟩ := subIn h
        have := way _ hx
        dsimp only at this
        rw [h] at this
        have h0 : at_ μ p.1 = none := by simpa using this.symm
        simp only [Option.getD_some, hold, h0, Option.getD_none]
        exact ite_eq_left ⟨_, hx, rfl⟩
    refine ⟨ρ, ⟨(call ρ).mpr ⟨μ, hμ, row⟩, (way_sem hy nd pa ρ).mpr fun p hp' => ?_⟩, fun v h => ?_, fun v f l => ?_⟩
    · obtain ⟨l, _, _⟩ := psIn (v := p.1) (x := p.2.1) (f := p.2.2) hp'
      obtain ⟨_, _, _, k⟩ := r.ent _ _ l
      rw [k, way p hp']; rfl
    · rw [has_false, lookup_way] at h
      split at h
      · rename_i hg
        obtain ⟨x, hx⟩ := (gone v).mp hg
        obtain ⟨f, hm⟩ := subIn hx
        have := way _ hm
        dsimp only at this
        rw [hx] at this
        simpa using this.symm
      · refine hG.out hμ (has_false.mpr ?_)
        split at h
        · simpa using h
        · exact h
    · rw [lookup_way] at l
      split at l
      · cases l
      rename_i hg
      split at l
      · rename_i hmb
        cases l' : List.lookup v fe with
        | none => rw [l'] at l; cases l
        | some f' =>
          rw [l'] at l; cases l
          obtain ⟨x, n, k, _⟩ := r.ent v _ l'
          obtain ⟨x', hx⟩ := mbIn hmb l'
          have := way _ hx
          dsimp only at this
          have ln : List.lookup v y.1 = none := by
            cases h : List.lookup v y.1 with
            | none => rfl
            | some x => exact absurd ((gone v).mpr ⟨x, h⟩) hg
          rw [ln] at this
          exact ⟨x, n, k, mark_tt.mpr (Option.isSome_iff_exists.mp this.symm)⟩
      · exact r.ent v f l

/-! ## The ways together -/

theorem Sep.nil {w : W} {b : List Goal} {fe : FEnv} : Sep w [] [] b fe := fun x h _ => by
  rcases h with h | ⟨v, _, h⟩ | ⟨v, h⟩
  · simp [goalsV] at h
  · simp [FEnv.has] at h
  · simp at h

theorem mem_joinD_nil {T : Sol → List Sol} {m : Sol} : m ∈ joinD [[]] T ↔ m ∈ T [] := by
  have hc : ∀ ν : Sol, Ref.compat [] ν = true := fun ν => by simp [Ref.compat]
  have hm : ∀ ν : Sol, Ref.merge [] ν = ν := fun ν => by simp [Ref.merge, List.filter_eq_self.mpr]
  simp only [mem_joinD, List.mem_singleton, exists_eq_left, hc, hm, true_and]
  exact ⟨fun ⟨ν, h, e⟩ => e ▸ h, fun h => ⟨m, h, rfl⟩⟩

/-- The parts of the ways are the whole. -/
theorem ways_all {d : List Triple} {ps : List (String × Nat × QTerm)} (nd : (ps.map (·.1)).Nodup) {G : List Sol} {e : Elt} {m : Nat} {x : Sol} :
    x ∈ evalElt m c d G e ↔ ∃ y ∈ presence ps, x ∈ evalElt m c d (G.filter (wayP ps y)) e := by
  rw [elt_linear]
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨y, hy, k⟩ := way_all (fun v => (at_ a v).isSome) ps nd
    exact ⟨y, hy, (elt_linear ..).mpr ⟨a, List.mem_filter.mpr ⟨ha, wayP_iff.mpr k⟩, hx⟩⟩
  · rintro ⟨y, _, hx⟩
    obtain ⟨a, ha, hx⟩ := (elt_linear ..).mp hx
    exact ⟨a, (List.mem_filter.mp ha).1, hx⟩

/-- What a way's result means: the element evaluated from the solutions of the way. -/
def WS (V : List Element) (D : Den) (F : List PDef) (c : Ctx) (classes : List Id) (inG : Bool) (w1 : W) (acc : List Goal) (fe : FEnv) (e : Elt)
    (ps : List (String × Nat × QTerm)) (w : W) (y : Way) (r : List Goal × FEnv) : Prop :=
  w.s.defs.toList <+: F → ∀ sc, ScOk V c classes inG sc → ∀ G, GS V D sc w1 acc fe G → ∀ m, evElt e ≤ m →
    GS V D sc w r.1 r.2 (evalElt m c (Metastrudel.Frontend.triples V sc classes) (G.filter (wayP ps y)) e)

theorem WS.le {inG : Bool} {w1 w w' : W} {acc : List Goal} {fe : FEnv} {e : Elt} {ps : List (String × Nat × QTerm)} (le : W.Le w w') {y : Way} {r : List Goal × FEnv}
    (h : WS V D F c classes inG w1 acc fe e ps w y r) : WS V D F c classes inG w1 acc fe e ps w' y r :=
  fun hF sc hs G hG m hm => (h (le.grows.defs.trans hF) sc hs G hG m hm).le le

theorem ways_union (hD : DefEq V D F) {inG : Bool} {w1 w w' : W} (hw : w.Ok) (hw' : w'.Ok) (le : W.Le w w') {acc : List Goal} {fe : FEnv} {e : Elt}
    {ps : List (String × Nat × QTerm)} (nd : (ps.map (·.1)).Nodup) {rs : List (List Goal × FEnv)} (gr : ∀ r ∈ rs, GR w [] r.1 r.2)
    (hr : All2 (WS V D F c classes inG w1 acc fe e ps w) (presence ps) rs) {L : UL} {flagged : List String} {cls : List (List QTerm × List Goal)} {j n : Nat} {d : Bool}
    {q : List Goal × FEnv} (u : UShape w w' id [] [] rs d L flagged cls j n q) (hF : w'.s.defs.toList <+: F) {sc : Scope} (hs : ScOk V c classes inG sc)
    {G : List Sol} (hG : GS V D sc w1 acc fe G) {m : Nat} (hm : evElt e ≤ m) :
    GS V D sc w' q.1 q.2 (evalElt m c (Metastrudel.Frontend.triples V sc classes) G e) := by
  have := UShape.sem hD hs.ctx hw hw' le (acc := []) (fe := []) GI.nil gr (by intro r _ v f _ l; simp at l) u hF GS.nil (WrapS.id hs.ctx) (fun _ => ⟨rfl, fun _ _ => rfl⟩)
    (All2.mapR (fun (y : Way) => fun _ : Sol => evalElt m c (Metastrudel.Frontend.triples V sc classes) (G.filter (wayP ps y)) e)
      ((hr.flip).imp fun r y (k : WS V D F c classes inG w1 acc fe e ps w y r) _ _ => GS.inS hs.ctx (k (le.grows.defs.trans hF) sc hs G hG m hm)))
    fun _ _ => Sep.nil
  refine this.mem fun x => ?_
  rw [mem_joinD_nil, ways_all nd]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩; exact ⟨_, ⟨y, hy, rfl⟩, h⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩; exact ⟨y, hy, h⟩

/-! ## The elements of a group in turn -/

theorem evElt_lt : ∀ {es : List Elt} {e : Elt}, e ∈ es → evElt e + 1 ≤ evL es
  | [], _, h => by simp at h
  | e' :: es, e, h => by
    simp only [evL]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := evElt_lt h; omega

/-- With enough fuel a group is evaluated element by element. -/
theorem evalElts_fold {d : List Triple} {M : Nat} : ∀ (es : List Elt) (m : Nat) (G : List Sol), evL es ≤ m → (∀ e ∈ es, evElt e ≤ M) →
    evalElts m c d G es = es.foldl (fun G e => evalElt M c d G e) G
  | [], m, G, h, _ => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from h)
    simp only [evalElts, List.foldl_nil]
  | e :: es, m, G, h, hM => by
    simp only [evL] at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) h)
    simp only [evalElts, List.foldl_cons]
    rw [(eval_fuel c m M).2.1 d G e (by omega) (hM e (by simp))]
    exact evalElts_fold es m _ (by omega) fun e' h' => hM e' (by simp [h'])

/-! ## The filters of a group -/

/-- The conjunction built so far stands for the filters met so far. -/
inductive PM (nt : Query.NameTable) (A : Nat → List Elt → Prop) (w : W) : Option Frontend.Expr → List Sparql.Expr → Prop
  | none : PM nt A w Option.none []
  | one {x f} : XM nt A w x f → PM nt A w (some x) [f]
  | and {p fs y f} : PM nt A w (some p) fs → XM nt A w y f → PM nt A w (some (.and p y)) (fs ++ [f])

theorem PM.mono {nt : Query.NameTable} {A B : Nat → List Elt → Prop} {w w' : W} (h : W.Le w w') (hA : ∀ j g, A j g → B j g) {φ : Option Frontend.Expr}
    {fs : List Sparql.Expr} (k : PM nt A w φ fs) : PM nt B w' φ fs := by
  induction k with
  | none => exact .none
  | one a => exact .one (a.mono h hA)
  | and _ a ih => exact .and ih (a.mono h hA)

theorem PM.none_inv {nt : Query.NameTable} {A : Nat → List Elt → Prop} {w : W} {fs : List Sparql.Expr} (k : PM nt A w Option.none fs) : fs = [] := by cases k; rfl

theorem XM.atoms {nt : Query.NameTable} {A : Nat → List Elt → Prop} {w : W} {x : Frontend.Expr} {e : Sparql.Expr} (k : XM nt A w x e) :
    x.atomsAll fun j => ∃ g, A j g := by
  induction k with
  | or _ _ i j => exact ⟨i, j⟩
  | and _ _ i j => exact ⟨i, j⟩
  | not _ i => exact i
  | cmp _ _ => trivial
  | bound _ => trivial
  | @ex j g neg sp a => cases neg <;> exact ⟨g, a⟩

theorem PM.some_ok {nt : Query.NameTable} {A : Nat → List Elt → Prop} {w : W} {φ : Option Frontend.Expr} {fs : List Sparql.Expr} (k : PM nt A w φ fs) :
    ∀ p, φ = some p → p.opsOk ∧ p.atomsAll fun j => ∃ g, A j g := by
  induction k with
  | none => intro p h; cases h
  | one a => intro p h; cases h; exact ⟨a.ops, a.atoms⟩
  | and _ a ih => intro p h; cases h; obtain ⟨h1, h2⟩ := ih _ rfl; exact ⟨⟨h1, a.ops⟩, h2, a.atoms⟩

theorem tri_and {a b : Tri} : (a.and b == .true) = ((a == .true) && (b == .true)) := by cases a <;> cases b <;> rfl

theorem PM.eval {A : Nat → List Elt → Prop} {w : W} (hw : w.Ok) (hc : c.nt = env.nt) {d : List Triple} {μ : Sol} {σ : Nat → Bool}
    (hA : ∀ j g, A j g → ∀ m, evL g ≤ m → σ j = !(kept m c d μ g).isEmpty) {φ : Option Frontend.Expr} {fs : List Sparql.Expr} (k : PM env.nt A w φ fs) :
    ∀ m, (∀ f ∈ fs, evE f ≤ m) → ∀ p, φ = some p → (eval3 σ (rowS w.s μ) p == .true) = fs.all fun f => evalExpr m c d μ f == .true := by
  induction k with
  | none => intro m _ p h; cases h
  | one a => intro m h p e; cases e; rw [a.eval hw hc hA m (h _ (by simp))]; simp
  | and _ a ih =>
    intro m h p e; cases e
    simp only [eval3, tri_and, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    rw [ih m (fun f hf => h f (by simp [hf])) _ rfl, a.eval hw hc hA m (h _ (by simp))]

/-- The truth of an atom for a solution. -/
noncomputable def atomV (V : List Element) (D : Den) (sc : Scope) (w : W) (fe : FEnv) (μ : Sol) (j : Nat) : Bool :=
  @decide (∃ ρ, Rep w fe ρ μ ∧ GSat V D sc ρ (w.s.atoms.getD j failG)) (Classical.propDecidable _)

theorem filter_sem (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V env c) {inG : Bool} {w1 w w' : W} (le1 : W.Le w1 w) (hw : w.Ok)
    {acc : List Goal} {fe : FEnv} (he : FeOk w1 fe) (gi : GI w [] acc fe) {φ : Option Frontend.Expr} {fs : List Sparql.Expr}
    (hg : ∀ e, φ = some e → e.atomsAll (AtomG w fe)) (k : PM env.nt (AtomIs V D F c classes inG w1 acc fe w) w φ fs)
    {gs : List Goal} (x : ((finishFilter [] acc fe φ).run env).run w.s = (gs, w'.s)) (hF : w'.s.defs.toList <+: F) {sc : Scope} (hs : ScOk V c classes inG sc)
    {G : List Sol} (hG : GS V D sc w1 acc fe G) {m : Nat} (hm : ∀ f ∈ fs, evE f ≤ m) :
    GS V D sc w' gs fe (G.filter fun μ => fs.all fun f => evalExpr m c (Metastrudel.Frontend.triples V sc classes) μ f == .true) := by
  have hG' := hG.le le1
  have truth : w.s.defs.toList <+: F → ∀ j g, AtomIs V D F c classes inG w1 acc fe w j g → ∀ μ ∈ G, ∀ m, evL g ≤ m → ∀ ρ, Rep w fe ρ μ →
      (GSat V D sc ρ (w.s.atoms.getD j failG) ↔ (kept m c (Metastrudel.Frontend.triples V sc classes) μ g).isEmpty = false) := by
    intro hF2 j g ⟨goal, h1, h2⟩ μ hμ m hm ρ r
    have : w.s.atoms.getD j failG = goal := by rw [Array.getD_eq_getD_getElem?, h1]; rfl
    rw [this]
    exact h2 hF2 sc hs G hG m hm μ hμ ρ (r.back he le1)
  have value : w.s.defs.toList <+: F → ∀ μ ∈ G, ∀ j g, AtomIs V D F c classes inG w1 acc fe w j g → ∀ m, evL g ≤ m →
      atomV V D sc w fe μ j = !(kept m c (Metastrudel.Frontend.triples V sc classes) μ g).isEmpty := by
    intro hF2 μ hμ j g a m hm
    obtain ⟨ρ, _, r⟩ := hG'.compl μ hμ
    rw [Bool.eq_iff_iff, Bool.not_eq_true']
    simp only [atomV, decide_eq_true_eq]
    exact ⟨fun ⟨ρ', r', h⟩ => (truth hF2 j g a μ hμ m hm ρ' r').mp h, fun h => ⟨ρ, r, (truth hF2 j g a μ hμ m hm ρ r).mpr h⟩⟩
  obtain ⟨w2, e2, _, le2, _, sem⟩ := (finishFilter_sem hD hf hs.ctx hw gi (fun _ => hG') (σ := atomV V D sc w fe) φ fun e he' => by
    obtain ⟨h1, h2⟩ := k.some_ok e he'
    refine ⟨hg e he', h1, fun hF2 => atomsAll_mono' (fun j a => ?_) e h2⟩
    obtain ⟨g, a⟩ := a
    intro μ hμ ρ r
    rw [truth hF2 j g a μ hμ _ (Nat.le_refl _) ρ r, value hF2 μ hμ j g a _ (Nat.le_refl _), Bool.not_eq_true']).at_ x
  have hF' : w2.s.defs.toList <+: F := by rw [e2]; exact hF
  have hF2 := le2.grows.defs.trans hF'
  refine ((sem hF').world e2).mem fun μ => ?_
  cases φ with
  | none => obtain rfl := k.none_inv; simp
  | some p =>
    simp only [List.mem_filter]
    refine and_congr_right fun hμ => ?_
    rw [keepS, k.eval hw hc.nt (fun j g a m hm => value hF2 μ hμ j g a m hm) m hm p rfl]

/-! ## The group -/

theorem filtersOf_snoc (d : List Elt) (e : Elt) : filtersOf (d ++ [e]) = filtersOf d ++ filtersOf [e] := by simp only [filtersOf, List.filterMap_append]

theorem elts_sem {n : Nat} (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V env c)
    (he : EltSem env V D F c classes n) (hx : ExprSem env V D F c classes n) : GroupSem env V D F c classes (n + 1) := by
  intro w fe0 acc0 es mu inG hw hn g0 hm0 hab nm
  have hf0 := g0.eo
  have nm := NmG.all.mp nm
  obtain ⟨okE, okX⟩ := group_ok hab
  have ne : ∀ e ∈ es, needElt e ≤ n := fun e h => by have := needG_mem h; omega
  have fl0 : ∀ v f, List.lookup v fe0 = some f → f = tt ∨ ∃ b, f = .var b := fun v f l => hf0.flag l
  let J : List Elt → W → List Goal × FEnv → Prop := fun d w1 q => EI w w1 fe0 d q ∧
    (w1.s.defs.toList <+: F → ∀ sc, ScOk V c classes inG sc → ∀ G, GS V D sc w acc0 fe0 G → ∀ M, (∀ e ∈ es, evElt e ≤ M) →
      GS V D sc w1 q.1 q.2 (d.foldl (fun G e => evalElt M c (Metastrudel.Frontend.triples V sc classes) G e) G))
  simp only [trElts]
  refine Run.bind (Q := J es) ?_ fun w1 q h1 le1 ⟨I, Is⟩ => ?_
  · have start : J [] w (acc0, fe0) :=
      ⟨⟨g0, fun _ l => l, fun v b l _ => ⟨b, l⟩, by simp, fun v h => Or.inl h, fun v b l => Or.inl l⟩, fun _ sc _ G hG M _ => hG⟩
    refine Run.forIn _ J es [] w _ hw start ?_
    rintro w1 done e ⟨acc, fe⟩ h1 le1 hd ⟨I, Is⟩
    obtain ⟨tl, hd⟩ := hd
    have hes : es = done ++ e :: tl := by rw [show es = [] ++ es from rfl, hd]
    have heM : e ∈ es := by rw [hes]; simp
    have hM := I.flags fl0 hm0
    have oE := eltOk_of (okE _ _ _ hes)
    have hf' := I.gi.eo
    dsimp only at hM hf' Is
    have main : Run env w1
        (if List.isEmpty (maybeBefore fe e) = true then do
            let x ← trElt n fe acc e
            pure (ForInStep.yield (x.fst, x.snd))
          else do
            let args ← envArgs fe
            let aj ← newDef [(args, orderGoals acc)] args.length
            let ps ← withFresh (maybeBefore fe e)
            let rs ← List.mapM (fun (c : List (String × Nat) × List Goal) => do
                let a ← envArgsSub c.1 fe
                trElt n ((fe.filter fun p => !(c.1.map (·.1)).contains p.1).map fun p =>
                    if (maybeBefore fe e).has p.1 = true then (p.1, tt) else p)
                  (callDef aj a :: c.2) e)
              (presence ps)
            let x ← unionCore id [] [] rs
            pure (ForInStep.yield (x.fst, x.snd)) : TM (ForInStep (List Goal × FEnv)))
        (fun w2 r => ∃ b', r = .yield b' ∧ J (done ++ [e]) w2 b') := by
      split
      · rename_i hem
        refine Run.bind (he w1 fe acc e mu _ inG h1 (ne e heM) I.gi (fun v hv f l => ?_) hM oE (nm e heM)) fun w2 r h2 le2 p =>
          Run.pure h2 _ ⟨_, rfl, I.step le1.grows.next p.1, fun hF sc hs G hG M hM' => ?_⟩
        · rcases hf'.flag l with rfl | ⟨b, rfl⟩
          · rfl
          · have := (mem_maybe hf').mpr ⟨⟨b, rfl⟩, l, hv⟩
            rw [List.isEmpty_iff.mp hem] at this; simp at this
        · rw [List.foldl_append]
          exact p.2 hF sc hs _ (Is (le2.grows.defs.trans hF) sc hs G hG M hM') M (hM' e heM)
      · refine Run.bind (Run.envArgs h1 hf') fun w0 l _ _ q0 => ?_
        obtain ⟨rfl, rfl⟩ := q0
        have fit : Fits w0 fe (pairs w0.s fe) := pairs_fits hf' hf'.self
        refine Run.bind (Run.newDefIs h1 _ fit.wf _ _ fun c hc => ?_) fun w2 aj h2 le2 ⟨da, dis⟩ => ?_
        · rw [List.mem_singleton] at hc; subst hc; exact I.gi.closeNil h1 fit
        refine Run.bind (Run.withFresh h2 _) fun w3 ps h3 le3 hps => ?_
        refine Run.bind (Run.mapM (env := env) _ (fun d w4 (rs : List (List Goal × FEnv)) => W.Le w3 w4 ∧ (d ≠ [] → rs ≠ []) ∧ (∀ r ∈ rs, WR w4 fe e r) ∧
            All2 (WS V D F c classes inG w0 acc fe e ps w4) d rs)
          (presence ps) [] w3 [] h3 ⟨W.Le.refl _, by simp, by simp, .nil⟩ fun w4 d y rs h4 le4 hy hi => ?_) fun w4 rs h4 le4 hrs => ?_
        · have le04 := (le2.trans le3).trans le4
          have d4 := (da.le (le3.trans le4))
          rw [← pairs_le le04 hf'] at d4
          have hp4 := hps.le h3 h4 le4
          refine Run.bind (way_start h4 (hf'.le h1 h4 le04) hM d4 hp4 (presence_way ps y hy)) fun w5 a h5 le5 ⟨ea, ga, cla, fla, k⟩ => ?_
          refine (he w5 _ _ e mu _ inG h5 (ne e heM) ga cla fla oE (nm e heM)).post fun w6 r h6 le6 p =>
            ⟨(le4.trans le5).trans le6, by simp, fun r' hr' => ?_, ?_⟩
          · rcases List.mem_append.mp hr' with hr' | hr'
            · have k' := hi.2.2.1 r' hr'; exact ⟨k'.gr.le h4 h6 (le5.trans le6), k'.keep, k'.cert, k'.new⟩
            · rw [List.mem_singleton] at hr'; subst hr'; exact k _ _ p.1
          · refine .snoc (hi.2.2.2.imp fun _ _ h => h.le (le5.trans le6)) fun hF sc hs G hG M hM' => ?_
            refine p.2 hF sc hs _ ?_ M hM'
            have dj := defs_look ((le5.trans le6).grows.defs.trans hF) (defs_grow (le3.trans le4) dis)
            rw [← pairs_le le04 hf'] at dj
            have := (start_sem hD hs.ctx h4 (hf'.le h1 h4 le04) (hG.le le04) dj hp4 hy).le le5
            rw [ea]; exact this
        · obtain ⟨_, r1, r2, r3⟩ := hrs
          simp only [List.nil_append] at r1 r2 r3
          have rne := r1 (presence_ne ps)
          have le14 := (le2.trans le3).trans le4
          have nd : (ps.map (·.1)).Nodup := by
            have : ps.map (·.1) = (maybeBefore fe e).map (·.1) := by rw [← hps.ent, List.map_map]; rfl
            rw [this]; unfold maybeBefore; exact hf'.nd.sublist (List.filter_sublist.map _)
          refine Run.bind (unionCore_shape (w0 := w0) (wrap := id) (fe := []) (acc := [])
            (cert := certE e ++ (fe.filter (·.2 == tt)).map (·.1)) (scope := fe.map (·.1) ++ scopeE e) h4 le14.grows.next GI.nil
            (fun r hr => (r2 r hr).gr) ScopeOk.id (fun _ _ => rne) (fun r hr v hv => ?_) (by intro v _ f l; simp at l)
            fun v hv r hr => ?_) fun w5 q h5 le5 ⟨u, d, L, flagged, cls, j, nn, sh⟩ => Run.pure h5 _ ⟨_, rfl, I.ways le1.grows.next rne (fun r hr => ⟨_, r2 r hr⟩)
              (fun v hv => ?_) (fun v hv => ?_) u, fun hF sc hs G hG M hM' => ?_⟩
          · rcases (r2 r hr).new v hv with hv | hv
            · obtain ⟨f, l⟩ := has_iff.mp hv
              exact List.mem_append_left _ (List.mem_map.mpr ⟨_, lookup_mem _ _ _ l, rfl⟩)
            · exact List.mem_append_right _ hv
          · rcases List.mem_append.mp hv with hv | hv
            · exact (r2 r hr).cert v hv
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
              obtain ⟨hp, hp2⟩ := List.mem_filter.mp hp
              have l := hf'.self p hp
              rw [eq_of_beq hp2] at l
              refine (r2 r hr).keep _ _ ?_ l
              cases hm : (maybeBefore fe e).has p.1 with
              | false => rfl
              | true => obtain ⟨_, l', _⟩ := (has_maybe hf').mp hm; rw [l] at l'; simp [tt] at l'
          · rcases hv with hv | hv
            · exact List.mem_append_left _ hv
            · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨lookup_mem _ _ _ hv, by simp⟩, rfl⟩)
          · exact (List.mem_append.mp hv).imp has_of_mem id
          · rw [List.foldl_append]
            exact ways_union hD h4 h5 le5 nd (fun r hr => (r2 r hr).gr) r3 sh hF hs
              (Is ((le14.trans le5).grows.defs.trans hF) sc hs G hG M hM') (hM' e heM)
    cases e with
    | filter x =>
      refine Run.pure h1 _ ⟨_, rfl, I.step le1.grows.next (EP.refl I.gi x), fun hF sc hs G hG M hM' => ?_⟩
      rw [List.foldl_append]
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (evElt_pos _) (hM' _ heM))
      simpa only [List.foldl_cons, List.foldl_nil, evalElt] using Is hF sc hs G hG _ hM'
    | triple s p o => exact main
    | union brs => exact main
    | optional g sp => exact main
    | minus g sp => exact main
    | graph nd g sp => exact main
  · obtain ⟨acc, fe⟩ := q
    dsimp only
    have hM := I.flags fl0 hm0
    have gi := I.gi
    dsimp only at hM gi Is
    let K : List Elt → W → Option Frontend.Expr → Prop := fun d w2 φ => (∀ e, φ = some e → e.atomsAll (AtomG w2 fe)) ∧
      W.Le w1 w2 ∧ PM env.nt (AtomIs V D F c classes inG w1 acc fe w2) w2 φ (filtersOf d)
    refine Run.bind (Q := K es) ?_ fun w2 φ h2 le2 ⟨hφ, _, hp⟩ => ?_
    · refine Run.forIn _ K es [] w1 none h1 ⟨by simp, W.Le.refl _, .none⟩ ?_
      intro w2 d e φ h2 le2 hd ⟨hφ, _, hp⟩
      have heM : e ∈ es := by obtain ⟨tl, hd⟩ := hd; rw [show es = [] ++ es from rfl, hd]; simp
      have skip : filtersOf [e] = [] → K (d ++ [e]) w2 φ := fun h => ⟨hφ, le2, by rw [filtersOf_snoc, h, List.append_nil]; exact hp⟩
      cases e with
      | filter x =>
        have nx := ne _ heM
        simp only [needElt] at nx
        refine Run.bind (hx w2 fe acc x _ inG h2 (by omega) (gi.le h1 h2 le2) hM (okX x heM) (by have := nm _ heM; unfold NmElt at this; exact this)) fun w3 y h3 le3 hy =>
          Run.pure h3 _ ⟨_, rfl, fun z hz => ?_, le2.trans le3, ?_⟩
        · cases φ with
          | none => cases hz; exact hy.1
          | some p => cases hz; exact ⟨atomsAll_mono' (fun j => AtomG.le le3) p (hφ p rfl), hy.1⟩
        · have hy2 := hy.2.mono (W.Le.refl _) fun _ _ k => AtomIs.back le2 k
          have hp := hp.mono le3 fun _ _ k => AtomIs.up le3 k
          rw [filtersOf_snoc, show filtersOf [.filter x] = [x] from rfl]
          cases φ with
          | none => rw [hp.none_inv]; exact .one hy2
          | some p => exact .and hp hy2
      | triple s p o => exact Run.pure h2 _ ⟨_, rfl, skip rfl⟩
      | union brs => exact Run.pure h2 _ ⟨_, rfl, skip rfl⟩
      | optional g sp => exact Run.pure h2 _ ⟨_, rfl, skip rfl⟩
      | minus g sp => exact Run.pure h2 _ ⟨_, rfl, skip rfl⟩
      | graph nd g sp => exact Run.pure h2 _ ⟨_, rfl, skip rfl⟩
    · refine Run.bind (finishFilter_guard h2 (gi.le h1 h2 le2) φ hφ).exact fun w3 gs h3 le3 ⟨r, x⟩ => Run.pure h3 _
        ⟨⟨r.finish (Or.inl rfl), I.sure, I.flg, I.cert, I.new, I.lo⟩, fun hF sc hs G hG m hm => ?_⟩
      have hM' : ∀ e ∈ es, evElt e ≤ m := fun e h => by have := evElt_lt h; omega
      rw [evalElts_fold es m G hm hM']
      exact (filter_sem hD hf hc le2 h2 gi.eo (gi.le h1 h2 le2) hφ hp x hF hs (Is ((le2.trans le3).grows.defs.trans hF) sc hs G hG m hM')
        fun f h => by have := evE_filters f h; omega).order

/-- **Every filter, element and group the translator makes means what the reference says**, given
fuel for its depth. -/
theorem translator_sem (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V env c) :
    ∀ n, ExprSem env V D F c classes n ∧ EltSem env V D F c classes n ∧ GroupSem env V D F c classes n
  | 0 => by
    refine ⟨fun w fe base e M inG _ hn => ?_, fun w fe acc e mu M inG _ hn => ?_, fun w fe acc es mu inG _ hn => ?_⟩
    · cases e <;> simp [needE] at hn
    · cases e <;> simp [needElt] at hn
    · have := needG_pos es; omega
  | n + 1 =>
    have ⟨hx, he, ht⟩ := translator_sem hD hf hc n
    have tg := (translator_guard env n).2.2
    ⟨expr_sem hD tg ht hx, elt_sem hD hf hc tg ht, elts_sem hD hf hc he hx⟩
end
end Metastrudel.Frontend.Sparql
