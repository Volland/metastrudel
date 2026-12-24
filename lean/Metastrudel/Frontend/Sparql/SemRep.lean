import Metastrudel.Frontend.Sparql.SemSol

/-!
# Rows and solutions

Task 4.1 (add-query-frontends-proofs), part B. `Rep w fe ρ μ`: the valuation `ρ` stands for the
solution `μ` in the environment `fe`. A variable's column holds its value, or the filler when it
is unbound, and its flag says which. So the row is a function of the solution (`rep_iff_row`),
and valuations of two groups that stand for the same values can be glued. `GS` says that goals
and a list of solutions mean the same, and `close_sat` that a definition made of such goals holds
exactly of the rows of those solutions.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Clause Slot)

/-! ## The variables of guarded goals -/

theorem on_goalsV {S : Sigs} {κ : Nat → VKind} {base : List Goal} : ∀ {gs : List Goal}, On S κ base gs →
    ∀ x ∈ goalsV gs, x ∈ gvars gs
  | [], _, x, h => by simp [goalsV] at h
  | g :: gs, o, x, h => by
    rw [gvars_cons, List.mem_append]
    simp only [goalsV, List.mem_append] at h
    have o1 : On S κ base [g] := fun y hy => o y (by rw [flatPos_cons]; exact List.mem_append_left _ hy)
    have o2 : On S κ base gs := fun y hy => o y (by rw [flatPos_cons]; exact List.mem_append_right _ hy)
    refine h.imp (fun h => ?_) (on_goalsV o2 x)
    cases g with
    | match_ m => simpa [gvars, flatPos, goalVs, goalV] using h
    | call p args => simpa [gvars, flatPos, goalVs, goalV] using h
    | not b =>
      have ok := o1 (.not b) (by simp [flatPos])
      simp only [goalV] at h
      refine mem_gvars.mpr ⟨.not b, by simp [flatPos], ?_⟩
      have : ∀ l : List Goal, (∀ g ∈ l, ∃ p args, g = .call p args) → x ∈ goalsV l → x ∈ goalVs (.not l) := by
        intro l
        induction l with
        | nil => intro _ h; simp [goalsV] at h
        | cons y l ih =>
          intro hl h
          obtain ⟨p, args, rfl⟩ := hl y (by simp)
          simp only [goalsV, goalV, List.mem_append] at h
          simp only [goalVs, List.flatMap_cons, List.mem_append] at ih ⊢
          exact h.imp id (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
      exact this b (fun g hg => by obtain ⟨p, a, e, _⟩ := ok g hg; exact ⟨p, a, e⟩) h
    | within s b =>
      simp only [goalV, List.mem_append] at h
      rw [gvars, flatPos_within, List.flatMap_cons, List.mem_append]
      refine h.imp id fun h => ?_
      exact on_goalsV (gs := b) (fun y hy => o1 y (by rw [flatPos_within]; exact List.mem_cons_of_mem _ hy)) x h
    | or a b => exact (show False from o1 (.or a b) (by simp [flatPos])).elim
    | pi n b => exact (show False from o1 (.pi n b) (by simp [flatPos])).elim
    | sigma n b => exact (show False from o1 (.sigma n b) (by simp [flatPos])).elim
    | hyp a b => exact (show False from o1 (.hyp a b) (by simp [flatPos])).elim

/-! ## A valuation stands for a solution -/

/-- The Term a variable's column holds. -/
def hold (μ : Sol) (v : String) : Term := (at_ μ v).getD filler
/-- The Term a variable's flag holds. -/
def mark (μ : Sol) (v : String) : Term := .val (.bool (at_ μ v).isSome)

structure Rep (w : W) (fe : FEnv) (ρ : Nat → Term) (μ : Sol) : Prop where
  out : ∀ v, fe.has v = false → at_ μ v = none
  ent : ∀ v f, List.lookup v fe = some f → ∃ x, Named w v x ∧ ρ x = hold μ v ∧ tval ρ f = mark μ v

theorem mark_tt {ρ : Nat → Term} {μ : Sol} {v : String} : tval ρ tt = mark μ v ↔ ∃ t, at_ μ v = some t := by
  simp only [tt, tval, mark, Term.val.injEq, Value.bool.injEq]
  rw [eq_comm, Option.isSome_iff_exists]

section
variable {w w' : W} {fe fe' : FEnv} {ρ ρ' : Nat → Term} {μ ν : Sol}

theorem Rep.sure (r : Rep w fe ρ μ) {v : String} (h : List.lookup v fe = some tt) : ∃ t, at_ μ v = some t := by
  obtain ⟨_, _, _, h⟩ := r.ent v _ h; exact mark_tt.mp h

theorem Rep.val (r : Rep w fe ρ μ) {v : String} {x : Nat} (h : fe.has v = true) (n : Named w v x) : ρ x = hold μ v := by
  obtain ⟨f, l⟩ := has_iff.mp h
  obtain ⟨y, n', e, _⟩ := r.ent v f l
  unfold Named at n n'; rw [n] at n'; cases n'; exact e

theorem Rep.le (h : W.Le w w') (r : Rep w fe ρ μ) : Rep w' fe ρ μ :=
  ⟨r.out, fun v f l => by obtain ⟨x, n, k⟩ := r.ent v f l; exact ⟨x, n.le h, k⟩⟩

/-- Only the columns and flags of the environment matter. -/
theorem Rep.congr (r : Rep w fe ρ μ) (h1 : ∀ v x, fe.has v = true → Named w v x → ρ' x = ρ x)
    (h2 : ∀ v b, List.lookup v fe = some (.var b) → ρ' b = ρ b) : Rep w fe ρ' μ :=
  ⟨r.out, fun v f l => by
    obtain ⟨x, n, e, m⟩ := r.ent v f l
    refine ⟨x, n, (h1 v x (has_iff.mpr ⟨f, l⟩) n).trans e, ?_⟩
    rw [← m]
    cases f with
    | var b => exact h2 v b l
    | _ => rfl⟩

/-- Two valuations that stand for solutions with the same values agree on the environment. -/
theorem Rep.agree (r : Rep w fe ρ μ) (r' : Rep w' fe' ρ' ν) {v : String} (h : at_ μ v = at_ ν v) :
    (∀ x, fe.has v = true → fe'.has v = true → Named w v x → Named w' v x → ρ x = ρ' x) ∧
    ∀ f f', List.lookup v fe = some f → List.lookup v fe' = some f' → tval ρ f = tval ρ' f' := by
  refine ⟨fun x h1 h2 n n' => ?_, fun f f' l l' => ?_⟩
  · rw [r.val h1 n, r'.val h2 n']; simp only [hold, h]
  · obtain ⟨_, _, _, m⟩ := r.ent v f l
    obtain ⟨_, _, _, m'⟩ := r'.ent v f' l'
    rw [m, m']; simp only [mark, h]
end

/-! ## Rows -/

/-- What the arguments of one entry of an environment hold for a solution. -/
def cell (μ : Sol) (p : String × QTerm) : List Term := match p.2 with
  | .var _ => [mark μ p.1, hold μ p.1]
  | _ => [hold μ p.1]

/-- What the arguments of an environment hold for a solution. -/
def rowOf (fe : FEnv) (μ : Sol) : List Term := fe.flatMap (cell μ)

theorem rowOf_congr {μ ν : Sol} : ∀ {fe : FEnv}, (∀ v, fe.has v = true → at_ μ v = at_ ν v) → rowOf fe μ = rowOf fe ν
  | [], _ => rfl
  | (v, f) :: fe, h => by
    have ih := rowOf_congr (fe := fe) (μ := μ) (ν := ν) fun u hu => h u (by simp only [FEnv.has, List.any_cons] at hu ⊢; simp [hu])
    have hv := h v (by simp [FEnv.has])
    unfold rowOf at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, ih]
    simp only [cell, mark, hold, hv]

/-- Every certain variable of the environment is bound. -/
def Certain (fe : FEnv) (μ : Sol) : Prop := ∀ v, List.lookup v fe = some tt → ∃ t, at_ μ v = some t

theorem rep_row {w : W} {fe : FEnv} (hf : FeOk w fe) {ρ : Nat → Term} {μ : Sol} (r : Rep w fe ρ μ) :
    ((pairs w.s fe).map (·.2)).map (tval ρ) = rowOf fe μ := by
  have : ∀ l : FEnv, (∀ p ∈ l, p ∈ fe) → ((pairs w.s l).map (·.2)).map (tval ρ) = rowOf l μ := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro h
      obtain ⟨v, f⟩ := p
      have ih := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      have l' := hf.self _ (h (v, f) (by simp))
      obtain ⟨x, n, e, m⟩ := r.ent v f l'
      unfold pairs rowOf at ih ⊢
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, ih]
      congr 1
      obtain ⟨_, _, rfl | ⟨b, rfl, _⟩⟩ := hf.look l'
      · simp [cell, pairOf, tt, n.val, tval, e]
      · simp only [cell, pairOf, n.val, List.map_cons, List.map_nil, ← m, ← e]; rfl
  exact this fe fun _ h => h

/-- **The row determines the solution**, as far as the environment goes. -/
theorem row_rep {w : W} {fe : FEnv} (hf : FeOk w fe) {ρ : Nat → Term} {μ : Sol} (ho : ∀ v, fe.has v = false → at_ μ v = none)
    (hc : Certain fe μ) (e : ((pairs w.s fe).map (·.2)).map (tval ρ) = rowOf fe μ) : Rep w fe ρ μ := by
  refine ⟨ho, fun v f l => ?_⟩
  have : ∀ l : FEnv, (∀ p ∈ l, p ∈ fe) → ((pairs w.s l).map (·.2)).map (tval ρ) = rowOf l μ →
      ∀ v f, (v, f) ∈ l → ∃ x, Named w v x ∧ ρ x = hold μ v ∧ tval ρ f = mark μ v := by
    intro l
    induction l with
    | nil => intro _ _ v f h; simp at h
    | cons p l ih =>
      intro h e v f hm
      obtain ⟨u, g⟩ := p
      have lu := hf.self _ (h (u, g) (by simp))
      obtain ⟨x, n, k⟩ := hf.look lu
      unfold pairs rowOf at e
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append] at e
      dsimp only at n k
      have key := List.append_inj e (by rcases k with rfl | ⟨b, rfl, _⟩ <;> simp [cell, pairOf, tt])
      rcases List.mem_cons.mp hm with h' | h'
      · cases h'
        refine ⟨x, n, ?_⟩
        rcases k with rfl | ⟨b, rfl, _⟩
        · have := key.1
          simp only [cell, pairOf, tt, n.val, List.map_cons, List.map_nil, tval, List.cons.injEq, and_true] at this
          exact ⟨this, mark_tt.mpr (hc v lu)⟩
        · have := key.1
          simp only [cell, pairOf, n.val, List.map_cons, List.map_nil, tval, List.cons.injEq, and_true] at this
          exact ⟨this.2, this.1⟩
      · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) key.2 v f h'
  exact this fe (fun _ h => h) e v f (lookup_mem _ _ _ l)

theorem pairs_arg {w : W} {fe : FEnv} (hf : FeOk w fe) : ∀ t ∈ (pairs w.s fe).map (·.2), Arg t := by
  intro t ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  rcases of_mem_pairs hf hz with ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl | rfl⟩ <;> trivial

/-! ## Goals and lists of solutions -/

/-- The goals `gs` with environment `fe` have the solutions `G`. -/
structure GS (V : List Element) (D : Den) (s : Scope) (w : W) (gs : List Goal) (fe : FEnv) (G : List Sol) : Prop where
  sound : ∀ ρ, GSatL V D s ρ gs → ∃ μ ∈ G, Rep w fe ρ μ
  compl : ∀ μ ∈ G, ∃ ρ, GSatL V D s ρ gs ∧ Rep w fe ρ μ
  func : ∀ μ ∈ G, Fun μ

section
variable {V : List Element} {D : Den} {F : List PDef} {s : Scope} {w w' : W} {gs : List Goal} {fe : FEnv} {G : List Sol}

theorem GS.nil : GS V D s w [] [] [[]] where
  sound := fun _ _ => ⟨[], by simp, ⟨fun _ _ => rfl, fun _ _ h => by simp at h⟩⟩
  compl := fun μ h => by
    rw [List.mem_singleton] at h; subst h
    exact ⟨fun _ => filler, trivial, ⟨fun _ _ => rfl, fun _ _ h => by simp at h⟩⟩
  func := fun μ h => by rw [List.mem_singleton] at h; subst h; exact Fun.nil

theorem GS.le (h : W.Le w w') (g : GS V D s w gs fe G) : GS V D s w' gs fe G where
  sound := fun ρ hρ => by obtain ⟨μ, hm, r⟩ := g.sound ρ hρ; exact ⟨μ, hm, r.le h⟩
  compl := fun μ hm => by obtain ⟨ρ, hρ, r⟩ := g.compl μ hm; exact ⟨ρ, hρ, r.le h⟩
  func := g.func

theorem GS.order (g : GS V D s w gs fe G) : GS V D s w (orderGoals gs) fe G where
  sound := fun ρ hρ => g.sound ρ ((gsatL_order gs).mp hρ)
  compl := fun μ hm => by obtain ⟨ρ, hρ, r⟩ := g.compl μ hm; exact ⟨ρ, (gsatL_order gs).mpr hρ, r⟩
  func := g.func

theorem GS.certain (g : GS V D s w gs fe G) {μ : Sol} (h : μ ∈ G) : Certain fe μ := fun _ l => by
  obtain ⟨_, _, r⟩ := g.compl μ h; exact r.sure l
theorem GS.out (g : GS V D s w gs fe G) {μ : Sol} (h : μ ∈ G) {v : String} (hv : fe.has v = false) : at_ μ v = none := by
  obtain ⟨_, _, r⟩ := g.compl μ h; exact r.out v hv

/-- A solution cut down to the variables of an environment. -/
def restr (fe : FEnv) (μ : Sol) : Sol := μ.filter fun p => fe.has p.1

theorem at_restr (fe : FEnv) (μ : Sol) (v : String) : at_ (restr fe μ) v = if fe.has v = true then at_ μ v else none := by
  unfold restr at_
  induction μ with
  | nil => simp
  | cons p μ ih =>
    obtain ⟨u, t⟩ := p
    rw [List.filter_cons]
    by_cases h : v = u
    · subst h
      split
      · rename_i h; simp only at h; simp
      · rename_i h; simp only at h; rw [ih]; simp [h]
    · split
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr h]; exact ih
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr h]; exact ih

theorem Fun.restr {μ : Sol} (h : Fun μ) (fe : FEnv) : Fun (restr fe μ) := fun v t hm => by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
  rw [at_restr, ite_eq_left h2]; exact h v t h1

theorem rowOf_restr (fe : FEnv) (μ : Sol) : rowOf fe (restr fe μ) = rowOf fe μ :=
  rowOf_congr fun v hv => by rw [at_restr, ite_eq_left hv]

/-- A valuation stands for the part of a solution that a part of the environment sees. -/
theorem Rep.restr {w : W} {fe fe' : FEnv} (hsub : ∀ v f, List.lookup v fe' = some f → List.lookup v fe = some f) {ρ : Nat → Term} {μ : Sol}
    (r : Rep w fe ρ μ) : Rep w fe' ρ (Sparql.restr fe' μ) :=
  ⟨fun v h => by rw [at_restr, h]; rfl, fun v f l => by
    obtain ⟨x, n, k1, k2⟩ := r.ent v f (hsub v f l)
    have hv := has_iff.mpr ⟨f, l⟩
    exact ⟨x, n, by rw [k1]; simp only [hold, at_restr, hv, ite_true], by rw [k2]; simp only [mark, at_restr, hv, ite_true]⟩⟩

/-- **A definition made of a group's goals**, with the arguments of a part `fe'` of its environment,
holds of the rows of the group's solutions. -/
theorem close_sat (hD : DefEq V D F) (hs : isContextB V s = true) {j n : Nat} {fe' : FEnv} (hf : FeOk w fe')
    (hsub : ∀ v f, List.lookup v fe' = some f → List.lookup v fe = some f) (g : GS V D s w gs fe G)
    (hj : F[j]? = some ⟨[((pairs w.s fe').map (·.2), orderGoals gs)], n⟩) {ρ : Nat → Term} {args : List QTerm} (ha : ∀ t ∈ args, Arg t) :
    GSat V D s ρ (callDef j args) ↔ ∃ μ ∈ G, args.map (tval ρ) = rowOf fe' μ := by
  have sub : ∀ {ρ μ}, Rep w fe ρ μ → ((pairs w.s fe').map (·.2)).map (tval ρ) = rowOf fe' μ := fun r => by
    rw [rep_row hf (r.restr hsub), rowOf_restr]
  rw [callDef_sat hD hs hj ha (by simpa using pairs_arg hf)]
  simp only [List.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨ρ', h1, h2⟩
    obtain ⟨μ, hm, r⟩ := g.order.sound ρ' h1
    exact ⟨μ, hm, h2 ▸ sub r⟩
  · rintro ⟨μ, hm, h⟩
    obtain ⟨ρ', h1, r⟩ := g.order.compl μ hm
    exact ⟨ρ', h1, (sub r).trans h.symm⟩

/-- The Call of such a definition, as the first goal of another group. -/
theorem GS.left (hD : DefEq V D F) (hs : isContextB V s = true) {j n : Nat} {fe' : FEnv} (hf : FeOk w fe') (le : W.Le w w')
    (hsub : ∀ v f, List.lookup v fe' = some f → List.lookup v fe = some f) (g : GS V D s w gs fe G)
    (hj : F[j]? = some ⟨[((pairs w.s fe').map (·.2), orderGoals gs)], n⟩) :
    GS V D s w' [callDef j ((pairs w.s fe').map (·.2))] fe' (G.map (restr fe')) := by
  have key : ∀ ρ, GSatL V D s ρ [callDef j ((pairs w.s fe').map (·.2))] ↔ ∃ μ ∈ G, ((pairs w.s fe').map (·.2)).map (tval ρ) = rowOf fe' μ :=
    fun ρ => by simp only [GSatL, and_true]; exact close_sat hD hs hf hsub g hj (pairs_arg hf)
  refine ⟨fun ρ h => ?_, fun μ h => ?_, fun μ h => ?_⟩
  · obtain ⟨μ, hm, e⟩ := (key ρ).mp h
    refine ⟨_, List.mem_map.mpr ⟨μ, hm, rfl⟩, Rep.le le (row_rep hf (fun v hv => by rw [at_restr, hv]; rfl) (fun v l => ?_) (by rw [rowOf_restr]; exact e))⟩
    rw [at_restr, ite_eq_left (has_iff.mpr ⟨_, l⟩)]; exact g.certain hm v (hsub v _ l)
  · obtain ⟨μ, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨ρ, h1, r⟩ := g.compl μ hm
    have r' := r.restr hsub
    exact ⟨ρ, (key ρ).mpr ⟨μ, hm, by rw [rep_row hf r', rowOf_restr]⟩, r'.le le⟩
  · obtain ⟨μ, hm, rfl⟩ := List.mem_map.mp h; exact (g.func μ hm).restr fe'
end

end Metastrudel.Frontend.Sparql
