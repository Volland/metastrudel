import Metastrudel.Frontend.Sparql.GuardLoop
import Metastrudel.Frontend.Sparql.NonRec

/-!
# Naming keeps a clause guarded

`add-query-frontends-proofs` 1.4. `nameDefs` replaces placeholder ids and renumbers variables.
Neither changes a flag test or the position of an argument, so a clause that keeps a layout still
keeps it, for the layouts carried over to the new ids.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Query (Goal Slot Clause)

/-! ## Changing the predicates -/

/-- `f` carries the layouts `S` to `S'` and leaves the builtins alone. -/
structure SigMap (S S' : Sigs) (f : Id → Id) : Prop where
  sig : ∀ p σ, S p σ → S' (f p) σ
  low : ∀ p : Id, p.raw < 2 ^ 127 → f p = p
  high : ∀ p : Id, ¬ p.raw < 2 ^ 127 → ¬ (f p).raw < 2 ^ 127

theorem substL_map (f : Id → Id) : ∀ gs : List Goal, substL f gs = gs.map (substG f)
  | [] => rfl
  | g :: gs => by simp only [substL, List.map_cons, substL_map f gs]

theorem flatPos_subst (f : Id → Id) : ∀ gs : List Goal, flatPos (substL f gs) = (flatPos gs).map (substG f)
  | [] => by simp [flatPos, substL]
  | .within s b :: gs => by
    simp only [substL, substG, flatPos, flatPos_subst f b, flatPos_subst f gs, List.map_cons, List.map_append]
  | .match_ _ :: gs | .call _ _ :: gs | .or _ _ :: gs | .not _ :: gs | .pi _ _ :: gs | .sigma _ _ :: gs | .hyp _ _ :: gs => by
    simp only [substL, substG, flatPos, flatPos_subst f gs, List.map_cons]

theorem Tested.subst {S S' : Sigs} {f : Id → Id} (h : SigMap S S' f) {gs : List Goal} {b : Nat} (t : Tested gs b) :
    Tested (substL f gs) b := by
  unfold Tested
  rw [flatPos_subst]
  refine List.mem_map.mpr ⟨_, t, ?_⟩
  simp only [substG]; rw [h.low _ (by decide)]

theorem Carries.subst {S S' : Sigs} {f : Id → Id} (h : SigMap S S' f) {gs : List Goal} {b x : Nat} :
    Carries S gs b x → Carries S' (substL f gs) b x
  | ⟨p, σ, args, l, h1, h2, h3, h4⟩ =>
    ⟨f p, σ, args, l, by rw [flatPos_subst]; exact List.mem_map.mpr ⟨_, h1, by simp only [substG]⟩, h.sig _ _ h2, h3, h4⟩

theorem RealIn.subst {S S' : Sigs} {f : Id → Id} (h : SigMap S S' f) {κ : Nat → VKind} {gs : List Goal} {x : Nat} :
    RealIn S κ gs x → RealIn S' κ (substL f gs) x
  | Or.inl r => Or.inl r
  | Or.inr ⟨r, b, t, c⟩ => Or.inr ⟨r, b, t.subst h, c.subst h⟩

theorem CallG.subst {S S' : Sigs} {f : Id → Id} (h : SigMap S S' f) {κ : Nat → VKind} {T T' R R' : Nat → Prop}
    (hT : ∀ b, T b → T' b) (hR : ∀ x, R x → R' x) {p : Id} {args : List QTerm} (c : CallG S κ T R p args) :
    CallG S' κ T' R' (f p) args := by
  by_cases hp : p.raw < 2 ^ 127
  · rw [h.low p hp]
    unfold CallG at c ⊢
    rw [if_pos hp] at c ⊢
    exact c.imp id fun c t ht => (c t ht).mono fun x _ => hR x
  · unfold CallG at c
    rw [if_neg hp] at c
    obtain ⟨σ, h1, h2, h3⟩ := c
    have c' : CallG (fun q τ => q = f p ∧ τ = σ) κ T R (f p) args := by
      unfold CallG; rw [if_neg (h.high p hp)]; exact ⟨σ, ⟨rfl, rfl⟩, h2, h3⟩
    exact c'.mono (fun q τ ⟨e1, e2⟩ => by rw [e1, e2]; exact h.sig _ _ h1) hT (fun x _ => hR x) fun _ _ => rfl

theorem ClauseG.subst {S S' : Sigs} {f : Id → Id} (h : SigMap S S' f) {σ : Sig} {args : List QTerm} {body : List Goal} :
    ClauseG S σ args body → ClauseG S' σ args (substL f body)
  | ⟨κ, h1, h2, h3⟩ => by
    refine ⟨κ, h1, fun z hz => ?_, fun g hg => ?_⟩
    · have hh := h2 z hz
      obtain ⟨k, t⟩ := z
      have uu : Usable (RealIn S κ body) t → Usable (RealIn S' κ (substL f body)) t := fun u => u.mono fun _ _ => RealIn.subst h
      cases k with
      | real => exact ⟨hh.1, uu hh.2⟩
      | flag l => exact hh
      | opt l =>
        intro t' ht'
        rcases hh t' ht' with ⟨a, u⟩ | a | ⟨b, x, e1, e2, e3, c⟩
        · exact Or.inl ⟨a, uu u⟩
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr ⟨b, x, e1, e2, e3, c.subst h⟩)
    · rw [flatPos_subst] at hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      have hh := h3 g0 hg0
      cases g0 with
      | match_ m => exact fun x hx => (hh x hx).subst h
      | call p a => exact CallG.subst h (fun _ => Tested.subst h) (fun _ => RealIn.subst h) hh
      | not b =>
        intro g hg
        rw [substL_map] at hg
        obtain ⟨g1, hg1, rfl⟩ := List.mem_map.mp hg
        obtain ⟨p, a, rfl, c⟩ := hh g1 hg1
        exact ⟨f p, a, by simp only [substG], CallG.subst h (fun _ => Tested.subst h) (fun _ => RealIn.subst h) c⟩
      | within s b => exact fun x hx => (hh x hx).subst h
      | or _ _ => exact hh
      | pi _ _ => exact hh
      | sigma _ _ => exact hh
      | hyp _ _ => exact hh

/-! ## Renumbering the variables -/

theorem Term.renameL_map (r : Nat → Nat) : ∀ ts : List QTerm, Query.Term.renameL r ts = ts.map (Query.Term.rename r)
  | [] => rfl
  | t :: ts => by simp only [Query.Term.renameL, List.map_cons, Term.renameL_map r ts]

theorem Goal.renameL_map (r : Nat → Nat) : ∀ gs : List Goal, Goal.renameL r gs = gs.map (Goal.rename r)
  | [] => rfl
  | g :: gs => by simp only [Goal.renameL, List.map_cons, Goal.renameL_map r gs]

theorem flatPos_rename (r : Nat → Nat) : ∀ gs : List Goal, flatPos (Goal.renameL r gs) = (flatPos gs).map (Goal.rename r)
  | [] => by simp [flatPos, Goal.renameL]
  | .within s b :: gs => by
    simp only [Goal.renameL, Goal.rename, flatPos, flatPos_rename r b, flatPos_rename r gs, List.map_cons, List.map_append]
  | .match_ _ :: gs | .call _ _ :: gs | .or _ _ :: gs | .not _ :: gs | .pi _ _ :: gs | .sigma _ _ :: gs | .hyp _ _ :: gs => by
    simp only [Goal.renameL, Goal.rename, flatPos, flatPos_rename r gs, List.map_cons]

theorem rename_tt (r : Nat → Nat) {t : QTerm} : Query.Term.rename r t = tt ↔ t = tt := by
  cases t <;> simp [Query.Term.rename, tt]

theorem rename_ff (r : Nat → Nat) {t : QTerm} : Query.Term.rename r t = ff ↔ t = ff := by
  cases t <;> simp [Query.Term.rename, ff]

theorem rename_var (r : Nat → Nat) (i : Nat) : Query.Term.rename r (.var i) = .var (r i) := rfl

theorem zip_rename (r : Nat → Nat) (σ : Sig) (args : List QTerm) :
    σ.zip (Query.Term.renameL r args) = (σ.zip args).map fun z => (z.1, Query.Term.rename r z.2) := by
  rw [Term.renameL_map, List.zip_map_right]; rfl

theorem slotVars_rename (r : Nat → Nat) (s : Slot) : slotVars (s.rename r) = (slotVars s).map r := by
  cases s <;> simp [slotVars, Slot.rename]

theorem slotsVars_rename (r : Nat → Nat) : ∀ xs : List (Option Slot), slotsVars (xs.map (·.map (·.rename r))) = (slotsVars xs).map r
  | [] => rfl
  | none :: xs => by simpa [slotsVars] using slotsVars_rename r xs
  | some s :: xs => by
    have := slotsVars_rename r xs
    simp only [slotsVars, List.map_cons, Option.map_some, List.flatMap_cons, List.map_append, slotVars_rename] at this ⊢
    rw [this]

section
variable {r : Nat → Nat} {S : Sigs} {κ κ' : Nat → VKind} (hk : ∀ x, κ' (r x) = κ x)

theorem Usable.rename {R R' : Nat → Prop} (h : ∀ x, R x → R' (r x)) : ∀ {t : QTerm}, Usable R t → Usable R' (Query.Term.rename r t)
  | .var x, u => h x u
  | .const _, _ | .val _, _ => trivial

theorem Tested.rename {gs : List Goal} {b : Nat} (t : Tested gs b) : Tested (Goal.renameL r gs) (r b) := by
  unfold Tested; rw [flatPos_rename]; exact List.mem_map.mpr ⟨_, t, rfl⟩

theorem Carries.rename {gs : List Goal} {b x : Nat} : Carries S gs b x → Carries S (Goal.renameL r gs) (r b) (r x)
  | ⟨p, σ, args, l, h1, h2, h3, h4⟩ =>
    ⟨p, σ, Query.Term.renameL r args, l, by rw [flatPos_rename]; exact List.mem_map.mpr ⟨_, h1, by simp only [Goal.rename]⟩, h2,
      by rw [zip_rename]; exact List.mem_map.mpr ⟨_, h3, rfl⟩, by rw [zip_rename]; exact List.mem_map.mpr ⟨_, h4, rfl⟩⟩

include hk

theorem RealIn.rename {gs : List Goal} {x : Nat} : RealIn S κ gs x → RealIn S κ' (Goal.renameL r gs) (r x)
  | Or.inl h => Or.inl ((hk x).trans h)
  | Or.inr ⟨h, b, t, c⟩ => Or.inr ⟨(hk x).trans h, r b, t.rename, c.rename⟩

theorem FlagTerm.rename {t : QTerm} : FlagTerm κ t → FlagTerm κ' (Query.Term.rename r t)
  | Or.inl h => Or.inl ((rename_tt r).mpr h)
  | Or.inr (Or.inl h) => Or.inr (Or.inl ((rename_ff r).mpr h))
  | Or.inr (Or.inr ⟨b, e, h⟩) => Or.inr (Or.inr ⟨r b, by rw [e, rename_var], (hk b).trans h⟩)

theorem CallG.rename {T T' R R' : Nat → Prop} (hT : ∀ b, T b → T' (r b)) (hR : ∀ x, R x → R' (r x)) {p : Id} {args : List QTerm}
    (c : CallG S κ T R p args) : CallG S κ' T' R' p (Query.Term.renameL r args) := by
  unfold CallG at c ⊢
  split at c
  · rename_i hp
    rw [if_pos hp]
    refine c.imp ?_ fun c t ht => ?_
    · rintro ⟨b, v, h1, rfl, h3⟩
      exact ⟨r b, v, h1, rfl, (hk b).trans h3⟩
    · rw [Term.renameL_map] at ht
      obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp ht
      exact (c t0 h0).rename hR
  · rename_i hp
    rw [if_neg hp]
    obtain ⟨σ, h1, h2, h3⟩ := c
    refine ⟨σ, h1, by rw [Term.renameL_map, List.length_map]; exact h2, fun z hz => ?_⟩
    rw [zip_rename] at hz ⊢
    obtain ⟨⟨k, t⟩, hm, rfl⟩ := List.mem_map.mp hz
    have hh := h3 _ hm
    cases k with
    | real => exact Usable.rename hR hh
    | flag l => exact FlagTerm.rename hk hh
    | opt l =>
      intro t' ht'
      obtain ⟨⟨k', t0⟩, hm', e⟩ := List.mem_map.mp ht'
      simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      rcases hh t0 hm' with ⟨a, u⟩ | ⟨b, a, u⟩
      · exact Or.inl ⟨(rename_tt r).mpr a, u.rename hR⟩
      · refine Or.inr ⟨r b, by rw [a, rename_var], u.imp ?_ fun u => ⟨hT b u.1, u.2.rename hR⟩⟩
        rintro ⟨x, e, h⟩
        exact ⟨r x, by dsimp only; rw [e, rename_var], (hk x).trans h⟩

end

theorem ClauseG.rename {S : Sigs} {r : Nat → Nat} (hr : ∀ x y, r x = r y → x = y) {σ : Sig} {args : List QTerm} {body : List Goal}
    (h : ClauseG S σ args body) : ClauseG S σ (Query.Term.renameL r args) (Goal.renameL r body) := by
  obtain ⟨κ, h1, h2, h3⟩ := h
  obtain ⟨κ', hk⟩ : ∃ κ' : Nat → VKind, ∀ x, κ' (r x) = κ x := by
    classical
    refine ⟨fun y => if e : ∃ x, r x = y then κ e.choose else .real, fun x => ?_⟩
    have e : ∃ x', r x' = r x := ⟨x, rfl⟩
    simp only [dif_pos e]
    rw [hr _ _ e.choose_spec]
  refine ⟨κ', by rw [Term.renameL_map, List.length_map]; exact h1, fun z hz => ?_, fun g hg => ?_⟩
  · rw [zip_rename] at hz ⊢
    obtain ⟨⟨k, t⟩, hm, rfl⟩ := List.mem_map.mp hz
    have hh := h2 _ hm
    cases k with
    | real => exact ⟨fun e => hh.1 ((rename_ff r).mp e), hh.2.rename fun _ => RealIn.rename hk⟩
    | flag l => exact FlagTerm.rename hk hh
    | opt l =>
      intro t' ht'
      obtain ⟨⟨k', t0⟩, hm', e⟩ := List.mem_map.mp ht'
      simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      rcases hh t0 hm' with ⟨a, u⟩ | a | ⟨b, x, e1, e2, e3, c⟩
      · exact Or.inl ⟨(rename_tt r).mpr a, u.rename fun _ => RealIn.rename hk⟩
      · exact Or.inr (Or.inl ((rename_ff r).mpr a))
      · exact Or.inr (Or.inr ⟨r b, r x, by rw [e1, rename_var], by dsimp only; rw [e2, rename_var], (hk x).trans e3, c.rename⟩)
  · rw [flatPos_rename] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have hh := h3 g0 hg0
    cases g0 with
    | match_ m =>
      intro y hy
      have e : slotsVars [(m.rename r).id, (m.rename r).home, (m.rename r).ty, (m.rename r).subject, (m.rename r).object] =
          (slotsVars [m.id, m.home, m.ty, m.subject, m.object]).map r := slotsVars_rename r [m.id, m.home, m.ty, m.subject, m.object]
      rw [e] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (hh x hx).rename hk
    | call p a => exact CallG.rename hk (fun _ => Tested.rename) (fun _ => RealIn.rename hk) hh
    | not b =>
      intro g hg
      rw [Goal.renameL_map] at hg
      obtain ⟨g1, hg1, rfl⟩ := List.mem_map.mp hg
      obtain ⟨p, a, rfl, c⟩ := hh g1 hg1
      exact ⟨p, _, by simp only [Goal.rename], CallG.rename hk (fun _ => Tested.rename) (fun _ => RealIn.rename hk) c⟩
    | within s b =>
      intro y hy
      rw [slotVars_rename] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (hh x hx).rename hk
    | or _ _ => exact hh
    | pi _ _ => exact hh
    | sigma _ _ => exact hh
    | hyp _ _ => exact hh

/-! ## The definitions by id -/

/-- What `nameDefs` puts for a placeholder when the ids so far are `ids`. -/
def subId (ids : Array Id) (p : Id) : Id := if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p

/-- The canonical clauses of a definition when the earlier ones have the ids `ids`. -/
def canonDef (ids : Array Id) (d : PDef) : AuxDef :=
  (d.clauses.map fun (args, body) =>
    match (Metastrudel.Query.canonClause [] (Clause.mk auxSelf args (substL (subId ids) body))).1 with
    | .mk _ a b => (a, b)).eraseDups

/-- The definitions in order, each with its id and its canonical clauses. -/
def namedFrom (H : Bytes → Bytes) (h : Id) : Array Id → List PDef → List (Id × AuxDef)
  | _, [] => []
  | ids, d :: ds =>
    let cn := canonDef ids d
    let pid := auxPred H h cn d.arity
    (pid, cn) :: namedFrom H h (ids.push pid) ds

theorem nameStep_eq (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (cls : List Clause) (ids : Array Id)
    (ls : List Query.Local) (d : PDef) : nameStep H h display (cls, ids, ls) d =
      if ids.contains (auxPred H h (canonDef ids d) d.arity) then (cls, ids.push (auxPred H h (canonDef ids d) d.arity), ls)
      else (cls ++ auxClauses H h (canonDef ids d) d.arity, ids.push (auxPred H h (canonDef ids d) d.arity),
        ls ++ [.pred (auxName H (canonDef ids d)) d.arity]) := rfl

theorem named_fold (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) : ∀ (ds : List PDef) (cls : List Clause)
    (ids : Array Id) (ls : List Query.Local),
    (ds.foldl (nameStep H h display) (cls, ids, ls)).2.1.toList = ids.toList ++ (namedFrom H h ids ds).map (·.1) ∧
    ∀ c ∈ (ds.foldl (nameStep H h display) (cls, ids, ls)).1, c ∈ cls ∨ ∃ x ∈ namedFrom H h ids ds, ∃ ab ∈ x.2, c = .mk x.1 ab.1 ab.2
  | [], cls, ids, ls => by simp [namedFrom]
  | d :: ds, cls, ids, ls => by
    rw [List.foldl_cons, nameStep_eq]
    simp only [namedFrom]
    generalize canonDef ids d = cn
    split
    · obtain ⟨h1, h2⟩ := named_fold H h display ds cls (ids.push (auxPred H h cn d.arity)) ls
      refine ⟨by rw [h1]; simp, fun c hc => (h2 c hc).imp id ?_⟩
      rintro ⟨x, hx, r⟩; exact ⟨x, List.mem_cons_of_mem _ hx, r⟩
    · obtain ⟨h1, h2⟩ := named_fold H h display ds (cls ++ auxClauses H h cn d.arity) (ids.push (auxPred H h cn d.arity))
        (ls ++ [.pred (auxName H cn) d.arity])
      refine ⟨by rw [h1]; simp, fun c hc => ?_⟩
      rcases h2 c hc with hc | ⟨x, hx, r⟩
      · rcases List.mem_append.mp hc with hc | hc
        · exact Or.inl hc
        · simp only [auxClauses, AuxDef.clauses, List.mem_map] at hc
          obtain ⟨ab, hab, rfl⟩ := hc
          exact Or.inr ⟨_, List.mem_cons_self, ab, hab, rfl⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, r⟩

/-- Entry `j` is definition `j`, named after the ones before it. -/
theorem named_get (H : Bytes → Bytes) (h : Id) : ∀ (ds : List PDef) (ids : Array Id) (j : Nat) (x : Id × AuxDef),
    (namedFrom H h ids ds)[j]? = some x → ∃ d ids', ds[j]? = some d ∧ x = (auxPred H h (canonDef ids' d) d.arity, canonDef ids' d) ∧
      ids'.toList = ids.toList ++ ((namedFrom H h ids ds).map (·.1)).take j
  | [], ids, j, x, hx => by simp [namedFrom] at hx
  | d :: ds, ids, 0, x, hx => by
    simp only [namedFrom, List.getElem?_cons_zero, Option.some.injEq] at hx
    exact ⟨d, ids, rfl, hx.symm, by simp⟩
  | d :: ds, ids, j + 1, x, hx => by
    simp only [namedFrom, List.getElem?_cons_succ] at hx
    obtain ⟨d', ids', h1, h2, h3⟩ := named_get H h ds _ j x hx
    exact ⟨d', ids', by simpa using h1, h2, by rw [h3]; simp [namedFrom]⟩

theorem named_length (H : Bytes → Bytes) (h : Id) : ∀ (ds : List PDef) (ids : Array Id), (namedFrom H h ids ds).length = ds.length
  | [], _ => rfl
  | d :: ds, ids => by simp only [namedFrom, List.length_cons, named_length H h ds]

/-- No two definitions with different canonical clauses get the same id. -/
def NoClash (H : Bytes → Bytes) (h : Id) (defs : List PDef) : Prop :=
  ∀ x ∈ namedFrom H h #[] defs, ∀ y ∈ namedFrom H h #[] defs, x.1 = y.1 → x.2 = y.2

instance (H : Bytes → Bytes) (h : Id) (defs : List PDef) : Decidable (NoClash H h defs) := by unfold NoClash; infer_instance

/-- The layouts by id: those of the definitions with that id (a placeholder keeps its own). -/
def finalSig (ids : List Id) (w : W) : Sigs := fun p σ =>
  (∃ j, ids[j]? = some p ∧ Def w j σ) ∨ ∃ j, p = ph j ∧ Def w j σ

theorem sub_sigMap {w : W} {ids : List Id} (hn : ∀ x ∈ ids, Near x) {ids' : Array Id} {k : Nat} (e : ids'.toList = ids.take k) :
    SigMap w.sig (finalSig ids w) (subId ids') := by
  have get : ∀ j x, ids'.toList[j]? = some x → ids[j]? = some x := fun j x hj => by
    rw [e, List.getElem?_take] at hj; split at hj
    · exact hj
    · cases hj
  have big : 2 ^ 127 ≤ phBase := by unfold phBase; exact Nat.pow_le_pow_right (by omega) (by omega)
  have cases' : ∀ p : Id, phBase ≤ p.raw → subId ids' p = p ∨ ids'.toList[p.raw - phBase]? = some (subId ids' p) := fun p hp => by
    unfold subId
    rw [if_pos hp, Array.getD_eq_getD_getElem?, Array.getElem?_toList]
    cases ids'[p.raw - phBase]? with
    | none => exact Or.inl rfl
    | some x => exact Or.inr rfl
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
  · rintro p σ ⟨j, rfl, d⟩
    have hr : (ph j).raw - phBase = j := by simp [ph]
    rcases cases' (ph j) (by simp [ph]) with h | h
    · rw [h]; exact Or.inr ⟨j, rfl, d⟩
    · rw [hr] at h; exact Or.inl ⟨j, get _ _ h, d⟩
  · unfold subId; rw [if_neg (by omega)]
  · by_cases hb : phBase ≤ p.raw
    · rcases cases' p hb with h | h
      · rw [h]; exact hp
      · have := (hn _ (List.mem_of_getElem? (get _ _ h))).1; omega
    · unfold subId; rw [if_neg hb]; exact hp

theorem canonDef_guard {w : W} {ids : List Id} (hn : ∀ x ∈ ids, Near x) {ids' : Array Id} {k : Nat} (e : ids'.toList = ids.take k)
    {d : PDef} {σ : Sig} (h : ∀ c ∈ d.clauses, ClauseG w.sig σ c.1 c.2) : ∀ ab ∈ canonDef ids' d, ClauseG (finalSig ids w) σ ab.1 ab.2 := by
  intro ab hab
  unfold canonDef at hab
  rw [List.mem_eraseDups, List.mem_map] at hab
  obtain ⟨⟨args, body⟩, hc, e'⟩ := hab
  dsimp only at e'
  rw [canonClause_rename_eq] at e'
  rw [← e']
  exact ((h _ hc).subst (sub_sigMap hn e)).rename (renumInj_injective _)

/-- Naming guarded definitions gives a guarded program. -/
theorem nameDefs_guarded (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) {w : W} (hw : w.Ok)
    (hc : NoClash H h w.s.defs.toList) :
    GuardedBy (finalSig (nameDefs H h display w.s.defs).2.1.toList w) (nameDefs H h display w.s.defs).1 := by
  rw [nameDefs_eq]
  obtain ⟨h1, h2⟩ := named_fold H h display w.s.defs.toList [] #[] []
  simp only [List.nil_append] at h1
  rw [h1]
  have near : ∀ x ∈ namedFrom H h #[] w.s.defs.toList, Near x.1 := fun x hx => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨d, ids', _, e, _⟩ := named_get H h _ _ j x hj
    rw [e]; exact auxPred_near _ _ _ _
  have near' : ∀ x ∈ (namedFrom H h #[] w.s.defs.toList).map (·.1), Near x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact near y hy
  have def_of : ∀ j, j < w.s.defs.size → ∃ d, w.s.defs[j]? = some d := fun j hj => ⟨_, Array.getElem?_eq_getElem hj⟩
  refine ⟨fun p σ hs => ?_, fun c hc' => ?_, fun c hc' σ hs => ?_⟩
  · have : ∃ j, Def w j σ := by rcases hs with ⟨j, _, d⟩ | ⟨j, _, d⟩ <;> exact ⟨j, d⟩
    obtain ⟨j, hj, rfl⟩ := this
    obtain ⟨d, hd⟩ := def_of j hj
    exact (hw.defs j d hd).1
  · rcases h2 c hc' with hh | ⟨x, hx, ab, _, rfl⟩
    · simp at hh
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      refine ⟨w.Sg j, Or.inl ⟨j, by rw [List.getElem?_map, hj]; rfl, ?_, rfl⟩⟩
      have := (List.getElem?_eq_some_iff.mp hj).1
      rw [named_length] at this; simpa using this
  · rcases h2 c hc' with hh | ⟨x, hx, ab, hab, rfl⟩
    · simp at hh
    · have hs : finalSig ((namedFrom H h #[] w.s.defs.toList).map (·.1)) w x.1 σ := hs
      rcases hs with ⟨j, hj, d⟩ | ⟨j, e, _⟩
      · rw [List.getElem?_map] at hj
        obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp hj
        have exy : x.2 = y.2 := hc x hx y (List.mem_of_getElem? hy) e.symm
        obtain ⟨pd, ids', g1, g2, g3⟩ := named_get H h _ _ j y hy
        rw [Array.getElem?_toList] at g1
        have g : ∀ c ∈ pd.clauses, ClauseG w.sig (w.Sg j) c.1 c.2 := fun c hc => ((hw.defs j pd g1).2 c hc).mono W.sigTo_sig
        rw [d.2] at g
        rw [exy, g2] at hab
        exact canonDef_guard near' (by simpa using g3) g ab hab
      · have := (near x hx).2
        rw [e] at this
        have big : 2 ^ 128 ≤ phBase := by unfold phBase; exact Nat.pow_le_pow_right (by omega) (by omega)
        have : (ph j).raw = phBase + j := rfl
        omega

end Metastrudel.Frontend.Sparql
