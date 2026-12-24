import Metastrudel.Frontend.Sparql.SemFuel

/-!
# `OPTIONAL` means what the reference says

Task 4.1 (add-query-frontends-proofs), part B. The definition of an optional part has a clause for a
match and one for none; its Call gives each solution its matches, or the solution itself when it has
none (`optional_rows`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Slot)

/-- One valuation stands for one solution, as far as lookups go. -/
theorem Rep.inj {w : W} {fe : FEnv} {ρ : Nat → Term} {μ ν : Sol} (r : Rep w fe ρ μ) (r' : Rep w fe ρ ν) (v : String) : at_ μ v = at_ ν v := by
  cases h : List.lookup v fe with
  | none => rw [r.out v (has_false.mpr h), r'.out v (has_false.mpr h)]
  | some f =>
    obtain ⟨x, n, a1, a2⟩ := r.ent v f h
    obtain ⟨y, n', b1, b2⟩ := r'.ent v f h
    unfold Named at n n'; rw [n] at n'; cases n'
    have hh := a1.symm.trans b1
    have hm := a2.symm.trans b2
    simp only [mark, Term.val.injEq, Value.bool.injEq] at hm
    simp only [hold] at hh
    cases e : at_ μ v <;> cases e' : at_ ν v <;> simp_all

/-- Solutions with the same row agree on the environment. -/
theorem row_inj {w : W} {fe : FEnv} (hf : FeOk w fe) {ρ : Nat → Term} {μ ν : Sol} (r : Rep w fe ρ μ) (hc : Certain fe ν)
    (e : rowOf fe μ = rowOf fe ν) {v : String} (hv : fe.has v = true) : at_ μ v = at_ ν v := by
  have r' : Rep w fe ρ (restr fe ν) := row_rep hf (fun v h => by rw [at_restr, h]; rfl)
    (fun v l => by rw [at_restr, ite_eq_left (has_iff.mpr ⟨_, l⟩)]; exact hc v l) (by rw [rep_row hf r, rowOf_restr]; exact e)
  rw [r.inj r' v, at_restr, ite_eq_left hv]

section
variable {V : List Element} {D : Den} {F : List PDef} {s : Scope}

/-- `m` is the solution `a` with the new variables of the match `q`. -/
structure Match (newVs : List String) (a q m : Sol) : Prop where
  new : ∀ v ∈ newVs, at_ m v = at_ q v
  old : ∀ v, v ∉ newVs → at_ m v = at_ a v

/-- **The Call of an optional part** gives each solution its matches `T a`, or itself. The part's goals
have the solutions `Q`; the rows on the left may be more than those of `G`. -/
theorem optional_rows' (hD : DefEq V D F) (hs : isContextB V s = true) {w0 w w4 : W} (hw0 : w0.Ok) (hw : w.Ok) (hw4 : w4.Ok) (le0 : W.Le w0 w) (le : W.Le w w4)
    {acc qg : List Goal} {fe feP feQ : FEnv} {newVs : List String} {N left : Nat} (hu : ∀ x, Uses w0 acc fe x → VarIn w0 fe x) (hN : w0.s.next ≤ N) (hNw : N ≤ w.s.next)
    (hP : FeOk w feP) (hPe : ∀ v f, List.lookup v feP = some f → List.lookup v fe = some f)
    (hPQ : ∀ v f, List.lookup v feP = some f → List.lookup v feQ = some f) (hQ : FeOk w feQ)
    (nd : newVs.Nodup) (hn : ∀ v ∈ newVs, fe.has v = false) (hi : ∀ v ∈ newVs, ∀ b, List.lookup v feQ = some (.var b) → N ≤ b)
    {G : List Sol} {Q : Sol → Prop} (g : GS V D s w0 acc fe G)
    (gqs : ∀ ρ, GSatL V D s ρ qg → ∃ q, Q q ∧ Rep w feQ ρ q) (gqc : ∀ q, Q q → ∃ ρ, GSatL V D s ρ qg ∧ Rep w feQ ρ q)
    (hl : ∀ ρ, ∀ args : List QTerm, (∀ t ∈ args, Arg t) → (∃ a ∈ G, args.map (tval ρ) = rowOf feP a) → GSat V D s ρ (callDef left args))
    {T : Sol → List Sol} (hT : ∀ a ∈ G, ∀ m ∈ T a, Fun m)
    (h1 : ∀ a ∈ G, ∀ q, Q q → (∀ v, feP.has v = true → at_ q v = at_ a v) → ∃ m ∈ T a, Match newVs a q m)
    (h2 : ∀ a ∈ G, ∀ m ∈ T a, ∃ q, Q q ∧ (∀ v, feP.has v = true → at_ q v = at_ a v) ∧ Match newVs a q m)
    {r : List Goal × FEnv} (sh : OptShape w w4 fe feQ acc qg ((pairs w.s feP).map (·.2)) left newVs r) (hF : w4.s.defs.toList <+: F) :
    GS V D s w4 r.1 r.2 (G.flatMap fun a => if (T a).isEmpty then [a] else T a) := by
  classical
  obtain ⟨bi, ex, opt, n1, n2, nZ, hbi, nbi, hnZ, dex, dopt, rfl⟩ := sh
  dsimp only
  have le04 := le0.trans le
  have hQ4 := hQ.le hw hw4 le
  have sA : ∀ t ∈ (pairs w.s feP).map (·.2), Arg t := pairs_arg hP
  generalize hsA : (pairs w.s feP).map (·.2) = sArgs at *
  -- the arguments for the new variables
  have zOf : ∀ t ∈ nZ, ∃ v ∈ newVs, (∃ x, Named w4 v x ∧ t = .var x ∧ feQ.has v = true) ∨ ∃ b, List.lookup v feQ = some (.var b) ∧ t = .var b := by
    intro t ht
    rw [hnZ] at ht
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
    obtain ⟨v, hv, x, n, ⟨l, rfl⟩ | ⟨b, l, _, rfl | rfl, _⟩⟩ := of_mem_newZ hQ4 hz
    · exact ⟨v, hv, Or.inl ⟨x, n, rfl, has_iff.mpr ⟨_, l⟩⟩⟩
    · exact ⟨v, hv, Or.inr ⟨b, l, rfl⟩⟩
    · exact ⟨v, hv, Or.inl ⟨x, n, rfl, has_iff.mpr ⟨_, l⟩⟩⟩
  have zIn : ∀ v ∈ newVs, ∀ f, List.lookup v feQ = some f → ∀ x, Named w4 v x → (.var x : QTerm) ∈ nZ ∧ (f = tt ∨ f ∈ nZ) := by
    intro v hv f l x n
    rw [hnZ]
    rcases hQ.flag l with rfl | ⟨b, rfl⟩
    · exact ⟨List.mem_map.mpr ⟨(.opt bi, .var x), List.mem_flatMap.mpr ⟨v, hv, by simp [newZ, l, tt, n.val]⟩, rfl⟩, Or.inl rfl⟩
    · exact ⟨List.mem_map.mpr ⟨(.opt b, .var x), List.mem_flatMap.mpr ⟨v, hv, by simp [newZ, l, n.val]⟩, rfl⟩,
        Or.inr (List.mem_map.mpr ⟨(.flag b, .var b), List.mem_flatMap.mpr ⟨v, hv, by simp [newZ, l]⟩, rfl⟩)⟩
  have zA : ∀ t ∈ nZ, Arg t := fun t ht => by
    obtain ⟨_, _, ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩⟩ := zOf t ht <;> trivial
  -- the environment after the Call
  have outL : ∀ v f, List.lookup v (fe ++ newVs.flatMap (newF bi feQ)) = some f →
      List.lookup v fe = some f ∨ (v ∈ newVs ∧ ((List.lookup v feQ = some tt ∧ f = .var bi) ∨ ∃ b, List.lookup v feQ = some (.var b) ∧ f = .var b)) := by
    intro v f h
    rw [lookup_append'] at h
    cases e : List.lookup v fe with
    | some f' => rw [e] at h; exact Or.inl h
    | none =>
      rw [e, Option.none_or, lookup_newF _ _ _ _ nd] at h
      split at h
      · rename_i hm
        refine Or.inr ⟨hm, ?_⟩
        rcases lookup_newF' h with ⟨b, l, rfl⟩ | ⟨⟨g', l, hg⟩, rfl⟩
        · exact Or.inr ⟨b, l, rfl⟩
        · rcases hQ.flag l with rfl | ⟨b, rfl⟩
          · exact Or.inl ⟨l, rfl⟩
          · exact absurd rfl (hg b)
      · cases h
  have outN : ∀ v, (fe ++ newVs.flatMap (newF bi feQ)).has v = false → fe.has v = false ∧ (v ∈ newVs → feQ.has v = false) := by
    intro v h
    have h' := has_false.mp h
    rw [lookup_append'] at h'
    cases e : List.lookup v fe with
    | some f' => rw [e] at h'; cases h'
    | none =>
      refine ⟨has_false.mpr e, fun hm => ?_⟩
      rw [e, Option.none_or, lookup_newF _ _ _ _ nd, ite_eq_left hm] at h'
      cases l : List.lookup v feQ with
      | none => exact has_false.mpr l
      | some f => rcases hQ.flag l with rfl | ⟨b, rfl⟩ <;> simp [newF, l, tt] at h'
  -- a valuation of a solution, and the values the Call gives the new variables
  have rep : ∀ {ρ a m}, Rep w0 fe ρ a → (∀ v, v ∉ newVs → at_ m v = at_ a v) → (∀ v ∈ newVs, feQ.has v = false → at_ m v = none) →
      (∀ v ∈ newVs, ∀ f, List.lookup v feQ = some f → ∀ x, Named w4 v x → ρ x = hold m v ∧ (f ≠ tt → tval ρ f = mark m v) ∧ (f = tt → ρ bi = mark m v)) →
      Rep w4 (fe ++ newVs.flatMap (newF bi feQ)) ρ m := by
    intro ρ a m r ho hnn hv
    refine ⟨fun v h => ?_, fun v f l => ?_⟩
    · obtain ⟨k1, k2⟩ := outN v h
      by_cases e : v ∈ newVs
      · exact hnn v e (k2 e)
      · rw [ho v e]; exact r.out v k1
    · rcases outL v f l with l' | ⟨hm, h⟩
      · obtain ⟨x, n, k1, k2⟩ := r.ent v f l'
        have : v ∉ newVs := fun h => by rw [has_false.mp (hn v h)] at l'; cases l'
        exact ⟨x, n.le le04, by rw [k1]; simp only [hold, ho v this], by rw [k2]; simp only [mark, ho v this]⟩
      · clear l
        rcases h with ⟨l, rfl⟩ | ⟨b, l, rfl⟩
        · obtain ⟨x, n, _⟩ := hQ4.look l
          obtain ⟨k1, _, k3⟩ := hv v hm _ l x n; exact ⟨x, n, k1, k3 rfl⟩
        · obtain ⟨x, n, _⟩ := hQ4.look l
          obtain ⟨k1, k2, _⟩ := hv v hm _ l x n; exact ⟨x, n, k1, k2 (by simp [tt])⟩
  -- the rows of the part and of a solution
  have rowQ : ∀ {ρ q}, Rep w feQ ρ q → sArgs.map (tval ρ) = rowOf feP q := fun r => by
    rw [← hsA, rep_row hP (r.restr hPQ), rowOf_restr]
  have rowA : ∀ {ρ a}, Rep w0 fe ρ a → sArgs.map (tval ρ) = rowOf feP a := fun r => by
    rw [← hsA, rep_row hP ((r.le le0).restr hPe), rowOf_restr]
  have agree : ∀ {ρ q a}, Rep w feQ ρ q → a ∈ G → rowOf feP q = rowOf feP a → ∀ v, feP.has v = true → at_ q v = at_ a v := by
    intro ρ q a r ha e v hv
    have := row_inj hP (r.restr hPQ) (ν := a) (fun v l => g.certain ha v (hPe v _ l)) (by rw [rowOf_restr]; exact e) hv
    rwa [at_restr, ite_eq_left hv] at this
  have exI : ∀ {ρ a}, a ∈ G → sArgs.map (tval ρ) = rowOf feP a → (GSat V D s ρ (callDef ex sArgs) ↔ T a ≠ []) := by
    intro ρ a ha er
    rw [callDef_sat hD hs (defs_look hF dex) sA (by simpa using sA)]
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨ρ', k1, k2⟩
      obtain ⟨q, hq, r⟩ := gqs ρ' ((gsatL_order _).mp k1)
      obtain ⟨m, hm, _⟩ := h1 a ha q hq (agree r ha ((rowQ r).symm.trans (k2.trans er)))
      exact List.ne_nil_of_mem hm
    · intro hne
      obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨q, hq, ag, _⟩ := h2 a ha m hm
      obtain ⟨ρ', k1, r⟩ := gqc q hq
      exact ⟨ρ', (gsatL_order _).mpr k1, (rowQ r).trans ((rowOf_congr ag).trans er.symm)⟩
  -- the Call
  have callArg : ∀ t ∈ sArgs ++ [.var bi] ++ nZ, Arg t := fun t ht => by
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (h | rfl) | h
    · exact sA t h
    · trivial
    · exact zA t h
  have call : ∀ ρ, GSat V D s ρ (callDef opt (sArgs ++ [.var bi] ++ nZ)) ↔
      (∃ ρ', GSatL V D s ρ' qg ∧ sArgs.map (tval ρ') = sArgs.map (tval ρ) ∧ ρ bi = .val (.bool true) ∧ nZ.map (tval ρ') = nZ.map (tval ρ)) ∨
      (∃ ρ', GSat V D s ρ' (callDef left sArgs) ∧ ¬ GSat V D s ρ' (callDef ex sArgs) ∧ sArgs.map (tval ρ') = sArgs.map (tval ρ) ∧
        ρ bi = .val (.bool false) ∧ ∀ t ∈ nZ, tval ρ t = .val (.bool false)) := by
    intro ρ
    rw [callDef_sat hD hs (defs_look hF dopt) callArg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.mem_append, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro t ((h | rfl) | h)
        · exact sA t h
        · trivial
        · exact zA t h
      · rintro t ((h | rfl) | ⟨_, _, rfl⟩)
        · exact sA t h
        · trivial
        · trivial)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, List.map_append, List.map_cons, List.map_nil]
    have sp : ∀ (a a' : List Term) (x x' : Term) (z z' : List Term), a.length = a'.length → (a ++ [x] ++ z = a' ++ [x'] ++ z' ↔ a = a' ∧ x = x' ∧ z = z') := by
      intro a a' x x' z z' hl
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hl])
        obtain ⟨h3, h4⟩ := List.append_inj h1 hl
        exact ⟨h3, by simpa using h4, h2⟩
      · rintro ⟨rfl, rfl, rfl⟩; rfl
    refine or_congr (exists_congr fun ρ' => ?_) (exists_congr fun ρ' => ?_)
    · rw [sp _ _ _ _ _ _ (by simp), gsatL_order]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
      simp only [tt, tval]; exact eq_comm
    · rw [sp _ _ _ _ _ _ (by simp)]
      simp only [GSatL, GSat, and_true, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
      · simp only [ff, tval]; exact eq_comm
      · rw [List.map_map, List.map_inj_left]
        exact forall_congr' fun t => imp_congr_right fun _ => by simp only [Function.comp, ff, tval]; exact eq_comm
  refine ⟨fun ρ hρ => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · rw [gsatL_append] at hρ
    obtain ⟨a, ha, r⟩ := g.sound ρ hρ.1
    rcases (call ρ).mp hρ.2.1 with ⟨ρ', k1, k2, k3, k4⟩ | ⟨ρ', k1, k2, k3, k4, k5⟩
    · obtain ⟨q, hq, r'⟩ := gqs ρ' k1
      obtain ⟨m, hm, mt⟩ := h1 a ha q hq (agree r' ha ((rowQ r').symm.trans (k2.trans (rowA r))))
      have ne : (T a).isEmpty = false := by cases e : T a with | nil => rw [e] at hm; simp at hm | cons _ _ => rfl
      refine ⟨m, List.mem_flatMap.mpr ⟨a, ha, by rw [ne]; exact hm⟩, rep r mt.old (fun v hv h => by rw [mt.new v hv]; exact r'.out v h) fun v hv f l x n => ?_⟩
      have eqn := List.map_inj_left.mp k4
      obtain ⟨z1, z2⟩ := zIn v hv f l x n
      obtain ⟨x', n', e1, e2⟩ := (r'.le le).ent v f l
      unfold Named at n n'; rw [n] at n'; cases n'
      have hh : hold m v = hold q v := by simp only [hold, mt.new v hv]
      have hk : mark m v = mark q v := by simp only [mark, mt.new v hv]
      refine ⟨by rw [hh, ← e1]; exact (eqn _ z1).symm, fun hne => ?_, fun hf => ?_⟩
      · rw [hk, ← e2]; exact (eqn _ (z2.resolve_left hne)).symm
      · subst hf; rw [k3, hk, ← e2]; rfl
    · have ne : T a = [] := Classical.byContradiction fun h => k2 ((exI ha (k3.trans (rowA r))).mpr h)
      refine ⟨a, List.mem_flatMap.mpr ⟨a, ha, by rw [ne]; simp⟩, rep r (fun _ _ => rfl) (fun v hv _ => r.out v (hn v hv)) fun v hv f l x n => ?_⟩
      have h0 := r.out v (hn v hv)
      obtain ⟨z1, z2⟩ := zIn v hv f l x n
      refine ⟨?_, fun hne => ?_, fun _ => ?_⟩
      · rw [show ρ x = _ from k5 _ z1]; simp only [hold, h0]; rfl
      · rw [k5 _ (z2.resolve_left hne)]; simp only [mark, h0]; rfl
      · rw [k4]; simp only [mark, h0]; rfl
  · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨ρ, k, r⟩ := g.compl a ha
    -- the variables of the group so far keep their values
    let σ (b : Term) (τ : Nat → Term) : Nat → Term := fun y => if y = bi then b else if (.var y : QTerm) ∈ nZ then τ y else ρ y
    have old : ∀ (b : Term) (τ : Nat → Term) y, Uses w0 acc fe y → σ b τ y = ρ y := by
      intro b τ y hy
      have vy := hu y hy
      have y1 : y ≠ bi := fun e => by have := vy.1; have := le0.grows.next; omega
      have y2 : (.var y : QTerm) ∉ nZ := fun h => by
        obtain ⟨v, hv, ⟨x, n, e, _⟩ | ⟨b, l, e⟩⟩ := zOf _ h
        · cases e; have := vy.2 v (le04.old _ _ n vy.1); rw [hn v hv] at this; cases this
        · cases e; have := hi v hv _ l; have := vy.1; omega
      simp only [σ, ite_eq_right y1, ite_eq_right y2]
    have new : ∀ (b : Term) (τ : Nat → Term), nZ.map (tval (σ b τ)) = nZ.map (tval τ) := by
      intro b τ
      refine List.map_inj_left.mpr fun t ht => ?_
      have : ∀ y, t = .var y → y ≠ bi := fun y e e' => by
        subst e'; subst e
        obtain ⟨v, hv, ⟨x, n, e, _⟩ | ⟨b, l, e⟩⟩ := zOf _ ht
        · cases e; rw [(nm_iff hw4).mpr n] at nbi; cases nbi
        · cases e
          obtain ⟨_, _, e | ⟨b', e, k⟩⟩ := hQ.look l
          · simp [tt] at e
          · cases e; have := k.lt; omega
      cases t with
      | var y => simp only [tval, σ, ite_eq_right (this y rfl), ite_eq_left ht]
      | _ => rfl
    have bv : ∀ (b : Term) τ, σ b τ bi = b := fun b τ => by simp only [σ, ite_true]
    have rs := fun b τ => r.uses (old b τ)
    have ks := fun b τ => GSatL.uses (old b τ) k
    by_cases e : T a = []
    · simp only [e, List.isEmpty_nil, ite_true, List.mem_singleton] at hm; subst hm
      have r' := rs (.val (.bool false)) fun _ => .val (.bool false)
      have allF : ∀ t ∈ nZ, tval (σ (.val (.bool false)) fun _ => .val (.bool false)) t = .val (.bool false) := fun t ht => by
        rw [List.map_inj_left.mp (new _ _) t ht]
        obtain ⟨_, _, ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩⟩ := zOf t ht <;> rfl
      refine ⟨σ (.val (.bool false)) fun _ => .val (.bool false), (gsatL_append _ _).mpr ⟨ks _ _, (call _).mpr (Or.inr ⟨_, hl _ _ sA ⟨m, ha, rowA r'⟩, fun h => (exI ha (rowA r')).mp h e, rfl, bv (.val (.bool false)) (fun _ => .val (.bool false)), allF⟩), trivial⟩,
        rep r' (fun _ _ => rfl) (fun v hv _ => r.out v (hn v hv)) fun v hv f l x n => ?_⟩
      have h0 := r.out v (hn v hv)
      obtain ⟨z1, z2⟩ := zIn v hv f l x n
      refine ⟨?_, fun hne => ?_, fun _ => ?_⟩
      · rw [show σ (.val (.bool false)) (fun _ => .val (.bool false)) x = _ from allF _ z1]; simp only [hold, h0]; rfl
      · rw [allF _ (z2.resolve_left hne)]; simp only [mark, h0]; rfl
      · rw [bv (.val (.bool false)) fun _ => .val (.bool false)]; simp only [mark, h0]; rfl
    · have ne : (T a).isEmpty = false := by cases h : T a with | nil => exact absurd h e | cons _ _ => rfl
      rw [ne] at hm
      obtain ⟨q, hq, ag, mt⟩ := h2 a ha m hm
      obtain ⟨τ, k1, rq⟩ := gqc q hq
      have r' := rs (.val (.bool true)) τ
      refine ⟨_, (gsatL_append _ _).mpr ⟨ks _ _, (call _).mpr (Or.inl ⟨τ, k1, (rowQ rq).trans ((rowOf_congr ag).trans (rowA r').symm), bv _ _, (new _ _).symm⟩), trivial⟩,
        rep r' mt.old (fun v hv h => by rw [mt.new v hv]; exact rq.out v h) fun v hv f l x n => ?_⟩
      have eqn := List.map_inj_left.mp (new (.val (.bool true)) τ)
      obtain ⟨z1, z2⟩ := zIn v hv f l x n
      obtain ⟨x', n', e1, e2⟩ := (rq.le le).ent v f l
      unfold Named at n n'; rw [n] at n'; cases n'
      have hh : hold m v = hold q v := by simp only [hold, mt.new v hv]
      have hk : mark m v = mark q v := by simp only [mark, mt.new v hv]
      refine ⟨by rw [hh, ← e1]; exact eqn _ z1, fun hne => ?_, fun hf => ?_⟩
      · rw [hk, ← e2]; exact eqn _ (z2.resolve_left hne)
      · subst hf; rw [bv (.val (.bool true)) τ, hk, ← e2]; rfl
  · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hm
    split at hm
    · rw [List.mem_singleton] at hm; subst hm; exact g.func _ ha
    · exact hT a ha m hm

/-- **The Call of an optional part** gives each solution its matches `T a`, or itself. -/
theorem optional_rows (hD : DefEq V D F) (hs : isContextB V s = true) {w0 w w4 : W} (hw0 : w0.Ok) (hw : w.Ok) (hw4 : w4.Ok) (le0 : W.Le w0 w) (le : W.Le w w4)
    {acc qg : List Goal} {fe feP feQ : FEnv} {newVs : List String} {N left : Nat} (gi : GI w0 [] acc fe) (hN : w0.s.next ≤ N) (hNw : N ≤ w.s.next)
    (hP : FeOk w feP) (hPe : ∀ v f, List.lookup v feP = some f → List.lookup v fe = some f)
    (hPQ : ∀ v f, List.lookup v feP = some f → List.lookup v feQ = some f) (hQ : FeOk w feQ)
    (nd : newVs.Nodup) (hn : ∀ v ∈ newVs, fe.has v = false) (hi : ∀ v ∈ newVs, ∀ b, List.lookup v feQ = some (.var b) → N ≤ b)
    {G Q : List Sol} (g : GS V D s w0 acc fe G) (gq : GS V D s w qg feQ Q)
    (hl : ∀ ρ, ∀ args : List QTerm, (∀ t ∈ args, Arg t) → (GSat V D s ρ (callDef left args) ↔ ∃ a ∈ G, args.map (tval ρ) = rowOf feP a))
    {T : Sol → List Sol} (hT : ∀ a ∈ G, ∀ m ∈ T a, Fun m)
    (h1 : ∀ a ∈ G, ∀ q ∈ Q, (∀ v, feP.has v = true → at_ q v = at_ a v) → ∃ m ∈ T a, Match newVs a q m)
    (h2 : ∀ a ∈ G, ∀ m ∈ T a, ∃ q ∈ Q, (∀ v, feP.has v = true → at_ q v = at_ a v) ∧ Match newVs a q m)
    {r : List Goal × FEnv} (sh : OptShape w w4 fe feQ acc qg ((pairs w.s feP).map (·.2)) left newVs r) (hF : w4.s.defs.toList <+: F) :
    GS V D s w4 r.1 r.2 (G.flatMap fun a => if (T a).isEmpty then [a] else T a) :=
  optional_rows' (Q := (· ∈ Q)) hD hs hw0 hw hw4 le0 le (fun _ h => gi.uses hw0 h) hN hNw hP hPe hPQ hQ nd hn hi g gq.sound gq.compl (fun ρ args ha h => (hl ρ args ha).mpr h) hT h1 h2 sh hF
end

end Metastrudel.Frontend.Sparql
