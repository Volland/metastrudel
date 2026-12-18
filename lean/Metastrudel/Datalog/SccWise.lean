import Metastrudel.Datalog.ScopeLocal

/-!
# `sccwise_eq_perfect`: the components of `stratify` come in dependency order

Task 4.1 of `add-reasoning-proofs`. First step: in `S.flatten` no component has an edge to a
component that comes after it, so evaluating the components one by one reads only finished facts
(positively) and lower strata (under `not`).
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace SccProof

/-- The level of each component, as `strataOf` computes it. -/
def lvOf (C : List (List Id)) (E : List (Id × Id × Bool)) : List Nat :=
  relax (compDeps C E) (fun n => if n then 1 else 0) (C.length + 1) (C.map fun _ => 0)

/-- The height of each component. -/
def htOf (C : List (List Id)) (E : List (Id × Id × Bool)) : List Nat :=
  relax (compDeps C E) (fun _ => 1) (C.length + 1) (C.map fun _ => 0)

def ordOf (C : List (List Id)) (E : List (Id × Id × Bool)) : List Nat :=
  (List.range C.length).mergeSort fun i j =>
    decide ((htOf C E).getD i 0 < (htOf C E).getD j 0 ∨
      ((htOf C E).getD i 0 = (htOf C E).getD j 0 ∧ i ≤ j))

theorem strataOf_eq (C : List (List Id)) (E : List (Id × Id × Bool)) :
    strataOf C E = ((List.range ((lvOf C E).foldl max 0 + 1)).map fun l =>
      ((ordOf C E).filter (fun i => (lvOf C E).getD i 0 == l)).map (C.getD · [])).filter (!·.isEmpty) := rfl

/-- No edge goes from an earlier component to a later one. -/
def NoFwd (P : List DClause) (x y : List Id) : Prop :=
  ∀ p ∈ x, ∀ q ∈ y, ∀ n, (p, q, n) ∉ edges P

theorem edge_dep (P : List DClause) {i j : Nat} (hi : i < (compsOf P).length) (hj : j < (compsOf P).length)
    (hij : i ≠ j) {p q : Id} {n : Bool} (hm : (p, q, n) ∈ edges P) (hp : p ∈ (compsOf P).getD i [])
    (hq : q ∈ (compsOf P).getD j []) : (j, n) ∈ depsAt P i := by
  have hdis := (sccs_facts P).dis
  rw [getD_of_lt _ _ hi] at hp
  rw [getD_of_lt _ _ hj] at hq
  have hqN := edge_target_mem_nodes P hm
  obtain ⟨hk, hqk⟩ := idx_of_mem P hqN
  rw [getD_of_lt _ _ hk] at hqk
  have hjk : (compsOf P).findIdx (·.contains q) = j := hdis _ _ hk hj q hqk hq
  refine (mem_depsAt P hi _).mpr ⟨p, q, n, hm, List.contains_iff_mem.mpr hp, ?_, by rw [hjk]⟩
  cases hc : (compsOf P)[i].contains q
  · rfl
  · exact absurd (hdis _ _ hi hj q (List.contains_iff_mem.mp hc) hq) hij

theorem lv_dep (P : List DClause) {i : Nat} (hi : i < (compsOf P).length) {e : Nat × Bool}
    (he : e ∈ depsAt P i) :
    (lvOf (compsOf P) (edges P)).getD e.1 0 + (if e.2 then 1 else 0) ≤ (lvOf (compsOf P) (edges P)).getD i 0 := by
  have h := lv_fix P (fun n => if n then 1 else 0) i hi e he
  have hl : lvOf (compsOf P) (edges P) = relax (depsOf P) (fun n => if n then 1 else 0)
      ((depsOf P).length + 1) (List.replicate (depsOf P).length 0) := by
    rw [depsOf_length P]
    unfold lvOf depsOf
    rw [List.map_const']
  rw [hl]
  exact h

theorem ht_dep (P : List DClause) {i : Nat} (hi : i < (compsOf P).length) {e : Nat × Bool}
    (he : e ∈ depsAt P i) :
    (htOf (compsOf P) (edges P)).getD e.1 0 + 1 ≤ (htOf (compsOf P) (edges P)).getD i 0 := by
  have h := lv_fix P (fun _ => 1) i hi e he
  have hl : htOf (compsOf P) (edges P) = relax (depsOf P) (fun _ => 1)
      ((depsOf P).length + 1) (List.replicate (depsOf P).length 0) := by
    rw [depsOf_length P]
    unfold htOf depsOf
    rw [List.map_const']
  rw [hl]
  exact h

theorem ord_pairwise (C : List (List Id)) (E : List (Id × Id × Bool)) :
    (ordOf C E).Pairwise (fun i j => decide ((htOf C E).getD i 0 < (htOf C E).getD j 0 ∨
      ((htOf C E).getD i 0 = (htOf C E).getD j 0 ∧ i ≤ j)) = true) := by
  unfold ordOf
  apply List.pairwise_mergeSort
  · intro a b c h1 h2
    simp only [decide_eq_true_eq] at *
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

theorem ord_nodup (C : List (List Id)) (E : List (Id × Id × Bool)) : (ordOf C E).Nodup := by
  unfold ordOf
  exact (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_range)

theorem mem_ord (C : List (List Id)) (E : List (Id × Id × Bool)) (i : Nat) : i ∈ ordOf C E ↔ i < C.length := by
  unfold ordOf
  rw [List.mem_mergeSort, List.mem_range]

theorem noFwd_of_ord (P : List DClause) {i j : Nat} (hi : i < (compsOf P).length) (hj : j < (compsOf P).length)
    (hij : i ≠ j)
    (hle : decide ((htOf (compsOf P) (edges P)).getD i 0 < (htOf (compsOf P) (edges P)).getD j 0 ∨
      ((htOf (compsOf P) (edges P)).getD i 0 = (htOf (compsOf P) (edges P)).getD j 0 ∧ i ≤ j)) = true) :
    NoFwd P ((compsOf P).getD i []) ((compsOf P).getD j []) := by
  intro p hp q hq n hm
  have hd := edge_dep P hi hj hij hm hp hq
  have := ht_dep P hi hd
  simp only [decide_eq_true_eq] at hle
  simp only at this
  omega

theorem noFwd_of_lv (P : List DClause) {i j : Nat} (hi : i < (compsOf P).length) (hj : j < (compsOf P).length)
    (hlt : (lvOf (compsOf P) (edges P)).getD i 0 < (lvOf (compsOf P) (edges P)).getD j 0) :
    NoFwd P ((compsOf P).getD i []) ((compsOf P).getD j []) := by
  intro p hp q hq n hm
  have hij : i ≠ j := by intro h; subst h; omega
  have hd := edge_dep P hi hj hij hm hp hq
  have := lv_dep P hi hd
  simp only at this
  split at this <;> omega

/-- In `S.flatten` no component has an edge to a later one. -/
theorem flatten_noFwd (P : List DClause) (S : List (List (List Id))) (h : stratify P = .ok S) :
    S.flatten.Pairwise (NoFwd P) := by
  obtain ⟨hS, _⟩ := stratify_ok_data P S h
  rw [strataOf_eq] at hS
  subst hS
  rw [List.pairwise_flatten]
  constructor
  · intro l hl
    obtain ⟨lv0, hl0, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hl).1
    rw [List.pairwise_map]
    have hp := List.Pairwise.and (ord_pairwise (compsOf P) (edges P)) (ord_nodup (compsOf P) (edges P))
    apply List.Pairwise.sublist List.filter_sublist
    refine List.Pairwise.imp_of_mem ?_ hp
    intro i j hi hj ⟨hle, hne⟩
    exact noFwd_of_ord P ((mem_ord _ _ i).1 hi) ((mem_ord _ _ j).1 hj) hne hle
  · apply List.Pairwise.sublist List.filter_sublist
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro l l' hl hl' hll' x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hio, hil⟩ := List.mem_filter.1 hi
    obtain ⟨hjo, hjl⟩ := List.mem_filter.1 hj
    simp only [beq_iff_eq] at hil hjl
    exact noFwd_of_lv P ((mem_ord _ _ i).1 hio) ((mem_ord _ _ j).1 hjo) (by omega)

/-! ## Locality by predicate and polarity

`LocalProof` compares two environments on the pairs a body demands. Here the facts are compared
by predicate, positive and negative reads apart, which is how `edges` records a dependency. -/

structure AgreeP (E E' : Env) (RP RN : Id → Prop) : Prop where
  V : E'.V = E.V
  dom : E'.dom = E.dom
  pos : ∀ f : Scope × Id × List Term, RP f.2.1 → (f ∈ E'.pos ↔ f ∈ E.pos)
  neg : ∀ f : Scope × Id × List Term, RN f.2.1 → (f ∈ E'.neg ↔ f ∈ E.neg)

mutual
theorem evalLit_loc2 (E E' : Env) (RP RN : Id → Prop) (hA : AgreeP E E' RP RN) (b : Bool) (s : Scope) :
    ∀ (σ : Subst) (l : Lit),
      (∀ q n, (q, n) ∈ Lit.deps b l → q ≠ Eval.Builtin.of → (n = false → RP q) ∧ (n = true → RN q)) →
      ∀ σ', σ' ∈ evalLit E b s σ l ↔ σ' ∈ evalLit E' b s σ l
  | σ, .match_ m, _, σ' => by
    obtain ⟨V, dom, pos, neg⟩ := E; obtain ⟨V', dom', pos', neg'⟩ := E'
    have hV := hA.V; have hd := hA.dom
    simp only at hV hd; subst hV; subst hd; exact Iff.rfl
  | σ, .call p args, hq, σ' => by
    obtain ⟨V, dom, pos, neg⟩ := E; obtain ⟨V', dom', pos', neg'⟩ := E'
    have hV := hA.V; have hd := hA.dom
    simp only at hV hd; subst hV; subst hd
    by_cases hof : p = Eval.Builtin.of
    · simp only [evalLit, hof, ite_true]; exact Iff.rfl
    · have hq' := hq p b (by simp [Lit.deps]) hof
      simp only [evalLit, hof, ite_false, List.mem_filterMap, List.mem_filter]
      cases b
      · have hr := hq'.1 rfl
        simp only [Bool.false_eq_true, ite_false]
        constructor
        · rintro ⟨f, hf, hb⟩
          have hfp : f.2.1 = p := (by simpa using hf.2 : f.1 = s ∧ f.2.1 = p).2
          exact ⟨f, ⟨(hA.pos f (hfp ▸ hr)).2 hf.1, hf.2⟩, hb⟩
        · rintro ⟨f, hf, hb⟩
          have hfp : f.2.1 = p := (by simpa using hf.2 : f.1 = s ∧ f.2.1 = p).2
          exact ⟨f, ⟨(hA.pos f (hfp ▸ hr)).1 hf.1, hf.2⟩, hb⟩
      · have hr := hq'.2 rfl
        simp only [ite_true]
        constructor
        · rintro ⟨f, hf, hb⟩
          have hfp : f.2.1 = p := (by simpa using hf.2 : f.1 = s ∧ f.2.1 = p).2
          exact ⟨f, ⟨(hA.neg f (hfp ▸ hr)).2 hf.1, hf.2⟩, hb⟩
        · rintro ⟨f, hf, hb⟩
          have hfp : f.2.1 = p := (by simpa using hf.2 : f.1 = s ∧ f.2.1 = p).2
          exact ⟨f, ⟨(hA.neg f (hfp ▸ hr)).1 hf.1, hf.2⟩, hb⟩
  | σ, .cmp op a c, _, σ' => by simp only [evalLit]
  | σ, .neg body, hq, σ' => by
    have hemp := isEmpty_congr (evalLits_loc2 E E' RP RN hA true s σ body (by
      intro q n hqn; exact hq q n (by simpa [Lit.deps] using hqn)))
    simp only [evalLit, hemp]
  | σ, .or l r, hq, σ' => by
    simp only [evalLit, List.mem_append]
    rw [evalLits_loc2 E E' RP RN hA b s σ l (fun q n h => hq q n (by simp [Lit.deps, h])) σ',
      evalLits_loc2 E E' RP RN hA b s σ r (fun q n h => hq q n (by simp [Lit.deps, h])) σ']
  | σ, .scoped m body, hq, σ' => by
    have hV := hA.V
    simp only [evalLit, hV]
    cases hsc : scopeOf s σ m with
    | none => exact Iff.rfl
    | some s' =>
      simp only
      by_cases hc : isContextB E.V s' = true
      · simp only [hc, ite_true]
        exact evalLits_loc2 E E' RP RN hA b s' σ body (fun q n h => hq q n (by simpa [Lit.deps] using h)) σ'
      · simp only [hc]; exact Iff.rfl
theorem evalLits_loc2 (E E' : Env) (RP RN : Id → Prop) (hA : AgreeP E E' RP RN) (b : Bool) (s : Scope) :
    ∀ (σ : Subst) (ls : List Lit),
      (∀ q n, (q, n) ∈ Lit.depsL b ls → q ≠ Eval.Builtin.of → (n = false → RP q) ∧ (n = true → RN q)) →
      ∀ σ', σ' ∈ evalLits E b s σ ls ↔ σ' ∈ evalLits E' b s σ ls
  | σ, [], _, σ' => Iff.rfl
  | σ, l :: ls, hq, σ' => by
    simp only [evalLits, List.mem_flatMap]
    have h1 : ∀ q n, (q, n) ∈ Lit.deps b l → q ≠ Eval.Builtin.of → (n = false → RP q) ∧ (n = true → RN q) :=
      fun q n h => hq q n (by simp [Lit.depsL, h])
    have h2 : ∀ q n, (q, n) ∈ Lit.depsL b ls → q ≠ Eval.Builtin.of → (n = false → RP q) ∧ (n = true → RN q) :=
      fun q n h => hq q n (by simp [Lit.depsL, h])
    constructor
    · rintro ⟨τ, hτ, hr⟩
      exact ⟨τ, (evalLit_loc2 E E' RP RN hA b s σ l h1 τ).mp hτ,
        (evalLits_loc2 E E' RP RN hA b s τ ls h2 σ').mp hr⟩
    · rintro ⟨τ, hτ, hr⟩
      exact ⟨τ, (evalLit_loc2 E E' RP RN hA b s σ l h1 τ).mpr hτ,
        (evalLits_loc2 E E' RP RN hA b s τ ls h2 σ').mpr hr⟩
end

theorem evalClause_loc2 (E E' : Env) (RP RN : Id → Prop) (hA : AgreeP E E' RP RN) (s : Scope) (c : DClause)
    (hq : ∀ q n, (q, n) ∈ Lit.depsL false c.body → q ≠ Eval.Builtin.of → (n = false → RP q) ∧ (n = true → RN q))
    (ts : List Term) : ts ∈ evalClause E s c ↔ ts ∈ evalClause E' s c := by
  unfold evalClause
  rw [List.mem_filterMap, List.mem_filterMap]
  constructor
  · rintro ⟨σ, hσ, hm⟩
    exact ⟨σ, (evalLits_loc2 E E' RP RN hA false s _ c.body hq σ).mp hσ, hm⟩
  · rintro ⟨σ, hσ, hm⟩
    exact ⟨σ, (evalLits_loc2 E E' RP RN hA false s _ c.body hq σ).mpr hσ, hm⟩

/-! ## One component -/

open AdomProof FuelProof PerfProof DemandProof

theorem pairsOn_idem (ps : List Id) (D : List (Scope × Id)) : pairsOn ps (pairsOn ps D) = pairsOn ps D := by
  unfold pairsOn
  rw [List.filter_filter]
  congr 1
  funext d
  simp

theorem mem_space_pair {A : List Term} {P : List DClause} {Ds : List (Scope × Id)} {x : Scope × Id × List Term}
    (h : x ∈ space P A Ds) : (x.1, x.2.1) ∈ Ds := by
  simp only [space, List.mem_flatMap, List.mem_map] at h
  obtain ⟨d, hd, ts, _, rfl⟩ := h
  exact hd

/-- The pairs of a component. -/
def cD (P : List DClause) (g : Graph) (a : AsOf) (comp : List Id) : List (Scope × Id) :=
  pairsOn comp (allPairs P (view g a))

/-- One round of a component: the clauses of its predicates over the facts below and so far. -/
def cStep (P : List DClause) (g : Graph) (a : AsOf) (comp : List Id) (acc : FactSet) : FactSet → FactSet :=
  fun J => tpOn (clausesOn comp P) (view g a) (adom P (view g a)) (cD P g a comp) acc (acc ++ J)

/-- The facts of a component, over the facts `acc` of the components before it. -/
def cF (P : List DClause) (g : Graph) (a : AsOf) (comp : List Id) (acc : FactSet) : FactSet :=
  iter (cStep P g a comp acc) (naiveFuel P g a (cD P g a comp)) []

def fComp (P : List DClause) (g : Graph) (a : AsOf) (acc : FactSet) (comp : List Id) : FactSet :=
  normFacts (acc ++ cF P g a comp acc)

theorem evalSCCs_eq (P : List DClause) (g : Graph) (a : AsOf) :
    evalSCCs P g a = match stratify P with
      | .error _ => []
      | .ok S => S.flatten.foldl (fComp P g a) [] := by
  unfold evalSCCs
  cases stratify P <;> rfl

section Comp
variable (P : List DClause) (g : Graph) (a : AsOf)
  (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)

include h1 in
theorem cStep_sub (comp : List Id) {acc : FactSet} (hl : FactsIn (adom P (view g a)) acc)
    {J : FactSet} (hJ : ∀ x ∈ J, x ∈ space P (adom P (view g a)) (cD P g a comp)) :
    ∀ x ∈ cStep P g a comp acc J, x ∈ space P (adom P (view g a)) (cD P g a comp) := by
  have := step_sub_space P g a rfl h1 (setup_el P g a) (setup_P P g a) comp
    (Ds := allPairs P (view g a)) (setup_Ds P g a _ (allPairs_ctx P (view g a))) hl
    (J := J) (by simpa only [cD] using hJ)
  simpa only [cStep, cD] using this

include h1 in
theorem cF_props (comp : List Id) {acc : FactSet} (hl : FactsIn (adom P (view g a)) acc) :
    FactsIn (adom P (view g a)) (cF P g a comp acc) ∧
    FSub (cStep P g a comp acc (cF P g a comp acc)) (cF P g a comp acc) ∧
    (∀ K, FSub (cStep P g a comp acc K) K → FSub (cF P g a comp acc) K) ∧
    (∀ x ∈ cF P g a comp acc, x.2.1 ∈ comp ∧ (x.1, x.2.1) ∈ allPairs P (view g a)) := by
  have hDs : ∀ d ∈ cD P g a comp, ScopeOK (adom P (view g a)) d.1 := fun d hd =>
    setup_Ds P g a _ (allPairs_ctx P (view g a)) d (List.mem_filter.1 hd).1
  have hsub : ∀ J : FactSet, (∀ x ∈ J, x ∈ space P (adom P (view g a)) (cD P g a comp)) →
      ∀ x ∈ cStep P g a comp acc J, x ∈ space P (adom P (view g a)) (cD P g a comp) :=
    fun J hJ => cStep_sub P g a h1 comp hl hJ
  have hF : ∀ x ∈ cF P g a comp acc, x ∈ space P (adom P (view g a)) (cD P g a comp) := by
    unfold cF
    exact iter_sub _ _ (fun J hJ => hsub J hJ) _ _ (by intro x hx; simp at hx)
  refine ⟨fun f hf => space_factsIn hDs f (hF f hf), ?_, ?_, ?_⟩
  · unfold cF
    apply iter_fixed _ (space P (adom P (view g a)) (cD P g a comp)) (fun J hJ => hsub J hJ)
    · exact List.nodup_nil
    · intro x hx; simp at hx
    · have := space_le_fuel P g a (cD P g a comp) comp
      rw [cD, pairsOn_idem] at this
      simpa [cD] using this
  · intro K hK
    unfold cF
    apply iter_least _ K _ hK _ _ (by intro x hx; simp at hx)
    intro J J' hJ
    apply tpOn_mono
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact List.mem_append.2 (Or.inl h)
    · exact List.mem_append.2 (Or.inr (hJ x h))
  · intro x hx
    have := mem_space_pair (hF x hx)
    simp only [cD, pairsOn, List.mem_filter, List.contains_iff_mem] at this
    exact ⟨this.2, this.1⟩

end Comp

/-! ## The facts of one step, by clause -/

theorem mem_tpOn_cl {ps : List Id} {P : List DClause} {V : List Element} {dom : List Term}
    {D : List (Scope × Id)} {lo I : FactSet} {x : Scope × Id × List Term} :
    x ∈ tpOn (clausesOn ps P) V dom (pairsOn ps D) lo I ↔
      x.2.1 ∈ ps ∧ (x.1, x.2.1) ∈ D ∧ ∃ c ∈ P, c.head = x.2.1 ∧ x.2.2 ∈ evalClause ⟨V, dom, I, lo⟩ x.1 c := by
  obtain ⟨s, p, ts⟩ := x
  simp only [tpOn, clausesOn, pairsOn, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    List.contains_iff_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s', p'⟩, ⟨hd, hp⟩, c, ⟨⟨hc, hh⟩, hh2⟩, t, ht, h1, h2, h3⟩
    subst h1; subst h2; subst h3
    exact ⟨hp, hd, c, hc, hh2, ht⟩
  · rintro ⟨hp, hd, c, hc, hh, ht⟩
    exact ⟨⟨s, p⟩, ⟨hd, hp⟩, c, ⟨⟨hc, hh ▸ hp⟩, hh⟩, ts, ht, rfl, rfl, rfl⟩

/-! ## One component joins a stratum -/

/-- After the components whose predicates are `dps`, the facts `acc` are those below the stratum
(`acc0`) and a set `G` that is closed under the clauses of `dps` and is below every set closed
under the clauses of the whole stratum `ps`. -/
def Inv (P : List DClause) (g : Graph) (a : AsOf) (ps : List Id) (acc0 : FactSet) (dps : List Id)
    (acc : FactSet) : Prop :=
  ∃ G : FactSet, (∀ x, x ∈ acc ↔ x ∈ acc0 ∨ x ∈ G) ∧ FactsIn (adom P (view g a)) G ∧
    (∀ x ∈ G, x.2.1 ∈ dps ∧ (x.1, x.2.1) ∈ allPairs P (view g a)) ∧
    FSub (tpOn (clausesOn dps P) (view g a) (adom P (view g a)) (pairsOn dps (allPairs P (view g a)))
      acc0 (acc0 ++ G)) G ∧
    (∀ K, FSub (tpOn (clausesOn ps P) (view g a) (adom P (view g a)) (pairsOn ps (allPairs P (view g a)))
      acc0 (acc0 ++ K)) K → FSub G K)

section Step
variable (P : List DClause) (g : Graph) (a : AsOf)
  (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)

include h1 in
theorem step_inv (ps below dps c : List Id) (acc0 acc : FactSet)
    (hacc0 : FactsIn (adom P (view g a)) acc0)
    (hdisj : ∀ q ∈ ps, q ∉ below)
    (hc_ps : ∀ q ∈ c, q ∈ ps) (hd_ps : ∀ q ∈ dps, q ∈ ps) (hcd : ∀ q ∈ c, q ∉ dps)
    (hdep : ∀ cl ∈ P, cl.head ∈ ps → ∀ q n, (q, n) ∈ Lit.depsL false cl.body → q ≠ Eval.Builtin.of →
      (n = false → q ∈ ps ∨ q ∈ below) ∧ (n = true → q ∈ below))
    (hfwd : ∀ cl ∈ P, cl.head ∈ dps → ∀ q n, (q, n) ∈ Lit.depsL false cl.body → q ≠ Eval.Builtin.of →
      q ∈ ps → q ∈ dps)
    (hinv : Inv P g a ps acc0 dps acc) : Inv P g a ps acc0 (dps ++ c) (fComp P g a acc c) := by
  obtain ⟨G, hacc, hGF, hGp, hGcl, hGleast⟩ := hinv
  have haccF : FactsIn (adom P (view g a)) acc := fun f hf =>
    ((hacc f).1 hf).elim (hacc0 f) (hGF f)
  obtain ⟨hFF, hFcl, hFleast, hFp⟩ := cF_props P g a h1 c haccF
  refine ⟨G ++ cF P g a c acc, ?_, factsIn_append hGF hFF, ?_, ?_, ?_⟩
  · intro x
    unfold fComp
    rw [mem_normFacts, List.mem_append, hacc x, List.mem_append]
    exact or_assoc
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact ⟨List.mem_append.2 (Or.inl (hGp x h).1), (hGp x h).2⟩
    · exact ⟨List.mem_append.2 (Or.inr (hFp x h).1), (hFp x h).2⟩
  · -- closed under the clauses of `dps ++ c`
    intro x hx
    obtain ⟨hxp, hxd, cl, hcl, hh, hev⟩ := mem_tpOn_cl.1 hx
    rcases List.mem_append.1 hxp with hxp | hxp
    · -- an earlier component: it reads nothing the new component derived
      have hA : AgreeP ⟨view g a, adom P (view g a), acc0 ++ G, acc0⟩
          ⟨view g a, adom P (view g a), acc0 ++ (G ++ cF P g a c acc), acc0⟩
          (fun q => q ∈ dps ∨ q ∈ below) (fun _ => True) := by
        refine ⟨rfl, rfl, ?_, fun f _ => Iff.rfl⟩
        intro f hf
        simp only [List.mem_append]
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr h
          · exfalso
            have hfc := (hFp f h).1
            rcases hf with hf | hf
            · exact hcd _ hfc hf
            · exact hdisj _ (hc_ps _ hfc) hf
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      have hq : ∀ q n, (q, n) ∈ Lit.depsL false cl.body → q ≠ Eval.Builtin.of →
          (n = false → (q ∈ dps ∨ q ∈ below)) ∧ (n = true → True) := by
        intro q n hqn hqo
        have hd := hdep cl hcl (hh ▸ hd_ps _ hxp) q n hqn hqo
        refine ⟨fun hn => ?_, fun _ => trivial⟩
        rcases hd.1 hn with h | h
        · exact Or.inl (hfwd cl hcl (hh ▸ hxp) q n hqn hqo h)
        · exact Or.inr h
      have hev' := (evalClause_loc2 _ _ _ _ hA x.1 cl hq x.2.2).2 hev
      have hxG := hGcl x (mem_tpOn_cl.2 ⟨hxp, hxd, cl, hcl, hh, hev'⟩)
      exact List.mem_append.2 (Or.inl hxG)
    · -- the new component
      have hA : AgreeP ⟨view g a, adom P (view g a), acc0 ++ (G ++ cF P g a c acc), acc0⟩
          ⟨view g a, adom P (view g a), acc ++ cF P g a c acc, acc⟩ (fun _ => True) (fun q => q ∈ below) := by
        refine ⟨rfl, rfl, ?_, ?_⟩
        · intro f _
          simp only [List.mem_append, hacc f]
          exact or_assoc
        · intro f hf
          simp only [hacc f]
          constructor
          · rintro (h | h)
            · exact h
            · exact absurd hf (hdisj _ (hd_ps _ (hGp f h).1))
          · exact Or.inl
      have hq : ∀ q n, (q, n) ∈ Lit.depsL false cl.body → q ≠ Eval.Builtin.of →
          (n = false → True) ∧ (n = true → q ∈ below) := by
        intro q n hqn hqo
        exact ⟨fun _ => trivial, (hdep cl hcl (hh ▸ hc_ps _ hxp) q n hqn hqo).2⟩
      have hev' := (evalClause_loc2 _ _ _ _ hA x.1 cl hq x.2.2).1 hev
      have hxF : x ∈ cF P g a c acc := by
        apply hFcl
        unfold cStep cD
        exact mem_tpOn_cl.2 ⟨hxp, hxd, cl, hcl, hh, hev'⟩
      exact List.mem_append.2 (Or.inr hxF)
  · -- least
    intro K hK
    have hGK := hGleast K hK
    have hFK : FSub (cF P g a c acc) K := by
      apply hFleast K
      intro x hx
      unfold cStep cD at hx
      obtain ⟨hxp, hxd, cl, hcl, hh, hev⟩ := mem_tpOn_cl.1 hx
      have hA : AgreeP ⟨view g a, adom P (view g a), acc0 ++ K, acc0⟩
          ⟨view g a, adom P (view g a), acc ++ K, acc⟩ (fun _ => True) (fun q => q ∈ below) := by
        refine ⟨rfl, rfl, ?_, ?_⟩
        · intro f _
          simp only [List.mem_append, hacc f]
          constructor
          · rintro ((h | h) | h)
            · exact Or.inl h
            · exact Or.inr (hGK f h)
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
        · intro f hf
          simp only [hacc f]
          constructor
          · rintro (h | h)
            · exact h
            · exact absurd hf (hdisj _ (hd_ps _ (hGp f h).1))
          · exact Or.inl
      have hq : ∀ q n, (q, n) ∈ Lit.depsL false cl.body → q ≠ Eval.Builtin.of →
          (n = false → True) ∧ (n = true → q ∈ below) := by
        intro q n hqn hqo
        exact ⟨fun _ => trivial, (hdep cl hcl (hh ▸ hc_ps _ hxp) q n hqn hqo).2⟩
      have hev' := (evalClause_loc2 _ _ _ _ hA x.1 cl hq x.2.2).2 hev
      exact hK x (mem_tpOn_cl.2 ⟨hc_ps _ hxp, hxd, cl, hcl, hh, hev'⟩)
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hGK x h
    · exact hFK x h

end Step

/-! ## A stratum, component by component -/

section Stratum
variable (P : List DClause) (g : Graph) (a : AsOf)
  (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)

theorem dep_edge_mem (P : List DClause) (hOf : ∀ c ∈ P, c.head ≠ Eval.Builtin.of) {cl : DClause}
    (hcl : cl ∈ P) {q : Id} {n : Bool} (h : (q, n) ∈ Lit.depsL false cl.body) :
    (cl.head, q, n) ∈ edges P := by
  unfold edges
  rw [List.mem_flatMap]
  exact ⟨cl, hcl, by simp only [hOf cl hcl, ite_false]; exact List.mem_map.2 ⟨(q, n), h, rfl⟩⟩

include h1 in
theorem fold_inv (hOf : ∀ c ∈ P, c.head ≠ Eval.Builtin.of) (below : List Id) (acc0 : FactSet)
    (hacc0 : FactsIn (adom P (view g a)) acc0) (st : List (List Id))
    (hdisj : ∀ q ∈ st.flatten, q ∉ below)
    (hNF : st.Pairwise (NoFwd P)) (hCD : st.Pairwise (fun X Y => ∀ q ∈ X, q ∉ Y))
    (hdep : ∀ cl ∈ P, cl.head ∈ st.flatten → ∀ q n, (q, n) ∈ Lit.depsL false cl.body → q ≠ Eval.Builtin.of →
      (n = false → q ∈ st.flatten ∨ q ∈ below) ∧ (n = true → q ∈ below)) :
    ∀ (rest done : List (List Id)) (acc : FactSet), done ++ rest = st →
      Inv P g a st.flatten acc0 done.flatten acc →
      Inv P g a st.flatten acc0 st.flatten (rest.foldl (fComp P g a) acc) := by
  intro rest
  induction rest with
  | nil =>
    intro done acc hst hinv
    simp only [List.append_nil] at hst
    subst hst
    exact hinv
  | cons c rest' ih =>
    intro done acc hst hinv
    subst hst
    have hNF' := List.pairwise_append.1 hNF
    have hCD' := List.pairwise_append.1 hCD
    have hc_mem : c ∈ done ++ c :: rest' := by simp
    have hc_ps : ∀ q ∈ c, q ∈ (done ++ c :: rest').flatten :=
      fun q hq => List.mem_flatten.2 ⟨c, hc_mem, hq⟩
    have hd_ps : ∀ q ∈ done.flatten, q ∈ (done ++ c :: rest').flatten := by
      intro q hq
      obtain ⟨X, hX, hqX⟩ := List.mem_flatten.1 hq
      exact List.mem_flatten.2 ⟨X, by simp [hX], hqX⟩
    have hcd : ∀ q ∈ c, q ∉ done.flatten := by
      intro q hq hqd
      obtain ⟨X, hX, hqX⟩ := List.mem_flatten.1 hqd
      exact hCD'.2.2 X hX c (by simp) q hqX hq
    have hfwd : ∀ cl ∈ P, cl.head ∈ done.flatten → ∀ q n, (q, n) ∈ Lit.depsL false cl.body →
        q ≠ Eval.Builtin.of → q ∈ (done ++ c :: rest').flatten → q ∈ done.flatten := by
      intro cl hcl hhd q n hqn hqo hq
      obtain ⟨X, hX, hhX⟩ := List.mem_flatten.1 hhd
      obtain ⟨Y, hY, hqY⟩ := List.mem_flatten.1 hq
      rcases List.mem_append.1 hY with hY | hY
      · exact List.mem_flatten.2 ⟨Y, hY, hqY⟩
      · exact absurd (dep_edge_mem P hOf hcl hqn) (hNF'.2.2 X hX Y hY cl.head hhX q hqY n)
    have hstep := step_inv P g a h1 (done ++ c :: rest').flatten below done.flatten c acc0 acc hacc0 hdisj
      hc_ps hd_ps hcd hdep hfwd hinv
    have := ih (done ++ [c]) (fComp P g a acc c) (by simp) (by
      simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using hstep)
    simpa only [List.foldl_cons] using this

end Stratum

/-- The components of `S.flatten` share no predicate. -/
theorem flatten_disj (P : List DClause) (S : List (List (List Id))) (h : stratify P = .ok S) :
    S.flatten.Pairwise (fun X Y => ∀ q ∈ X, q ∉ Y) := by
  obtain ⟨hS, _⟩ := stratify_ok_data P S h
  rw [strataOf_eq] at hS
  subst hS
  have hdis := (sccs_facts P).dis
  have key : ∀ i j, i < (compsOf P).length → j < (compsOf P).length → i ≠ j →
      ∀ q ∈ (compsOf P).getD i [], q ∉ (compsOf P).getD j [] := by
    intro i j hi hj hij q hqi hqj
    rw [getD_of_lt _ _ hi] at hqi
    rw [getD_of_lt _ _ hj] at hqj
    exact hij (hdis i j hi hj q hqi hqj)
  rw [List.pairwise_flatten]
  constructor
  · intro l hl
    obtain ⟨lv0, hl0, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hl).1
    rw [List.pairwise_map]
    apply List.Pairwise.sublist List.filter_sublist
    refine List.Pairwise.imp_of_mem ?_ (ord_nodup (compsOf P) (edges P))
    intro i j hi hj hne
    exact key i j ((mem_ord _ _ i).1 hi) ((mem_ord _ _ j).1 hj) hne
  · apply List.Pairwise.sublist List.filter_sublist
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro l l' hl hl' hll' x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hio, hil⟩ := List.mem_filter.1 hi
    obtain ⟨hjo, hjl⟩ := List.mem_filter.1 hj
    simp only [beq_iff_eq] at hil hjl
    exact key i j ((mem_ord _ _ i).1 hio) ((mem_ord _ _ j).1 hjo) (by intro h; subst h; omega)

/-! ## Strata as sets of predicates -/

section Strata
variable (P : List DClause) (S : List (List (List Id))) (hS : stratify P = .ok S)

theorem stratumOf_mem {p : Id} {i : Nat} (h : stratumOf S p = some i) :
    ∃ hi : i < S.length, p ∈ S[i].flatten := by
  unfold stratumOf at h
  rw [List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hlt, hany, _⟩ := h
  refine ⟨hlt, ?_⟩
  obtain ⟨comp, hc, hcp⟩ := List.any_eq_true.mp hany
  exact List.mem_flatten.mpr ⟨comp, hc, List.contains_iff_mem.mp hcp⟩

include hS in
theorem strata_ne {i j : Nat} (hi : i < S.length) (hj : j < S.length) (hij : i ≠ j) {p : Id}
    (h1 : p ∈ S[i].flatten) (h2 : p ∈ S[j].flatten) : False := by
  have hd := strata_disjoint P S hS
  rw [List.pairwise_iff_getElem] at hd
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact hd i j hi hj hlt p h1 h2
  · exact hd j i hj hi hlt p h2 h1

theorem mem_below {k : Nat} {q : Id} :
    q ∈ (S.take k).flatten.flatten ↔ ∃ j, ∃ (_ : j < k), ∃ (hj : j < S.length), q ∈ S[j].flatten := by
  constructor
  · intro h
    obtain ⟨X, hX, hqX⟩ := List.mem_flatten.1 h
    obtain ⟨st, hst, hXst⟩ := List.mem_flatten.1 hX
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hst
    simp only [List.length_take] at hj
    refine ⟨j, by omega, by omega, List.mem_flatten.2 ⟨X, ?_, hqX⟩⟩
    simpa [List.getElem_take] using hXst
  · rintro ⟨j, hjk, hj, hq⟩
    obtain ⟨X, hX, hqX⟩ := List.mem_flatten.1 hq
    refine List.mem_flatten.2 ⟨X, List.mem_flatten.2 ⟨S[j], ?_, hX⟩, hqX⟩
    exact List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp [List.getElem_take]⟩

include hS in
theorem here_not_below {k : Nat} (hk : k < S.length) {q : Id} (hq : q ∈ (S.getD k []).flatten) :
    q ∉ (S.take k).flatten.flatten := by
  intro h
  obtain ⟨j, hjk, hj, hqj⟩ := (mem_below S).1 h
  rw [getD_of_lt _ _ hk] at hq
  exact strata_ne P S hS hj hk (by omega) hqj hq

include hS in
theorem stratum_dep (hOf : ∀ c ∈ P, c.head ≠ Eval.Builtin.of) {k : Nat} (hk : k < S.length)
    {cl : DClause} (hcl : cl ∈ P) (hh : cl.head ∈ (S.getD k []).flatten) (q : Id) (n : Bool)
    (hqn : (q, n) ∈ Lit.depsL false cl.body) :
    (n = false → q ∈ (S.getD k []).flatten ∨ q ∈ (S.take k).flatten.flatten) ∧
      (n = true → q ∈ (S.take k).flatten.flatten) := by
  obtain ⟨i, j, hi, hj, hji, hneg⟩ := stratify_order P S hS _ _ _ (dep_edge_mem P hOf hcl hqn)
  obtain ⟨hiS, hhi⟩ := stratumOf_mem S hi
  obtain ⟨hjS, hqj⟩ := stratumOf_mem S hj
  rw [getD_of_lt _ _ hk] at hh ⊢
  have hik : i = k := by
    by_cases hne : i = k
    · exact hne
    · exact (strata_ne P S hS hiS hk hne hhi hh).elim
  subst hik
  have hlow : j < i → q ∈ (S.take i).flatten.flatten := fun hlt =>
    (mem_below S).2 ⟨j, hlt, hjS, hqj⟩
  constructor
  · intro _
    rcases Nat.lt_or_eq_of_le hji with hlt | heq
    · exact Or.inr (hlow hlt)
    · subst heq; exact Or.inl hqj
  · intro hn
    exact hlow (hneg hn)

end Strata

/-! ## The strata one after another -/

section Whole
variable (P : List DClause) (g : Graph) (a : AsOf)
  (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
  (hOf : ∀ c ∈ P, c.head ≠ Eval.Builtin.of) (S : List (List (List Id))) (hS : stratify P = .ok S)

/-- The facts after the first `k` strata. -/
def Acc (k : Nat) : FactSet := (S.take k).foldl (fun acc st => st.foldl (fComp P g a) acc) []

theorem Acc_succ {k : Nat} (hk : k < S.length) :
    Acc P g a S (k + 1) = S[k].foldl (fComp P g a) (Acc P g a S k) := by
  unfold Acc
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

include hS in
theorem evalSCCs_eq_Acc : evalSCCs P g a = Acc P g a S S.length := by
  rw [evalSCCs_eq, hS]
  unfold Acc
  rw [List.take_length]
  show List.foldl (fComp P g a) [] S.flatten = _
  rw [List.foldl_flatten]

def Good (k : Nat) : Prop :=
  FactsIn (adom P (view g a)) (Acc P g a S k) ∧
    ∀ x ∈ Acc P g a S k, x.2.1 ∈ (S.take k).flatten.flatten ∧ (x.1, x.2.1) ∈ allPairs P (view g a)

include h1 hOf hS in
theorem stratum_inv {k : Nat} (hk : k < S.length) (hg : Good P g a S k) :
    Inv P g a (S.getD k []).flatten (Acc P g a S k) (S.getD k []).flatten (Acc P g a S (k + 1)) := by
  have hmem : S[k] ∈ S := List.getElem_mem hk
  have hNF : S[k].Pairwise (NoFwd P) :=
    (flatten_noFwd P S hS).sublist (List.sublist_flatten_of_mem hmem)
  have hCD : S[k].Pairwise (fun X Y => ∀ q ∈ X, q ∉ Y) :=
    (flatten_disj P S hS).sublist (List.sublist_flatten_of_mem hmem)
  rw [Acc_succ P g a S hk, getD_of_lt _ _ hk]
  refine fold_inv P g a h1 hOf ((S.take k).flatten.flatten) (Acc P g a S k) hg.1 S[k] ?_ hNF hCD ?_ S[k] [] _ (by simp) ?_
  · intro q hq
    have := here_not_below P S hS hk (q := q) (by rw [getD_of_lt _ _ hk]; exact hq)
    exact this
  · intro cl hcl hh q n hqn hqo
    have := stratum_dep P S hS hOf hk hcl (by rw [getD_of_lt _ _ hk]; exact hh) q n hqn
    rw [getD_of_lt _ _ hk] at this
    exact this
  · refine ⟨[], fun x => by simp, fun f hf => by simp at hf, fun x hx => by simp at hx, ?_, fun K _ x hx => by simp at hx⟩
    intro x hx
    obtain ⟨hxp, _⟩ := mem_tpOn_cl.1 hx
    simp at hxp

include h1 hOf hS in
theorem good_all : ∀ k, k ≤ S.length → Good P g a S k := by
  intro k
  induction k with
  | zero => intro _; simp [Good, Acc, FactsIn]
  | succ k ih =>
    intro hk
    have hk' : k < S.length := hk
    have hg := ih (Nat.le_of_succ_le hk)
    obtain ⟨G, hacc, hGF, hGp, _, _⟩ := stratum_inv P g a h1 hOf S hS hk' hg
    rw [getD_of_lt _ _ hk'] at hGp
    refine ⟨fun f hf => ?_, fun x hx => ?_⟩
    · rcases (hacc f).1 hf with h | h
      · exact hg.1 f h
      · exact hGF f h
    · rcases (hacc x).1 hx with h | h
      · exact ⟨(mem_below S).2 (by
          obtain ⟨j, hj, hjS, hq⟩ := (mem_below S).1 (hg.2 x h).1
          exact ⟨j, by omega, hjS, hq⟩), (hg.2 x h).2⟩
      · exact ⟨(mem_below S).2 ⟨k, by omega, hk', (hGp x h).1⟩, (hGp x h).2⟩

end Whole

theorem tpOn_env_congr {ps : List Id} (P : List DClause) (V : List Element) (dom : List Term)
    (D : List (Scope × Id)) {lo lo' I I' : FactSet} (hlo : ∀ x, x ∈ lo ↔ x ∈ lo')
    (hI : ∀ x, x ∈ I ↔ x ∈ I') (x : Scope × Id × List Term) :
    x ∈ tpOn (clausesOn ps P) V dom (pairsOn ps D) lo I ↔
      x ∈ tpOn (clausesOn ps P) V dom (pairsOn ps D) lo' I' := by
  rw [mem_tpOn_cl, mem_tpOn_cl]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨c, hc, hh, hev⟩
    exact ⟨c, hc, hh, (evalClause_loc2 ⟨V, dom, I, lo⟩ ⟨V, dom, I', lo'⟩ (fun _ => True) (fun _ => True)
      ⟨rfl, rfl, fun f _ => (hI f).symm, fun f _ => (hlo f).symm⟩ x.1 c
      (fun q n _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) x.2.2).1 hev⟩
  · rintro ⟨c, hc, hh, hev⟩
    exact ⟨c, hc, hh, (evalClause_loc2 ⟨V, dom, I, lo⟩ ⟨V, dom, I', lo'⟩ (fun _ => True) (fun _ => True)
      ⟨rfl, rfl, fun f _ => (hI f).symm, fun f _ => (hlo f).symm⟩ x.1 c
      (fun q n _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) x.2.2).2 hev⟩

section Whole2
variable (P : List DClause) (g : Graph) (a : AsOf)
  (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
  (hOf : ∀ c ∈ P, c.head ≠ Eval.Builtin.of) (S : List (List (List Id))) (hS : stratify P = .ok S)

include h1 hOf hS in
theorem acc_succ_cases {m : Nat} (hm : m < S.length) {x : Scope × Id × List Term}
    (hx : x ∈ Acc P g a S (m + 1)) : x ∈ Acc P g a S m ∨ x.2.1 ∈ (S.getD m []).flatten := by
  have hg := good_all P g a h1 hOf S hS m (Nat.le_of_lt hm)
  obtain ⟨G, hacc, _, hGp, _, _⟩ := stratum_inv P g a h1 hOf S hS hm hg
  rcases (hacc x).1 hx with h | h
  · exact Or.inl h
  · exact Or.inr (hGp x h).1

include h1 hOf hS in
theorem acc_mono {k : Nat} : ∀ m, k ≤ m → m ≤ S.length → ∀ x, x ∈ Acc P g a S k → x ∈ Acc P g a S m := by
  intro m hkm
  induction hkm with
  | refl => intro _ x hx; exact hx
  | @step m hle ih =>
    intro hm x hx
    have hm' : m < S.length := hm
    have hg := good_all P g a h1 hOf S hS m (Nat.le_of_lt hm')
    obtain ⟨G, hacc, _, _, _, _⟩ := stratum_inv P g a h1 hOf S hS hm' hg
    exact (hacc x).2 (Or.inl (ih (Nat.le_of_lt hm') x hx))

include h1 hOf hS in
theorem acc_late {k : Nat} (hk : k < S.length) : ∀ m, k + 1 ≤ m → m ≤ S.length → ∀ x,
    x ∈ Acc P g a S m → x.2.1 ∈ (S.getD k []).flatten → x ∈ Acc P g a S (k + 1) := by
  intro m hkm
  induction hkm with
  | refl => intro _ x hx _; exact hx
  | @step m hle ih =>
    intro hm x hx hxp
    have hm' : m < S.length := hm
    rcases acc_succ_cases P g a h1 hOf S hS hm' hx with h | h
    · exact ih (Nat.le_of_lt hm') x h hxp
    · exfalso
      have hne : m ≠ k := Nat.ne_of_gt hle
      rw [getD_of_lt _ _ hm'] at h
      rw [getD_of_lt _ _ hk] at hxp
      exact strata_ne P S hS hm' hk hne h hxp

include h1 hOf hS in
theorem isPerfect_evalSCCs : IsPerfect P g a (evalSCCs P g a) := by
  rw [evalSCCs_eq_Acc P g a S hS]
  refine ⟨S, hS, fun f hf => ((good_all P g a h1 hOf S hS S.length (Nat.le_refl _)).2 f hf).2, ?_⟩
  intro k hk
  dsimp only
  have hg := good_all P g a h1 hOf S hS k (Nat.le_of_lt hk)
  obtain ⟨G, hacc, hGF, hGp, hGcl, hGleast⟩ := stratum_inv P g a h1 hOf S hS hk hg
  have hN := good_all P g a h1 hOf S hS S.length (Nat.le_refl _)
  have hlow : ∀ x, x ∈ onPreds (S.take k).flatten.flatten (Acc P g a S S.length) ↔ x ∈ Acc P g a S k := by
    intro x
    rw [mem_onPreds]
    constructor
    · rintro ⟨hx, hxp⟩
      obtain ⟨j, hjk, hj, hq⟩ := (mem_below S).1 hxp
      have hq' : x.2.1 ∈ (S.getD j []).flatten := by rw [getD_of_lt _ _ hj]; exact hq
      have hx1 := acc_late P g a h1 hOf S hS hj S.length (Nat.succ_le_of_lt hj) (Nat.le_refl _) x hx hq'
      exact acc_mono P g a h1 hOf S hS (k := j + 1) k hjk (Nat.le_of_lt hk) x hx1
    · intro hx
      exact ⟨acc_mono P g a h1 hOf S hS (k := k) S.length (Nat.le_of_lt hk) (Nat.le_refl _) x hx,
        (hg.2 x hx).1⟩
  have hH : ∀ x, x ∈ onPreds (S.getD k []).flatten (Acc P g a S S.length) ↔ x ∈ G := by
    intro x
    rw [mem_onPreds]
    constructor
    · rintro ⟨hx, hxp⟩
      have hx1 := acc_late P g a h1 hOf S hS hk S.length (Nat.succ_le_of_lt hk) (Nat.le_refl _) x hx hxp
      rcases (hacc x).1 hx1 with h | h
      · exact absurd (hg.2 x h).1 (here_not_below P S hS hk hxp)
      · exact h
    · intro hx
      exact ⟨acc_mono P g a h1 hOf S hS (k := k + 1) S.length (Nat.succ_le_of_lt hk) (Nat.le_refl _) x
        ((hacc x).2 (Or.inr hx)), (hGp x hx).1⟩
  constructor
  · intro x hx
    have hx' : x ∈ tpOn (clausesOn (S.getD k []).flatten P) (view g a) (adom P (view g a))
        (pairsOn (S.getD k []).flatten (allPairs P (view g a))) (Acc P g a S k) (Acc P g a S k ++ G) := by
      refine (tpOn_env_congr P _ _ _ hlow ?_ x).1 hx
      intro y
      simp only [List.mem_append, hlow y]
      rw [hH y]
    exact (hH x).2 (hGcl x hx')
  · intro K hK
    have hK' : FSub (tpOn (clausesOn (S.getD k []).flatten P) (view g a) (adom P (view g a))
        (pairsOn (S.getD k []).flatten (allPairs P (view g a))) (Acc P g a S k) (Acc P g a S k ++ K)) K := by
      intro x hx
      apply hK
      refine (tpOn_env_congr P _ _ _ hlow ?_ x).2 hx
      intro y
      simp only [List.mem_append, hlow y]
    intro x hx
    exact hGleast K hK' x ((hH x).1 hx)

end Whole2

/-! ## The result -/

theorem normFacts_idem (F : FactSet) : normFacts (normFacts F) = normFacts F :=
  PermProof.normFacts_congr (fun x => by rw [mem_normFacts])

theorem canon_foldl {β : Type} (f : FactSet → β → FactSet)
    (hf : ∀ acc b, normFacts acc = acc → normFacts (f acc b) = f acc b) :
    ∀ (l : List β) (acc : FactSet), normFacts acc = acc → normFacts (l.foldl f acc) = l.foldl f acc
  | [], acc, h => h
  | b :: l, acc, h => canon_foldl f hf l (f acc b) (hf acc b h)

end SccProof

open SccProof in
-- @tg: verifies:: [[openspec:reasoning#Routing preserves answers]] {level: proof}
/-- SCC-by-SCC evaluation equals the whole perfect model. The arity hypothesis is the one the fuel
bound of `naive` needs, and no clause has `of` as its head (such a clause adds no edge, so the
components would not order it). -/
theorem sccwise_eq_perfect (P : List DClause) (g : Graph) (a : AsOf)
    (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
    (hOf : ∀ c ∈ P, c.head ≠ Eval.Builtin.of) :
    Stratified P → evalSCCs P g a = perfectModel P g a := by
  intro hst
  obtain ⟨S, hS⟩ := stratify_complete P hst
  have hE := isPerfect_evalSCCs P g a h1 hOf S hS
  have hM := naive_isPerfect P g a h1 hst
  have hmem := perfect_unique P g a _ _ hE hM
  have hcE : normFacts (evalSCCs P g a) = evalSCCs P g a := by
    rw [evalSCCs_eq_Acc P g a S hS]
    unfold SccProof.Acc
    exact canon_foldl (fun acc st => st.foldl (fComp P g a) acc)
      (fun acc st h => canon_foldl (fComp P g a) (fun _ c _ => normFacts_idem _) st acc h) _ [] (by simp [normFacts])
  have hcM : normFacts (perfectModel P g a) = perfectModel P g a := by
    unfold perfectModel naive naiveWith
    rw [hS]
    exact canon_foldl _ (fun lower st _ => normFacts_idem _) S [] (by simp [normFacts])
  calc evalSCCs P g a = normFacts (evalSCCs P g a) := hcE.symm
    _ = normFacts (perfectModel P g a) := PermProof.normFacts_congr hmem
    _ = perfectModel P g a := hcM

end Metastrudel.Datalog
