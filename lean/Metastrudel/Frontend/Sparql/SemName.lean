import Metastrudel.Frontend.Sparql.Sem

/-!
# The named program means its definitions

Task 4.1. `DefEq V D defs`: the interpretation `D` satisfies the equation of every definition,
read with placeholders for the predicates, as the translator writes them. `named_defEq`: the
perfect model of the program that `nameDefs` makes gives such an interpretation, when no two
different definitions get one id. After this no hash, renumbering or fixpoint is left.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Query (Goal Clause)

/-- The Terms the arguments `args` stand for in scope `s` under `ρ`. -/
def ArgVals (s : Scope) (ρ : Nat → Term) (args : List QTerm) (ts : List Term) : Prop :=
  ∃ as, args.mapM lowerTerm = .ok as ∧ as.mapM (·.get s (tot ρ)) = some ts

/-- A clause derives `ts` in `s`. -/
def Derives (V : List Element) (D : Den) (s : Scope) (c : List QTerm × List Goal) (ts : List Term) : Prop :=
  ∃ ρ, GSatL V D s ρ c.2 ∧ ArgVals s ρ c.1 ts

/-- `D` satisfies the equation of each definition. -/
def DefEq (V : List Element) (D : Den) (defs : List PDef) : Prop :=
  ∀ j d, defs[j]? = some d → ∀ s ts, D (ph j) s ts ↔ isContextB V s = true ∧ ∃ c ∈ d.clauses, Derives V D s c ts

/-- Every definition calls only builtins and earlier definitions. -/
def CallsBack (defs : List PDef) : Prop :=
  ∀ j d, defs[j]? = some d → ∀ c ∈ d.clauses, ∀ p ∈ goalsCalls c.2, isBuiltin p ∨ ∃ k, k < j ∧ p = ph k

/-! ## Every named clause is in the program -/

theorem named_mem (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) : ∀ (ds : List PDef) (cls : List Clause)
    (ids : Array Id) (ls : List Query.Local) (seen : List (Id × AuxDef)),
    ids.toList = seen.map (·.1) → (∀ x ∈ seen, ∀ ab ∈ x.2, Clause.mk x.1 ab.1 ab.2 ∈ cls) →
    (∀ x ∈ seen ++ namedFrom H h ids ds, ∀ y ∈ seen ++ namedFrom H h ids ds, x.1 = y.1 → x.2 = y.2) →
    ∀ x ∈ seen ++ namedFrom H h ids ds, ∀ ab ∈ x.2, Clause.mk x.1 ab.1 ab.2 ∈ (ds.foldl (nameStep H h display) (cls, ids, ls)).1
  | [], cls, ids, ls, seen, _, hs, _ => by simpa [namedFrom] using hs
  | d :: ds, cls, ids, ls, seen, he, hs, hn => by
    rw [List.foldl_cons, nameStep_eq]
    simp only [namedFrom] at hn ⊢
    generalize hcn : canonDef ids d = cn at hn ⊢
    generalize hpid : auxPred H h cn d.arity = pid at hn ⊢
    have hassoc : ∀ l : List (Id × AuxDef), seen ++ (pid, cn) :: l = (seen ++ [(pid, cn)]) ++ l := by simp
    have he' : (ids.push pid).toList = (seen ++ [(pid, cn)]).map (·.1) := by simp [he]
    rw [hassoc] at hn ⊢
    split
    · rename_i hc
      refine named_mem H h display ds cls _ ls _ he' ?_ hn
      intro x hx ab hab
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx ab hab
      · simp only [List.mem_singleton] at hx; subst hx
        have : pid ∈ ids.toList := by simpa using hc
        rw [he] at this
        obtain ⟨y, hy, e⟩ := List.mem_map.1 this
        have e2 := hn y (by simp [hy]) (pid, cn) (by simp) e
        have := hs y hy ab (by rw [e2]; exact hab)
        rwa [e] at this
    · refine named_mem H h display ds _ _ _ _ he' ?_ hn
      intro x hx ab hab
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (hs x hx ab hab)
      · simp only [List.mem_singleton] at hx; subst hx
        refine List.mem_append_right _ ?_
        simp only [auxClauses, AuxDef.clauses, hpid, List.mem_map]
        exact ⟨ab, hab, rfl⟩

/-- The clauses of the program are exactly the canonical clauses of the definitions. -/
theorem mem_program (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (defs : Array PDef)
    (hn : NoClash H h defs.toList) (c : Clause) :
    c ∈ (nameDefs H h display defs).1 ↔ ∃ x ∈ namedFrom H h #[] defs.toList, ∃ ab ∈ x.2, c = .mk x.1 ab.1 ab.2 := by
  rw [nameDefs_eq]
  constructor
  · intro hc
    rcases (named_fold H h display defs.toList [] #[] []).2 c hc with hc | hc
    · simp at hc
    · exact hc
  · rintro ⟨x, hx, ab, hab, rfl⟩
    exact named_mem H h display defs.toList [] #[] [] [] rfl (by simp)
      (fun x hx y hy => hn x (by simpa using hx) y (by simpa using hy)) x (by simpa using hx) ab hab

/-! ## A canonical clause derives what its definition's clause does -/

theorem lower_parts {h : Id} {c : Clause} {dc : DClause} (hl : lower h c = .ok dc) :
    dc.head = c.pred ∧ c.args.mapM lowerTerm = .ok dc.args ∧ lowerGoals c.body = .ok dc.body := by
  unfold lower at hl
  split at hl
  · cases hl
  · simp only [bind, Except.bind, pure, Except.pure] at hl
    split at hl
    · cases hl
    · rename_i as has
      split at hl
      · cases hl
      · rename_i b hb
        cases hl
        exact ⟨rfl, has, hb⟩

theorem derives_rename {V : List Element} {D : Den} {s : Scope} {r : Nat → Nat} (hr : ∀ x y, r x = r y → x = y)
    (args : List QTerm) (body : List Goal) (ts : List Term) :
    Derives V D s (Query.Term.renameL r args, Query.Goal.renameL r body) ts ↔ Derives V D s (args, body) ts := by
  have hav : ∀ ρ, ArgVals s ρ (Query.Term.renameL r args) ts ↔ ArgVals s (ρ ∘ r) args ts := fun ρ => by
    simp only [ArgVals, mapM_lowerTerm_rename]
    cases args.mapM lowerTerm with
    | error e => simp [Except.map]
    | ok as => simp only [Except.map, Except.ok.injEq, exists_eq_left', mapM_ren]
  simp only [Derives, gsatL_rename, hav]
  constructor
  · rintro ⟨ρ, h⟩; exact ⟨ρ ∘ r, h⟩
  · rintro ⟨ρ, h⟩
    classical
    let ρ' : Nat → Term := fun y => if hy : ∃ x, r x = y then ρ hy.choose else default
    have : ρ' ∘ r = ρ := by
      funext x
      have hx : ∃ x', r x' = r x := ⟨x, rfl⟩
      simp only [Function.comp, ρ', dif_pos hx]
      rw [hr _ _ hx.choose_spec]
    exact ⟨ρ', by rw [this]; exact h⟩

theorem subId_small (ids : Array Id) {p : Id} (h : isBuiltin p) : subId ids p = p := by
  unfold subId
  have : (2 : Nat) ^ 127 ≤ phBase := by unfold phBase; exact Nat.pow_le_pow_right (by omega) (by omega)
  unfold isBuiltin at h
  rw [if_neg (by omega)]

theorem subId_ph (ids : Array Id) {k : Nat} {x : Id} (h : ids.toList[k]? = some x) : subId ids (ph k) = x := by
  unfold subId
  have e : (ph k).raw = phBase + k := rfl
  rw [if_pos (by omega), e, Array.getD_eq_getD_getElem?, Nat.add_sub_cancel_left]
  rw [Array.getElem?_toList] at h
  rw [h]; rfl

/-- The interpretation a fact set gives the placeholders, through the final ids. -/
def denIds (ids : Array Id) (I : FactSet) : Den := fun p s ts => (s, subId ids p, ts) ∈ I

theorem near_not_builtin {p : Id} (h : Near p) : ¬ isBuiltin p := fun hb => by
  have := h.1; unfold isBuiltin at hb; omega

/-- The program `nameDefs` makes satisfies the equations of the definitions it was made from. -/
theorem named_defEq (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (defs : Array PDef)
    (hn : NoClash H h defs.toList) (hb : CallsBack defs.toList) {P : List DClause} {g : Graph} {a : AsOf} {I : FactSet} (home : Id)
    (hP : ∀ dc, dc ∈ P ↔ ∃ c ∈ (nameDefs H h display defs).1, lower home c = .ok dc)
    (hL : ∀ c ∈ (nameDefs H h display defs).1, ∃ dc, lower home c = .ok dc)
    (hR : Runs P) (hI : IsPerfect P g a I) :
    DefEq (view g a) (denIds (nameDefs H h display defs).2.1 I) defs.toList := by
  generalize hids : (nameDefs H h display defs).2.1 = ids
  have hids' : ids.toList = (namedFrom H h #[] defs.toList).map (·.1) := by
    rw [← hids, nameDefs_eq, (named_fold H h display defs.toList [] #[] []).1]; simp
  intro j d hd s ts
  have hj : j < (namedFrom H h #[] defs.toList).length := by
    rw [named_length]; exact (List.getElem?_eq_some_iff.1 hd).1
  obtain ⟨x, hx⟩ : ∃ x, (namedFrom H h #[] defs.toList)[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
  obtain ⟨d', ids', hd', ex, eids⟩ := named_get H h _ _ j x hx
  rw [hd] at hd'; cases hd'
  have hxm := List.mem_of_getElem? hx
  have hj' : ids.toList[j]? = some x.1 := by rw [hids', List.getElem?_map, hx]; rfl
  have near : ∀ k y, ids.toList[k]? = some y → Near y := fun k y hy => by
    rw [hids', List.getElem?_map] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨_, _, _, e, _⟩ := named_get H h _ _ k z hz
    rw [e]; exact auxPred_near _ _ _ _
  -- the ids the canonical form was made with are the first `j` of the final ones
  have hsub : ∀ c ∈ d.clauses, IdsOk (denIds ids I) (denOf I) (subId ids') (goalsCalls c.2) := by
    intro c hc p hp
    refine ⟨subId_small ids', fun hnb => ?_⟩
    rcases hb j d hd c hc p hp with hp' | ⟨k, hk, rfl⟩
    · exact (hnb hp').elim
    · obtain ⟨y, hy⟩ : ∃ y, ids.toList[k]? = some y := by
        refine ⟨_, List.getElem?_eq_getElem ?_⟩
        rw [hids', List.length_map]; omega
      have hy' : ids'.toList[k]? = some y := by
        rw [eids, ← hids']; simp [List.getElem?_take, hk]; simpa using hy
      rw [subId_ph ids' hy']
      refine ⟨near_not_builtin (near k y hy), fun s ts => ?_⟩
      simp only [denIds, denOf, subId_ph ids hy]
  have hB : ∀ p, isBuiltin p → ∀ s ts, denIds ids I p s ts ↔ denOf I p s ts := fun p hp s ts => by
    simp only [denIds, denOf, subId_small ids hp]
  -- a canonical clause and the clause it was made from
  have canon : ∀ c ∈ d.clauses, ∀ args body, (Metastrudel.Query.canonClause [] (Clause.mk auxSelf c.1 (substL (subId ids') c.2))).1 =
      .mk auxSelf args body → (Derives (view g a) (denOf I) s (args, body) ts ↔ Derives (view g a) (denIds ids I) s c ts) := by
    intro c hc args body e
    rw [canonClause_rename_eq] at e
    simp only [Clause.rename, Clause.mk.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [derives_rename (renumInj_injective _)]
    simp only [Derives]
    exact exists_congr fun ρ => and_congr_left fun _ => gsatL_subst hB c.2 s (hsub c hc)
  show (s, subId ids (ph j), ts) ∈ I ↔ _
  rw [subId_ph ids hj', perfect_eq hR hI]
  refine and_congr_right fun _ => ?_
  have hsat : ∀ {c : Clause} {dc : DClause}, lower home c = .ok dc →
      ((∃ ρ : Nat → Term, Lit.SatL (modelEnv P (view g a) I) false s (tot ρ) dc.body ∧ dc.args.mapM (·.get s (tot ρ)) = some ts) ↔
        Derives (view g a) (denOf I) s (c.args, c.body) ts) := by
    intro c dc hl
    obtain ⟨_, h2, h3⟩ := lower_parts hl
    refine exists_congr fun ρ => and_congr (gsatL_lower (E := modelEnv P (view g a) I) rfl rfl c.body dc.body false s h3) ?_
    simp only [ArgVals, h2, Except.ok.injEq, exists_eq_left']
  constructor
  · rintro ⟨dc, hdc, hh, hsol⟩
    obtain ⟨c, hc, hl⟩ := (hP dc).1 hdc
    obtain ⟨y, hy, ab, hab, rfl⟩ := (mem_program H h display defs hn c).1 hc
    have hy1 : y.1 = x.1 := by rw [← hh, (lower_parts hl).1]; rfl
    have hy2 : y.2 = x.2 := hn y hy x hxm hy1
    rw [hy2, ex] at hab
    simp only [canonDef, List.mem_eraseDups, List.mem_map] at hab
    obtain ⟨c0, hc0, e⟩ := hab
    refine ⟨c0, hc0, (canon c0 hc0 ab.1 ab.2 ?_).1 ((hsat hl).1 hsol)⟩
    rw [canonClause_rename_eq] at e ⊢
    simp only [Clause.rename] at e ⊢
    rw [← e]
  · rintro ⟨c0, hc0, hsol⟩
    let r := renumInj (Query.sites (Clause.mk auxSelf c0.1 (substL (subId ids') c0.2)).evs)
    let ab : List QTerm × List Goal := (Query.Term.renameL r c0.1, Query.Goal.renameL r (substL (subId ids') c0.2))
    have hab : ab ∈ x.2 := by
      rw [ex]
      simp only [canonDef, List.mem_eraseDups, List.mem_map]
      refine ⟨c0, hc0, ?_⟩
      rw [canonClause_rename_eq]
      rfl
    have hc : Clause.mk x.1 ab.1 ab.2 ∈ (nameDefs H h display defs).1 :=
      (mem_program H h display defs hn _).2 ⟨x, hxm, ab, hab, rfl⟩
    obtain ⟨dc, hl⟩ := hL _ hc
    refine ⟨dc, (hP dc).2 ⟨_, hc, hl⟩, (lower_parts hl).1, (hsat hl).2 ?_⟩
    refine (canon c0 hc0 ab.1 ab.2 ?_).2 hsol
    rw [canonClause_rename_eq]
    rfl

end Metastrudel.Frontend.Sparql
