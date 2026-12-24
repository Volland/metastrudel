import Metastrudel.Frontend.Cypher.SemOptional
import Metastrudel.Frontend.Sparql.SemQuery

/-!
# The columns of `RETURN *` come in the reference's order

Task 4.2 (add-query-frontends-proofs). The variables of the environment after the clauses of a part
are the names of their patterns in order of first occurrence (`body_keys`), as in `Ref.boundNames`.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Slot Clause)

/-- `Q` holds of the result, whatever the state. -/
def Post {α : Type} (Q : α → Prop) (m : TM α) : Prop := ∀ env s, Q ((m.run env).run s).1

theorem Post.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Post Q (Pure.pure a : TM α) := fun _ _ => h
theorem Post.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {m : TM α} {f : α → TM β} (h : Post P m) (h' : ∀ a, P a → Post Q (f a)) : Post Q (m >>= f) :=
  fun env s => by rw [run_bind]; exact h' _ (h env s) _ _
theorem Post.any {α : Type} (m : TM α) : Post (fun _ => True) m := fun _ _ => trivial
theorem Post.forIn {α β : Type} (f : α → β → TM (ForInStep β)) (I : List α → β → Prop)
    (step : ∀ d x b, I d b → Post (fun r => ∃ b', r = .yield b' ∧ I (d ++ [x]) b') (f x b)) (xs : List α) (b : β) (h : I [] b) : Post (I xs) (forIn xs b f) :=
  fun env s => forIn_keeps f I (fun d x b env s h => step d x b h env s) xs [] b env s h

/-- The variables of an environment that are not property columns. -/
def npk (fe : FEnv) : List String := (fe.map (·.1)).filter fun v => !isPropKey v

theorem mem_npk {fe : FEnv} {v : String} (h : isPropKey v = false) : v ∈ npk fe ↔ fe.has v = true := by
  unfold npk FEnv.has
  rw [List.mem_filter, List.mem_map, List.any_eq_true]
  simp [h]

theorem npk_append (a b : FEnv) : npk (a ++ b) = npk a ++ npk b := by unfold npk; rw [List.map_append, List.filter_append]

theorem optionalCore_keys (fe : FEnv) (acc : List Goal) (sArgs : List QTerm) (left : Nat) (newVs : List String) (qg : List Goal) (feQ : FEnv) :
    Post (fun r => r.2.map (·.1) = fe.map (·.1) ++ newVs.filter feQ.has) (optionalCore fe acc sArgs left newVs qg feQ) := by
  unfold optionalCore
  refine (Post.any _).bind fun bi _ => ?_
  dsimp only
  refine Post.bind (P := fun r : List QTerm × List QTerm × FEnv => r.2.2.map (·.1) = fe.map (·.1) ++ newVs.filter feQ.has) ?_ fun r h => ?_
  · refine Post.forIn _ (fun d (r : List QTerm × List QTerm × FEnv) => r.2.2.map (·.1) = fe.map (·.1) ++ d.filter feQ.has) (fun d v r h => ?_) _ _ (by simp)
    refine (Post.any _).bind fun x _ => ?_
    have hv : ∀ o, List.lookup v feQ = o → feQ.has v = o.isSome := fun o e => by
      cases o with
      | none => exact has_false.mpr e
      | some f => exact has_iff.mpr ⟨f, e⟩
    rw [List.filter_append]
    cases e : List.lookup v feQ with
    | none => exact Post.pure ⟨_, rfl, by rw [h]; simp [hv _ e]⟩
    | some f =>
      dsimp only
      split <;> exact Post.pure ⟨_, rfl, by simp [h, hv _ e]⟩
  · exact (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => Post.pure h

theorem access_keys (fe : FEnv) (pre acc : List Goal) (v k : String) : Post (fun r => npk r.2 = npk fe) (access fe pre acc v k) := by
  unfold access
  dsimp only
  split
  · exact Post.pure rfl
  · refine (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => ?_
    intro env s
    unfold npk
    rw [optionalCore_keys _ _ _ _ _ _ _ env s, List.filter_append]
    have : ∀ q : String → Bool, ([propKey v k].filter q).filter (fun v => !isPropKey v) = [] := fun q => by
      rw [List.filter_eq_nil_iff]; intro u hu
      have := (List.mem_filter.mp hu).1; rw [List.mem_singleton] at this; subst this; simp [propKey_isProp]
    rw [this, List.append_nil]

theorem accessAll_keys (fe : FEnv) (pre acc : List Goal) (as : List (String × String)) : Post (fun r => npk r.2 = npk fe) (accessAll fe pre acc as) := by
  unfold accessAll
  refine Post.bind (Post.forIn _ (fun _ (r : List Goal × FEnv) => npk r.2 = npk fe) (fun d x r h => ?_) _ _ rfl) fun r h => Post.pure h
  exact Post.bind (access_keys r.2 pre r.1 x.1 x.2) fun q hq => Post.pure ⟨_, rfl, hq.trans h⟩

theorem applyCond_keys (fe : FEnv) (pre acc : List Goal) (e : Expr) : Post (fun r => npk r.2 = npk fe) (applyCond fe pre acc e) := by
  unfold applyCond
  exact Post.bind (accessAll_keys fe pre acc _) fun r h => (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => Post.pure h

/-- The names of `vs` after those of `ks`, each once. -/
def addKeys (ks vs : List String) : List String := vs.foldl (fun ks v => if ks.contains v then ks else ks ++ [v]) ks

theorem addKeys_append (ks a b : List String) : addKeys ks (a ++ b) = addKeys (addKeys ks a) b := List.foldl_append ..

theorem mem_addKeys (v : String) : ∀ (vs ks : List String), v ∈ addKeys ks vs ↔ v ∈ ks ∨ v ∈ vs
  | [], ks => by simp [addKeys]
  | u :: vs, ks => by
    rw [show addKeys ks (u :: vs) = addKeys (if ks.contains u then ks else ks ++ [u]) vs from rfl, mem_addKeys v vs]
    split
    · rename_i h
      have h : u ∈ ks := by simpa using h
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h' | h')
        · exact Or.inl h'
        · rcases List.mem_cons.mp h' with rfl | h'
          · exact Or.inl h
          · exact Or.inr h'
    · simp [or_assoc]

theorem addCertain_keys : ∀ (vs : List String) (fe : FEnv), (∀ v ∈ vs, isPropKey v = false) → npk (addCertain fe vs) = addKeys (npk fe) vs
  | [], fe, _ => rfl
  | v :: vs, fe, h => by
    have hv := h v (by simp)
    rw [show addCertain fe (v :: vs) = addCertain (if fe.has v then fe else fe ++ [(v, tt)]) vs from rfl, addCertain_keys vs _ fun u hu => h u (List.mem_cons_of_mem _ hu),
      show addKeys (npk fe) (v :: vs) = addKeys (if (npk fe).contains v then npk fe else npk fe ++ [v]) vs from rfl]
    have : (npk fe).contains v = fe.has v := by rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_npk hv]
    rw [this]
    cases fe.has v with
    | true => rfl
    | false =>
      congr 1
      show npk (fe ++ [(v, tt)]) = npk fe ++ [v]
      rw [npk_append]; simp [npk, hv]

theorem matchPlain_keys (fe : FEnv) (pre acc : List Goal) (m : MatchClause) : Post (fun r => npk r.2 = addKeys (npk fe) (patNames m.pats)) (trMatchPlain fe pre acc m) := by
  unfold trMatchPlain
  have e : npk (addCertain fe (m.pats.flatMap pathNames')) = addKeys (npk fe) (patNames m.pats) := addCertain_keys _ _ fun v hv => pats_np hv
  refine (Post.any _).bind fun r _ => ?_
  dsimp only
  cases m.cond with
  | none => exact Post.pure e
  | some x => exact fun env s => (applyCond_keys _ _ _ x env s).trans e

theorem eraseDups_filter (p : String → Bool) : ∀ (n : Nat) (l : List String), l.length ≤ n → (l.filter p).eraseDups = l.eraseDups.filter p
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, v :: l, h => by
    have hl : (l.filter fun u => !u == v).length ≤ n := Nat.le_trans (List.length_filter_le _ _) (by simpa using h)
    rw [List.eraseDups_cons, List.filter_cons, List.filter_cons]
    cases hp : p v with
    | true =>
      simp only [ite_true]
      rw [List.eraseDups_cons, ← eraseDups_filter p n _ hl, List.filter_filter, List.filter_filter]
      congr 2; apply List.filter_congr; intro u _; exact Bool.and_comm _ _
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [← eraseDups_filter p n _ hl, List.filter_filter]
      congr 1; apply List.filter_congr; intro u _
      by_cases e : u = v
      · subst e; simp [hp]
      · simp [e]

theorem addKeys_eq : ∀ (vs ks : List String), addKeys ks vs = ks ++ vs.eraseDups.filter fun v => !ks.contains v
  | [], ks => by simp [addKeys]
  | v :: vs, ks => by
    rw [show addKeys ks (v :: vs) = addKeys (if ks.contains v then ks else ks ++ [v]) vs from rfl, addKeys_eq vs, List.eraseDups_cons, List.filter_cons,
      eraseDups_filter _ _ _ (Nat.le_refl _), List.filter_filter]
    cases h : ks.contains v with
    | true =>
      simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      congr 1; apply List.filter_congr; intro u _
      by_cases e : u = v
      · subst e; have : u ∈ ks := by simpa using h
        simp [this]
      · simp [e]
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      rw [List.append_assoc, List.singleton_append]
      congr 2; apply List.filter_congr; intro u _
      by_cases e : u = v <;> simp [e]

theorem addKeys_nil (vs : List String) : addKeys [] vs = vs.eraseDups := by rw [addKeys_eq]; simp

theorem clause_keys (fe : FEnv) (acc : List Goal) (m : MatchClause) : Post (fun r => npk r.2 = addKeys (npk fe) (patNames m.pats)) (trClause fe acc m) := by
  unfold trClause
  split
  · exact matchPlain_keys fe [] acc m
  · dsimp only
    refine (Post.any _).bind fun _ _ => (Post.any _).bind fun _ _ => Post.bind (matchPlain_keys _ _ _ m) fun q hq env s => ?_
    unfold npk
    rw [optionalCore_keys _ _ _ _ _ _ _ env s, List.filter_append]
    show npk fe ++ _ = _
    rw [addKeys_eq]
    congr 1
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro v hv
    have hv : v ∈ patNames m.pats := List.mem_eraseDups.mp hv
    have np := pats_np hv
    have h1 : q.2.has v = true := (mem_npk np).mp (by rw [hq]; exact (mem_addKeys _ _ _).mpr (Or.inr hv))
    have h2 : (npk fe).contains v = fe.has v := by rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_npk np]
    show (!isPropKey v && q.2.has v && !fe.has v) = !(npk fe).contains v
    rw [np, h1, h2]; rfl

theorem body_keys (s : Single) : Post (fun r => npk r.2 = Ref.boundNames s) (trBody s) := by
  unfold trBody
  refine Post.bind (P := fun r : List Goal × FEnv => npk r.2 = Ref.boundNames s) ?_ fun r h env st => (accessAll_keys _ _ _ _ env st).trans h
  have := Post.forIn (fun (m : MatchClause) (r : List Goal × FEnv) => (do let q ← trClause r.2 r.1 m; pure (ForInStep.yield (q.1, q.2)) : TM _))
    (fun d (r : List Goal × FEnv) => npk r.2 = addKeys [] (d.flatMap fun m => patNames m.pats)) (fun d m r h => ?_) s.clauses ([], []) rfl
  · unfold Ref.boundNames
    rw [← addKeys_nil]; exact this
  · refine Post.bind (clause_keys r.2 r.1 m) fun q hq => Post.pure ⟨_, rfl, ?_⟩
    dsimp only
    rw [hq, h, List.flatMap_append, addKeys_append]; simp

end Metastrudel.Frontend.Cypher
