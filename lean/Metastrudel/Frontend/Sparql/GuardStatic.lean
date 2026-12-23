import Metastrudel.Frontend.Sparql.Translate

/-!
# What the static checks say about a group

`add-query-frontends-proofs` 1.4. A group binds for certain what its elements bind for certain
(`certG`), and at most what they mention outside filters and `MINUS` (`scopeG`). `AbsOk` of its
pattern gives a condition per element and per `EXISTS` group.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Pat

/-! ## Certain and in-scope variables -/

theorem names_occ : ∀ p : Pat, names p.occ = inScope p
  | .triple vs sp => by simp [names, occ, inScope, Function.comp_def]
  | .empty => rfl
  | .join a b | .union a b => by
    have := names_occ a; have := names_occ b; simp_all [names, occ, inScope]
  | .opt a b _ => by
    have := names_occ a; have := names_occ b; simp_all [names, occ, inScope, Function.comp_def]
  | .graph g _ p => by have := names_occ p; simp_all [names, occ, inScope, Function.comp_def]
  | .minus a _ _ | .filter a _ | .exists a _ _ => by have := names_occ a; simp_all [names, occ, inScope]

theorem mem_maybeAfter {mu : List String} {p : Pat} {v : String} :
    v ∈ maybeAfter mu p ↔ (v ∈ mu ∨ v ∈ inScope p) ∧ v ∉ p.certain := by
  unfold maybeAfter; rw [names_occ]; simp only [List.mem_filter, List.mem_append, decide_eq_true_eq]

theorem patExists_cs : ∀ (e : Expr) (a : Pat), (patExists a e).certain = a.certain ∧ inScope (patExists a e) = inScope a
  | .or x y, a | .and x y, a => by
    unfold patExists
    exact ⟨(patExists_cs y _).1.trans (patExists_cs x a).1, (patExists_cs y _).2.trans (patExists_cs x a).2⟩
  | .not x, a => by unfold patExists; exact patExists_cs x a
  | .exists _ _ _, _ | .cmp _ _ _ _, _ | .bound _ _, _ => by unfold patExists; exact ⟨rfl, rfl⟩

theorem patFilters_cs : ∀ (es : List Elt) (a : Pat), (patFilters a es).certain = a.certain ∧ inScope (patFilters a es) = inScope a
  | [], _ => ⟨rfl, rfl⟩
  | .filter e :: es, a => by
    unfold patFilters
    have h := patFilters_cs es (.filter (patExists a e) (exprVars e))
    exact ⟨h.1.trans (patExists_cs e a).1, h.2.trans (patExists_cs e a).2⟩
  | .triple _ _ _ :: es, a | .union _ :: es, a | .optional _ _ :: es, a | .minus _ _ :: es, a | .graph _ _ _ :: es, a => by
    unfold patFilters; exact patFilters_cs es a

def certE (e : Elt) : List String := (patElt .empty e).certain
def scopeE (e : Elt) : List String := inScope (patElt .empty e)

theorem patElt_cs (e : Elt) (a : Pat) : (patElt a e).certain = a.certain ++ certE e ∧ inScope (patElt a e) = inScope a ++ scopeE e := by
  cases e <;> simp [patElt, certE, scopeE, certain, inScope]

theorem patSeq_cs : ∀ (es : List Elt) (a : Pat),
    (patSeq a es).certain = a.certain ++ es.flatMap certE ∧ inScope (patSeq a es) = inScope a ++ es.flatMap scopeE
  | [], a => by simp [patSeq]
  | e :: es, a => by
    have h := patSeq_cs es (patElt a e)
    have h' := patElt_cs e a
    unfold patSeq
    rw [h.1, h.2, h'.1, h'.2]; simp

theorem patG_cert (g : List Elt) : (patG g).certain = g.flatMap certE := by
  unfold patG; rw [(patFilters_cs _ _).1, (patSeq_cs _ _).1]; rfl
theorem patG_scope' (g : List Elt) : inScope (patG g) = g.flatMap scopeE := by
  unfold patG; rw [(patFilters_cs _ _).2, (patSeq_cs _ _).2]; rfl
theorem ownVars_one (e : Elt) : inScope (patSeq .empty [e]) = scopeE e := by rw [(patSeq_cs _ _).2]; simp [inScope]

theorem mem_patU_cert (v : String) : ∀ gs : List (List Elt), v ∈ (patU gs).certain → gs ≠ [] ∧ ∀ g ∈ gs, v ∈ (patG g).certain
  | [], h => by simp [patU, certain] at h
  | [g], h => ⟨by simp, by simpa [patU, patG] using h⟩
  | g :: g' :: gs, h => by
    simp only [patU, certain, List.mem_filter, decide_eq_true_eq] at h
    refine ⟨by simp, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact (mem_patU_cert v (g' :: gs) h.2).2 x hx

theorem mem_patU_scope (v : String) : ∀ gs : List (List Elt), v ∈ inScope (patU gs) ↔ ∃ g ∈ gs, v ∈ inScope (patG g)
  | [] => by simp [patU, inScope]
  | [g] => by simp [patU, patG]
  | g :: g' :: gs => by
    have := mem_patU_scope v (g' :: gs)
    simp only [patU, inScope, List.mem_append, this]
    simp [patG]

theorem cert_scope : ∀ (p : Pat) (v : String), v ∈ p.certain → v ∈ inScope p
  | .triple _ _, _, h => h
  | .empty, _, h => h
  | .join a b, v, h => by
    simp only [certain, inScope, List.mem_append] at h ⊢; exact h.imp (cert_scope a v) (cert_scope b v)
  | .opt a _ _, v, h => List.mem_append_left _ (cert_scope a v h)
  | .union a _, v, h => List.mem_append_left _ (cert_scope a v (List.mem_filter.mp h).1)
  | .graph _ _ p, v, h => by
    simp only [certain, inScope, List.mem_append] at h ⊢; exact h.imp id (cert_scope p v)
  | .minus a _ _, v, h | .filter a _, v, h | .exists a _ _, v, h => cert_scope a v h

/-! ## `AbsOk` per element -/

theorem maybeAfter_mono {mu mu' : List String} (h : ∀ v ∈ mu', v ∈ mu) (p : Pat) : ∀ v ∈ maybeAfter mu' p, v ∈ maybeAfter mu p :=
  fun v hv => by rw [mem_maybeAfter] at hv ⊢; exact ⟨hv.1.imp (h v) id, hv.2⟩

theorem AbsOk.anti : ∀ (p : Pat) {mu mu' : List String}, (∀ v ∈ mu', v ∈ mu) → AbsOk mu p → AbsOk mu' p
  | .triple _ _, _, _, _, _ | .empty, _, _, _, _ => trivial
  | .join a b, _, _, h, o | .union a b, _, _, h, o => ⟨AbsOk.anti a h o.1, AbsOk.anti b h o.2⟩
  | .opt a b _, _, _, h, o => ⟨AbsOk.anti a h o.1, AbsOk.anti b (maybeAfter_mono h a) o.2⟩
  | .graph _ _ p, _, _, h, o => AbsOk.anti p h o
  | .filter p _, _, _, h, o => AbsOk.anti p h o
  | .minus a b _, _, _, h, o | .exists a b _, _, _, h, o =>
    ⟨AbsOk.anti a h o.1, fun v hv hm => o.2.1 v hv (maybeAfter_mono h a v hm), AbsOk.anti b (maybeAfter_mono h a) o.2.2⟩

/-- No `EXISTS` group of a filter mentions a variable of `M`, and each is fine. -/
def ExOk (M : List String) : Expr → Prop
  | .or a b | .and a b => ExOk M a ∧ ExOk M b
  | .not e => ExOk M e
  | .exists _ g _ => (∀ v ∈ (patG g).allVars, v ∉ M) ∧ AbsOk M (patG g)
  | .cmp _ _ _ _ | .bound _ _ => True

theorem maybeAfter_eq {mu : List String} {p q : Pat} (h1 : p.certain = q.certain) (h2 : inScope p = inScope q) :
    maybeAfter mu p = maybeAfter mu q := by unfold maybeAfter; rw [names_occ, names_occ, h1, h2]

theorem patExists_ok (mu : List String) : ∀ (e : Expr) (a : Pat), AbsOk mu (patExists a e) → AbsOk mu a ∧ ExOk (maybeAfter mu a) e
  | .or x y, a, h | .and x y, a, h => by
    unfold patExists at h
    obtain ⟨h1, h2⟩ := patExists_ok mu y _ h
    obtain ⟨h3, h4⟩ := patExists_ok mu x a h1
    rw [maybeAfter_eq (patExists_cs x a).1 (patExists_cs x a).2] at h2
    exact ⟨h3, h4, h2⟩
  | .not x, a, h => by unfold patExists at h; exact patExists_ok mu x a h
  | .exists _ g _, a, h => by unfold patExists at h; exact ⟨h.1, h.2⟩
  | .cmp _ _ _ _, a, h | .bound _ _, a, h => by unfold patExists at h; exact ⟨h, trivial⟩

theorem patFilters_ok (mu : List String) : ∀ (es : List Elt) (a : Pat), AbsOk mu (patFilters a es) →
    AbsOk mu a ∧ ∀ e, Elt.filter e ∈ es → ExOk (maybeAfter mu a) e
  | [], a, h => ⟨h, by simp⟩
  | .filter e :: es, a, h => by
    unfold patFilters at h
    obtain ⟨h1, h2⟩ := patFilters_ok mu es _ h
    obtain ⟨h3, h4⟩ := patExists_ok mu e a h1
    refine ⟨h3, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e' | hx
    · cases e'; exact h4
    · have := h2 x hx
      rwa [maybeAfter_eq (p := .filter (patExists a e) (exprVars e)) (q := a) (patExists_cs e a).1 (patExists_cs e a).2] at this
  | .triple _ _ _ :: es, a, h | .union _ :: es, a, h | .optional _ _ :: es, a, h | .minus _ _ :: es, a, h
  | .graph _ _ _ :: es, a, h => by
    unfold patFilters at h
    obtain ⟨h1, h2⟩ := patFilters_ok mu es _ h
    exact ⟨h1, fun x hx => h2 x (by simpa using hx)⟩

theorem patSeq_ok (mu : List String) : ∀ (l : List Elt) (e : Elt) (r : List Elt) (a : Pat), AbsOk mu (patSeq a (l ++ e :: r)) →
    AbsOk mu (patElt (patSeq a l) e)
  | [], e, r, a, h => by
    simp only [List.nil_append, patSeq] at h ⊢
    have : ∀ (es : List Elt) (b : Pat), AbsOk mu (patSeq b es) → AbsOk mu b := by
      intro es
      induction es with
      | nil => exact fun _ h => h
      | cons x xs ih =>
        intro b h
        unfold patSeq at h
        have := ih _ h
        cases x <;> simp only [patElt, AbsOk] at this <;> first | exact this.1 | exact this
    exact this r _ h
  | x :: l, e, r, a, h => by simp only [List.cons_append, patSeq] at h ⊢; exact patSeq_ok mu l e r _ h

/-- The maybe-unbound variables after the elements `l`. -/
def maybeSeq (mu : List String) (l : List Elt) : List String := maybeAfter mu (patSeq .empty l)

theorem mem_maybeSeq {mu : List String} {l : List Elt} {v : String} :
    v ∈ maybeSeq mu l ↔ (v ∈ mu ∨ v ∈ l.flatMap scopeE) ∧ v ∉ l.flatMap certE := by
  unfold maybeSeq; rw [mem_maybeAfter, (patSeq_cs _ _).1, (patSeq_cs _ _).2]; simp [certain, inScope]

/-- What `AbsOk` says of the group's elements and filters. -/
theorem group_ok {mu : List String} {es : List Elt} (h : AbsOk mu (patG es)) :
    (∀ l e r, es = l ++ e :: r → AbsOk mu (patElt (patSeq .empty l) e)) ∧ ∀ e, Elt.filter e ∈ es → ExOk (maybeSeq mu es) e := by
  obtain ⟨h1, h2⟩ := patFilters_ok mu es _ h
  exact ⟨fun l e r he => patSeq_ok mu l e r _ (he ▸ h1), h2⟩

theorem patU_ok (mu : List String) : ∀ gs : List (List Elt), AbsOk mu (patU gs) → ∀ g ∈ gs, AbsOk mu (patG g)
  | [], _, _, h => by simp at h
  | [g], h, x, hx => by simp at hx; subst hx; simpa [patU, patG] using h
  | g :: g' :: gs, h, x, hx => by
    simp only [patU, AbsOk] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact patU_ok mu (g' :: gs) h.2 x hx

/-! ## Dropping optional parts -/

/-- `a'` binds no less for certain than `a`, and mentions no more. -/
def Less (a a' : Pat) : Prop := (∀ v ∈ a.certain, v ∈ a'.certain) ∧ ∀ v ∈ inScope a', v ∈ inScope a

theorem Less.maybe {a a' : Pat} (h : Less a a') (mu : List String) : ∀ v ∈ maybeAfter mu a', v ∈ maybeAfter mu a := fun v hv => by
  rw [mem_maybeAfter] at hv ⊢; exact ⟨hv.1.imp id (h.2 v), fun hc => hv.2 (h.1 v hc)⟩

theorem Less.elt {a a' : Pat} (h : Less a a') (e : Elt) : Less (patElt a e) (patElt a' e) := by
  have h1 := patElt_cs e a; have h2 := patElt_cs e a'
  unfold Less
  rw [h1.1, h1.2, h2.1, h2.2]
  exact ⟨fun v hv => by simp only [List.mem_append] at hv ⊢; exact hv.imp (h.1 v) id,
    fun v hv => by simp only [List.mem_append] at hv ⊢; exact hv.imp (h.2 v) id⟩

theorem absOk_elt {mu : List String} {a a' : Pat} (h : Less a a') (e : Elt) (ha : AbsOk mu a → AbsOk mu a') :
    AbsOk mu (patElt a e) → AbsOk mu (patElt a' e) := by
  have m := h.maybe mu
  cases e <;> simp only [patElt, AbsOk]
  case triple => exact fun o => ⟨ha o.1, trivial⟩
  case union => exact fun o => ⟨ha o.1, o.2⟩
  case optional => exact fun o => ⟨ha o.1, AbsOk.anti _ m o.2⟩
  case minus => exact fun o => ⟨ha o.1, fun v hv hm => o.2.1 v hv (m v hm), AbsOk.anti _ m o.2.2⟩
  case graph => exact fun o => ⟨ha o.1, o.2⟩
  case filter => exact ha

theorem absOk_exists {mu : List String} : ∀ (e : Expr) {a a' : Pat}, Less a a' → (AbsOk mu a → AbsOk mu a') →
    AbsOk mu (patExists a e) → AbsOk mu (patExists a' e)
  | .or x y, a, a', h, ha | .and x y, a, a', h, ha => by
    unfold patExists
    refine absOk_exists y ?_ (absOk_exists x h ha)
    unfold Less; rw [(patExists_cs x a).1, (patExists_cs x a).2, (patExists_cs x a').1, (patExists_cs x a').2]; exact h
  | .not x, a, a', h, ha => by unfold patExists; exact absOk_exists x h ha
  | .exists _ g _, a, a', h, ha => by
    unfold patExists
    exact fun o => ⟨ha o.1, fun v hv hm => o.2.1 v hv (h.maybe mu v hm), AbsOk.anti _ (h.maybe mu) o.2.2⟩
  | .cmp _ _ _ _, a, a', _, ha | .bound _ _, a, a', _, ha => by unfold patExists; exact ha

/-- `g'` is `g` without some of its optional parts. -/
inductive Drops : List Elt → List Elt → Prop
  | nil : Drops [] []
  | keep (e : Elt) {g g' : List Elt} : Drops g g' → Drops (e :: g) (e :: g')
  | drop (p : List Elt) (sp : Span) {g g' : List Elt} : Drops g g' → Drops (.optional p sp :: g) g'

theorem Drops.sub {g g' : List Elt} (h : Drops g g') : ∀ e ∈ g', e ∈ g := by
  induction h with
  | nil => exact fun _ h => h
  | keep e _ ih => intro x hx; exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp id (ih x))
  | drop _ _ _ ih => exact fun x hx => List.mem_cons_of_mem _ (ih x hx)

theorem dropFrom_drops (used : List String) : ∀ (g before : List Elt), Drops g (dropFrom used before g)
  | [], _ => .nil
  | e :: es, before => by
    cases e with
    | optional p sp =>
      simp only [dropFrom]
      split
      · exact .keep _ (dropFrom_drops used es _)
      · exact .drop _ _ (dropFrom_drops used es _)
    | _ => simp only [dropFrom, ite_true]; exact .keep _ (dropFrom_drops used es _)

theorem dropOptionals_drops (g : List Elt) : Drops g (dropOptionals g) := by unfold dropOptionals; exact dropFrom_drops _ _ _

theorem absOk_filters {mu : List String} {es es' : List Elt} (d : Drops es es') : ∀ {a a' : Pat},
    Less a a' → (AbsOk mu a → AbsOk mu a') → AbsOk mu (patFilters a es) → AbsOk mu (patFilters a' es') := by
  induction d with
  | nil => exact fun _ ha => ha
  | drop _ _ _ ih => intro a a' h ha; simp only [patFilters]; exact ih h ha
  | keep e _ ih =>
    intro a a' h ha
    cases e with
    | filter e =>
      unfold patFilters
      refine ih ?_ (absOk_exists e h ha)
      show Less (.filter _ _) (.filter _ _)
      unfold Less; simp only [certain, inScope]
      rw [(patExists_cs e a).1, (patExists_cs e a).2, (patExists_cs e a').1, (patExists_cs e a').2]; exact h
    | _ => simp only [patFilters]; exact ih h ha

theorem absOk_seq {mu : List String} {es es' : List Elt} (d : Drops es es') : ∀ {a a' : Pat}, Less a a' → (AbsOk mu a → AbsOk mu a') →
    Less (patSeq a es) (patSeq a' es') ∧ (AbsOk mu (patSeq a es) → AbsOk mu (patSeq a' es')) := by
  induction d with
  | nil => exact fun h ha => ⟨h, ha⟩
  | keep e _ ih => intro a a' h ha; simp only [patSeq]; exact ih (h.elt e) (absOk_elt h e ha)
  | drop _ _ _ ih =>
    intro a a' h ha
    simp only [patSeq]
    exact ih ⟨h.1, fun v hv => List.mem_append_left _ (h.2 v hv)⟩ fun o => ha o.1

theorem dropOptionals_ok {mu : List String} {g : List Elt} (h : AbsOk mu (patG g)) : AbsOk mu (patG (dropOptionals g)) := by
  have d := dropOptionals_drops g
  unfold patG at h ⊢
  obtain ⟨h1, h2⟩ := absOk_seq (mu := mu) d (a := .empty) (a' := .empty) ⟨fun _ h => h, fun _ h => h⟩ (fun h => h)
  exact absOk_filters d h1 h2 h

/-! ## The patterns and the filters of an optional part -/

theorem patSeq_pats : ∀ (g : List Elt) (a : Pat), patSeq a (g.filter (!·.isFilter)) = patSeq a g
  | [], _ => rfl
  | e :: g, a => by
    cases e <;> rw [List.filter_cons] <;> simp only [Elt.isFilter, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, patSeq] <;>
      exact patSeq_pats g _

theorem patFilters_pats : ∀ (g : List Elt) (a : Pat), patFilters a (g.filter (!·.isFilter)) = a
  | [], _ => rfl
  | e :: g, a => by
    cases e <;> rw [List.filter_cons] <;> simp only [Elt.isFilter, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, patFilters] <;>
      exact patFilters_pats g _

theorem patSeq_filters : ∀ (g : List Elt) (a : Pat), patSeq a (g.filter (·.isFilter)) = a
  | [], _ => rfl
  | e :: g, a => by
    cases e <;> rw [List.filter_cons] <;> simp only [Elt.isFilter, if_true, Bool.false_eq_true, if_false, patSeq] <;>
      exact patSeq_filters g _

theorem patG_pats (g : List Elt) : patG (g.filter (!·.isFilter)) = patSeq .empty g := by unfold patG; rw [patFilters_pats, patSeq_pats]

theorem scope_filter (e : Elt) (h : e.isFilter = true) : scopeE e = [] ∧ certE e = [] := by
  cases e <;> simp [Elt.isFilter] at h
  exact ⟨rfl, rfl⟩

theorem scope_filters (g : List Elt) (v : String) : v ∉ (g.filter (·.isFilter)).flatMap scopeE := fun h => by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
  rw [(scope_filter e (List.mem_filter.mp he).2).1] at h; simp at h

theorem flatMap_pats (f : Elt → List String) (hf : ∀ e, e.isFilter = true → f e = []) : ∀ g : List Elt,
    (g.filter (!·.isFilter)).flatMap f = g.flatMap f
  | [] => rfl
  | e :: g => by
    rw [List.filter_cons]
    cases h : e.isFilter with
    | true => simp [hf e h, flatMap_pats f hf g]
    | false => simp [flatMap_pats f hf g]

theorem ExOk.anti {M M' : List String} (h : ∀ v ∈ M', v ∈ M) : ∀ e : Expr, ExOk M e → ExOk M' e
  | .or a b, o | .and a b, o => ⟨ExOk.anti h a o.1, ExOk.anti h b o.2⟩
  | .not e, o => ExOk.anti (M := M) h e o
  | .exists _ _ _, o => ⟨fun v hv hm => o.1 v hv (h v hm), AbsOk.anti _ h o.2⟩
  | .cmp _ _ _ _, _ | .bound _ _, _ => trivial

theorem patExists_mk (mu : List String) : ∀ (e : Expr) (a : Pat), AbsOk mu a → ExOk (maybeAfter mu a) e → AbsOk mu (patExists a e)
  | .or x y, a, h, o | .and x y, a, h, o => by
    unfold patExists
    refine patExists_mk mu y _ (patExists_mk mu x a h o.1) ?_
    rw [maybeAfter_eq (patExists_cs x a).1 (patExists_cs x a).2]; exact o.2
  | .not x, a, h, o => by unfold patExists; exact patExists_mk mu x a h o
  | .exists _ g _, a, h, o => by unfold patExists; exact ⟨h, o⟩
  | .cmp _ _ _ _, a, h, _ | .bound _ _, a, h, _ => by unfold patExists; exact h

theorem patFilters_mk (mu : List String) : ∀ (es : List Elt) (a : Pat), AbsOk mu a → (∀ e, Elt.filter e ∈ es → ExOk (maybeAfter mu a) e) →
    AbsOk mu (patFilters a es)
  | [], a, h, _ => h
  | .filter e :: es, a, h, o => by
    unfold patFilters
    refine patFilters_mk mu es _ (patExists_mk mu e a h (o e (by simp))) fun x hx => ?_
    rw [maybeAfter_eq (p := .filter (patExists a e) (exprVars e)) (q := a) (patExists_cs e a).1 (patExists_cs e a).2]
    exact o x (List.mem_cons_of_mem _ hx)
  | .triple _ _ _ :: es, a, h, o | .union _ :: es, a, h, o | .optional _ _ :: es, a, h, o | .minus _ _ :: es, a, h, o
  | .graph _ _ _ :: es, a, h, o => by unfold patFilters; exact patFilters_mk mu es a h fun x hx => o x (List.mem_cons_of_mem _ hx)

/-- The patterns of a group are fine alone, and its filters are after them. -/
theorem split_ok {M : List String} {g : List Elt} (h : AbsOk M (patG g)) :
    AbsOk M (patG (g.filter (!·.isFilter))) ∧ AbsOk (maybeSeq M g) (patG (g.filter (·.isFilter))) := by
  refine ⟨?_, ?_⟩
  · rw [patG_pats]; exact (patFilters_ok M g _ h).1
  · unfold patG; rw [patSeq_filters]
    refine patFilters_mk _ _ _ trivial fun e he => ExOk.anti (fun v hv => ?_) e ((group_ok h).2 e (List.mem_filter.mp he).1)
    rw [mem_maybeAfter] at hv; simpa [inScope] using hv.1

/-! ## The variables a group mentions -/

def lvE (e : Expr) : List String := (leavesE e).flatMap leafVars
def lvElt (e : Elt) : List String := (leavesElt e).flatMap leafVars
def lvG (g : List Elt) : List String := (leavesG g).flatMap leafVars
def lvGs (gs : List (List Elt)) : List String := (leavesGs gs).flatMap leafVars

theorem mem_groupVars {g : List Elt} {v : String} : v ∈ groupVars g ↔ v ∈ lvG g := by unfold groupVars lvG; exact List.mem_eraseDups

theorem mem_lvG {v : String} : ∀ {g : List Elt}, v ∈ lvG g ↔ ∃ e ∈ g, v ∈ lvElt e
  | [] => by simp [lvG, leavesG]
  | e :: es => by
    have := mem_lvG (v := v) (g := es)
    simp only [lvG, lvElt, leavesG, List.flatMap_append, List.mem_append] at this ⊢
    rw [this]; simp

theorem mem_lvGs {v : String} : ∀ {gs : List (List Elt)}, v ∈ lvGs gs ↔ ∃ g ∈ gs, v ∈ lvG g
  | [] => by simp [lvGs, leavesGs]
  | g :: gs => by
    have := mem_lvGs (v := v) (gs := gs)
    simp only [lvG, lvGs, leavesGs, List.flatMap_append, List.mem_append] at this ⊢
    rw [this]; simp

theorem allVars_exists (v : String) : ∀ (e : Expr) (a : Pat), v ∈ a.allVars → v ∈ (patExists a e).allVars
  | .or x y, a, h | .and x y, a, h => by unfold patExists; exact allVars_exists v y _ (allVars_exists v x a h)
  | .not x, a, h => by unfold patExists; exact allVars_exists v x a h
  | .exists _ _ _, a, h => by unfold patExists; exact List.mem_append_left _ h
  | .cmp _ _ _ _, a, h | .bound _ _, a, h => by unfold patExists; exact h

theorem allVars_elt (v : String) (e : Elt) (a : Pat) (h : v ∈ a.allVars) : v ∈ (patElt a e).allVars := by
  cases e <;> simp only [patElt, allVars, List.mem_append] <;> first | exact Or.inl h | exact h

theorem allVars_seq (v : String) : ∀ (es : List Elt) (a : Pat), v ∈ a.allVars → v ∈ (patSeq a es).allVars
  | [], _, h => h
  | e :: es, a, h => by unfold patSeq; exact allVars_seq v es _ (allVars_elt v e a h)

theorem allVars_filters (v : String) : ∀ (es : List Elt) (a : Pat), v ∈ a.allVars → v ∈ (patFilters a es).allVars
  | [], _, h => h
  | .filter e :: es, a, h => by
    unfold patFilters; exact allVars_filters v es _ (List.mem_append_left _ (allVars_exists v e a h))
  | .triple _ _ _ :: es, a, h | .union _ :: es, a, h | .optional _ _ :: es, a, h | .minus _ _ :: es, a, h
  | .graph _ _ _ :: es, a, h => by unfold patFilters; exact allVars_filters v es a h

theorem allVars_ofSeq (v : String) : ∀ (es : List Elt) (a : Pat) (e : Elt), e ∈ es → (∀ b, v ∈ (patElt b e).allVars) →
    v ∈ (patSeq a es).allVars
  | x :: es, a, e, he, h => by
    unfold patSeq
    rcases List.mem_cons.mp he with rfl | he
    · exact allVars_seq v es _ (h a)
    · exact allVars_ofSeq v es _ e he h

theorem allVars_ofFilter (v : String) : ∀ (es : List Elt) (a : Pat) (e : Expr), Elt.filter e ∈ es →
    (v ∈ exprVars e ∨ ∀ b, v ∈ (patExists b e).allVars) → v ∈ (patFilters a es).allVars
  | .filter x :: es, a, e, he, h => by
    unfold patFilters
    rcases List.mem_cons.mp he with he | he
    · cases he
      exact allVars_filters v es _ (List.mem_append.mpr (h.symm.imp (fun h => h a) id))
    · exact allVars_ofFilter v es _ e he h
  | .triple _ _ _ :: es, a, e, he, h | .union _ :: es, a, e, he, h | .optional _ _ :: es, a, e, he, h | .minus _ _ :: es, a, e, he, h
  | .graph _ _ _ :: es, a, e, he, h => by unfold patFilters; exact allVars_ofFilter v es a e (by simpa using he) h

theorem allVars_patU (v : String) : ∀ gs : List (List Elt), (∃ g ∈ gs, v ∈ (patG g).allVars) → v ∈ (patU gs).allVars
  | [], h => by simp at h
  | [g], h => by simpa [patU, patG] using h
  | g :: g' :: gs, ⟨x, hx, h⟩ => by
    simp only [patU, allVars, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl h
    · exact Or.inr (allVars_patU v (g' :: gs) ⟨x, hx, h⟩)

theorem nodeLeaf (n : Node) : leafVars (.node n) = nodeVars n ∧ leafVars (.cls n) = nodeVars n := by cases n <;> exact ⟨rfl, rfl⟩

mutual
theorem allVars_E (v : String) : ∀ e : Expr, v ∈ lvE e → v ∈ exprVars e ∨ ∀ b, v ∈ (patExists b e).allVars
  | .or x y, h | .and x y, h => by
    simp only [lvE, leavesE, List.flatMap_append, List.mem_append] at h
    simp only [exprVars, List.mem_append]
    rcases h with h | h
    · rcases allVars_E v x h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr fun b => by unfold patExists; exact allVars_exists v y _ (h b)
    · rcases allVars_E v y h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr fun b => by unfold patExists; exact h _
  | .not x, h => by
    simp only [lvE, leavesE] at h
    rcases allVars_E v x h with h | h
    · exact Or.inl h
    · exact Or.inr fun b => by unfold patExists; exact h _
  | .cmp _ a b _, h => by
    simp only [lvE, leavesE, List.flatMap_cons, List.flatMap_nil, List.append_nil, (nodeLeaf _).1] at h
    exact Or.inl h
  | .bound u _, h => by simp only [lvE, leavesE, List.flatMap_cons, List.flatMap_nil, List.append_nil, leafVars] at h; exact Or.inl h
  | .exists _ g _, h => by
    simp only [lvE, leavesE] at h
    have := allVars_G v g h
    exact Or.inr fun b => by unfold patExists; exact List.mem_append_right _ this
theorem allVars_Elt (v : String) : ∀ e : Elt, v ∈ lvElt e →
    (∀ b, v ∈ (patElt b e).allVars) ∨ ∃ x, e = .filter x ∧ (v ∈ exprVars x ∨ ∀ b, v ∈ (patExists b x).allVars)
  | .triple s p o, h => by
    refine Or.inl fun b => ?_
    simp only [patElt, allVars, List.mem_append]
    simp only [lvElt, leavesElt, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, (nodeLeaf _).1] at h
    refine Or.inr ?_
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr ?_)
      cases p with
      | var u _ => simpa [verbLeaves, leafVars, verbVars] using h
      | a _ => simp [verbLeaves] at h
      | path q =>
        exfalso
        have : ∀ (q : Path), v ∉ (pathLeaves q).flatMap leafVars := by
          intro q; induction q <;> simp_all [pathLeaves, leafVars]
        exact this q (by simpa [verbLeaves] using h)
    · refine Or.inr ?_
      cases p <;> simpa [(nodeLeaf _).1, (nodeLeaf _).2] using h
  | .union gs, h => by
    simp only [lvElt, leavesElt] at h
    have := allVars_Gs v gs h
    exact Or.inl fun b => List.mem_append_right _ (allVars_patU v gs this)
  | .optional g _, h | .minus g _, h => by
    simp only [lvElt, leavesElt] at h
    have := allVars_G v g h
    exact Or.inl fun b => List.mem_append_right _ this
  | .graph n g _, h => by
    simp only [lvElt, leavesElt, List.flatMap_cons, List.mem_append, (nodeLeaf _).1] at h
    refine Or.inl fun b => List.mem_append_right _ (List.mem_append.mpr (h.imp id fun h => allVars_G v g h))
  | .filter x, h => by simp only [lvElt, leavesElt] at h; exact Or.inr ⟨x, rfl, allVars_E v x h⟩
theorem allVars_L (v : String) : ∀ g : List Elt, v ∈ lvG g → ∃ e ∈ g,
    (∀ b, v ∈ (patElt b e).allVars) ∨ ∃ x, e = .filter x ∧ (v ∈ exprVars x ∨ ∀ b, v ∈ (patExists b x).allVars)
  | [], h => by simp [lvG, leavesG] at h
  | e :: es, h => by
    simp only [lvG, leavesG, List.flatMap_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨e, by simp, allVars_Elt v e h⟩
    · obtain ⟨x, hx, h⟩ := allVars_L v es h; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
theorem allVars_G (v : String) : ∀ g : List Elt, v ∈ lvG g → v ∈ (patG g).allVars := fun g h => by
  obtain ⟨e, he, h | ⟨x, rfl, h⟩⟩ := allVars_L v g h
  · exact allVars_filters v g _ (allVars_ofSeq v g _ e he h)
  · exact allVars_ofFilter v g _ x he h
theorem allVars_Gs (v : String) : ∀ gs : List (List Elt), v ∈ lvGs gs → ∃ g ∈ gs, v ∈ (patG g).allVars
  | [], h => by simp [lvGs, leavesGs] at h
  | g :: gs, h => by
    simp only [lvGs, leavesGs, List.flatMap_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨g, by simp, allVars_G v g h⟩
    · obtain ⟨x, hx, h⟩ := allVars_Gs v gs h; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
end

theorem groupVars_all {g : List Elt} {v : String} (h : v ∈ groupVars g) : v ∈ (patG g).allVars := allVars_G v g (mem_groupVars.mp h)

theorem dropOptionals_vars {g : List Elt} {v : String} (h : v ∈ groupVars (dropOptionals g)) : v ∈ groupVars g := by
  rw [mem_groupVars, mem_lvG] at h ⊢
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, (dropOptionals_drops g).sub e he, h⟩

mutual
theorem scopeE_vars (v : String) : ∀ e : Elt, v ∈ scopeE e → v ∈ lvElt e
  | .triple s p o, h => by
    simp only [scopeE, patElt, inScope, List.nil_append, List.mem_append] at h
    simp only [lvElt, leavesElt, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, (nodeLeaf _).1]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr ?_)
      cases p <;> simp_all [verbLeaves, leafVars, verbVars]
    · refine Or.inr ?_
      cases p <;> simpa [(nodeLeaf _).1, (nodeLeaf _).2] using h
  | .union gs, h => by
    simp only [scopeE, patElt, inScope, List.nil_append] at h
    exact scopeGs_vars v gs ((mem_patU_scope v gs).mp h)
  | .optional g _, h => by
    simp only [scopeE, patElt, inScope, List.nil_append] at h
    exact scopeG_vars v g (by rw [← patG_scope']; exact h)
  | .minus g _, h => by simp [scopeE, patElt, inScope] at h
  | .graph n g _, h => by
    simp only [scopeE, patElt, inScope, List.nil_append, List.mem_append] at h
    simp only [lvElt, leavesElt, List.flatMap_cons, List.mem_append, (nodeLeaf _).1]
    exact h.imp id fun h => scopeG_vars v g (by rw [← patG_scope']; exact h)
  | .filter _, h => by simp [scopeE, patElt, inScope] at h
theorem scopeG_vars (v : String) : ∀ g : List Elt, v ∈ g.flatMap scopeE → v ∈ lvG g
  | [], h => by simp at h
  | e :: es, h => by
    simp only [List.flatMap_cons, List.mem_append] at h
    simp only [lvG, leavesG, List.flatMap_append, List.mem_append]
    exact h.imp (scopeE_vars v e) (scopeG_vars v es)
theorem scopeGs_vars (v : String) : ∀ gs : List (List Elt), (∃ g ∈ gs, v ∈ inScope (patG g)) → v ∈ lvGs gs
  | [], h => by simp at h
  | g :: gs, ⟨x, hx, h⟩ => by
    simp only [lvGs, leavesGs, List.flatMap_append, List.mem_append]
    rcases List.mem_cons.mp hx with e | hx
    · exact Or.inl (scopeG_vars v g (by rw [← patG_scope', ← e]; exact h))
    · exact Or.inr (scopeGs_vars v gs ⟨x, hx, h⟩)
end

theorem scope_groupVars {g : List Elt} {v : String} (h : v ∈ inScope (patG g)) : v ∈ groupVars g :=
  mem_groupVars.mpr (scopeG_vars v g (by rw [← patG_scope']; exact h))

end Metastrudel.Frontend.Sparql
