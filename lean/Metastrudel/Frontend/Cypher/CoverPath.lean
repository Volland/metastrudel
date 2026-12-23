import Metastrudel.Frontend.Cypher.Translate
import Metastrudel.Frontend.Sparql.CoverAll

/-!
# Coverage of Cypher patterns

`add-query-frontends-proofs` 2.1. The goals of a node, a relationship and a path need nothing
from outside and bind the value variable of every name the pattern has, anonymous ones included.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Datalog
open Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal)

/-! ## The state only grows -/

theorem pres_nameId (s : String) : Preserves (nameId s) := by
  unfold nameId
  refine Preserves.bind Preserves.read fun env => ?_
  split <;> exact Preserves.pure _

theorem pres_trNode (n : NodePat) : Preserves (trNode n) := by
  unfold trNode
  refine Preserves.bind (pres_varOf _) fun x => ?_
  refine Preserves.bind (Preserves.forIn _ (fun _ _ => Preserves.bind (pres_nameId _) fun _ => Preserves.pure _) _ _) fun _ => ?_
  exact Preserves.bind (Preserves.forIn _ (fun _ _ => Preserves.bind (pres_nameId _) fun _ => Preserves.pure _) _ _) fun _ => Preserves.pure _

/-! ## Goals that stand alone -/

/-- Goals fine anywhere. -/
def Free (gs : List Goal) : Prop := Cover [] gs

theorem Free.cover {gs : List Goal} (h : Free gs) : Cover [] gs := h

theorem Free.append {a b : List Goal} (ha : Free a) (hb : Free b) : Free (a ++ b) := Cover.append ha (Cover.mono hb (by simp))

theorem Free.goal {g : Goal} {gs : List Goal} (h : Free gs) (hg : Free [g]) : Free (gs ++ [g]) := h.append hg

theorem link_free (p : Id) (x : Nat) (o : QTerm) :
    Free [linkGoal p (.var x) o] ∧ x ∈ goalsBinds [linkGoal p (.var x) o] ∧ termVars o ⊆ goalsBinds [linkGoal p (.var x) o] := by
  have e : goalBinds (linkGoal p (.var x) o) = x :: termVars o := by
    have c : slotVars (.const p) = [] := rfl
    have d : slotVars (slotOf (.var x)) = [x] := rfl
    simp [linkGoal, isVal, goalBinds, slotsVars, slotOf_vars, c, d]
  refine ⟨(Cover.pos1 (by simp [linkGoal, isVal, goalRank]) fun B _ =>
    ⟨_, GOk_linkGoal B p (.var x) o rfl, fun v hv => by simp [hv], ?_⟩), ?_, ?_⟩
  · rw [e]; intro v hv; exact List.mem_append_right _ (by simpa [termVars] using hv)
  · simp [goalsBinds, e]
  · intro v hv; simp [goalsBinds, e, hv]

theorem match_each (m : Query.MatchPat) : Each [] [.match_ m] :=
  Each.one (Cover.pos1 (by simp [goalRank]) fun B _ => ⟨_, GOk_match' B m, fun v hv => by simp [hv],
    fun v hv => List.mem_append_right _ (by simpa [goalBinds] using hv)⟩)

theorem match_free (m : Query.MatchPat) : Free [.match_ m] := (match_each m).cover

theorem mem_app {gs hs : List Goal} {x : Nat} (h : x ∈ goalsBinds gs) : x ∈ goalsBinds (gs ++ hs) := by
  rw [goalsBinds_append]; exact List.mem_append_left _ h

theorem mem_app' {gs hs : List Goal} {x : Nat} (h : x ∈ goalsBinds hs) : x ∈ goalsBinds (gs ++ hs) := by
  rw [goalsBinds_append]; exact List.mem_append_right _ h

/-! ## Triples -/

theorem nameId_ok {F : TS → Prop} (s : String) : HoareS F (nameId s) (fun s _ => F s) := by
  unfold nameId
  refine HoareS.bind (Q := fun s _ => F s) (fun env s hs h => ⟨hs, h⟩) fun env => ?_
  split <;> exact HoareS.pure _ fun _ h => h

/-- A loop that looks a name up and adds one free goal per turn. -/
theorem names_ok {α : Type} {F : TS → Prop} (nm : α → String) (g : α → Id → Goal) {V : List Nat}
    (hg : ∀ a i, Cover V [g a i]) (xs : List α) (gs : List Goal) (h : Free gs) (hV : V ⊆ goalsBinds gs) :
    HoareS F (forIn xs gs fun a r => do let i ← nameId (nm a); pure (ForInStep.yield (r ++ [g a i])) : TM (List Goal))
      (fun s r => (Free r ∧ goalsBinds gs ⊆ goalsBinds r) ∧ F s) := by
  refine HoareS.pre (HoareS.forIn (Inv := fun s r => (Free r ∧ goalsBinds gs ⊆ goalsBinds r) ∧ F s) _ xs gs ?_)
    fun s hs => And.intro ⟨h, fun _ h => h⟩ hs
  intro a _ r
  exact HoareS.bind (nameId_ok _) fun i => HoareS.pure _ fun s h => ⟨⟨Cover.append h.1.1 ((hg a i).mono fun v hv =>
    List.mem_append_right _ (h.1.2 (hV hv))), fun v hv => mem_app (h.1.2 hv)⟩, h.2⟩

theorem trNode_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (n : NodePat) :
    HoareS F (trNode n) (fun s gs => (Free gs ∧ Bound s (goalsBinds gs) (nodeName n)) ∧ F s) := by
  unfold trNode
  refine HoareS.bind (HoareS.varOf' hF _) fun x => ?_
  dsimp only
  have h0 : Free [atomGoal (.var x)] := match_free _
  have b0 : x ∈ goalsBinds [atomGoal (.var x)] := by simp [atomGoal, isVal, goalsBinds, goalBinds, slotsVars, slotOf, slotVars]
  refine HoareS.bind (names_ok (fun l : Ident => l.name) (fun _ i => ofGoal (.var x) i)
    (fun _ i => (ofGoal_cover [x] (.var x) i trivial (by simp [termVars])).1) n.labels _ h0 (by simpa using b0)) fun g1 => ?_
  refine HoareS.use fun s1 h1 => ?_
  refine HoareS.bind (names_ok (fun p : PropEntry => p.key.name) (fun p i => linkGoal i (.var x) (.val (cyLitValue p.value)))
    (fun _ i => (link_free i x _).1) n.props g1 h1.1.1 (by simp)) fun g2 => ?_
  exact HoareS.pure _ fun s h => ⟨⟨h.1.1, x, h.2.2.1, h.1.2 (h1.1.2 b0)⟩, h.2.2.2⟩

theorem trRel_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (r : RelPat) (a b : Nat) :
    HoareS F (trRel r a b) (fun s q => (Free q.1 ∧ a ∈ goalsBinds q.1 ∧ b ∈ goalsBinds q.1 ∧ q.2 ∈ goalsBinds q.1 ∧
      List.lookup (relName r) s.vars = some q.2) ∧ F s) := by
  unfold trRel
  refine HoareS.bind (HoareS.varOf' hF _) fun rx => ?_
  refine HoareS.bind (Q := fun s _ => List.lookup (relName r) s.vars = some rx ∧ F s)
    ((HoareS.mapM (F := fun s => List.lookup (relName r) s.vars = some rx ∧ F s) (R := fun _ _ => True) _ r.types
      fun t _ => (nameId_ok _).post fun _ _ h => ⟨trivial, h⟩).post fun _ _ h => h.2) fun tys => ?_
  dsimp only
  have hK : ∀ s t, Grows s t → (List.lookup (relName r) s.vars = some rx ∧ F s) →
      (List.lookup (relName r) t.vars = some rx ∧ F t) := fun s t hg h => ⟨lookup_of_prefix _ hg.vars h.1, hF s t hg h.2⟩
  -- every direction has the same two ends
  have ends_ok : ∀ q ∈ relAlts r.dir a b tys, (a = q.2.1 ∧ b = q.2.2) ∨ (a = q.2.2 ∧ b = q.2.1) := by
    intro q h
    obtain ⟨t, _, h1⟩ := List.mem_flatMap.mp h
    obtain ⟨e, h2, h3⟩ := List.mem_map.mp h1; subst h3
    unfold relEnds at h2
    split at h2 <;> simp at h2
    · subst h2; exact Or.inl ⟨rfl, rfl⟩
    · subst h2; exact Or.inr ⟨rfl, rfl⟩
    · rcases h2 with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  have one : ∀ (t : Option Id) (e : Nat × Nat), (t, e) ∈ relAlts r.dir a b tys → Binds [.var rx, .var a, .var b]
      [.match_ ⟨some (.var rx), none, t.map .const, some (.var e.1), some (.var e.2), true, some .link⟩] := by
    intro t e h
    refine ⟨match_each _, ?_⟩
    have : ∀ v ∈ [rx, e.1, e.2], v ∈ goalsBinds [.match_ ⟨some (.var rx), none, t.map .const, some (.var e.1), some (.var e.2), true, some .link⟩] := by
      intro v hv
      cases t <;> simp [goalsBinds, goalBinds, slotsVars, slotVars] at hv ⊢ <;> exact hv
    intro v hv
    simp [tvars, termVars] at hv
    apply this
    rcases ends_ok _ h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> subst ha <;> subst hb <;> simp <;> rcases hv with h | h | h <;> simp [h]
  have nf : ∀ t ∈ [(.var rx : QTerm), .var a, .var b], NoFn t := by
    intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> trivial
  have fin : ∀ gs, Binds [.var rx, .var a, .var b] gs → HoareS (fun s => List.lookup (relName r) s.vars = some rx ∧ F s)
      (do let r ← forIn r.props gs fun p r => do
              let i ← nameId p.key.name
              pure (ForInStep.yield (r ++ [linkGoal i (.var rx) (.val (cyLitValue p.value))]))
          pure (r, rx) : TM (List Goal × Nat))
      (fun s q => (Free q.1 ∧ a ∈ goalsBinds q.1 ∧ b ∈ goalsBinds q.1 ∧ q.2 ∈ goalsBinds q.1 ∧
        List.lookup (relName r) s.vars = some q.2) ∧ F s) := by
    intro gs h
    refine HoareS.bind (names_ok (fun p : PropEntry => p.key.name) (fun p i => linkGoal i (.var rx) (.val (cyLitValue p.value)))
      (fun _ i => (link_free i rx _).1) r.props gs h.1.cover (by simp)) fun g2 => HoareS.pure _ fun s h' => ?_
    have m : ∀ v ∈ [rx, a, b], v ∈ goalsBinds g2 := fun v hv => h'.1.2 (h.2 (by simpa [tvars, termVars] using hv))
    exact ⟨⟨h'.1.1, m a (by simp), m b (by simp), m rx (by simp), h'.2.1⟩, h'.2.2⟩
  split
  · rename_i t e heq
    exact fin _ (one t e (by rw [heq]; simp))
  · refine HoareS.bind (HoareS.newDef hK _ _ fun c hc => ?_) fun j => fin _ ⟨Each.one (Cover.callDef [] j _ nf), ?_⟩
    · obtain ⟨⟨t, e⟩, hq, rfl⟩ := List.mem_map.mp hc
      exact (one t e hq).clause nf
    · rw [binds_callDef]; exact fun _ h => h

theorem trPath_ok {F : TS → Prop} (hF : ∀ s t, Grows s t → F s → F t) (p : PathPat) :
    HoareS F (trPath p) (fun s q => (Free q.1 ∧ (∀ x ∈ q.2, x ∈ goalsBinds q.1) ∧
      ∀ v ∈ pathNames' p, Bound s (goalsBinds q.1) v) ∧ F s) := by
  unfold trPath
  refine HoareS.bind (HoareS.varOf' hF _) fun hx => ?_
  refine HoareS.bind (trNode_ok (F := fun s => List.lookup (nodeName p.head) s.vars = some hx ∧ F s)
    (fun s t hg h => ⟨lookup_of_prefix _ hg.vars h.1, hF s t hg h.2⟩) p.head) fun gs => ?_
  dsimp only
  let Inv := fun (d : List (RelPat × NodePat)) (s : TS) (q : List Goal × Nat × List Nat) =>
    (Free q.1 ∧ q.2.1 ∈ goalsBinds q.1 ∧ (∀ x ∈ q.2.2, x ∈ goalsBinds q.1) ∧
      ∀ v ∈ nodeName p.head :: d.flatMap (fun (r, n) => [relName r, nodeName n]), Bound s (goalsBinds q.1) v) ∧ F s
  refine HoareS.bind (Q := Inv p.steps) ?_ fun q => HoareS.pure _ fun s h => ⟨⟨h.1.1, h.1.2.2.1, h.1.2.2.2⟩, h.2⟩
  refine HoareS.pre (HoareS.forInDone (Inv := Inv) _ p.steps [] (gs, hx, []) ?_) fun s h => ?_
  · rintro ⟨r, n⟩ _ d ⟨g, prev, rels⟩
    dsimp only
    have hI : ∀ s t, Grows s t → Inv d s (g, prev, rels) → Inv d t (g, prev, rels) := fun s t hg h =>
      ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, fun v hv => (h.1.2.2.2 v hv).grows hg⟩, hF s t hg h.2⟩
    refine HoareS.bind (HoareS.varOf' hI _) fun nx => ?_
    have h1 := fun s t hg (h : List.lookup (nodeName n) s.vars = some nx ∧ Inv d s (g, prev, rels)) =>
      And.intro (lookup_of_prefix _ (Grows.vars hg) h.1) (hI s t hg h.2)
    refine HoareS.bind (trRel_ok h1 r prev nx) fun q => ?_
    obtain ⟨rg, rx⟩ := q
    refine HoareS.bind (trNode_ok (fun s t hg h => And.intro
      (And.intro h.1.1 (And.intro h.1.2.1 (And.intro h.1.2.2.1 (And.intro h.1.2.2.2.1 (lookup_of_prefix _ (Grows.vars hg) h.1.2.2.2.2)))))
      (h1 s t hg h.2)) n) fun ng => ?_
    refine HoareS.pure _ fun s h => ⟨_, rfl, ?_⟩
    obtain ⟨⟨n1, n2⟩, ⟨r1, _, r3, r4, r5⟩, l, ⟨i1, _, i3, i4⟩, f⟩ := h
    refine ⟨⟨(i1.append r1).append n1, mem_app (mem_app' r3), fun x hx => ?_, fun v hv => ?_⟩, f⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact mem_app (mem_app (i3 x hx))
      · simp at hx; subst hx; exact mem_app (mem_app' r4)
    · rw [List.flatMap_append, ← List.cons_append] at hv
      rcases List.mem_append.mp hv with hv | hv
      · exact (i4 v hv).sub fun _ h => mem_app (mem_app h)
      · simp at hv
        rcases hv with rfl | rfl
        · exact ⟨rx, r5, mem_app (mem_app' r4)⟩
        · exact n2.sub fun _ h => mem_app' h
  · obtain ⟨⟨h1, h2⟩, l, f⟩ := h
    obtain ⟨y, l', m⟩ := h2
    rw [l] at l'; cases l'
    exact ⟨⟨h1, m, by simp, fun v hv => by simp at hv; subst hv; exact ⟨hx, l, m⟩⟩, f⟩

/-- The relationships of a `MATCH` differ: comparisons over what the patterns bind. -/
theorem uniqueness_each {V : List Nat} : ∀ rs : List Nat, (∀ x ∈ rs, x ∈ V) → Each V (uniqueness rs)
  | [], _ => Each.nil V
  | r :: rs, h => by
    unfold uniqueness
    refine Each.append (fun g hg => ?_) (uniqueness_each rs fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
    refine Cover.cmp _ (by decide) _ _ trivial trivial fun v hv => ?_
    simp [termVars] at hv
    rcases hv with rfl | rfl
    · exact h _ (by simp)
    · exact h _ (List.mem_cons_of_mem _ hs)

end Metastrudel.Frontend.Cypher
