import Metastrudel.Frontend.Cypher.SemPath

/-!
# What the Cypher reference computes

Task 4.2 (add-query-frontends-proofs). The rows the reference evaluator gives a clause, stated by
the values of the variables: the patterns hold of them (`matched_sound`, `matched_complete`), and
the `WHERE` is a function of them when every property has one Value (`evalG`). The property columns
a row carries then add nothing: each is the property of its variable's value (`PropOk`).
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Query (Goal Slot Clause)

abbrev Row := Ref.Sol

/-- The value a row gives a variable: none when the variable is null or not in the row. -/
def val (μ : Row) (v : String) : Option Term := (μ.lookup v).join
def key (μ : Row) (v : String) : Bool := (μ.lookup v).isSome

theorem val_of {μ : Row} {v : String} {o : Option Term} (h : μ.lookup v = some o) : val μ v = o := by unfold val; rw [h]; rfl
theorem val_none {μ : Row} {v : String} (h : key μ v = false) : val μ v = none := by
  unfold key at h; unfold val
  cases e : μ.lookup v with | none => rfl | some o => rw [e] at h; cases h
theorem key_iff {μ : Row} {v : String} : key μ v = true ↔ μ.lookup v = some (val μ v) := by
  unfold key val; cases μ.lookup v <;> simp
theorem key_false {μ : Row} {v : String} : key μ v = false ↔ μ.lookup v = none := by unfold key; cases μ.lookup v <;> simp

theorem lookup_app (v : String) : ∀ a b : Row, List.lookup v (a ++ b) = (List.lookup v a).or (List.lookup v b)
  | [], b => by simp
  | (u, o) :: a, b => by
    rw [List.cons_append, List.lookup_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_app v a b

/-- The row agrees with the values `g`. -/
def Agree (μ : Row) (g : String → Option Term) : Prop := ∀ v o, μ.lookup v = some o → o = g v

/-- `μ'` is `μ` with values for `vs`. -/
structure Ext' (μ μ' : Row) (vs : List String) : Prop where
  old : ∀ v o, μ.lookup v = some o → μ'.lookup v = some o
  same : ∀ v, v ∉ vs → μ'.lookup v = μ.lookup v
  bound : ∀ v ∈ vs, ∃ t, μ'.lookup v = some (some t)

theorem Ext'.refl (μ : Row) : Ext' μ μ [] := ⟨fun _ _ h => h, fun _ _ => rfl, by simp⟩

theorem Ext'.trans {a b c : Row} {u v : List String} (h : Ext' a b u) (h' : Ext' b c v) : Ext' a c (u ++ v) where
  old := fun x o e => h'.old x o (h.old x o e)
  same := fun x hx => by
    simp only [List.mem_append, not_or] at hx; rw [h'.same x hx.2, h.same x hx.1]
  bound := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨t, e⟩ := h.bound x hx; exact ⟨t, h'.old _ _ e⟩
    · exact h'.bound x hx

theorem Ext'.val {a b : Row} {vs : List String} (h : Ext' a b vs) {v : String} {t : Term} (e : val a v = some t) : Cypher.val b v = some t := by
  unfold Cypher.val at e
  cases l : a.lookup v with
  | none => rw [l] at e; cases e
  | some o => rw [l] at e; rw [val_of (h.old v o l)]; exact e

theorem bind_sound {μ μ' : Row} {v : String} {t : Term} (h : Ref.bindVar μ v t = some μ') : Ext' μ μ' [v] ∧ val μ' v = some t := by
  unfold Ref.bindVar at h
  split at h
  · rename_i u l
    split at h
    · rename_i e
      cases h
      have e : u = t := by simpa using e
      subst e
      exact ⟨⟨fun _ _ h => h, fun _ _ => rfl, by simp [l]⟩, val_of l⟩
    · cases h
  · cases h
  · rename_i l
    cases h
    have e : List.lookup v (μ ++ [(v, some t)]) = some (some t) := by rw [lookup_app, l]; simp [List.lookup]
    refine ⟨⟨fun x o h => by rw [lookup_app, h]; rfl, fun x hx => ?_, by simp [e]⟩, val_of e⟩
    rw [lookup_app]
    have : (x == v) = false := by simpa using hx
    simp [List.lookup, this]

theorem bind_complete {μ : Row} {g : String → Option Term} (ha : Agree μ g) {v : String} {t : Term} (h : g v = some t) :
    ∃ μ', Ref.bindVar μ v t = some μ' ∧ Agree μ' g := by
  unfold Ref.bindVar
  cases l : μ.lookup v with
  | none =>
    refine ⟨_, rfl, fun x o h' => ?_⟩
    rw [lookup_app] at h'
    cases e : μ.lookup x with
    | some o' => rw [e] at h'; exact ha x o (by rw [e]; exact h')
    | none =>
      rw [e, Option.none_or, List.lookup_cons] at h'
      split at h'
      · rename_i k; rw [show x = v by simpa using k, h]; exact (Option.some.inj h').symm
      · simp at h'
  | some o =>
    have := ha v o l; rw [h] at this; subst this
    exact ⟨μ, by simp, ha⟩

/-! ## Paths -/

section
variable {c : Ref.Ctx} (hn : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes)
include hn

theorem Ends.node {d : Direction} {a b : Id} {r : Rel} (hr : r ∈ c.pg.rels) (h : Ends d a b r) : b ∈ c.pg.nodes := by
  obtain ⟨h1, h2⟩ := hn r hr
  unfold Ends at h
  cases d <;> simp only at h
  · exact h.2 ▸ h2
  · exact h.2 ▸ h1
  · rcases h with h | h
    · exact h.2 ▸ h2
    · exact h.2 ▸ h1

/-- The relationships `u'` used after those of `vs`. -/
structure Used (g : String → Option Term) (u u' : List Id) (vs : List String) : Prop where
  is : u'.map (fun i => some (Term.ref i)) = (vs.map g).reverse ++ u.map fun i => some (Term.ref i)
  nodup : u.Nodup → u'.Nodup

omit hn in
theorem Used.trans {g : String → Option Term} {a b c : List Id} {vs ws : List String} (h : Used g a b vs) (h' : Used g b c ws) : Used g a c (vs ++ ws) :=
  ⟨by rw [h'.is, h.is]; simp, fun k => h'.nodup (h.nodup k)⟩

omit hn in
theorem Used.congr {g g' : String → Option Term} {a b : List Id} {vs : List String} (e : ∀ v ∈ vs, g v = g' v) (h : Used g a b vs) : Used g' a b vs :=
  ⟨by rw [h.is, List.map_congr_left e], h.nodup⟩

def stepNames (ps : List (RelPat × NodePat)) : List String := ps.flatMap fun q => [relName q.1, nodeName q.2]

theorem go_sound : ∀ (ps : List (RelPat × NodePat)) (acc : List (Row × Id × List Id)) {μ' : Row} {b : Id} {u' : List Id},
    (μ', b, u') ∈ Ref.matchPath.go c ps acc → ∃ μ a u, (μ, a, u) ∈ acc ∧ Ext' μ μ' (stepNames ps) ∧ StepsHold c (val μ') a ps ∧
      Used (val μ') u u' (ps.map fun q => relName q.1)
  | [], acc, μ', b, u', h => by
    unfold Ref.matchPath.go at h
    exact ⟨_, _, _, h, Ext'.refl _, trivial, by simp, id⟩
  | (r, n) :: ps, acc, μ', b, u', h => by
    unfold Ref.matchPath.go at h
    obtain ⟨μ2, i, u2, hm, ex, st, us⟩ := go_sound ps _ h
    obtain ⟨⟨μ, a, u⟩, ha, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨rel, i'⟩, hs, hm⟩ := List.mem_filterMap.mp hm
    obtain ⟨s1, s2, s3⟩ := mem_steps.mp hs
    dsimp only at hm
    split at hm
    · cases hm
    rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', List.contains_eq_mem, decide_eq_false_iff_not] at hc
    cases e1 : Ref.bindVar μ (relName r) (.ref rel.id) with
    | none => rw [e1] at hm; cases hm
    | some μ1 =>
      rw [e1] at hm
      cases e2 : Ref.bindVar μ1 (nodeName n) (.ref i') with
      | none => simp [e2] at hm
      | some μ3 =>
        simp [e2] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        obtain ⟨x1, v1⟩ := bind_sound e1
        obtain ⟨x2, v2⟩ := bind_sound e2
        have k1 : val μ' (relName r) = some (.ref rel.id) := ex.val (x2.val v1)
        have k2 : val μ' (nodeName n) = some (.ref i') := ex.val v2
        refine ⟨μ, a, u, ha, ?_, ⟨rel, i', s1, s2, s3, Ends.node hn s1 s3, hc.2, k1, k2, st⟩, ?_⟩
        · exact (x1.trans x2).trans ex
        · have one : Used (val μ') u (rel.id :: u) [relName r] := ⟨by simp [k1], fun h => List.nodup_cons.mpr ⟨hc.1, h⟩⟩
          exact one.trans us

omit hn in
theorem go_complete {g : String → Option Term} : ∀ (ps : List (RelPat × NodePat)) (acc : List (Row × Id × List Id)) {μ : Row} {a : Id} {u : List Id},
    (μ, a, u) ∈ acc → Agree μ g → StepsHold c g a ps → ((ps.map fun q => g (relName q.1)).reverse ++ u.map fun i => some (Term.ref i)).Nodup →
      ∃ μ' b u', (μ', b, u') ∈ Ref.matchPath.go c ps acc ∧ Agree μ' g ∧
        u'.map (fun i => some (Term.ref i)) = (ps.map fun q => g (relName q.1)).reverse ++ u.map fun i => some (Term.ref i)
  | [], acc, μ, a, u, h, ha, _, _ => by
    unfold Ref.matchPath.go; exact ⟨μ, a, u, h, ha, by simp⟩
  | (r, n) :: ps, acc, μ, a, u, h, ha, ⟨rel, b, s1, s2, s3, s4, s5, s6, s7, s8⟩, nd => by
    unfold Ref.matchPath.go
    obtain ⟨μ1, e1, a1⟩ := bind_complete ha s6
    obtain ⟨μ2, e2, a2⟩ := bind_complete a1 s7
    have nd' : ((ps.map fun q => g (relName q.1)).reverse ++ (rel.id :: u).map fun i => some (Term.ref i)).Nodup := by simpa [s6] using nd
    have nu : rel.id ∉ u := by
      have := (List.nodup_append.mp nd').2.1
      rw [List.map_cons, List.nodup_cons] at this
      exact fun hm => this.1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
    obtain ⟨μ', b', u', k1, k2, k3⟩ := go_complete ps
      (acc.flatMap fun (μ', a, u) => (Ref.stepsFrom c r a).filterMap fun (rel, b) =>
          if u.contains rel.id || !(Ref.nodeHas c n b) then none
          else do
            let μ1 ← Ref.bindVar μ' (relName r) (.ref rel.id)
            let μ2 ← Ref.bindVar μ1 (nodeName n) (.ref b)
            pure (μ2, b, rel.id :: u)) (μ := μ2) (a := b) (u := rel.id :: u)
      (List.mem_flatMap.mpr ⟨(μ, a, u), h, List.mem_filterMap.mpr ⟨(rel, b), mem_steps.mpr ⟨s1, s2, s3⟩, by simp [nu, s5, e1, e2]⟩⟩) a2 s8 nd'
    exact ⟨μ', b', u', k1, k2, by rw [k3]; simp [s6]⟩

theorem path_sound {μ μ' : Row} {u u' : List Id} {p : PathPat} (h : (μ', u') ∈ Ref.matchPath c μ u p) :
    Ext' μ μ' (pathNames' p) ∧ PathHolds c (val μ') p ∧ Used (val μ') u u' (relNames p) := by
  unfold Ref.matchPath at h
  obtain ⟨⟨μ2, b, u2⟩, h', e⟩ := List.mem_map.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨μ1, a, u1, hm, ex, st, us⟩ := go_sound hn _ _ h'
  obtain ⟨⟨μ3, i⟩, hm', e⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨j, hj, e⟩ := List.mem_filterMap.mp hm'
  obtain ⟨j1, j2⟩ := List.mem_filter.mp hj
  obtain ⟨μ4, e, e'⟩ := Option.map_eq_some_iff.mp e
  cases e'
  obtain ⟨x, v⟩ := bind_sound e
  exact ⟨x.trans ex, ⟨_, j1, j2, ex.val v, st⟩, us⟩

omit hn in
theorem path_complete {g : String → Option Term} {μ : Row} {u : List Id} {p : PathPat} (ha : Agree μ g) (h : PathHolds c g p)
    (nd : (((relNames p).map g).reverse ++ u.map fun i => some (Term.ref i)).Nodup) :
    ∃ μ' u', (μ', u') ∈ Ref.matchPath c μ u p ∧ Agree μ' g ∧
      u'.map (fun i => some (Term.ref i)) = ((relNames p).map g).reverse ++ u.map fun i => some (Term.ref i) := by
  obtain ⟨i, h1, h2, h3, h4⟩ := h
  obtain ⟨μ1, e1, a1⟩ := bind_complete ha h3
  have er : (relNames p).map g = p.steps.map fun q => g (relName q.1) := by simp [relNames, Function.comp_def]
  rw [er] at nd ⊢
  obtain ⟨μ', b, u', k1, k2, k3⟩ := go_complete p.steps
    (((c.pg.nodes.filter (Ref.nodeHas c p.head)).filterMap fun h => (Ref.bindVar μ (nodeName p.head) (.ref h)).map (·, h)).map fun (μ', h) => (μ', h, u))
    (μ := μ1) (a := i) (u := u)
    (List.mem_map.mpr ⟨(μ1, i), List.mem_filterMap.mpr ⟨i, List.mem_filter.mpr ⟨h1, h2⟩, by simp [e1]⟩, rfl⟩) a1 h4 nd
  exact ⟨μ', u', List.mem_map.mpr ⟨_, k1, rfl⟩, k2, k3⟩

omit hn in
theorem PathHolds.congr {g g' : String → Option Term} {p : PathPat} (h : ∀ v ∈ pathNames' p, g v = g' v) (k : PathHolds c g p) : PathHolds c g' p := by
  obtain ⟨i, h1, h2, h3, h4⟩ := k
  refine ⟨i, h1, h2, (h (nodeName p.head) (by simp [pathNames'])) ▸ h3, h4.congr fun q hq => ?_⟩
  have : ∀ v ∈ [relName q.1, nodeName q.2], g v = g' v := fun v hv => h v (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, hq, hv⟩))
  exact ⟨this _ (by simp), this _ (by simp)⟩

omit hn in
theorem PathHolds.bound {g : String → Option Term} {p : PathPat} (k : PathHolds c g p) : ∀ v ∈ pathNames' p, ∃ t, g v = some t := by
  obtain ⟨i, _, _, h3, h4⟩ := k
  intro v hv
  unfold pathNames' at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨_, h3⟩
  · obtain ⟨q, hq, hv⟩ := List.mem_flatMap.mp hv
    have key : ∀ (ps : List (RelPat × NodePat)) (a : Id), StepsHold c g a ps → q ∈ ps → (∃ t, g (relName q.1) = some t) ∧ ∃ t, g (nodeName q.2) = some t := by
      intro ps
      induction ps with
      | nil => intro _ _ h; cases h
      | cons z ps ih =>
        rintro a ⟨rel, b, _, _, _, _, _, h6, h7, h8⟩ hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨⟨_, h6⟩, _, h7⟩
        · exact ih b h8 hz
    obtain ⟨k1, k2⟩ := key _ _ h4 hq
    simp at hv; rcases hv with rfl | rfl <;> assumption

/-! ## The patterns of a clause -/

omit hn in
theorem nodup_rev {α : Type} {l : List α} : l.reverse.Nodup ↔ l.Nodup := by
  unfold List.Nodup; rw [List.pairwise_reverse]; exact ⟨fun h => h.imp Ne.symm, fun h => h.imp Ne.symm⟩

def patNames (ps : List PathPat) : List String := ps.flatMap pathNames'
def patRels (ps : List PathPat) : List String := ps.flatMap relNames

/-- The patterns hold of the values `g`, with no relationship used twice. -/
def PatsHold (c : Ref.Ctx) (g : String → Option Term) (ps : List PathPat) : Prop :=
  (∀ p ∈ ps, PathHolds c g p) ∧ ((patRels ps).map g).Nodup

omit hn in
theorem relNames_sub {p : PathPat} : ∀ v ∈ relNames p, v ∈ pathNames' p := fun v hv => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)

def matched (c : Ref.Ctx) (ps : List PathPat) (acc : List (Row × List Id)) : List (Row × List Id) :=
  ps.foldl (fun acc p => acc.flatMap fun (μ', u) => Ref.matchPath c μ' u p) acc

theorem matched_go : ∀ (ps : List PathPat) (acc : List (Row × List Id)) {μ' : Row} {u' : List Id}, (μ', u') ∈ matched c ps acc →
    ∃ μ u, (μ, u) ∈ acc ∧ Ext' μ μ' (patNames ps) ∧ (∀ p ∈ ps, PathHolds c (val μ') p) ∧ Used (val μ') u u' (patRels ps)
  | [], acc, μ', u', h => ⟨μ', u', h, Ext'.refl _, by simp, by simp [patRels], id⟩
  | p :: ps, acc, μ', u', h => by
    obtain ⟨μ1, u1, hm, ex, ho, us⟩ := matched_go ps _ h
    obtain ⟨⟨μ, u⟩, ha, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨x, k, s⟩ := path_sound hn hm
    have eq : ∀ v ∈ pathNames' p, val μ1 v = val μ' v := fun v hv => by
      obtain ⟨t, e⟩ := k.bound v hv; rw [e, ex.val e]
    refine ⟨μ, u, ha, by simpa [patNames] using x.trans ex, fun q hq => ?_, by simpa [patRels] using (s.congr fun v hv => eq v (relNames_sub v hv)).trans us⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact k.congr eq
    · exact ho q hq

omit hn in
theorem matched_come {g : String → Option Term} : ∀ (ps : List PathPat) (acc : List (Row × List Id)) {μ : Row} {u : List Id}, (μ, u) ∈ acc → Agree μ g →
    (∀ p ∈ ps, PathHolds c g p) → (((patRels ps).map g).reverse ++ u.map fun i => some (Term.ref i)).Nodup → ∃ μ' u', (μ', u') ∈ matched c ps acc ∧ Agree μ' g
  | [], acc, μ, u, h, ha, _, _ => ⟨μ, u, h, ha⟩
  | p :: ps, acc, μ, u, h, ha, hp, nd => by
    have nd : (((patRels ps).map g).reverse ++ (((relNames p).map g).reverse ++ u.map fun i => some (Term.ref i))).Nodup := by simpa [patRels] using nd
    obtain ⟨μ1, u1, k1, k2, k3⟩ := path_complete ha (hp p (by simp)) (List.nodup_append.mp nd).2.1
    exact matched_come ps (acc.flatMap fun (μ', u) => Ref.matchPath c μ' u p) (List.mem_flatMap.mpr ⟨(μ, u), h, k1⟩) k2 (fun q hq => hp q (by simp [hq])) (by rw [k3]; exact nd)

theorem matched_sound {μ μ' : Row} {ps : List PathPat} (h : μ' ∈ (matched c ps [(μ, [])]).map (·.1)) :
    Ext' μ μ' (patNames ps) ∧ PatsHold c (val μ') ps := by
  obtain ⟨⟨μ2, u⟩, h', rfl⟩ := List.mem_map.mp h
  obtain ⟨μ1, u1, hm, ex, ho, us⟩ := matched_go hn ps _ h'
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  refine ⟨ex, ho, ?_⟩
  have e := us.is
  have n := us.nodup List.nodup_nil
  simp only [List.map_nil, List.append_nil] at e
  have : (u.map fun i => some (Term.ref i)).Nodup := n.map (f := fun i => some (Term.ref i)) (fun a b hab h => hab (by simpa using h))
  rw [e] at this
  exact nodup_rev.mp this

omit hn in
theorem matched_complete {μ : Row} {g : String → Option Term} {ps : List PathPat} (ha : Agree μ g) (h : PatsHold c g ps) :
    ∃ μ' ∈ (matched c ps [(μ, [])]).map (·.1), Agree μ' g := by
  obtain ⟨μ', u', k1, k2⟩ := matched_come (c := c) ps [(μ, [])] (List.mem_singleton.mpr rfl) ha h.1
    (by simp only [List.map_nil, List.append_nil]; exact nodup_rev.mpr h.2)
  exact ⟨μ', List.mem_map.mpr ⟨_, k1, rfl⟩, k2⟩
end

/-! ## Properties -/

/-- The first Value of the property `k` of a node or relationship. -/
def propVal (c : Ref.Ctx) (o : Option Term) (k : String) : Option Term :=
  match o, Ref.nameOf c k with
  | some (.ref id), some kid => ((c.pg.props.filter fun (e, t, _) => e == id && Ref.readsAs c kid t).map fun p => Term.val p.2.2).head?
  | _, _ => none

/-- No node or relationship has two Values of the property `k`. -/
def SingleValued (c : Ref.Ctx) (k : String) : Prop :=
  ∀ kid, Ref.nameOf c k = some kid → ∀ x v v', HasProp c x kid v → HasProp c x kid v' → v = v'

/-- The property columns of a row are the properties of its variables. -/
def PropOk (c : Ref.Ctx) (μ : Row) : Prop :=
  ∀ v k o, μ.lookup (propKey v k) = some o → key μ v = true ∧ o = propVal c (val μ v) k

theorem access_rows {c : Ref.Ctx} {μ : Row} {v k : String} (hs : SingleValued c k) (hp : PropOk c μ) (hk : key μ v = true) (hv : isPropKey v = false) :
    Ref.expandAccess c μ v k ≠ [] ∧ ∀ μ' ∈ Ref.expandAccess c μ v k, PropOk c μ' ∧ (∀ u, isPropKey u = false → μ'.lookup u = μ.lookup u) ∧
      (∀ u o, μ.lookup u = some o → μ'.lookup u = some o) ∧ key μ' (propKey v k) = true ∧ ∀ u, key μ' u = true → key μ u = true ∨ u = propKey v k := by
  have old : ∀ μ' : Row, μ' = μ ++ [(propKey v k, propVal c (val μ v) k)] → key μ (propKey v k) = false →
      PropOk c μ' ∧ (∀ u, isPropKey u = false → μ'.lookup u = μ.lookup u) ∧
      (∀ u o, μ.lookup u = some o → μ'.lookup u = some o) ∧ key μ' (propKey v k) = true ∧ ∀ u, key μ' u = true → key μ u = true ∨ u = propKey v k := by
    rintro μ' rfl hn
    have look : ∀ u, List.lookup u (μ ++ [(propKey v k, propVal c (val μ v) k)]) =
        (μ.lookup u).or (if u = propKey v k then some (propVal c (val μ v) k) else none) := fun u => by
      rw [lookup_app, List.lookup_cons]
      by_cases e : u = propKey v k
      · simp [e]
      · rw [ite_eq_right e, show (u == propKey v k) = false by simpa using e]; rfl
    have np : ∀ u, isPropKey u = false → List.lookup u (μ ++ [(propKey v k, propVal c (val μ v) k)]) = μ.lookup u := fun u hu => by
      rw [look, ite_eq_right (fun e => by rw [e, propKey_isProp] at hu; cases hu)]; simp
    have ol : ∀ u o, μ.lookup u = some o → List.lookup u (μ ++ [(propKey v k, propVal c (val μ v) k)]) = some o := fun u o h => by rw [look, h]; rfl
    refine ⟨fun v' k' o h => ?_, np, ol, ?_, fun u hu => ?_⟩
    · rw [look] at h
      cases e : μ.lookup (propKey v' k') with
      | some o' =>
        rw [e] at h; obtain ⟨h1, h2⟩ := hp v' k' o' e
        have l := ol v' _ (key_iff.mp h1)
        exact ⟨by unfold key; rw [l]; rfl, by rw [val_of l, ← h2]; exact (Option.some.inj h).symm⟩
      | none =>
        rw [e, Option.none_or] at h
        split at h
        · rename_i e'; obtain ⟨rfl, rfl⟩ := propKey_inj e'
          have l := np v' hv
          exact ⟨by unfold key; rw [l]; exact hk, by rw [show val (μ ++ [_]) v' = val μ v' from congrArg Option.join l]; exact (Option.some.inj h).symm⟩
        · cases h
    · unfold key; rw [look, key_false.mp hn]; simp
    · unfold key at hu ⊢
      rw [look] at hu
      by_cases e : u = propKey v k
      · exact Or.inr e
      · rw [ite_eq_right e, Option.or_none] at hu; exact Or.inl hu
  unfold Ref.expandAccess
  dsimp only
  split
  · rename_i h
    refine ⟨by simp, fun μ' hm => ?_⟩
    rw [List.mem_singleton] at hm; subst hm
    exact ⟨hp, fun _ _ => rfl, fun _ _ h => h, h, fun _ h => Or.inl h⟩
  · rename_i h
    have hn : key μ (propKey v k) = false := Bool.eq_false_iff.mpr h
    split
    · rename_i id kid l e
      have ev : val μ v = some (.ref id) := val_of l
      have pv : propVal c (some (.ref id)) k = ((c.pg.props.filter fun (e, t, _) => e == id && Ref.readsAs c kid t).map fun p => Term.val p.2.2).head? := by
        simp only [propVal, e]
      split
      · rename_i em
        refine ⟨by simp, fun μ' hm => old μ' ?_ hn⟩
        rw [List.mem_singleton] at hm; subst hm
        rw [ev, pv]
        have := List.isEmpty_iff.mp em
        rw [List.map_eq_nil_iff] at this
        rw [this]; rfl
      · rename_i em
        refine ⟨by simpa using em, fun μ' hm => old μ' ?_ hn⟩
        obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hm
        obtain ⟨⟨i, t, x'⟩, hx, rfl⟩ := List.mem_map.mp hx'
        rw [ev, pv]
        cases hl : c.pg.props.filter fun (e, t, _) => e == id && Ref.readsAs c kid t with
        | nil => rw [hl] at hx; cases hx
        | cons y ys =>
          obtain ⟨i', t', y'⟩ := y
          have hy : (i', t', y') ∈ c.pg.props.filter fun (e, t, _) => e == id && Ref.readsAs c kid t := by rw [hl]; simp
          obtain ⟨a1, a2⟩ := List.mem_filter.mp hx
          obtain ⟨b1, b2⟩ := List.mem_filter.mp hy
          simp only [Bool.and_eq_true, beq_iff_eq] at a2 b2
          obtain ⟨rfl, a2⟩ := a2; obtain ⟨rfl, b2⟩ := b2
          rw [hs kid e _ x' y' ⟨t, a1, a2⟩ ⟨t', b1, b2⟩]; simp
    · rename_i hne
      refine ⟨by simp, fun μ' hm => old μ' ?_ hn⟩
      rw [List.mem_singleton] at hm; subst hm
      have : propVal c (val μ v) k = none := by
        unfold propVal
        split
        · rename_i id kid e1 e2
          exact absurd (by rw [key_iff.mp hk, e1]) (fun h => hne id kid h e2)
        · rfl
      rw [this]

/-- What the property accesses `as` make of a row. -/
structure Acc (c : Ref.Ctx) (μ μ' : Row) (as : List (String × String)) : Prop where
  prop : PropOk c μ'
  same : ∀ u, isPropKey u = false → μ'.lookup u = μ.lookup u
  old : ∀ u o, μ.lookup u = some o → μ'.lookup u = some o
  has : ∀ a ∈ as, key μ' (propKey a.1 a.2) = true
  new : ∀ u, key μ' u = true → key μ u = true ∨ ∃ a ∈ as, u = propKey a.1 a.2

theorem Acc.val {c : Ref.Ctx} {μ μ' : Row} {as : List (String × String)} (h : Acc c μ μ' as) {a : String × String} (ha : a ∈ as) (hv : isPropKey a.1 = false) :
    Cypher.val μ' (propKey a.1 a.2) = propVal c (Cypher.val μ a.1) a.2 := by
  have := (h.prop _ _ _ (key_iff.mp (h.has a ha))).2
  rw [this]; unfold Cypher.val; rw [h.same _ hv]

/-- The accesses are of variables in the row, and of properties with one Value. -/
def AccOk (c : Ref.Ctx) (μ : Row) (as : List (String × String)) : Prop :=
  ∀ a ∈ as, isPropKey a.1 = false ∧ key μ a.1 = true ∧ SingleValued c a.2

theorem accesses_go (c : Ref.Ctx) : ∀ (as : List (String × String)) (G : List Row) (μ : Row), PropOk c μ → AccOk c μ as →
    let r := fun (G : List Row) => as.foldl (fun (G' : List Row) (a : String × String) => G'.flatMap fun μ => Ref.expandAccess c μ a.1 a.2) G
    (μ ∈ G → ∃ μ' ∈ r G, Acc c μ μ' as) ∧ (∀ μ' ∈ r [μ], Acc c μ μ' as) ∧ ∀ G μ', μ' ∈ r G ↔ ∃ μ ∈ G, μ' ∈ r [μ]
  | [], G, μ, hp, _ => by
    have a0 : Acc c μ μ [] := ⟨hp, fun _ _ => rfl, fun _ _ h => h, by simp, fun _ h => Or.inl h⟩
    refine ⟨fun h => ⟨μ, h, a0⟩, fun μ' h => ?_, fun G μ' => by simp⟩
    simp at h; subst h; exact a0
  | a :: as, G, μ, hp, ho => by
    obtain ⟨h1, h2, h3⟩ := ho a (by simp)
    obtain ⟨ne, rows⟩ := access_rows h3 hp h2 h1
    -- one access, then the rest
    have step : ∀ μ1 ∈ Ref.expandAccess c μ a.1 a.2, PropOk c μ1 ∧ AccOk c μ1 as ∧ ∀ μ', Acc c μ1 μ' as → Acc c μ μ' (a :: as) := fun μ1 h => by
      obtain ⟨p, s, o, k, n⟩ := rows μ1 h
      refine ⟨p, fun b hb => ?_, fun μ' e => ⟨e.prop, fun u hu => (e.same u hu).trans (s u hu), fun u x hx => e.old u x (o u x hx), fun b hb => ?_, fun u hu => ?_⟩⟩
      · obtain ⟨b1, b2, b3⟩ := ho b (by simp [hb]); exact ⟨b1, by unfold key at b2 ⊢; rw [s _ b1]; exact b2, b3⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · unfold key; rw [e.old _ _ (key_iff.mp k)]; rfl
        · exact e.has b hb
      · rcases e.new u hu with hu | ⟨b, hb, rfl⟩
        · exact (n u hu).imp id fun e => ⟨a, by simp, e⟩
        · exact Or.inr ⟨b, by simp [hb], rfl⟩
    have split : ∀ (G : List Row) (μ' : Row), μ' ∈ (a :: as).foldl (fun (G' : List Row) (a : String × String) => G'.flatMap fun μ => Ref.expandAccess c μ a.1 a.2) G ↔
        ∃ μ1 ∈ G.flatMap fun μ => Ref.expandAccess c μ a.1 a.2, μ' ∈ as.foldl (fun (G' : List Row) (a : String × String) => G'.flatMap fun μ => Ref.expandAccess c μ a.1 a.2) [μ1] :=
      fun G μ' => (splits as _ _)
    refine ⟨fun h => ?_, fun μ' h => ?_, fun G μ' => ?_⟩
    · obtain ⟨μ1, hm⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨p, o, k⟩ := step μ1 hm
      obtain ⟨μ', h', e⟩ := (accesses_go c as (G.flatMap fun μ => Ref.expandAccess c μ a.1 a.2) μ1 p o).1 (List.mem_flatMap.mpr ⟨μ, h, hm⟩)
      exact ⟨μ', h', k μ' e⟩
    · obtain ⟨μ1, hm, h⟩ := (split _ _).mp h
      obtain ⟨p, o, k⟩ := step μ1 (by simpa using hm)
      exact k μ' ((accesses_go c as [] μ1 p o).2.1 μ' h)
    · rw [split]
      constructor
      · rintro ⟨μ1, hm, h⟩
        obtain ⟨ν, hν, hm⟩ := List.mem_flatMap.mp hm
        exact ⟨ν, hν, (split _ _).mpr ⟨μ1, by simpa using hm, h⟩⟩
      · rintro ⟨ν, hν, h⟩
        obtain ⟨μ1, hm, h⟩ := (split _ _).mp h
        exact ⟨μ1, List.mem_flatMap.mpr ⟨ν, hν, by simpa using hm⟩, h⟩
where
  splits : ∀ (as : List (String × String)) (G : List Row) (μ' : Row),
      μ' ∈ as.foldl (fun (G' : List Row) (a : String × String) => G'.flatMap fun μ => Ref.expandAccess c μ a.1 a.2) G ↔
        ∃ μ1 ∈ G, μ' ∈ as.foldl (fun (G' : List Row) (a : String × String) => G'.flatMap fun μ => Ref.expandAccess c μ a.1 a.2) [μ1]
    | [], G, μ' => by simp
    | a :: as, G, μ' => by
      rw [List.foldl_cons, splits as]
      constructor
      · rintro ⟨μ1, hm, h⟩
        obtain ⟨ν, hν, hm⟩ := List.mem_flatMap.mp hm
        exact ⟨ν, hν, by rw [List.foldl_cons, splits as]; exact ⟨μ1, by simpa using hm, h⟩⟩
      · rintro ⟨ν, hν, h⟩
        rw [List.foldl_cons, splits as] at h
        obtain ⟨μ1, hm, h⟩ := h
        exact ⟨μ1, List.mem_flatMap.mpr ⟨ν, hν, by simpa using hm⟩, h⟩

theorem expand_mem {c : Ref.Ctx} {G : List Row} {as : List (String × String)} {μ' : Row} :
    μ' ∈ Ref.expandAccesses c G as ↔ ∃ μ ∈ G, μ' ∈ Ref.expandAccesses c [μ] as := accesses_go.splits c _ _ _

theorem expand_rows {c : Ref.Ctx} {μ : Row} (hp : PropOk c μ) {as : List (String × String)} (ha : AccOk c μ as) :
    (∃ μ', μ' ∈ Ref.expandAccesses c [μ] as) ∧ ∀ μ' ∈ Ref.expandAccesses c [μ] as, Acc c μ μ' as := by
  have ha' : AccOk c μ as.eraseDups := fun a h => ha a (List.mem_eraseDups.mp h)
  have up : ∀ μ', Acc c μ μ' as.eraseDups → Acc c μ μ' as := fun μ' e =>
    ⟨e.prop, e.same, e.old, fun a h => e.has a (List.mem_eraseDups.mpr h), fun u hu => (e.new u hu).imp id fun ⟨a, h, e⟩ => ⟨a, List.mem_eraseDups.mp h, e⟩⟩
  obtain ⟨h1, h2, _⟩ := accesses_go c as.eraseDups [μ] μ hp ha'
  exact ⟨by obtain ⟨μ', h, _⟩ := h1 (by simp); exact ⟨μ', h⟩, fun μ' h => up μ' (h2 μ' h)⟩

/-! ## The filter -/

def opG (c : Ref.Ctx) (g : String → Option Term) : Operand → Option Term
  | .var v => g (varKey v.name)
  | .prop v k => propVal c (g (varKey v.name)) k.name
  | .lit l _ => (Ref.litOf l).map .val

/-- A path pattern matches with the values `g` of the variables `B`. -/
def PathMatches (c : Ref.Ctx) (B : String → Bool) (g : String → Option Term) (p : PathPat) : Prop :=
  ∃ g', (∀ v ∈ pathNames' p, B v = true → g' v = g v) ∧ PatsHold c g' [p]

open Classical in
/-- A `WHERE` expression by the values `g` of the variables `B`. -/
noncomputable def evalG (c : Ref.Ctx) (B : String → Bool) (g : String → Option Term) : Expr → Tri
  | .or a b => (evalG c B g a).or (evalG c B g b)
  | .and a b => (evalG c B g a).and (evalG c B g b)
  | .not e => (evalG c B g e).not
  | .bool b _ => .ofBool b
  | .cmp op a b _ =>
    match opG c g a, opG c g b with
    | some x, some y => cmpTable op x y
    | _, _ => .unknown
  | .isNull neg a _ => .ofBool ((opG c g a).isNone != neg)
  | .path p => .ofBool (decide (PathMatches c B g p))

theorem path_iff {c : Ref.Ctx} (hn : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes) {μ : Row} {p : PathPat} :
    (Ref.matchPath c μ [] p).isEmpty = false ↔ PathMatches c (key μ) (val μ) p := by
  constructor
  · intro h
    obtain ⟨⟨μ', u'⟩, hm⟩ := List.exists_mem_of_ne_nil (Ref.matchPath c μ [] p) (fun e => by rw [e] at h; cases h)
    have : μ' ∈ (matched c [p] [(μ, [])]).map (·.1) := List.mem_map.mpr ⟨(μ', u'), by simpa [matched] using hm, rfl⟩
    obtain ⟨ex, k⟩ := matched_sound hn this
    exact ⟨val μ', fun v _ hv => val_of (ex.old v _ (key_iff.mp hv)), k⟩
  · rintro ⟨g', h1, h2⟩
    classical
    -- the values of the row, then those of the match
    let g : String → Option Term := fun v => if key μ v = true then val μ v else g' v
    have e : ∀ v ∈ pathNames' p, g' v = g v := fun v hv => by
      show g' v = if _ then _ else _
      split
      · rename_i k; exact h1 v hv k
      · rfl
    have k : PatsHold c g [p] := ⟨fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact (h2.1 q (by simp)).congr e, by
      rw [← List.map_congr_left (f := g')]
      · exact h2.2
      · intro v hv; exact e v (relNames_sub v (by simpa [patRels] using hv))⟩
    obtain ⟨μ', hm, _⟩ := matched_complete (μ := μ) (fun v o l => by
      show o = if _ then _ else _
      rw [ite_eq_left (by unfold key; rw [l]; rfl), val_of l]) k
    obtain ⟨x, hx, _⟩ := List.mem_map.mp hm
    have hx : x ∈ Ref.matchPath c μ [] p := by simpa [matched] using hx
    cases e : Ref.matchPath c μ [] p with
    | nil => rw [e] at hx; cases hx
    | cons _ _ => rfl

theorem evalExpr_eq {c : Ref.Ctx} (hn : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes) {μ : Row} (hp : PropOk c μ) :
    ∀ e : Expr, (∀ a ∈ exprAccesses e, key μ (propKey a.1 a.2) = true) → Ref.evalExpr c μ e = evalG c (key μ) (val μ) e := by
  have op : ∀ o : Operand, (∀ a ∈ operandAccess o, key μ (propKey a.1 a.2) = true) → Ref.operandVal c μ o = opG c (val μ) o := fun o h => by
    cases o with
    | var v => rfl
    | lit l sp => rfl
    | prop v k => exact (hp _ _ _ (key_iff.mp (h (varKey v.name, k.name) (by simp [operandAccess])))).2
  intro e
  induction e with
  | or a b iha ihb | and a b iha ihb =>
    intro h
    simp only [exprAccesses, List.mem_append] at h
    simp only [Ref.evalExpr, evalG]; rw [iha fun x hx => h x (Or.inl hx), ihb fun x hx => h x (Or.inr hx)]
  | not e ih => intro h; simp only [Ref.evalExpr, evalG]; rw [ih h]
  | bool => intro _; rfl
  | cmp o a b sp =>
    intro h
    simp only [exprAccesses, List.mem_append] at h
    simp only [Ref.evalExpr, evalG]; rw [op a fun x hx => h x (Or.inl hx), op b fun x hx => h x (Or.inr hx)]; rfl
  | isNull neg a sp => intro h; simp only [Ref.evalExpr, evalG]; rw [op a h]
  | path p =>
    intro _
    simp only [Ref.evalExpr, evalG]
    congr 1
    have := path_iff hn (μ := μ) (p := p)
    by_cases k : PathMatches c (key μ) (val μ) p
    · rw [this.mpr k]; simp [k]
    · cases e : (Ref.matchPath c μ [] p).isEmpty with
      | false => exact absurd (this.mp e) k
      | true => simp [k]

/-- The filter depends on the variables it mentions. -/
theorem evalG_congr {c : Ref.Ctx} {B B' : String → Bool} {g g' : String → Option Term} : ∀ e : Expr, (∀ v ∈ exprVars e, g (varKey v.name) = g' (varKey v.name)) →
    (∀ p ∈ exprPaths e, ∀ v ∈ pathNames' p, B v = B' v ∧ (B v = true → g v = g' v)) → evalG c B g e = evalG c B' g' e := by
  have op : ∀ o : Operand, (∀ v ∈ operandVar o, g (varKey v.name) = g' (varKey v.name)) → opG c g o = opG c g' o := fun o h => by
    cases o with
    | var v => exact h v (by simp [operandVar])
    | lit l sp => rfl
    | prop v k => simp only [opG]; rw [h v (by simp [operandVar])]
  intro e
  induction e with
  | or a b iha ihb | and a b iha ihb =>
    intro h1 h2
    simp only [exprVars, exprPaths, List.mem_append] at h1 h2
    simp only [evalG]; rw [iha (fun x hx => h1 x (Or.inl hx)) fun x hx => h2 x (Or.inl hx), ihb (fun x hx => h1 x (Or.inr hx)) fun x hx => h2 x (Or.inr hx)]
  | not e ih => intro h1 h2; simp only [evalG]; rw [ih h1 h2]
  | bool => intro _ _; rfl
  | cmp o a b sp =>
    intro h _
    simp only [exprVars, List.mem_append] at h
    simp only [evalG]; rw [op a fun x hx => h x (Or.inl hx), op b fun x hx => h x (Or.inr hx)]
  | isNull neg a sp => intro h _; simp only [evalG]; rw [op a h]
  | path p =>
    intro _ h
    simp only [evalG]
    congr 1
    have h := h p (by simp [exprPaths])
    refine decide_eq_decide.mpr (exists_congr fun k => and_congr_left fun _ => forall_congr' fun v => forall_congr' fun hv => ?_)
    obtain ⟨h1, h2⟩ := h v hv
    rw [← h1]
    exact forall_congr' fun b => by rw [h2 b]

end Metastrudel.Frontend.Cypher
