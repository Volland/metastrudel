import Metastrudel.Graph

/-!
# Laws

Every rule of [[kernel-invariants]] as a Prop, its Bool check (the violation
function returns nothing), and the agreement theorem `check_iff`. The Rust
kernel mirrors the Bool side (`metastrudel-core::kernel`), never the Prop.

Then the structural laws: layers, home, membership, commit.
-/
namespace Metastrudel

/-! ## Generic lemmas -/

@[simp] theorem violIf_eq_nil {α} (l : List α) (b : α → Bool) (f : α → Violation) :
    violIf l b f = [] ↔ ∀ x ∈ l, b x = false := by
  simp [violIf, List.filterMap_eq_nil_iff]

theorem violIf_isEmpty {α} (l : List α) (b : α → Bool) (f : α → Violation) :
    (violIf l b f).isEmpty = true ↔ ∀ x ∈ l, b x = false := by
  rw [List.isEmpty_iff, violIf_eq_nil]

theorem filterMap_isEmpty {α β} (l : List α) (f : α → Option β) :
    (l.filterMap f).isEmpty = true ↔ ∀ x ∈ l, f x = none := by
  simp [List.filterMap_eq_nil_iff]

theorem insertId_ne_nil (x : Id) (l : List Id) : insertId x l ≠ [] := by
  induction l with
  | nil => simp [insertId]
  | cons y ys ih => simp only [insertId]; split
                    · simp
                    · split <;> simp

theorem sortIds_eq_nil (l : List Id) : sortIds l = [] ↔ l = [] := by
  cases l with
  | nil => simp [sortIds]
  | cons x xs => simp only [sortIds, List.foldr_cons, reduceCtorEq, iff_false]; exact insertId_ne_nil _ _

theorem mem_dedupIds_aux (acc xs : List Id) (y : Id) :
    y ∈ xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons z zs ih => simp only [List.foldl_cons]; rw [ih]; split <;> grind

theorem mem_dedupIds (l : List Id) (y : Id) : y ∈ dedupIds l ↔ y ∈ l := by
  unfold dedupIds; rw [mem_dedupIds_aux]; simp

theorem matchList_eq_none {β : Type} (l : List Id) (f : List Id → β) :
    (match l with | [] => none | bs => some (f bs)) = none ↔ l = [] := by
  cases l <;> simp

namespace Rules
variable (c : Cand)

/-! ## One Prop, one check and one agreement theorem per rule id -/

/-- [[kernel-invariants#^unknown-id]]: every retracted id is live before the delta. -/
def UnknownId : Prop := ∀ r ∈ c.R, ∃ e ∈ c.g, e.live = true ∧ e.id = r
def unknownId.check : Bool := (unknownId c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Retract needs a live element]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^unknown-id]] {level: proof}
theorem unknownId.check_iff : unknownId.check c = true ↔ UnknownId c := by
  simp only [unknownId.check, unknownId, violIf_isEmpty, Bool.not_eq_false', UnknownId, Graph.isLive,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- [[kernel-invariants#^malformed]]: every asserted element is within bounds,
has non-empty intervals, and no Membership link has a Value object. -/
def Malformed : Prop := ∀ e ∈ c.N,
  e.id.inBounds ∧ e.home.inBounds ∧ e.type.inBounds ∧ e.valid.inBounds ∧ e.valid.nonempty ∧
  ∀ s o, e.link = some (s, o) → s.inBounds ∧ match o with
    | .ref x => x.inBounds = true
    | .val v => v.inBounds ∧ PS.isMembershipType c.P e.type = false
def malformed.check : Bool := (malformed c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Primitive values]] {level: proof}
-- @tg: verifies:: [[openspec:kernel#Membership]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^malformed]] {level: proof}
theorem malformed.check_iff : malformed.check c = true ↔ Malformed c := by
  simp only [malformed.check, malformed, violIf_isEmpty, Malformed, malformedEl, Bool.not_eq_false',
    Bool.and_eq_true]
  apply forall_congr'; intro e; apply imp_congr_right; intro _
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    intro s o hl; rw [hl] at h6
    cases o <;> simp_all
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ?_⟩
    cases hl : e.link with
    | none => rfl
    | some p => obtain ⟨s, o⟩ := p; have := h6 s o hl; cases o <;> simp_all

/-- [[kernel-invariants#^dangling-ref]]: every well-bounded asserted element
names only live elements, and its subject chain ends at an Atom. -/
def DanglingRef : Prop := ∀ e ∈ c.N, malformedEl c.P e = false → danglingOf c.P e = []
def danglingRef.check : Bool := (danglingRef c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Reference integrity]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^dangling-ref]] {level: proof}
theorem danglingRef.check_iff : danglingRef.check c = true ↔ DanglingRef c := by
  simp only [danglingRef.check, danglingRef, violIf_isEmpty, DanglingRef, Bool.and_eq_false_iff,
    Bool.not_eq_eq_eq_not]
  apply forall_congr'; intro e; apply imp_congr_right; intro _
  constructor
  · rintro (h | h) hm
    · simp_all
    · simpa using h
  · intro h
    by_cases hm : malformedEl c.P e = true
    · exact Or.inl hm
    · exact Or.inr (by simp [h (by simpa using hm)])

/-- [[kernel-invariants#^id-kind]]: content-addressed elements, and only they, have bit 127 set. -/
def IdKind : Prop := ∀ e ∈ N' c, e.id.isHashed = PS.isContentAddressed c.P e
def idKind.check : Bool := (idKind c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Id kinds]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^id-kind]] {level: proof}
theorem idKind.check_iff : idKind.check c = true ↔ IdKind c := by
  simp only [idKind.check, idKind, violIf_isEmpty, IdKind, bne_eq_false_iff_eq]
  exact forall_congr' fun e => imp_congr_right fun _ => eq_comm

/-- [[kernel-invariants#^layer]] -/
def Layer_ : Prop := ∀ e ∈ N' c, layerOk c.P e = true
def layer.check : Bool := (layer c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Layer rule]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^layer]] {level: proof}
theorem layer.check_iff : layer.check c = true ↔ Layer_ c := by
  simp only [layer.check, layer, violIf_isEmpty, Layer_, Bool.not_eq_false']

/-- [[kernel-invariants#^prelude]]: no element of the reserved range (the
prelude or a shipped vocabulary) is retracted, no client element has a
reserved id or a reserved subject. -/
def Prelude_ : Prop :=
  (∀ x ∈ c.C, x.isReserved = false) ∧
  ∀ e ∈ N' c, e.id.isReserved = false ∧ ∀ s o, e.link = some (s, o) → s.isReserved = false
def prelude.check : Bool := (prelude c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Closed Meta]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^prelude]] {level: proof}
theorem prelude.check_iff : prelude.check c = true ↔ Prelude_ c := by
  simp only [prelude.check, prelude, List.isEmpty_iff, List.append_eq_nil_iff, violIf_eq_nil, Prelude_]
  apply and_congr
  · simp
  · apply forall_congr'; intro e; apply imp_congr_right; intro _
    cases hl : e.link with
    | none => simp
    | some p => obtain ⟨s, o⟩ := p; simp

/-- [[kernel-invariants#^meta-shape]] -/
def MetaShape : Prop := ∀ e ∈ N' c, needsShape c.P e = true → shapeOk c.P e = true
def metaShape.check : Bool := (metaShape c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Meta link shapes]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^meta-shape]] {level: proof}
-- @tg: verifies:: [[openspec:typing#Refinement predicates]] {level: proof}
-- @tg: verifies:: [[openspec:certified-checking#External predicate]] {level: proof}
theorem metaShape.check_iff : metaShape.check c = true ↔ MetaShape c := by
  simp only [metaShape.check, metaShape, violIf_isEmpty, MetaShape, Bool.and_eq_false_iff,
    Bool.not_eq_false']
  exact forall_congr' fun e => imp_congr_right fun _ => by cases needsShape c.P e <;> simp

/-- [[kernel-invariants#^sub-cycle]]: no present `sub_of` link lies on a cycle. -/
def SubCycle : Prop := ∀ l ∈ subOfLinks c.P, PS.descends c.P (linkEnds l).2 (linkEnds l).1 = false
def subCycle.check : Bool := (subCycle c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Subtype acyclicity]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^sub-cycle]] {level: proof}
theorem subCycle.check_iff : subCycle.check c = true ↔ SubCycle c := by
  simp only [subCycle.check, subCycle, List.isEmpty_iff, List.filterMap_eq_nil_iff, SubCycle]
  constructor
  · intro h l hl
    cases hc : PS.descends c.P (linkEnds l).2 (linkEnds l).1
    · rfl
    · exfalso
      have hr := h (sccRep c.P (linkEnds l).1)
        ((mem_dedupIds _ _).2 (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, hc⟩, rfl⟩))
      generalize hs : sortIds _ = L at hr
      cases L with
      | nil =>
        rw [sortIds_eq_nil, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hs
        have := hs l (List.mem_filter.2 ⟨hl, hc⟩); simp at this
      | cons _ _ => simp at hr
  · intro h r _
    have : (subOfLinks c.P).filter (fun l => PS.descends c.P (linkEnds l).2 (linkEnds l).1) = [] := by
      rw [List.filter_eq_nil_iff]; intro l hl; simp [h l hl]
    simp [this, sortIds]

/-- [[kernel-invariants#^home]] -/
def Home : Prop := ∀ e ∈ N' c, homeOk c.P e = true
def home.check : Bool := (home c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Home]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^home]] {level: proof}
theorem home.check_iff : home.check c = true ↔ Home c := by
  simp only [home.check, home, violIf_isEmpty, Home, Bool.not_eq_false']

/-- [[kernel-invariants#^home-in-use]]: a retracted context homes no surviving live element. -/
def HomeInUse : Prop := ∀ x ∈ c.C, PS.isContext c.G x = true →
  ∀ y ∈ c.G, y.home = x → y.id ≠ x → y.id ∈ c.C
def homeInUse.check : Bool := (homeInUse c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Home in use]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^home-in-use]] {level: proof}
theorem homeInUse.check_iff : homeInUse.check c = true ↔ HomeInUse c := by
  simp only [homeInUse.check, homeInUse, List.isEmpty_iff, List.filterMap_eq_nil_iff, HomeInUse]
  apply forall_congr'; intro x; apply imp_congr_right; intro _
  cases hx : PS.isContext c.G x
  · simp
  · simp only [ite_true, true_implies]
    split
    · rename_i hs
      simp only [survivors, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hs
      simp only [true_iff]; intro y hy hh hne; have := hs y hy; grind
    · rename_i hs
      simp only [reduceCtorEq, false_iff]; intro h; apply hs
      simp only [survivors, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro y hy; have := h y hy; grind

/-- [[kernel-invariants#^member-type]]: no changed `sub_of` link flips the
Membership family of a link type that has live links. -/
def MemberType : Prop := ∀ s ∈ changedSubOf c,
  frozenBlockers c P.Membership (fun T => c.P.any fun l => l.isLink && l.type == T) s = []
def memberType.check : Bool := (memberType c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Membership types are frozen while in use]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^member-type]] {level: proof}
theorem memberType.check_iff : memberType.check c = true ↔ MemberType c := by
  simp only [memberType.check, memberType, filterMap_isEmpty, MemberType]
  exact forall_congr' fun s => imp_congr_right fun _ => by split <;> simp_all

/-- [[kernel-invariants#^context-type]] -/
def ContextType : Prop := ∀ s ∈ changedSubOf c,
  frozenBlockers c P.Context (fun T => c.P.any (·.type == T)) s = []
def contextType.check : Bool := (contextType c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Context types are frozen while in use]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^context-type]] {level: proof}
theorem contextType.check_iff : contextType.check c = true ↔ ContextType c := by
  simp only [contextType.check, contextType, filterMap_isEmpty, ContextType]
  exact forall_congr' fun s => imp_congr_right fun _ => by split <;> simp_all

/-- [[kernel-invariants#^containment]] -/
def Containment : Prop := ∀ e ∈ N' c, exceeded c.post c.P e = []
def containment.check : Bool := (containment c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Lifetime containment]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^containment]] {level: proof}
theorem containment.check_iff : containment.check c = true ↔ Containment c := by
  simp only [containment.check, containment, violIf_isEmpty, Containment]
  simp

/-- [[kernel-invariants#^type-in-use]]: a retracted type is the type of no
surviving live element and the object of no surviving `domain`/`range` link. -/
def TypeInUse : Prop := ∀ x ∈ c.C, PS.isType c.G x = true →
  ∀ y ∈ c.G, (y.type = x ∨ ((y.type = P.domain ∨ y.type = P.range) ∧ y.object? = some (.ref x))) → y.id ∈ c.C
def typeInUse.check : Bool := (typeInUse c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Type in use]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^type-in-use]] {level: proof}
theorem typeInUse.check_iff : typeInUse.check c = true ↔ TypeInUse c := by
  simp only [typeInUse.check, typeInUse, List.isEmpty_iff, List.filterMap_eq_nil_iff, TypeInUse]
  apply forall_congr'; intro x; apply imp_congr_right; intro _
  cases hx : PS.isType c.G x
  · simp
  · simp only [ite_true, true_implies]
    split
    · rename_i hs
      simp only [survivors, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hs
      simp only [true_iff]; intro y hy hcond; have := hs y hy; grind
    · rename_i hs
      simp only [reduceCtorEq, false_iff]; intro h; apply hs
      simp only [survivors, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro y hy; have := h y hy; grind

/-- [[kernel-invariants#^key-mark]]: no key mark (or its card) changes on a
type that has an instance in any version before the delta, and no key mark
`t → l` is asserted while `l` types a live link that is not a key link. -/
def KeyMark : Prop :=
  (∀ e ∈ N' c, ∀ t, markedType c.P e = some t → markBlocked c e true t = false) ∧
  (∀ e ∈ c.G, e.id ∈ c.C → ∀ t, markedType c.G e = some t → markBlocked c e false t = false)
def keyMark.check : Bool := (keyMark c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Key marks]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^key-mark]] {level: proof}
theorem keyMark.check_iff : keyMark.check c = true ↔ KeyMark c := by
  simp only [keyMark.check, keyMark, List.isEmpty_iff, List.filterMap_eq_nil_iff, List.mem_append, List.mem_map,
    List.mem_filter, KeyMark]
  constructor
  · intro h
    refine ⟨fun e he t ht => ?_, fun e he hc t ht => ?_⟩
    · have := h (e, true, markedType c.P e) (Or.inl ⟨e, he, rfl⟩)
      simp only [ht] at this; split at this
      · simp at this
      · rename_i hn; simpa using hn
    · have := h (e, false, markedType c.G e) (Or.inr ⟨e, ⟨he, by simpa using hc⟩, rfl⟩)
      simp only [ht] at this; split at this
      · simp at this
      · rename_i hn; simpa using hn
  · rintro ⟨h1, h2⟩ p hp
    obtain ⟨e, a, t?⟩ := p
    rcases hp with ⟨e', he, he'⟩ | ⟨e', ⟨he, hc⟩, he'⟩
    · simp only [Prod.mk.injEq] at he'; obtain ⟨rfl, rfl, rfl⟩ := he'
      split
      · rename_i t ht; simp [h1 e' he t ht]
      · rfl
    · simp only [Prod.mk.injEq] at he'; obtain ⟨rfl, rfl, rfl⟩ := he'
      split
      · rename_i t ht; simp [h2 e' he (by simpa using hc) t ht]
      · rfl

/-- [[kernel-invariants#^key-hash]] -/
def KeyHash : Prop := ∀ e ∈ N' c, keyHashOk c.H c.P e = true
def keyHash.check : Bool := (keyHash c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Content-addressed identity]] {level: proof}
-- @tg: verifies:: [[openspec:kernel#Key-link counts]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^key-hash]] {level: proof}
theorem keyHash.check_iff : keyHash.check c = true ↔ KeyHash c := by
  simp only [keyHash.check, keyHash, violIf_isEmpty, KeyHash, Bool.not_eq_false']

/-- [[kernel-invariants#^key-stable]]: key links come and go only with their subject. -/
def KeyStable : Prop :=
  (∀ e ∈ N' c, PS.isKeyLink c.P e = true → ∀ s, e.subject? = some s → s ∈ c.nIds) ∧
  (∀ e ∈ c.G, e.id ∈ c.C → PS.isKeyLink c.G e = true → ∀ s, e.subject? = some s → s ∈ c.C)
def keyStable.check : Bool := (keyStable c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Key stability]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^key-stable]] {level: proof}
theorem keyStable.check_iff : keyStable.check c = true ↔ KeyStable c := by
  simp only [keyStable.check, keyStable, List.isEmpty_iff, List.append_eq_nil_iff, violIf_eq_nil, KeyStable,
    List.mem_filter]
  apply and_congr
  · apply forall_congr'; intro e; apply imp_congr_right; intro _
    cases hk : PS.isKeyLink c.P e <;> cases hs : e.subject? <;> simp [Cand.nIds]
  · constructor
    · intro h e he hc hk s hs
      have := h e ⟨he, by simpa using hc⟩
      simp [hk, hs] at this; exact this
    · rintro h e ⟨he, hc⟩
      cases hk : PS.isKeyLink c.G e <;> cases hs : e.subject? <;> simp
      exact h e he (by simpa using hc) hk _ hs

/-- [[kernel-invariants#^id-collision]]: a content-addressed assert has the
key content of every earlier version of its id. -/
def IdCollision : Prop := ∀ e ∈ N' c, PS.isContentAddressed c.P e = true →
  ∀ v ∈ c.g, v.id = e.id →
    keyContent c.g c.marks (fun l => l.tx.start == v.tx.start) v = keyContent c.post c.marks (fun l => l.tx.start == c.t) e
def idCollision.check : Bool := (idCollision c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Content id collisions are detected]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^id-collision]] {level: proof}
theorem idCollision.check_iff : idCollision.check c = true ↔ IdCollision c := by
  simp only [idCollision.check, idCollision, violIf_isEmpty, IdCollision, Bool.and_eq_false_iff,
    List.any_eq_false, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not]
  apply forall_congr'; intro e; apply imp_congr_right; intro _
  cases PS.isContentAddressed c.P e <;> simp

/-- [[kernel-invariants#^duplicate-id]]: an asserted id is not live (unless
retracted), and is asserted once. -/
def DuplicateId : Prop := ∀ x ∈ dedupIds ((N' c).map (·.id)),
  (c.g.isLive x = true → x ∈ c.C) ∧ ((N' c).filter (·.id == x)).length ≤ 1
def duplicateId.check : Bool := (duplicateId c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Id uniqueness]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^duplicate-id]] {level: proof}
theorem duplicateId.check_iff : duplicateId.check c = true ↔ DuplicateId c := by
  simp only [duplicateId.check, duplicateId, List.isEmpty_iff, violIf_eq_nil, DuplicateId]
  apply forall_congr'; intro x; apply imp_congr_right; intro _
  cases h : c.g.isLive x <;> simp <;> omega

/-- [[kernel-invariants#^no-update]]: a new version keeps the fields of every earlier version. -/
def NoUpdate : Prop := ∀ e ∈ N' c, ∀ v ∈ c.g, v.id = e.id → v.home = e.home ∧ v.type = e.type ∧ v.link = e.link
def noUpdate.check : Bool := (noUpdate c).isEmpty

-- @tg: verifies:: [[openspec:kernel#Re-assertion creates a version]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^no-update]] {level: proof}
theorem noUpdate.check_iff : noUpdate.check c = true ↔ NoUpdate c := by
  simp only [noUpdate.check, noUpdate, List.isEmpty_iff, violIf_eq_nil, NoUpdate, List.any_eq_false]
  apply forall_congr'; intro e; apply imp_congr_right; intro _
  apply forall_congr'; intro v; apply imp_congr_right; intro _
  constructor
  · intro h hid; have := h; grind
  · intro h; have := h; grind

/-- All the kernel rules hold for the candidate. -/
def AllHold : Prop :=
  UnknownId c ∧ Malformed c ∧ DanglingRef c ∧ IdKind c ∧ Layer_ c ∧ Prelude_ c ∧ MetaShape c ∧
  SubCycle c ∧ Home c ∧ HomeInUse c ∧ MemberType c ∧ ContextType c ∧ Containment c ∧ TypeInUse c ∧
  KeyMark c ∧ KeyHash c ∧ KeyStable c ∧ IdCollision c ∧ DuplicateId c ∧ NoUpdate c

theorem dedupAdj_eq_nil {α : Type} [DecidableEq α] : ∀ l : List α, dedupAdj l = [] ↔ l = []
  | [] => by simp [dedupAdj]
  | [a] => by simp [dedupAdj]
  | a :: b :: rest => by
    simp only [dedupAdj, reduceCtorEq, iff_false]
    split
    · intro h; exact absurd ((dedupAdj_eq_nil (b :: rest)).1 h) (by simp)
    · simp

theorem sortViolations_eq_nil (vs : List Violation) : sortViolations vs = [] ↔ vs = [] := by
  simp only [sortViolations, dedupAdj_eq_nil]
  rw [← List.length_eq_zero_iff, (List.mergeSort_perm vs _).length_eq, List.length_eq_zero_iff]

-- @tg: verifies:: [[kernel-invariants#^violations]] {level: proof}
/-- The commit accepts exactly when every rule holds. -/
theorem all_eq_nil_iff : all c = [] ↔ AllHold c := by
  simp only [all, sortViolations_eq_nil, List.append_eq_nil_iff, AllHold]
  have e (f : Cand → List Violation) (P : Prop) (h : (f c).isEmpty = true ↔ P) : f c = [] ↔ P := by
    rw [← h]; simp
  rw [e _ _ (unknownId.check_iff c), e _ _ (malformed.check_iff c), e _ _ (danglingRef.check_iff c),
    e _ _ (idKind.check_iff c), e _ _ (layer.check_iff c), e _ _ (prelude.check_iff c),
    e _ _ (metaShape.check_iff c), e _ _ (subCycle.check_iff c), e _ _ (home.check_iff c),
    e _ _ (homeInUse.check_iff c), e _ _ (memberType.check_iff c), e _ _ (contextType.check_iff c),
    e _ _ (containment.check_iff c), e _ _ (typeInUse.check_iff c), e _ _ (keyMark.check_iff c),
    e _ _ (keyHash.check_iff c), e _ _ (keyStable.check_iff c), e _ _ (idCollision.check_iff c),
    e _ _ (duplicateId.check_iff c), e _ _ (noUpdate.check_iff c)]
  simp only [and_assoc]

end Rules

end Metastrudel
