import Metastrudel.Typing
import Metastrudel.Cascade

/-!
# Affected contexts and the FastChecker

Design D5 and D8 of `add-typing`: the touched Elements of a candidate, the
affected Contexts and Signatures (`affected`, five clauses, clause 5 with the
downward closure `Δ↓`), `refTouched`, the FastChecker `fastCheck`, the full
check `fullCheck` and `fastCheckAfter` ([[tg.md/adr/0080-checker-lifetime-per-store]]),
the deferred External Obligations, `commitChecked`, runs over mixed
Checkers, and their laws.

`affected_complete` is the one tracked exception of this module (task 6.3): its
proof follows every rule's dependencies through the five clauses. It is
checked on every scenario below (`completeOn`), and every other law here is
proved from it or without it.
-/
namespace Metastrudel

/-- A candidate as `mkCand` builds it: the graph before with the cascade
closed at `c.t`, plus the asserts. The laws below hold for such candidates. -/
def Cand.Shaped (c : Cand) : Prop := c.post = c.g.map (closeAt c.C c.t) ++ c.N

namespace Typing

/-! ## Touched elements -/

/-- The touched Elements of a candidate: its asserts `c.N` and the live
versions of the ids it retracts, cascade included (`c.C`). -/
def touched (c : Cand) : List Element := c.N ++ c.G.filter fun e => c.C.contains e.id

theorem mkCand_shaped (H : Bytes → Bytes) (g : Graph) (d : Delta) (t : Timestamp) :
    (mkCand H g d t).Shaped := mkCand_post H g d t

/-! ## Affected contexts (design D5) -/

/-- The Contexts `x` is a Member of in `S`: its home, and the subject of every
Membership Link to it (the witnesses of `memberB`). -/
def memberOf (S : List Element) (x : Id) : List Id :=
  (match PS.find S x with | some e => [e.home] | none => []) ++
  S.filterMap fun l => match l.link with
    | some (m, .ref y) => if y == x && PS.isMembershipType S l.type && PS.has S x then some m else none
    | _ => none

/-- Clause 1: every Context a touched Element is a Member of. -/
def clause1 (c : Cand) (S : List Element) : List Id := (touched c).flatMap fun e => memberOf S e.id

/-- Clause 2: the subject of every touched Link whose type descends from Membership. -/
def clause2 (c : Cand) (S : List Element) : List Id :=
  (touched c).filterMap fun e => if PS.isMembershipType S e.type then e.subject? else none

/-- Clause 3: the subject of every touched `conforms_to` Link, and of the
`conforms_to` Link every touched Binding hangs on. -/
def clause3 (c : Cand) (S : List Element) : List Id :=
  (touched c).filterMap fun e =>
    if e.type == P.conforms_to then e.subject?
    else if isParam S e.type then (e.subject?.bind (PS.find S)).bind (·.subject?)
    else none

/-- `Sig0`: the Signatures among clauses 1–3, and the subjects of touched `extends` Links. -/
def sig0 (c : Cand) (S : List Element) : List Id :=
  (clause1 c S ++ clause2 c S ++ clause3 c S).filter (isSignatureB S) ++
  (touched c).filterMap fun e => if e.type == P.extends_ then e.subject? else none

/-- Clause 4: every Signature whose closure meets `Sig0`, and every Context conforming to one. -/
def clause4 (c : Cand) (S : List Element) : List Id :=
  let s0 := sig0 c S
  let sigs := (signatures S).filter fun s' => (closure S s').any s0.contains
  sigs ++ (closedContexts S).filter fun M => (conformances S M).any fun cs => sigs.contains cs.2

/-- A predicate Link type: one of the five, or M6's `external`. -/
def isPredLinkType (t : Id) : Bool := predicateLinkTypes.contains t || t == extLinkType

/-- `Δ`: both endpoints of every touched `sub_of` or `refines` Link, and the
subject of every touched predicate Link. -/
def delta5 (c : Cand) : List Id :=
  (touched c).flatMap fun e =>
    if e.type == P.sub_of || e.type == P.refines then
      match e.link with | some (a, .ref b) => [a, b] | some (a, _) => [a] | none => []
    else if isPredLinkType e.type then e.subject?.toList else []

/-- The edges `Δ` is closed downward along: present `refines` Links, and
present `sub_of` Links whose object is a refined type. -/
def downEdges (S : List Element) : List (Id × Id) :=
  refinesEdges S ++ (PS.subOfEdges S).filter fun p => (baseOf S p.2).isSome

/-- `Δ↓`: every type that reaches a member of `Δ` along `downEdges`. -/
def deltaDown (c : Cand) (S : List Element) : List Id :=
  let es := (downEdges S).map fun p => (p.2, p.1)
  PS.reachFrom es (es.length + 1) (delta5 c) (delta5 c)

/-- `U`: every type at or above a member of `Δ↓` (order `≤`). -/
def upSet (c : Cand) (S : List Element) : List Id :=
  let d := deltaDown c S
  PS.reachFrom (ordEdges S) ((ordEdges S).length + 1) d d

/-- The link types and types a rule table names. -/
def tableNames (T : Table) : List Id :=
  T.rules.flatMap (fun r => r.lt :: (namedType r).toList) ++ T.memberCards.map (·.type)

/-- What a closed Context's judgment reads types of: its rule table, its
allowed types and its Binding objects (`allowed` holds both). -/
def contextNames (S : List Element) (M : Id) : List Id :=
  tableNames (table S M) ++ (conformances S M).flatMap fun cs => allowed S M cs.1

/-- What a Signature's judgment reads types of: its closure's rules and member types. -/
def sigNames (S : List Element) (s : Id) : List Id :=
  tableNames (ownTable S s) ++ (closure S s).flatMap fun s' => (decodeSig S s').types

/-- Clause 5: every closed Context and Signature whose names meet `U`. -/
def clause5 (c : Cand) (S : List Element) : List Id :=
  let U := upSet c S
  if U.isEmpty then [] else
  (closedContexts S).filter (fun M => (contextNames S M).any U.contains) ++
  (signatures S).filter (fun s => (sigNames S s).any U.contains)

/-- The five clauses, read in one present set. -/
def affectedIn (c : Cand) (S : List Element) : List Id :=
  clause1 c S ++ clause2 c S ++ clause3 c S ++ clause4 c S ++ clause5 c S

-- @tg: implements:: [[decisions#Affected contexts]]
/-- The Contexts and Signatures whose judgment the candidate can change, read
before (`c.G`) and after (`c.P`), sorted and without duplicates (design D5). -/
def affected (c : Cand) : List Id := sortIds (affectedIn c c.G ++ affectedIn c c.P)

/-- A link type the `refinement` rule reads: `refines`, `sub_of` or a predicate Link type. -/
def refLinkType (t : Id) : Bool := t == P.refines || t == P.sub_of || isPredLinkType t

/-- The candidate touches what `refinement` or `refined-instance` reads: a
`refines`, `sub_of` or predicate Link, or an Element whose declared type is a
Primitive or a refined type (before or after). -/
def refTouched (c : Cand) : Bool :=
  (touched c).any fun e =>
    refLinkType e.type || isPrimitive e.type || (baseOf c.G e.type).isSome || (baseOf c.P e.type).isSome

/-! ## The FastChecker (design D5, D8) -/

/-- The judgment of `m` in `S`: its Context violations if it is closed, and
its Signature violations if it is a Signature. -/
def judged (S : List Element) (m : Id) : List Violation :=
  (if closedB S m then contextViolations holdsAll S m else []) ++
  (if isSignatureB S m then sigViolations S m else [])

/-- `m` is judged clean in `S`. -/
def Judged (S : List Element) (m : Id) : Prop := judged S m = []

/-- The FastChecker: the affected Contexts and Signatures, and the
refinements when the candidate touches them. -/
def fastCheck (c : Cand) : List Violation :=
  sortViolations ((affected c).flatMap (judged c.P) ++
    (if refTouched c then refinementViolations c.P else []))

/-- Every closed Context, Signature and refinement of a present set. -/
def fullCheckS (S : List Element) : List Violation :=
  sortViolations ((closedContexts S ++ signatures S).flatMap (judged S) ++ refinementViolations S)

/-- Every closed Context, every Signature and every refinement of `c.P` (a full `TypedWF` check). -/
def fullCheck (c : Cand) : List Violation := fullCheckS c.P

/-- ADR 0080: the affected set is enough only after a commit made by the FastChecker. -/
def fastCheckAfter (last : Option String) (c : Cand) : List Violation :=
  if last = some "fast" then fastCheck c else fullCheck c

/-- A sort key for Obligations (its fields in order). -/
def Obligation.key (o : Obligation) : List Int :=
  [(o.pred.raw : Int), (match o.mode with | .commit _ => 0 | .offline _ => 1),
   (match o.mode with | .commit b | .offline b => (b : Int)),
   o.ctx.raw, o.carrier.raw, o.refined.raw] ++ termK o.subject

/-- The External Obligations the typing of the affected closed Contexts met
while `fastCheck` judged them, sorted and without duplicates (design D8). -/
def deferred (c : Cand) : List Obligation :=
  dedupAdj ((((affected c).filter (closedB c.P)).flatMap (contextObligations c.P)).mergeSort
    fun a b => decide (a.key ≤ b.key))

/-! ## Commit with a Checker (design D8) -/

/-- Commit `d` on `g`: kernel violations first; then the Checker `chk` on the
kernel-clean candidate; then apply as `commit` does. -/
def commitChecked (chk : Cand → List Violation) (H : Bytes → Bytes) (g : Graph) (d : Delta)
    (clock : Timestamp) : Except (List Violation) (Graph × CommitResult) :=
  let t := txTime g clock
  let c := mkCand H g d t
  match Rules.all c with
  | _ :: _ => .error (Rules.all c)
  | [] =>
    match chk c with
    | _ :: _ => .error (chk c)
    | [] =>
      if c.N.isEmpty && c.C.isEmpty then .ok (g, ⟨g.lastTx, [], [], c.noops⟩)
      else .ok (c.post, ⟨t, sortIds (c.N.map (·.id)), c.C, c.noops⟩)

/-- One commit of a run, with the name of the Checker that made the last
commit: the FastChecker (`fastCheckAfter`), or any other named Checker. -/
inductive RunStep (H : Bytes → Bytes) : Graph × Option String → Graph × Option String → Prop
  | fast {g g' : Graph} {last : Option String} {d : Delta} {clock : Timestamp} {r : CommitResult} :
      commitChecked (fastCheckAfter last) H g d clock = .ok (g', r) → RunStep H (g, last) (g', some "fast")
  | other {g g' : Graph} {last : Option String} {d : Delta} {clock : Timestamp} {r : CommitResult}
      {chk : Cand → List Violation} {name : String} :
      commitChecked chk H g d clock = .ok (g', r) → name ≠ "fast" → RunStep H (g, last) (g', some name)

/-- The states a store reaches from its initial graph `base` (the prelude and the
shipped vocabulary), whatever Checkers its commits used. -/
inductive RunReachable (H : Bytes → Bytes) : Graph × Option String → Prop
  | init : RunReachable H (base, none)
  | step {s s' : Graph × Option String} : RunReachable H s → RunStep H s s' → RunReachable H s'

/-! ## Generic lemmas -/

theorem mem_violIf {α} {l : List α} {b : α → Bool} {f : α → Violation} {v : Violation}
    (h : v ∈ violIf l b f) : ∃ x ∈ l, v = f x := by
  simp only [violIf, List.mem_filterMap] at h
  obtain ⟨x, hx, h⟩ := h
  split at h
  · exact ⟨x, hx, (Option.some.inj h).symm⟩
  · cases h

theorem mem_dedupAdj {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α), x ∈ dedupAdj l → x ∈ l
  | [], x, h => by simp [dedupAdj] at h
  | [a], x, h => by simpa [dedupAdj] using h
  | a :: b :: rest, x, h => by
    simp only [dedupAdj] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupAdj (b :: rest) x h)
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (mem_dedupAdj (b :: rest) x h)

theorem mem_sortViolations {vs : List Violation} {v : Violation} (h : v ∈ sortViolations vs) : v ∈ vs :=
  (List.mergeSort_perm vs _).mem_iff.1 (mem_dedupAdj _ _ h)

/-- A FastChecker violation with Context `ctx`. -/
def TvAt (ctx : Option Id) (v : Violation) : Prop :=
  v.source = .checker "fast" ∧ (∃ r, v.rule = .typing r) ∧ v.context = ctx

theorem tvAt_violIf {α} {ctx : Option Id} {l : List α} {b : α → Bool} {f : α → Violation}
    (hf : ∀ x, TvAt ctx (f x)) : ∀ v ∈ violIf l b f, TvAt ctx v := by
  intro v hv; obtain ⟨x, -, rfl⟩ := mem_violIf hv; exact hf x

theorem contextViolations_tv {ext : ExtJudge} {S : List Element} {M : Id} :
    ∀ v ∈ contextViolations ext S M, TvAt (some M) v := by
  simp only [contextViolations, ruleConflict.violations, ruleConflict.violationsT, domain.violations,
    domain.violationsT, range.violations, range.violationsT, card.violations, card.violationsT,
    memberCard.violations, memberCard.violationsT, binding.violations, allowedType.violations,
    List.forall_mem_append]
  and_intros <;> exact tvAt_violIf fun _ => ⟨rfl, ⟨_, rfl⟩, rfl⟩

theorem sigViolations_tv {S : List Element} {s : Id} : ∀ v ∈ sigViolations S s, TvAt (some s) v := by
  simp only [sigViolations, ruleConflict.sigViolations, ruleConflict.violationsT,
    foreignParameter.violations, List.forall_mem_append]
  and_intros <;> exact tvAt_violIf fun _ => ⟨rfl, ⟨_, rfl⟩, rfl⟩

theorem refinementViolations_tv {S : List Element} : ∀ v ∈ refinementViolations S, TvAt none v := by
  simp only [refinementViolations, refinement.violations, refinedInstance.violations,
    List.forall_mem_append]
  and_intros <;> exact tvAt_violIf fun _ => ⟨rfl, ⟨_, rfl⟩, rfl⟩

theorem judged_tv {S : List Element} {m : Id} {v : Violation} (h : v ∈ judged S m) :
    TvAt (some m) v ∧ (closedB S m = true ∨ isSignatureB S m = true) := by
  simp only [judged, List.mem_append] at h
  rcases h with h | h
  · split at h
    · exact ⟨contextViolations_tv v h, .inl ‹_›⟩
    · cases h
  · split at h
    · exact ⟨sigViolations_tv v h, .inr ‹_›⟩
    · cases h

theorem closedB_mem {S : List Element} {M : Id} (h : closedB S M = true) : M ∈ closedContexts S := by
  simp only [closedB, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at h
  obtain ⟨⟨c, s⟩, hcs⟩ := h
  obtain ⟨e, he, -, ht, hl⟩ := (mem_conformances S M c s).1 hcs
  simp only [closedContexts, mem_dedupIds, List.mem_filterMap]
  exact ⟨e, he, by simp [ht, hl]⟩

theorem isSignatureB_mem {S : List Element} {s : Id} (h : isSignatureB S s = true) : s ∈ signatures S := by
  simp only [isSignatureB, PS.typeIs, PS.typeOf, beq_iff_eq] at h
  cases hf : PS.find S s with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    simp only [signatures, mem_dedupIds, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨e, ⟨find_mem hf, h⟩, PS.find_id hf⟩

theorem judged_nil_of {S : List Element} {m : Id} (h1 : m ∉ closedContexts S) (h2 : m ∉ signatures S) :
    judged S m = [] := by
  have a : closedB S m = false := by
    cases hc : closedB S m
    · rfl
    · exact absurd (closedB_mem hc) h1
  have b : isSignatureB S m = false := by
    cases hc : isSignatureB S m
    · rfl
    · exact absurd (isSignatureB_mem hc) h2
  simp [judged, a, b]

theorem refinementsOk_iff_nil {S : List Element} : RefinementsOk S ↔ refinementViolations S = [] := by
  rw [← refinementsOk_check_iff, refinementsOkB, List.isEmpty_iff]

/-- `TypedWF` is the judgment of every `m` and of the refinements. -/
theorem typedWF_iff_judged {S : List Element} :
    TypedWF holdsAll S ↔ (∀ m, Judged S m) ∧ refinementViolations S = [] := by
  rw [← refinementsOk_iff_nil]
  constructor
  · rintro ⟨hc, hs, hr⟩
    refine ⟨fun m => ?_, hr⟩
    simp only [Judged, judged, List.append_eq_nil_iff]
    constructor
    · split
      · rename_i h
        have := conforms_check_iff.2 (hc m h); rwa [conformsB, List.isEmpty_iff] at this
      · rfl
    · split
      · rename_i h
        have := sigConsistent_check_iff.2 (hs m h); rwa [sigConsistentB, List.isEmpty_iff] at this
      · rfl
  · rintro ⟨hj, hr⟩
    refine ⟨fun M hM => ?_, fun s hs => ?_, hr⟩
    · have := hj M; simp only [Judged, judged, hM, ite_true, List.append_eq_nil_iff] at this
      exact conforms_check_iff.1 (by rw [conformsB, List.isEmpty_iff]; exact this.1)
    · have := hj s; simp only [Judged, judged, hs, ite_true, List.append_eq_nil_iff] at this
      exact sigConsistent_check_iff.1 (by rw [sigConsistentB, List.isEmpty_iff]; exact this.2)

theorem fullCheckS_iff {S : List Element} : fullCheckS S = [] ↔ TypedWF holdsAll S := by
  rw [typedWF_iff_judged, fullCheckS, Rules.sortViolations_eq_nil, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  apply and_congr_left'
  constructor
  · intro h m
    by_cases h1 : m ∈ closedContexts S
    · exact h m (List.mem_append_left _ h1)
    by_cases h2 : m ∈ signatures S
    · exact h m (List.mem_append_right _ h2)
    exact judged_nil_of h1 h2
  · intro h m _; exact h m

/-- `fastCheck` is empty exactly when every affected `m` is judged clean, and
the refinements are when the candidate touches them. -/
theorem fastCheck_nil_iff {c : Cand} :
    fastCheck c = [] ↔ (∀ m ∈ affected c, Judged c.P m) ∧ (refTouched c = true → RefinementsOk c.P) := by
  rw [fastCheck, Rules.sortViolations_eq_nil, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  apply and_congr Iff.rfl
  cases refTouched c <;> simp [refinementsOk_iff_nil]

/-! ## Laws (design D5, D8) -/

-- @tg: verifies:: [[openspec:typing#Full check after another checker's commit]] {level: proof}
theorem fullcheck_iff {c : Cand} : fullCheck c = [] ↔ TypedWF holdsAll c.P := fullCheckS_iff

-- @tg: verifies:: [[openspec:typing#FastChecker verdict]] {level: proof}
theorem fastcheck_sound {c : Cand} :
    fastCheck c = [] → (∀ m ∈ affected c, Judged c.P m) ∧ (refTouched c = true → RefinementsOk c.P) :=
  fastCheck_nil_iff.1

-- @tg: verifies:: [[openspec:typing#FastChecker verdict]] {level: proof}
theorem fastcheck_exact {c : Cand} :
    (∀ m ∈ affected c, Judged c.P m) ∧ (refTouched c = true → RefinementsOk c.P) → fastCheck c = [] :=
  fastCheck_nil_iff.2

theorem mem_fastCheck {c : Cand} {v : Violation} (h : v ∈ fastCheck c) :
    (∃ m ∈ affected c, v ∈ judged c.P m) ∨ v ∈ refinementViolations c.P := by
  have h := mem_sortViolations h
  simp only [List.mem_append, List.mem_flatMap] at h
  rcases h with h | h
  · exact .inl h
  · split at h
    · exact .inr h
    · cases h

-- @tg: verifies:: [[openspec:typing#Typing violations]] {level: proof}
/-- Every FastChecker violation has source `checker "fast"` and a typing rule id. -/
theorem fastcheck_source {c : Cand} {v : Violation} (h : v ∈ fastCheck c) :
    v.source = .checker "fast" ∧ ∃ r, v.rule = .typing r := by
  rcases mem_fastCheck h with ⟨m, -, hm⟩ | hr
  · exact ⟨(judged_tv hm).1.1, (judged_tv hm).1.2.1⟩
  · exact ⟨(refinementViolations_tv v hr).1, (refinementViolations_tv v hr).2.1⟩

-- @tg: verifies:: [[openspec:typing#Closed contexts are the only typed contexts]] {level: proof}
/-- The FastChecker reports nothing in an open Context that is not a Signature. -/
theorem fastcheck_open_silent {c : Cand} {v : Violation} (h : v ∈ fastCheck c) :
    v.context = none ∨ ∃ m, v.context = some m ∧ (closedB c.P m = true ∨ isSignatureB c.P m = true) := by
  rcases mem_fastCheck h with ⟨m, -, hm⟩ | hr
  · exact .inr ⟨m, (judged_tv hm).1.2.2, (judged_tv hm).2⟩
  · exact .inl (refinementViolations_tv v hr).2.2

/-! ### Refinements untouched -/

theorem filterMap_filter_of {α β} (l : List α) (q : α → Bool) (f : α → Option β)
    (h : ∀ x, q x = false → f x = none) : (l.filter q).filterMap f = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hq : q a = true
    · rw [List.filter_cons_of_pos hq, List.filterMap_cons, List.filterMap_cons, ih]
    · rw [List.filter_cons_of_neg hq, List.filterMap_cons, h a (by simpa using hq), ih]

theorem all_filter_of {α} (l : List α) (q : α → Bool) (f : α → Bool)
    (h : ∀ x, q x = false → f x = true) : (l.filter q).all f = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hq : q a
    · simp [ih, h a hq]
    · simp [ih]

/-- The live set after a shaped candidate: the survivors of the live set
before, then the live asserts. -/
theorem shaped_P {c : Cand} (hc : c.Shaped) :
    c.P = c.G.filter (fun e => !c.C.contains e.id) ++ c.N.filter (·.live) := by
  rw [Cand.P, hc, Graph.liveSet, List.filter_append, Cand.G, Graph.liveSet, List.filter_filter]
  congr 1
  rw [List.filter_map]
  have hp : ∀ e, ((fun x : Element => x.live) ∘ closeAt c.C c.t) e = (!c.C.contains e.id && e.live) := by
    intro e
    simp only [Function.comp, closeAt]
    cases h1 : e.live <;> cases h2 : c.C.contains e.id <;> simp [Element.live, Interval.isOpen] at * <;>
      simp_all
  rw [List.filter_congr (fun e _ => hp e)]
  conv => rhs; rw [← List.map_id (List.filter _ _)]
  apply List.map_congr_left
  intro e he
  have := (List.mem_filter.1 he).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  have hn : e.id ∉ c.C := by simpa using this.1
  simp [closeAt, hn]

/-- A filter that no touched Element passes is the same before and after. -/
theorem filter_untouched {c : Cand} (hc : c.Shaped) (q : Element → Bool)
    (h : ∀ e ∈ touched c, q e = false) : c.P.filter q = c.G.filter q := by
  rw [shaped_P hc, List.filter_append, List.filter_filter]
  have h2 : (c.N.filter (·.live)).filter q = [] := by
    rw [List.filter_eq_nil_iff]; intro e he
    have := h e (List.mem_append_left _ (List.mem_filter.1 he).1); simp [this]
  rw [h2, List.append_nil]
  apply List.filter_congr; intro e he
  cases hC : c.C.contains e.id
  · simp
  · have := h e (List.mem_append_right _ (List.mem_filter.2 ⟨he, hC⟩)); simp [this]

theorem baseOf_congr {S S' : List Element} (h : refinesEdges S = refinesEdges S') : baseOf S = baseOf S' := by
  funext r; unfold baseOf bases reachRefines; rw [h]

/-- The Elements `refinement` reads: Links of a type `refLinkType` names. -/
def refRel (e : Element) : Bool := refLinkType e.type

theorem refinesEdges_rel (S : List Element) : refinesEdges (S.filter refRel) = refinesEdges S := by
  apply filterMap_filter_of; intro e he
  have : e.type ≠ P.refines := by
    intro h; simp [refRel, refLinkType, h] at he
  simp [this]

theorem subOfEdges_rel (S : List Element) : PS.subOfEdges (S.filter refRel) = PS.subOfEdges S := by
  apply filterMap_filter_of; intro e he
  have : (e.type == P.sub_of) = false := by
    simp only [refRel, refLinkType, Bool.or_eq_false_iff] at he; exact he.1.2
  simp [this]

theorem refSubjects_rel (S : List Element) : refSubjects (S.filter refRel) = refSubjects S := by
  simp only [refSubjects]; congr 1
  apply filterMap_filter_of; intro e he
  simp only [refRel, refLinkType, isPredLinkType, Bool.or_eq_false_iff] at he
  have hp : e.type ∉ predicateLinkTypes := by simpa using he.2.1
  simp [he.1.1, hp, he.2.2]

theorem fitsB_rel (S : List Element) (r p : Id) : fitsB (S.filter refRel) r p = fitsB S r p := by
  simp only [fitsB]
  apply all_filter_of; intro e he
  simp only [refRel, refLinkType, isPredLinkType, Bool.or_eq_false_iff] at he
  have hp : e.type ∉ predicateLinkTypes := by simpa using he.2.1
  simp only [predicateLinkTypes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  simp [h1, h2, h3, h4, h5]

theorem refinement_rel (S : List Element) :
    refinement.violations (S.filter refRel) = refinement.violations S := by
  have he := refinesEdges_rel S
  have hb := baseOf_congr he
  simp only [refinement.violations, refOkB, subOfOkB, refSubjects_rel, subOfEdges_rel, fitsB_rel, hb,
    bases, reachRefines, he]

-- @tg: verifies:: [[openspec:typing#Affected contexts]] {level: proof}
/-- A candidate that touches no `refines`, `sub_of` or predicate Link, and no
Element of a Primitive or refined type, leaves the refinement violations as they were. -/
theorem refinement_untouched {c : Cand} (hc : c.Shaped) (h : ¬ refTouched c = true) :
    refinementViolations c.G = refinementViolations c.P := by
  simp only [refTouched, List.any_eq_true, not_exists, not_and, Bool.or_eq_true, not_or,
    Bool.not_eq_true] at h
  have hrel : c.P.filter refRel = c.G.filter refRel :=
    filter_untouched hc _ fun e he => (h e he).1.1.1
  have he : refinesEdges c.G = refinesEdges c.P := by
    rw [← refinesEdges_rel c.G, ← refinesEdges_rel c.P, hrel]
  have hb : baseOf c.P = baseOf c.G := (baseOf_congr he).symm
  have hr : refinement.violations c.G = refinement.violations c.P := by
    rw [← refinement_rel c.G, ← refinement_rel c.P, hrel]
  simp only [refinementViolations, hr, refinedInstance.violations, hb]
  congr 1
  have hq := filter_untouched hc (fun e => isPrimitive e.type || (baseOf c.G e.type).isSome)
    fun e he => by simp [(h e he).1.1.2, (h e he).1.2]
  simp only [violIf]
  rw [← filterMap_filter_of c.G (fun e => isPrimitive e.type || (baseOf c.G e.type).isSome),
    ← filterMap_filter_of c.P (fun e => isPrimitive e.type || (baseOf c.G e.type).isSome), hq]
  · intro x hx; simp [hx]
  · intro x hx; simp [hx]

-- Tracked exception: states [[openspec:typing#Affected contexts]]; no `verifies` edge until proved.
-- Task 6.3 allows it for this theorem only; the baseline file in `lean/` counts it. The proof
-- follows every typing rule's dependencies through the five clauses of design D5.
-- Checked on every scenario of this module by `Fx.completeOn`.
/-- Outside the affected set, the judgment of a kernel-clean candidate does not change. -/
theorem affected_complete {c : Cand} {m : Id} (hk : Rules.all c = []) (hwf : WF c.H c.g) (hc : c.Shaped)
    (h : m ∉ affected c) : judged c.G m = judged c.P m := by
  sorry

-- @tg: verifies:: [[openspec:typing#FastChecker verdict]] {level: proof}
/-- On a typed-well-formed graph, the FastChecker accepts exactly when the graph
after the delta is typed-well-formed. -/
theorem fastcheck_preserves_typedwf {c : Cand} (hk : Rules.all c = []) (hwf : WF c.H c.g) (hc : c.Shaped)
    (hG : TypedWF holdsAll c.G) : fastCheck c = [] ↔ TypedWF holdsAll c.P := by
  have hG' := typedWF_iff_judged.1 hG
  constructor
  · intro h
    have hs := fastcheck_sound h
    refine typedWF_iff_judged.2 ⟨fun m => ?_, ?_⟩
    · by_cases hm : m ∈ affected c
      · exact hs.1 m hm
      · unfold Judged; rw [← affected_complete hk hwf hc hm]; exact hG'.1 m
    · cases hr : refTouched c
      · rw [← refinement_untouched hc (by simp [hr])]; exact hG'.2
      · exact refinementsOk_iff_nil.1 (hs.2 hr)
  · intro hP
    have hP' := typedWF_iff_judged.1 hP
    exact fastcheck_exact ⟨fun m _ => hP'.1 m, fun _ => refinementsOk_iff_nil.2 hP'.2⟩

theorem mem_contextObligations_ctx {S : List Element} {M : Id} {o : Obligation}
    (h : o ∈ contextObligations S M) : o.ctx = M := by
  have tm : ∀ k t T, o ∈ termObligations S M k t T → o.ctx = M := by
    intro k t T ht
    cases t with
    | ref _ => simp [termObligations] at ht
    | val v =>
      simp only [termObligations, List.mem_flatMap, List.mem_filterMap] at ht
      obtain ⟨_, -, p, -, hp⟩ := ht
      split at hp
      · cases hp; rfl
      · cases hp
  simp only [contextObligations, List.mem_eraseDups, List.mem_flatMap] at h
  obtain ⟨p, -, hp⟩ := h
  split at hp
  · split at hp
    · simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · split at hp
        · exact tm _ _ _ hp
        · cases hp
      · split at hp
        · exact tm _ _ _ hp
        · cases hp
    · cases hp
  · cases hp

-- @tg: verifies:: [[openspec:typing#External refinements without an ElpiChecker]] {level: proof}
/-- Every deferred Obligation belongs to an affected closed Context. -/
theorem deferred_sound {c : Cand} {o : Obligation} (h : o ∈ deferred c) :
    o.ctx ∈ affected c ∧ closedB c.P o.ctx = true := by
  have h := (List.mergeSort_perm _ _).mem_iff.1 (mem_dedupAdj _ _ h)
  simp only [List.mem_flatMap, List.mem_filter] at h
  obtain ⟨m, ⟨hm, hc⟩, ho⟩ := h
  rw [mem_contextObligations_ctx ho]; exact ⟨hm, hc⟩

/-! ### Commits and runs -/

-- @tg: verifies:: [[openspec:typing#Typing violations]] {level: proof}
/-- The Checker runs only on a kernel-clean candidate: kernel violations come alone. -/
theorem commitChecked_kernel_first {chk : Cand → List Violation} {H : Bytes → Bytes} {g : Graph}
    {d : Delta} {clock : Timestamp} (h : Rules.all (mkCand H g d (txTime g clock)) ≠ []) :
    commitChecked chk H g d clock = .error (Rules.all (mkCand H g d (txTime g clock))) := by
  unfold commitChecked
  simp only
  split
  · rfl
  · rename_i hn; exact absurd hn h

/-- With a Checker that reports nothing, `commitChecked` is `commit`. -/
theorem commitChecked_nil : commitChecked (fun _ => []) = commit := by
  funext H g d clock
  rfl

theorem commitChecked_ok {chk : Cand → List Violation} {H : Bytes → Bytes} {g g' : Graph} {d : Delta}
    {clock : Timestamp} {r : CommitResult} (h : commitChecked chk H g d clock = .ok (g', r)) :
    Rules.all (mkCand H g d (txTime g clock)) = [] ∧ chk (mkCand H g d (txTime g clock)) = [] ∧
      commit H g d clock = .ok (g', r) ∧ g'.liveSet = (mkCand H g d (txTime g clock)).P := by
  unfold commitChecked at h
  simp only at h
  split at h
  · cases h
  · rename_i hk
    split at h
    · cases h
    · rename_i hc
      refine ⟨hk, hc, ?_, ?_⟩
      · unfold commit; simp only; rw [hk]; exact h
      · split at h
        · rename_i hNC
          simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hNC
          rw [Cand.P, mkCand_post, hNC.1, hNC.2]
          have hid : closeAt [] (txTime g clock) = id := by funext e; simp [closeAt]
          rw [hid, List.map_id, List.append_nil]
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
          rfl

theorem prelude_all_ids : prelude.all (fun e => isPreludeId e.id) = true := by decide +kernel

/-- The prelude is well-formed whatever the hash: it has no content-addressed Element. -/
theorem prelude_wf_any (H : Bytes → Bytes) : WF H prelude := by
  have h := prelude_wf
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun e he => ?_, h4, h5⟩
  have hp : isPreludeId e.id = true :=
    List.all_eq_true.1 prelude_all_ids e (List.mem_filter.1 he).1
  have := h3 e he
  simp only [wfEl, hp, Bool.true_or, Bool.and_true] at this ⊢
  exact this

theorem prelude_fullCheck : fullCheckS (Graph.liveSet prelude) = [] := by decide +kernel

-- @tg: verifies:: [[openspec:typing#Reachable graphs are typed-well-formed]] {level: proof}
/-- The prelude is typed-well-formed (by decision). -/
theorem prelude_typedwf : TypedWF holdsAll (Graph.liveSet prelude) := fullCheckS_iff.1 prelude_fullCheck

/-- No live Element of the initial graph is a content-addressed Atom or a key Link,
so its key-hash check does not read the hash. -/
theorem base_no_keys : (Graph.liveSet base).all (fun e =>
    !(e.isAtom && !(PS.marks (Graph.liveSet base) e.type).isEmpty) &&
    !PS.isKeyLink (Graph.liveSet base) e) = true := by decide +kernel

theorem keyHashOk_base (H H' : Bytes → Bytes) {e : Element} (he : e ∈ Graph.liveSet base) :
    Rules.keyHashOk H (Graph.liveSet base) e = Rules.keyHashOk H' (Graph.liveSet base) e := by
  have h := List.all_eq_true.1 base_no_keys e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [Rules.keyHashOk, h.1, h.2, Bool.false_eq_true, ite_false]

/-- The initial graph is well-formed whatever the hash. -/
theorem base_wf_any (H : Bytes → Bytes) : WF H base := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := base_wf
  refine ⟨h1, h2, fun e he => ?_, h4, h5⟩
  have := h3 e he
  simp only [wfEl] at this ⊢
  rw [keyHashOk_base H blake3 he]; exact this

theorem base_fullCheck : fullCheckS (Graph.liveSet base) = [] := by decide +kernel

-- @tg: verifies:: [[openspec:typing#Reachable graphs are typed-well-formed]] {level: proof}
/-- The initial graph is typed-well-formed (by decision). -/
theorem base_typedwf : TypedWF holdsAll (Graph.liveSet base) := fullCheckS_iff.1 base_fullCheck

-- @tg: verifies:: [[openspec:typing#Reachable graphs are typed-well-formed]] {level: proof}
-- @tg: verifies:: [[openspec:typing#Full check after another checker's commit]] {level: proof}
/-- Per store ([[tg.md/adr/0080-checker-lifetime-per-store]]): after a FastChecker
commit the graph is well-formed and typed-well-formed, whatever Checkers the
earlier commits used. -/
theorem commitChecked_typedwf {H : Bytes → Bytes} {g : Graph} (h : RunReachable H (g, some "fast")) :
    WF H g ∧ TypedWF holdsAll g.liveSet := by
  suffices ∀ s, RunReachable H s → WF H s.1 ∧ (s.2 = some "fast" → TypedWF holdsAll s.1.liveSet) by
    exact ⟨(this _ h).1, (this _ h).2 rfl⟩
  intro s hs
  induction hs with
  | init => exact ⟨base_wf_any H, fun h => by cases h⟩
  | step _ hst ih =>
    cases hst with
    | @fast g g' last d clock r hc =>
      obtain ⟨hk, hchk, hcm, hlive⟩ := commitChecked_ok hc
      refine ⟨commit_preserves_wf ih.1 hcm, fun _ => ?_⟩
      show TypedWF holdsAll g'.liveSet
      rw [hlive]
      by_cases hl : last = some "fast"
      · simp only [fastCheckAfter, hl, ite_true] at hchk
        exact (fastcheck_preserves_typedwf hk ih.1 (mkCand_shaped _ _ _ _) (ih.2 hl)).1 hchk
      · simp only [fastCheckAfter, hl, ite_false] at hchk
        exact fullcheck_iff.1 hchk
    | @other g g' last d clock r chk name hc hn =>
      obtain ⟨-, -, hcm, -⟩ := commitChecked_ok hc
      refine ⟨commit_preserves_wf ih.1 hcm, fun h => ?_⟩
      simp only [Option.some.injEq] at h; exact absurd h hn

/-! ## Checks

The scenarios of [[openspec:typing#Affected contexts]], [[openspec:typing#FastChecker verdict]],
[[openspec:typing#Full check after another checker's commit]],
[[openspec:typing#Closing and opening a context]], [[openspec:typing#Rebinding a parameter]] and
[[openspec:typing#Typing violations]], over the scenario fixture. `fast given when`
commits the fixture and the GIVEN deltas, then runs the FastChecker on the
WHEN candidate (kernel-clean, or `none`); `check given when` also checks that
`fastCheck` agrees with `fullCheck` and that no `m` outside `affected` changes
its judgment (`affected_complete` on this candidate).
-/

namespace Fx
open Sc

def graphOf (steps : List Delta) : Option Graph :=
  let (g, outs) := Sc.run ((fixture :: steps).zipIdx.map fun (d, i) => (d, (100 * (i + 1) : Int)))
  if outs.all Sc.isOk then some g else none

def clockAfter (steps : List Delta) : Int := 100 * (steps.length + 2)

/-- The WHEN candidate, if it is kernel-clean. -/
def candOf (steps : List Delta) (w : Delta) : Option Cand :=
  (graphOf steps).bind fun g =>
    let c := mkCand blake3 g w (txTime g (clockAfter steps))
    if (Rules.all c).isEmpty then some c else none

def toV (x : Violation) : V := (x.rule.name, x.elements.map (·.raw), x.context.map (·.raw))

def aff (steps : List Delta) (w : Delta) : Option (List Nat) :=
  (candOf steps w).map fun c => (affected c).map (·.raw)

def fast (steps : List Delta) (w : Delta) : Option (List V) :=
  (candOf steps w).map fun c => (fastCheck c).map toV

/-- `affected_complete` and `fastCheck = fullCheck` on one candidate whose graph before is typed-well-formed. -/
def completeOn (c : Cand) : Bool :=
  let cands := dedupIds (closedContexts c.G ++ signatures c.G ++ closedContexts c.P ++ signatures c.P)
  fullCheckS c.G == [] &&
  cands.all (fun m => (affected c).contains m || judged c.G m == judged c.P m) &&
  (refTouched c || refinementViolations c.G == refinementViolations c.P) &&
  fastCheck c == fullCheck c

def check (steps : List Delta) (w : Delta) : Bool := ((candOf steps w).map completeOn) == some true

/-! ### Affected contexts -/

-- @tg: verifies:: [[openspec:typing#Affected contexts#Data write in another context]] {level: unit}
#guard aff [[conf42, conf7]] [atom 73310 team7 person] == some [team7] &&
  check [[conf42, conf7]] [atom 73310 team7 person]

def squad1 := 73321
def squadGiven : List Delta :=
  [[conf42, conf7, link 73320 lib 19 squad (ref team), atom squad1 lib 10,
    link 73322 squad1 18 squad1 (ref squad)]]

-- @tg: verifies:: [[openspec:typing#Affected contexts#Rule change reaches every conforming context]] {level: unit}
#guard aff squadGiven [link 73323 team 16 owner (str "1..1")] == some [team, squad, team7, team42, squad1] &&
  check squadGiven [link 73323 team 16 owner (str "1..1")]

-- @tg: verifies:: [[openspec:typing#Affected contexts#Membership link marks its subject]] {level: unit}
#guard aff [] [link 73330 hr 11 team42 (ref r2d2)] == some [hr, team42] &&
  check [] [link 73330 hr 11 team42 (ref r2d2)]

-- @tg: verifies:: [[openspec:typing#Affected contexts#Subtype change reaches contexts that name the supertype]] {level: unit}
#guard aff [[link 73340 team 15 owner (ref person), conf42, atom 73341 lib 2]]
    [link 73342 lib 12 73341 (ref person)] == some [lib, team, team42] &&
  check [[link 73340 team 15 owner (ref person), conf42, atom 73341 lib 2]] [link 73342 lib 12 73341 (ref person)]

def adultGiven : List Delta :=
  [adultRefAge ++ [link 73350 team 15 age (ref adult), conf42], [link 73351 team42 age alice (int 20)]]

-- @tg: verifies:: [[openspec:typing#Affected contexts#Refinement change reaches refined subtypes]] {level: unit}
#guard (aff adultGiven [link 73352 lib 30 ageT (int 10)]).map (·.contains team42) == some true &&
  fast adultGiven [link 73352 lib 30 ageT (int 10)] == some [v "range" [73351, 73350] (some team42)] &&
  check adultGiven [link 73352 lib 30 ageT (int 10)]

/-! ### FastChecker verdict -/

-- @tg: verifies:: [[openspec:typing#FastChecker verdict#Rejection names only affected contexts]] {level: unit}
#guard fast [[card11, conf42, conf7]] [link 73300 team7 owner owns7 (ref alice), link 73301 team7 owner owns7 (ref bob)] ==
    some [v "card" [owns7, 72002] (some team7)] &&
  check [[card11, conf42, conf7]] [link 73300 team7 owner owns7 (ref alice), link 73301 team7 owner owns7 (ref bob)]

/-- Replay `(delta, checker)` steps from the prelude through `commitChecked`, the
FastChecker by `fastCheckAfter` and any other name by the no-op Checker; a
failed commit leaves the state unchanged. Returns the final state and each
commit's violations. -/
def runC (steps : List (Delta × String)) : (Graph × Option String) × List (List V) :=
  steps.zipIdx.foldl (fun (st, outs) ((d, chk), i) =>
    let r := if chk == "fast" then commitChecked (fastCheckAfter st.2) blake3 st.1 d (100 * (i + 1))
      else commitChecked (fun _ => []) blake3 st.1 d (100 * (i + 1))
    match r with
    | .ok (g', _) => ((g', some chk), outs ++ [[]])
    | .error vs => (st, outs ++ [vs.map toV])) ((base, none), [])

-- @tg: verifies:: [[openspec:typing#FastChecker verdict#Acceptance keeps every closed context conforming]] {level: unit}
-- (proved for every run by `commitChecked_typedwf`; here one run with each accepted commit checked)
#guard
  let steps : List (Delta × String) := [(fixture, "fast"), ([card11, conf42], "fast"),
    ([atom 73390 team42 owns, link 73391 team42 owner 73390 (ref alice)], "fast"),
    ([link 73392 team42 owner 73390 (ref bob)], "fast"), ([conf7], "fast")]
  (runC steps).2 == [[], [], [], [v "card" [73390, 72002] (some team42)], []] &&
    fullCheckS (runC steps).1.1.liveSet == []

def noopRun : List (Delta × String) :=
  [(fixture, "fast"), ([card11, conf42], "fast"),
   ([link 73360 team42 owner owns7 (ref alice), link 73361 team42 owner owns7 (ref bob)], "none"),
   ([atom 73362 team7 person], "fast")]

-- @tg: verifies:: [[openspec:typing#Full check after another checker's commit#Violations left by a no-op commit are found]] {level: unit}
#guard (runC noopRun).2 == [[], [], [], [v "card" [owns7, 72002] (some team42)]]

-- @tg: verifies:: [[openspec:typing#Full check after another checker's commit#Back to incremental checking]] {level: unit}
#guard
  let st := runC (noopRun ++ [([retract 73361], "fast")])
  let g := st.1.1
  let c := mkCand blake3 g [atom 73363 team7 person] (txTime g 1000)
  st.2.getLast? == some [] && st.1.2 == some "fast" &&
    (affected c).map (·.raw) == [team7] && fastCheckAfter st.1.2 c == [] &&
    (runC (noopRun ++ [([retract 73361], "fast"), ([atom 73363 team7 person], "fast")])).2.getLast? == some []

/-! ### Reachable graphs, closing and opening, rebinding -/

-- @tg: verifies:: [[openspec:typing#Reachable graphs are typed-well-formed#Fresh store is typed-well-formed]] {level: unit}
#guard closedContexts (Graph.liveSet prelude) == [] && signatures (Graph.liveSet prelude) == [] &&
  refSubjects (Graph.liveSet prelude) == [] && fastCheck (mkCand blake3 prelude [] 1) == []

-- @tg: verifies:: [[openspec:typing#Closing and opening a context#Closing a context with bad data is rejected]] {level: unit}
#guard fast [[card11, atom 73000 team7 owns, link 73001 team7 owner 73000 (ref alice),
    link 73002 team7 owner 73000 (ref bob)]] [conf7] == some [v "card" [73000, 72002] (some team7)] &&
  check [[card11, atom 73000 team7 owns, link 73001 team7 owner 73000 (ref alice),
    link 73002 team7 owner 73000 (ref bob)]] [conf7]

-- @tg: verifies:: [[openspec:typing#Closing and opening a context#Opening a context]] {level: unit}
#guard fast [[atom agent team 5], [conf42, bind42 72302 person]] [retract 72000] == some [] &&
  check [[atom agent team 5], [conf42, bind42 72302 person]] [retract 72000] &&
  -- later writes to team42 are not judged: it is open
  (candOf [[atom agent team 5], [conf42, bind42 72302 person], [retract 72000]]
    [atom 73380 team42 owns, link 73381 team42 owner 73380 (ref alice)]).map
    (fun c => (closedB c.P ⟨team42⟩, fastCheck c)) == some (false, [])

-- @tg: verifies:: [[openspec:typing#Rebinding a parameter#Rebinding to an incompatible type]] {level: unit}
#guard fast [[atom agent team 5, link 72301 team 15 owner (ref agent)], [conf42, bind42 72302 person],
    [link 72303 team42 owner owns7 (ref alice)]] [retract 72302, bind42 72304 robot] ==
    some [v "range" [72303, 72301] (some team42)] &&
  check [[atom agent team 5, link 72301 team 15 owner (ref agent)], [conf42, bind42 72302 person],
    [link 72303 team42 owner owns7 (ref alice)]] [retract 72302, bind42 72304 robot]

-- @tg: verifies:: [[openspec:typing#Rebinding a parameter#Unbinding is rejected]] {level: unit}
#guard fast [[atom agent team 5], [conf42, bind42 72302 person]] [retract 72302] ==
    some [v "binding" [72000, agent] (some team42)] &&
  check [[atom agent team 5], [conf42, bind42 72302 person]] [retract 72302]

-- @tg: verifies:: [[openspec:typing#Rebinding a parameter#Unbinding with the conformance is accepted]] {level: unit}
#guard fast [[atom agent team 5], [conf42, bind42 72302 person]] [retract 72302, retract 72000] == some [] &&
  check [[atom agent team 5], [conf42, bind42 72302 person]] [retract 72302, retract 72000]

/-! ### Typing violations -/

-- @tg: verifies:: [[openspec:typing#Typing violations#One violation per rule link]] {level: unit}
#guard fast [[link 73100 org 15 owner (ref person), atom agent team 5, link 73101 team 15 owner (ref agent),
    link 73102 lib 19 team (ref org)], [conf42, bind42 72302 person]] [link 73103 team42 owner owns7 (ref r2d2)] ==
    some [v "range" [73103, 73100] (some team42), v "range" [73103, 73101] (some team42)] &&
  check [[link 73100 org 15 owner (ref person), atom agent team 5, link 73101 team 15 owner (ref agent),
    link 73102 lib 19 team (ref org)], [conf42, bind42 72302 person]] [link 73103 team42 owner owns7 (ref r2d2)]

-- @tg: verifies:: [[openspec:typing#Typing violations#Kernel and typing violations are not mixed]] {level: unit}
#guard (graphOf [[card11, conf42]]).map (fun g =>
    match commitChecked (fastCheckAfter (some "fast")) blake3 g
      [retract robot, link 73370 team42 owner owns7 (ref alice), link 73371 team42 owner owns7 (ref bob)] 1000 with
    | .error vs => vs.map toV
    | .ok _ => []) == some [("type-in-use", [robot, r2d2], none)]

/-! ### Refinements, through the FastChecker -/

#guard fast [ageRefInt] [link 72902 lib 29 ageT (.val (Value.mkDec 5 1))] == some [v "refinement" [ageT] none] &&
  check [ageRefInt] [link 72902 lib 29 ageT (.val (Value.mkDec 5 1))]
#guard fast [] [link 72946 lib 12 person (ref 24)] == some [v "refinement" [person] none] &&
  check [] [link 72946 lib 12 person (ref 24)]
#guard fast [ageRefInt] [atom 72960 hr ageT] == some [v "refined-instance" [72960, ageT] none] &&
  check [ageRefInt] [atom 72960 hr ageT]

/-! ### External predicates are deferred (design D8)

A hand-built candidate whose asserts are the hand-built view `extView` of
`Typing.lean` (Email `refines` Str with `External(validEmail, commit 100)`,
`email range Email` in Team, team42 `conforms_to` Team, an email Link from alice to Str "x"). -/

def extCand : Option Cand :=
  extView.map fun S => { H := blake3, g := [], t := 0, d := [], R := [], C := [], N := S, noops := [], post := S }

-- @tg: verifies:: [[openspec:typing#External refinements without an ElpiChecker#External predicate is deferred, not judged]] {level: unit}
#guard extCand.map (fun c => (fastCheck c, deferred c, (affected c).contains ⟨team42⟩)) ==
  some ([], [⟨⟨validEmail⟩, .commit 100, ⟨team42⟩, ⟨emailLink⟩, str "x", ⟨emailT⟩⟩], true)

end Fx

end Typing
end Metastrudel
