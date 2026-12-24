import Metastrudel.Typing
import Metastrudel.Cascade
import Metastrudel.AffectedLemmas

/-!
# Affected contexts and the FastChecker

Design D5 and D8 of `add-typing`: the touched Elements of a candidate, the
affected Contexts and Signatures (`affected`, five clauses, clause 5 with the
downward closure `Δ↓`), `refTouched`, the FastChecker `fastCheck`, the full
check `fullCheck` and `fastCheckAfter` ([[tg.md/adr/0080-checker-lifetime-per-store]]),
the deferred External Obligations, `commitChecked`, runs over mixed
Checkers, and their laws.

`affected_complete` (task 6.3) is proved for candidates as `mkCand` builds
them on a typed-well-formed graph: its proof follows every rule's dependencies
through the five clauses (lemmas in `AffectedLemmas` and `AffProof` below). It
is also checked on every scenario below (`completeOn`).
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

theorem termOf_congr {S S' : List Element} (h : refinesEdges S = refinesEdges S') : termOf S = termOf S' := by
  funext r; unfold termOf bases reachRefines; rw [h]

theorem baseOf_congr {S S' : List Element} (h : refinesEdges S = refinesEdges S') : baseOf S = baseOf S' := by
  funext r; unfold baseOf; rw [termOf_congr h]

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
  have hb := termOf_congr he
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

/-! ## Proof of `affected_complete`

What each clause of `affected` rules out (`AffProof`), and the facts of a
`Proper` candidate outside the affected set (`Aff.Proper`): the frames of
`TabHyp`, `CtxHyp` and `SigHyp` and value typing through canonical types. -/

namespace AffProof
open Aff

variable {c : Cand}

theorem touched_eq : touched c = touchedOf c := rfl

theorem mem_affected {S : List Element} {m : Id} (hS : S = c.G ∨ S = c.P) (h : m ∈ affectedIn c S) :
    m ∈ affected c := by
  unfold affected; rw [CascadeL.mem_sortIds]
  rcases hS with rfl | rfl
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

theorem memberOf_of_memberB {S : List Element} {M x : Id} (h : memberB S M x = true) : M ∈ memberOf S x := by
  unfold memberB at h; unfold memberOf
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · apply List.mem_append_left
    split at h
    · rename_i e _; simp at h; simp [*]
    · cases h
  · apply List.mem_append_right
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨l, hl, ⟨hm, hlk⟩, hh⟩ := h
    simp only [List.mem_filterMap]
    exact ⟨l, hl, by simp [hlk, hm, hh]⟩

theorem mem_clause1 {S : List Element} {M : Id} {t : Element} (ht : t ∈ touched c)
    (h : memberB S M t.id = true) : M ∈ clause1 c S :=
  List.mem_flatMap.2 ⟨t, ht, memberOf_of_memberB h⟩

theorem mem_clause2 {S : List Element} {M : Id} {l : Element} (hl : l ∈ touched c)
    (h : PS.isMembershipType S l.type = true) (hs : l.subject? = some M) : M ∈ clause2 c S :=
  List.mem_filterMap.2 ⟨l, hl, by simp [h, hs]⟩

theorem mem_clause3_conf {S : List Element} {M : Id} {t : Element} (ht : t ∈ touched c)
    (h : t.type = P.conforms_to) (hs : t.subject? = some M) : M ∈ clause3 c S :=
  List.mem_filterMap.2 ⟨t, ht, by simp [h, hs]⟩

theorem mem_clause3_bind {S : List Element} {M c' : Id} {t l : Element} (ht : t ∈ touched c)
    (h : t.type ≠ P.conforms_to) (hp : isParam S t.type = true) (hs : t.subject? = some c')
    (hf : PS.find S c' = some l) (hl : l.subject? = some M) : M ∈ clause3 c S :=
  List.mem_filterMap.2 ⟨t, ht, by simp [h, hp, hs, hf, hl]⟩

theorem mem_sig0_ext {S : List Element} {u : Id} {t : Element} (ht : t ∈ touched c)
    (h : t.type = P.extends_) (hs : t.subject? = some u) : u ∈ sig0 c S :=
  List.mem_append_right _ (List.mem_filterMap.2 ⟨t, ht, by simp [h, hs]⟩)

theorem mem_sig0 {S : List Element} {x : Id} (h : x ∈ clause1 c S ∨ x ∈ clause2 c S ∨ x ∈ clause3 c S)
    (hs : isSignatureB S x = true) : x ∈ sig0 c S := by
  apply List.mem_append_left
  refine List.mem_filter.2 ⟨?_, hs⟩
  rcases h with h | h | h <;> simp [h]

theorem mem_clause4 {S : List Element} {M c' s x : Id} (hs : isSignatureB S s = true)
    (hx : x ∈ closure S s) (h0 : x ∈ sig0 c S) (hcs : (c', s) ∈ conformances S M) : M ∈ clause4 c S := by
  unfold clause4
  have hsig : s ∈ (signatures S).filter fun s' => (closure S s').any (sig0 c S).contains :=
    List.mem_filter.2 ⟨mem_signatures hs, List.any_eq_true.2 ⟨x, hx, by simpa using h0⟩⟩
  refine List.mem_append_right _ (List.mem_filter.2 ⟨mem_closedContexts hcs, List.any_eq_true.2 ⟨(c', s), hcs, ?_⟩⟩)
  simpa using hsig


theorem mem_clause4_sig {S : List Element} {s x : Id} (hs : s ∈ signatures S) (hx : x ∈ closure S s)
    (h0 : x ∈ sig0 c S) : s ∈ clause4 c S :=
  List.mem_append_left _ (List.mem_filter.2 ⟨hs, List.any_eq_true.2 ⟨x, hx, by simpa using h0⟩⟩)

theorem sigNames_lt {S : List Element} {s : Id} {r : SigRule} (hr : r ∈ (ownTable S s).rules) :
    r.lt ∈ sigNames S s :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩))

theorem sigNames_named {S : List Element} {s D : Id} {r : SigRule} (hr : r ∈ (ownTable S s).rules)
    (hD : namedType r = some D) : D ∈ sigNames S s :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, by simp [hD]⟩))

theorem mem_deltaDown {S : List Element} {y : Id} (h : y ∈ delta5 c) : y ∈ deltaDown c S :=
  reachFrom_seen _ _ _ _ h

theorem mem_upSet {S : List Element} {y x : Id} (hy : y ∈ deltaDown c S) (h : Reach (ordEdges S) y x) :
    x ∈ upSet c S :=
  reachFrom_complete (ordEdges S) (deltaDown c S) (Nat.le_refl _) hy h

theorem mem_clause5 {S : List Element} {M x : Id} (hM : M ∈ closedContexts S) (hx : x ∈ contextNames S M)
    (hu : x ∈ upSet c S) : M ∈ clause5 c S := by
  unfold clause5
  have hne : (upSet c S).isEmpty = false := by
    cases h : upSet c S with
    | nil => rw [h] at hu; cases hu
    | cons _ _ => rfl
  simp only [hne, Bool.false_eq_true, ite_false]
  exact List.mem_append_left _ (List.mem_filter.2 ⟨hM, List.any_eq_true.2 ⟨x, hx, by simpa using hu⟩⟩)

theorem mem_clause5_sig {S : List Element} {s x : Id} (hs : s ∈ signatures S) (hx : x ∈ sigNames S s)
    (hu : x ∈ upSet c S) : s ∈ clause5 c S := by
  unfold clause5
  have hne : (upSet c S).isEmpty = false := by
    cases h : upSet c S with
    | nil => rw [h] at hu; cases hu
    | cons _ _ => rfl
  simp only [hne, Bool.false_eq_true, ite_false]
  exact List.mem_append_right _ (List.mem_filter.2 ⟨hs, List.any_eq_true.2 ⟨x, hx, by simpa using hu⟩⟩)

theorem mem_delta5_edge {t : Element} (ht : t ∈ touched c) (hty : t.type = P.sub_of ∨ t.type = P.refines)
    {a b : Id} (hl : t.link = some (a, .ref b)) : a ∈ delta5 c ∧ b ∈ delta5 c := by
  have hb : (t.type == P.sub_of || t.type == P.refines) = true := by
    rcases hty with h | h <;> simp [h]
  constructor <;> exact List.mem_flatMap.2 ⟨t, ht, by simp [hb, hl]⟩

theorem mem_delta5_pred {t : Element} (ht : t ∈ touched c) (hty : isPredLinkType t.type = true)
    {a : Id} (hs : t.subject? = some a) : a ∈ delta5 c := by
  refine List.mem_flatMap.2 ⟨t, ht, ?_⟩
  by_cases hb : (t.type == P.sub_of || t.type == P.refines) = true
  · simp only [Element.subject?, Option.map_eq_some_iff] at hs
    obtain ⟨⟨a', o⟩, hl, rfl⟩ := hs
    simp only [hb, ite_true, hl]
    cases o <;> simp
  · simp only [Bool.not_eq_true] at hb
    simp [hb, hty, hs]

theorem names_rule_lt {S : List Element} {M : Id} {r : SigRule} (hr : r ∈ (table S M).rules) :
    r.lt ∈ contextNames S M :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩))

theorem names_rule_named {S : List Element} {M D : Id} {r : SigRule} (hr : r ∈ (table S M).rules)
    (hD : namedType r = some D) : D ∈ contextNames S M :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, by simp [hD]⟩))

theorem names_card {S : List Element} {M : Id} {mc : MemberCard} (hm : mc ∈ (table S M).memberCards) :
    mc.type ∈ contextNames S M :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨mc, hm, rfl⟩))

theorem names_allowed {S : List Element} {M c' A : Id} (hA : A ∈ allowed S M c') :
    A ∈ contextNames S M := by
  unfold allowed at hA
  split at hA
  · rename_i c'' s hf
    have hm := List.mem_of_find?_eq_some hf
    have hc := List.find?_some hf
    simp only [beq_iff_eq] at hc
    subst hc
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(c'', s), hm, ?_⟩)
    unfold allowed; rw [hf]; exact hA
  · cases hA


theorem predOf_link {S : List Element} {y : Id} {e : Element} {p : Pred} (h : predOf S y e = some p) :
    isPredLinkType e.type = true ∧ e.subject? = some y := by
  unfold predOf at h
  split at h
  · rename_i s w hl
    split at h
    · cases h
    · rename_i hs
      have hs' : s = y := Classical.byContradiction hs
      subst hs'
      have hsub : e.subject? = some s := by simp [Element.subject?, hl]
      split at h
      · rename_i ht; exact ⟨by simp [isPredLinkType, predicateLinkTypes, ht], hsub⟩
      split at h
      · rename_i ht; exact ⟨by simp [isPredLinkType, predicateLinkTypes, ht], hsub⟩
      split at h
      · rename_i ht; exact ⟨by simp [isPredLinkType, predicateLinkTypes, ht], hsub⟩
      split at h
      · rename_i ht; exact ⟨by simp [isPredLinkType, predicateLinkTypes, ht], hsub⟩
      split at h
      · rename_i ht; exact ⟨by simp [isPredLinkType, predicateLinkTypes, ht], hsub⟩
      cases h
  · rename_i s q hl
    split at h
    · rename_i hs; obtain ⟨rfl, ht⟩ := hs
      exact ⟨by simp [isPredLinkType, ht], by simp [Element.subject?, hl]⟩
    · cases h
  · cases h

end AffProof
namespace Aff.Proper
open AffProof
variable {c : Cand} (K : Proper c)
include K

omit K in
theorem mem_T {t : Element} : t ∈ touched c ↔ t ∈ c.N ∨ (t ∈ c.G ∧ t.id ∈ c.C) := by
  simp [touched]

theorem T_in {t : Element} (ht : t ∈ touched c) : t ∈ c.G ∨ t ∈ c.P := by
  rcases mem_T.1 ht with h | h
  · exact .inr ((mem_P K.hpost).2 (.inr ⟨h, K.hNlive t h⟩))
  · exact .inl h.1

/-! A Signature `s` whose closure meets no `Sig0`, before or after. -/
section Quiet
variable {s : Id} (hsG : isSignatureB c.G s = true) (hsC : s ∉ c.C)
  (hq : ∀ S, (S = c.G ∨ S = c.P) → ∀ x ∈ closure S s, x ∉ sig0 c S)

include hsC hq in
theorem q_noC {x : Id} (hx : x ∈ closure c.G s) : x ∉ c.C := by
  rw [mem_closure_iff] at hx
  induction hx with
  | refl => exact hsC
  | @step y x hr he _ =>
    intro hxC
    obtain ⟨l, hl, ht, hlk⟩ := mem_ext.1 he
    have hlC := K.cascade_obj hl hlk hxC (by rw [ht]; decide) (by rw [ht]; decide)
    exact hq _ (.inl rfl) y ((mem_closure_iff _ _ _).2 hr)
      (mem_sig0_ext (mem_T.2 (.inr ⟨hl, hlC⟩)) ht (by simp [Element.subject?, hlk]))

include hq in
omit K in
theorem q_extG {t : Element} (ht : t ∈ touched c) {u v : Id}
    (he : extendsFn t = some (u, v)) : u ∉ closure c.G s := fun hu => by
  obtain ⟨hty, hl⟩ := extendsFn_some he
  exact hq _ (.inl rfl) u hu (mem_sig0_ext ht hty (by simp [Element.subject?, hl]))

include hq in
theorem q_extP {t : Element} (ht : t ∈ touched c) {u v : Id}
    (he : extendsFn t = some (u, v)) : u ∉ closure c.P s := fun hu => by
  rw [mem_closure_iff] at hu
  rcases reach_first_new (es := extendsEdges c.G) hu with h | ⟨x, y, h1, h2, h3, -⟩
  · exact q_extG hq ht he ((mem_closure_iff _ _ _).2 h)
  · obtain ⟨e, he', hty, hl⟩ := mem_ext.1 h1
    have heG : e ∉ c.G := fun hg => h2 (mem_ext.2 ⟨e, hg, hty, hl⟩)
    have heT : e ∈ touched c := (K.frame.pg e he').resolve_left heG
    exact hq _ (.inl rfl) x ((mem_closure_iff _ _ _).2 h3) (mem_sig0_ext heT hty (by simp [Element.subject?, hl]))

include hq in
theorem q_closure_eq {x : Id} : x ∈ closure c.G s ↔ x ∈ closure c.P s :=
  K.frame.closure_iff (fun _ ht _ _ he => ⟨q_extG hq ht he, K.q_extP hq ht he⟩)

include hsG hq in
theorem q_affG {x : Id} (hx : x ∈ closure c.G s)
    (h : x ∈ clause1 c c.G ∨ x ∈ clause2 c c.G ∨ x ∈ clause3 c c.G) : False :=
  hq _ (.inl rfl) x hx (mem_sig0 h (K.closure_sig hsG hx))

include hsG hsC hq in
theorem q_affP {x : Id} (hx : x ∈ closure c.G s)
    (h : x ∈ clause1 c c.P ∨ x ∈ clause2 c c.P ∨ x ∈ clause3 c c.P) : False :=
  hq _ (.inr rfl) x ((K.q_closure_eq hq).1 hx) (mem_sig0 h (K.sig_P (K.closure_sig hsG hx) (K.q_noC hsC hq hx)))

include hsG hsC hq in
theorem q_hMemST {s' : Id} (hs' : s' ∈ closure c.G s)
    {t : Element} (ht : t ∈ touched c) : memberB c.G s' t.id = false ∧ memberB c.P s' t.id = false :=
  ⟨Bool.eq_false_iff.2 fun h => K.q_affG hsG hq hs' (.inl (mem_clause1 ht h)),
   Bool.eq_false_iff.2 fun h => K.q_affP hsG hsC hq hs' (.inl (mem_clause1 ht h))⟩

include hsG hsC hq in
theorem q_hMemS {s' : Id} (hs' : s' ∈ closure c.G s) (x : Id) : memberB c.G s' x = memberB c.P s' x := by
  refine K.frame.memberB_eq (fun t ht => K.q_hMemST hsG hsC hq hs' ht) (fun l hl x hlk => ⟨fun _ => ?_, fun _ => ?_⟩)
    K.memberFrozen x
  · exact Bool.eq_false_iff.2 fun h => K.q_affG hsG hq hs' (.inr (.inl (mem_clause2 hl h (by simp [Element.subject?, hlk]))))
  · exact Bool.eq_false_iff.2 fun h => K.q_affP hsG hsC hq hs' (.inr (.inl (mem_clause2 hl h (by simp [Element.subject?, hlk]))))

include hsG hsC hq in
theorem q_hHome {s' : Id} (hs' : s' ∈ closure c.G s) {t : Element} (ht : t ∈ touched c) : t.home ≠ s' := by
  intro heq; subst heq
  rcases K.T_in ht with hg | hp
  · exact K.q_affG hsG hq hs' (.inl (mem_clause1 ht (memberB_of_find (K.find_G hg))))
  · exact K.q_affP hsG hsC hq hs' (.inl (mem_clause1 ht (memberB_of_find (K.find_P hp))))

end Quiet

section Aff
variable {m : Id} (hm : m ∉ affected c)
include hm


omit K in
theorem no1 {S : List Element} (hS : S = c.G ∨ S = c.P) : m ∉ clause1 c S := fun h =>
  hm (mem_affected hS (by unfold affectedIn; simp [h]))
omit K in
theorem no2 {S : List Element} (hS : S = c.G ∨ S = c.P) : m ∉ clause2 c S := fun h =>
  hm (mem_affected hS (by unfold affectedIn; simp [h]))
omit K in
theorem no3 {S : List Element} (hS : S = c.G ∨ S = c.P) : m ∉ clause3 c S := fun h =>
  hm (mem_affected hS (by unfold affectedIn; simp [h]))
omit K in
theorem no4 {S : List Element} (hS : S = c.G ∨ S = c.P) : m ∉ clause4 c S := fun h =>
  hm (mem_affected hS (by unfold affectedIn; simp [h]))
omit K in
theorem no5 {S : List Element} (hS : S = c.G ∨ S = c.P) : m ∉ clause5 c S := fun h =>
  hm (mem_affected hS (by unfold affectedIn; simp [h]))

omit K in
theorem hCT : ∀ t ∈ touched c, confFn m t = none := by
  intro t ht
  cases h : confFn m t with
  | none => rfl
  | some p =>
    unfold confFn at h
    split at h
    · rename_i hty
      split at h
      · rename_i m' s' hl
        split at h
        · rename_i hmm; subst hmm
          exact absurd (mem_clause3_conf (S := c.G) ht hty (by simp [Element.subject?, hl])) (no3 hm (.inl rfl))
        · cases h
      · cases h
    · cases h

theorem conf_iff {p : Id × Id} : p ∈ conformances c.G m ↔ p ∈ conformances c.P m :=
  K.frame.conformances_iff (hCT hm)

theorem conf_sC {c' s : Id} (hcs : (c', s) ∈ conformances c.G m) : s ∉ c.C := by
  intro hsC
  obtain ⟨e, he, -, ht, hl⟩ := mem_conf.1 hcs
  have := K.cascade_obj he hl hsC (by rw [ht]; decide) (by rw [ht]; decide)
  exact no3 hm (.inl rfl) (mem_clause3_conf (mem_T.2 (.inr ⟨he, this⟩)) ht (by simp [Element.subject?, hl]))

theorem conf_q {c' s : Id} (hcs : (c', s) ∈ conformances c.G m) :
    ∀ S, (S = c.G ∨ S = c.P) → ∀ x ∈ closure S s, x ∉ sig0 c S := by
  intro S hS x hx h0
  rcases hS with rfl | rfl
  · exact no4 hm (.inl rfl) (mem_clause4 (K.conf_sig hcs) hx h0 hcs)
  · exact no4 hm (.inr rfl) (mem_clause4 (K.sig_P (K.conf_sig hcs) (K.conf_sC hm hcs)) hx h0 ((K.conf_iff hm).1 hcs))

theorem closure_noC {c' s x : Id} (hcs : (c', s) ∈ conformances c.G m) (hx : x ∈ closure c.G s) : x ∉ c.C :=
  K.q_noC (K.conf_sC hm hcs) (K.conf_q hm hcs) hx

theorem sigAffG {c' s x : Id} (hcs : (c', s) ∈ conformances c.G m) (hx : x ∈ closure c.G s)
    (h : x ∈ clause1 c c.G ∨ x ∈ clause2 c c.G ∨ x ∈ clause3 c c.G) : False :=
  K.q_affG (K.conf_sig hcs) (K.conf_q hm hcs) hx h

theorem extG {c' s : Id} (hcs : (c', s) ∈ conformances c.G m) {t : Element} (ht : t ∈ touched c) {u v : Id}
    (he : extendsFn t = some (u, v)) : u ∉ closure c.G s := q_extG (K.conf_q hm hcs) ht he

theorem extP {c' s : Id} (hcs : (c', s) ∈ conformances c.G m) {t : Element} (ht : t ∈ touched c) {u v : Id}
    (he : extendsFn t = some (u, v)) : u ∉ closure c.P s := K.q_extP (K.conf_q hm hcs) ht he

theorem closure_eq {c' s : Id} (hcs : (c', s) ∈ conformances c.G m) {x : Id} :
    x ∈ closure c.G s ↔ x ∈ closure c.P s := K.q_closure_eq (K.conf_q hm hcs)

theorem sigAffP {c' s x : Id} (hcs : (c', s) ∈ conformances c.G m) (hx : x ∈ closure c.G s)
    (h : x ∈ clause1 c c.P ∨ x ∈ clause2 c c.P ∨ x ∈ clause3 c c.P) : False :=
  K.q_affP (K.conf_sig hcs) (K.conf_sC hm hcs) (K.conf_q hm hcs) hx h

theorem hMemST {c' s : Id} (hcs : (c', s) ∈ conformances c.G m) {s' : Id} (hs' : s' ∈ closure c.G s)
    {t : Element} (ht : t ∈ touched c) : memberB c.G s' t.id = false ∧ memberB c.P s' t.id = false :=
  K.q_hMemST (K.conf_sig hcs) (K.conf_sC hm hcs) (K.conf_q hm hcs) hs' ht

theorem hMemS {c' s : Id} (hcs : (c', s) ∈ conformances c.G m) {s' : Id} (hs' : s' ∈ closure c.G s) (x : Id) :
    memberB c.G s' x = memberB c.P s' x :=
  K.q_hMemS (K.conf_sig hcs) (K.conf_sC hm hcs) (K.conf_q hm hcs) hs' x

theorem hHome {c' s : Id} (hcs : (c', s) ∈ conformances c.G m) {s' : Id} (hs' : s' ∈ closure c.G s)
    {t : Element} (ht : t ∈ touched c) : t.home ≠ s' :=
  K.q_hHome (K.conf_sig hcs) (K.conf_sC hm hcs) (K.conf_q hm hcs) hs' ht

set_option linter.unusedSectionVars false in
theorem conf_noC {c' s : Id} (hcs : (c', s) ∈ conformances c.G m) : c' ∉ c.C := by
  intro hC
  obtain ⟨e, he, rfl, ht, hl⟩ := mem_conf.1 hcs
  exact no3 hm (.inl rfl) (mem_clause3_conf (mem_T.2 (.inr ⟨he, hC⟩)) ht (by simp [Element.subject?, hl]))

theorem hBT {c' s : Id} (hcs : (c', s) ∈ conformances c.G m) {t : Element} (ht : t ∈ touched c)
    (hsub : t.subject? = some c') :
    (t ∈ c.G → isParam c.G t.type = false) ∧ (t ∈ c.P → isParam c.P t.type = false) := by
  obtain ⟨e, he, rfl, hty, hl⟩ := mem_conf.1 hcs
  have heP : e ∈ c.P := (mem_P K.hpost).2 (.inl ⟨he, K.conf_noC hm hcs⟩)
  have hne : ∀ S, (S = c.G ∨ S = c.P) → isParam S t.type = true → t.type ≠ P.conforms_to := by
    intro S hS hp hc
    rw [hc] at hp
    obtain ⟨p, hpp, hpid, hpty⟩ := conf_prelude
    have hf : PS.find S P.conforms_to = some p := by
      rw [← hpid]
      rcases hS with rfl | rfl
      · exact K.find_G (K.prelude_G hpp)
      · exact K.find_P (K.prelude_P hpp)
    simp [isParam, PS.typeIs, PS.typeOf, hf, hpty] at hp
  constructor
  · intro _
    refine Bool.eq_false_iff.2 fun hp => no3 hm (.inl rfl) ?_
    exact mem_clause3_bind ht (hne _ (.inl rfl) hp) hp hsub (K.find_G he) (by simp [Element.subject?, hl])
  · intro _
    refine Bool.eq_false_iff.2 fun hp => no3 hm (.inr rfl) ?_
    exact mem_clause3_bind ht (hne _ (.inr rfl) hp) hp hsub (K.find_P heP) (by simp [Element.subject?, hl])

theorem tabHyp : TabHyp c.G c.P (touchedOf c) m where
  F := K.frame
  hS := K.survOk
  hfz := K.memberFrozen
  hCT := hCT hm
  hExt := fun _ _ hcs _ ht _ _ he => ⟨K.extG hm hcs ht he, K.extP hm hcs ht he⟩
  hHome := fun _ _ hcs _ hs' _ ht => K.hHome hm hcs hs' ht
  hMemS := fun _ _ hcs _ hs' x => K.hMemS hm hcs hs' x
  hMemST := fun _ _ hcs _ hs' _ ht => K.hMemST hm hcs hs' ht
  hBT := fun _ _ hcs _ ht hsub => K.hBT hm hcs ht hsub

set_option linter.unusedSectionVars false in
theorem hMemT' : ∀ t ∈ touched c, memberB c.G m t.id = false ∧ memberB c.P m t.id = false := fun _ ht =>
  ⟨Bool.eq_false_iff.2 fun h => no1 hm (.inl rfl) (mem_clause1 ht h),
   Bool.eq_false_iff.2 fun h => no1 hm (.inr rfl) (mem_clause1 ht h)⟩

theorem hMem' (x : Id) : memberB c.G m x = memberB c.P m x :=
  K.frame.memberB_eq (K.hMemT' hm) (fun l hl _ hlk =>
    ⟨fun _ => Bool.eq_false_iff.2 fun h => no2 hm (.inl rfl) (mem_clause2 hl h (by simp [Element.subject?, hlk])),
     fun _ => Bool.eq_false_iff.2 fun h => no2 hm (.inr rfl) (mem_clause2 hl h (by simp [Element.subject?, hlk]))⟩)
    K.memberFrozen x

set_option linter.unusedSectionVars false in
theorem up5 {S : List Element} (hS : S = c.G ∨ S = c.P) (hM : m ∈ closedContexts S) {v x : Id}
    (hv : v ∈ delta5 c) (hr : Reach (ordEdges S) v x) (hx : x ∈ contextNames S m) : False :=
  no5 hm hS (mem_clause5 hM hx (mem_upSet (mem_deltaDown hv) hr))

set_option linter.unusedSectionVars false in
theorem up5d {S : List Element} (hS : S = c.G ∨ S = c.P) (hM : m ∈ closedContexts S) {d x : Id}
    (hd : d ∈ deltaDown c S) (hr : Reach (ordEdges S) d x) (hx : x ∈ contextNames S m) : False :=
  no5 hm hS (mem_clause5 hM hx (mem_upSet hd hr))

section Closed
variable (hM : m ∈ closedContexts c.G) (hMP : m ∈ closedContexts c.P)
include hM hMP

theorem hDesc' : ∀ a, ∀ r ∈ (table c.G m).rules, PS.descends c.G a r.lt = PS.descends c.P a r.lt := by
  intro a r hr
  have hrP := ((K.tabHyp hm).table_rules).1 hr
  have one : ∀ {A B : List Element}, Frame A B (touchedOf c) → (B = c.G ∨ B = c.P) → m ∈ closedContexts B →
      r.lt ∈ contextNames B m → Reach (PS.subOfEdges A) a r.lt → Reach (PS.subOfEdges B) a r.lt := by
    intro A B F hB hMB hn h
    refine reach_transfer (fun p hp hnp v hv hr' => ?_) h
    obtain ⟨e, he, hty, hl⟩ := mem_subOfEdges.1 hp
    have heB : e ∉ B := fun h' => hnp (mem_subOfEdges.2 ⟨e, h', hty, hl⟩)
    have heT : e ∈ touched c := (F.gp e he).resolve_left heB
    subst hv
    exact K.up5 hm hB hMB (mem_delta5_edge heT (.inl hty) hl).2 (sub_ord hr') hn
  cases hG : PS.descends c.G a r.lt <;> cases hP : PS.descends c.P a r.lt <;> try rfl
  · rw [descends_iff] at hP
    have := one K.frame.symm (.inl rfl) hM (names_rule_lt hr) hP
    rw [← descends_iff, hG] at this; cases this
  · rw [descends_iff] at hG
    have := one K.frame (.inr rfl) hMP (names_rule_lt hrP) hG
    rw [← descends_iff, hP] at this; cases this

theorem hLe' : ∀ a A, ((∃ c', A ∈ allowed c.G m c') ∨ ∃ r ∈ (table c.G m).rules, namedType r = some A) →
    (TypeLe c.G a A ↔ TypeLe c.P a A) := by
  intro a A hA
  have hnG : A ∈ contextNames c.G m := by
    rcases hA with ⟨_, h⟩ | ⟨r, hr, hD⟩
    · exact names_allowed h
    · exact names_rule_named hr hD
  have hnP : A ∈ contextNames c.P m := by
    rcases hA with ⟨_, h⟩ | ⟨r, hr, hD⟩
    · exact names_allowed ((K.tabHyp hm).allowed_iff.1 h)
    · exact names_rule_named ((K.tabHyp hm).table_rules.1 hr) hD
  refine K.frame.typeLe_transfer (fun t ht u v hf => ?_)
  obtain ⟨hty, hl⟩ := ordFn_some hf
  have hv := (mem_delta5_edge ht hty hl).2
  exact ⟨fun h => K.up5 hm (.inl rfl) hM hv h hnG, fun h => K.up5 hm (.inr rfl) hMP hv h hnP⟩

theorem hU' : ∀ D, ((∃ r ∈ (table c.G m).rules, namedType r = some D) ∨
    ∃ mc ∈ (table c.G m).memberCards, mc.type = D) →
    ∀ t ∈ touchedOf c, ∀ u v, subOfFn t = some (u, v) →
      ¬ Reach (typeEdges c.G m) v D ∧ ¬ Reach (typeEdges c.P m) v D := by
  intro D hD t ht u v hf
  have hnG : D ∈ contextNames c.G m := by
    rcases hD with ⟨r, hr, hD⟩ | ⟨mc, hmc, rfl⟩
    · exact names_rule_named hr hD
    · exact names_card hmc
  have hnP : D ∈ contextNames c.P m := by
    rcases hD with ⟨r, hr, hD⟩ | ⟨mc, hmc, rfl⟩
    · exact names_rule_named ((K.tabHyp hm).table_rules.1 hr) hD
    · exact names_card ((K.tabHyp hm).table_cards.1 hmc)
  obtain ⟨hty, hl⟩ := ordFn_some (.inl hf)
  have hv := (mem_delta5_edge ht hty hl).2
  have one : ∀ S, (S = c.G ∨ S = c.P) → m ∈ closedContexts S → D ∈ contextNames S m →
      ¬ Reach (typeEdges S m) v D := by
    intro S hS hMS hn h
    rcases reach_first_new (es := PS.subOfEdges S) h with h | ⟨a, p, h1, h2, h3, -⟩
    · exact K.up5 hm hS hMS hv (sub_ord h) hn
    · rcases List.mem_append.1 h1 with h1 | h1
      · exact h2 h1
      · obtain ⟨_, ha⟩ := bindEdge_allowed h1
        exact K.up5 hm hS hMS hv (sub_ord h3) (names_allowed ha)
  exact ⟨one _ (.inl rfl) hM hnG, one _ (.inr rfl) hMP hnP⟩

set_option linter.unusedSectionVars false in
theorem hLtP' : ∀ L ∈ linkTypes c.P, L ∈ linkTypes c.G ∨
    ∀ r ∈ (table c.G m).rules, PS.descends c.P L r.lt = false := by
  intro L hL
  by_cases hT : TId (touchedOf c) L
  · right; intro r hr
    have hrP := (K.tabHyp hm).table_rules.1 hr
    refine Bool.eq_false_iff.2 fun h => ?_
    rw [descends_iff] at h
    rcases Reach.head h with heq | ⟨y, hy, hyr⟩
    · exact (K.tabHyp hm).lt_untouched hr (heq ▸ hT)
    · obtain ⟨e, he, hty, hl⟩ := mem_subOfEdges.1 hy
      have heT : e ∈ touched c := by
        rcases K.frame.pg e he with hg | ht
        · exact absurd hT ((K.survOk e hg he).2.2 _ _ hl).1
        · exact ht
      exact K.up5 hm (.inr rfl) hMP (mem_delta5_edge heT (.inl hty) hl).2 (sub_ord hyr) (names_rule_lt hrP)
  · left
    unfold linkTypes at hL ⊢; rw [mem_dedupIds] at hL ⊢
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hL
    have ⟨heP, hlt⟩ := List.mem_filter.1 he
    have heG : e ∈ c.G := (K.frame.pg e heP).resolve_right (fun ht => hT ⟨e, ht, rfl⟩)
    refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨heG, ?_⟩, rfl⟩
    unfold PS.isLinkType at hlt ⊢; rw [K.frame.typeIn_eq hT]; exact hlt

set_option linter.unusedSectionVars false in
theorem hLb' : ∀ e ∈ c.G, PS.isType c.G e.id = true → ∀ r ∈ (table c.G m).rules, ∀ D,
    namedType r = some D → TypeLe c.G e.id D → e ∈ c.P := by
  intro e he _ r hr D hD hle
  refine Classical.byContradiction fun hnP => ?_
  have heT : e ∈ touched c := (K.frame.gp e he).resolve_left hnP
  rcases Reach.head hle with heq | ⟨y, hy, hyr⟩
  · exact (K.tabHyp hm).named_untouched hr hD ⟨e, heT, heq⟩
  · obtain ⟨l, hl, hf⟩ := mem_ordEdges.1 hy
    obtain ⟨hty, hlk⟩ := ordFn_some hf
    have hlT : l ∈ touched c := by
      rcases K.frame.gp l hl with hp | ht
      · exact absurd ⟨e, heT, rfl⟩ ((K.survOk l hl hp).2.2 _ _ hlk).1
      · exact ht
    exact K.up5 hm (.inl rfl) hM (mem_delta5_edge hlT hty hlk).2 hyr (names_rule_named hr hD)

theorem ctxHyp'
    (hTyD : ∀ x k D, ¬ TId (touchedOf c) x → ((∃ r ∈ (table c.G m).rules, namedType r = some D) ∨
      ∃ mc ∈ (table c.G m).memberCards, mc.type = D) →
      (Typed holdsAll c.G m k (.ref x) D ↔ Typed holdsAll c.P m k (.ref x) D))
    (hTyV : ∀ v k D, (∃ r ∈ (table c.G m).rules, rangeOf r = some D) →
      Typed holdsAll c.G m k (.val v) D → Typed holdsAll c.P m k (.val v) D) :
    CtxHyp c.G c.P (touchedOf c) m :=
  (K.tabHyp hm).ctxHyp (K.hMem' hm) (K.hMemT' hm) (K.hDesc' hm hM hMP) (K.hLe' hm hM hMP)
    hTyD hTyV (K.hLtP' hm hM hMP) (K.hLb' hm hM hMP)

omit K hm hM hMP in
theorem countP_lt {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a, p a = true → q a = true) →
    (∃ a ∈ l, q a = true ∧ p a = false) → l.countP p < l.countP q
  | [], _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | b :: l, hi, h => by
    have hle : l.countP p ≤ l.countP q := List.countP_mono_left fun a _ => hi a
    rw [List.countP_cons, List.countP_cons]
    obtain ⟨a, ha, hq, hp⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [hq, hp]; omega
    · have := countP_lt hi ⟨a, ha, hq, hp⟩
      cases hb : p b
      · simp; omega
      · simp [hi b hb]; omega

omit K hm hM hMP in
/-- Induction along `refines`: a well-formed chain has no cycle. -/
theorem refines_ind {S : List Element} (hR : Refinement S) {motive : Id → Prop}
    (h : ∀ y, (∀ b ∈ bases S y, motive b) → motive y) (y : Id) : motive y := by
  classical
  generalize hn : (refSubjects S).countP (fun r => decide (reachesRefines S y r)) = n
  induction n using Nat.strongRecOn generalizing y with
  | _ n ih =>
    refine h y fun b hb => ih _ ?_ b rfl
    rw [← hn]
    have hy : y ∈ refSubjects S := refines_mem_refSubjects (mem_bases.1 hb)
    refine countP_lt (fun a ha => ?_) ⟨y, hy, decide_eq_true (.refl : Reach (refinesEdges S) y y), ?_⟩
    · simp only [decide_eq_true_eq] at ha ⊢
      exact Reach.trans (.step .refl (mem_bases.1 hb)) ha
    · simpa using (hR.1 y hy).2.2 b hb

omit K hm hM hMP in
theorem reach_agree {S S' : List Element} {y z : Id}
    (h : ∀ z, reachesRefines S y z → ∀ b, b ∈ bases S z ↔ b ∈ bases S' z) :
    reachesRefines S y z ↔ reachesRefines S' y z := by
  constructor
  · intro hz
    induction hz with
    | refl => exact .refl
    | @step z' w hz' he ih => exact .step ih (mem_bases.1 ((h z' hz' w).1 (mem_bases.2 he)))
  · intro hz
    induction hz with
    | refl => exact .refl
    | @step z' w hz' he ih => exact .step ih (mem_bases.1 ((h z' ih w).2 (mem_bases.2 he)))

omit K hm hM hMP in
/-- A typing of an Element: a type on the chain of its declared type, then `sub_of` Links and Bindings. -/
theorem spineEl {ext : ExtJudge} {S : List Element} {M k x T : Id} (h : Typed ext S M k (.ref x) T) :
    ∃ e r, PS.find S x = some e ∧ reachesRefines S e.type r ∧ Reach (typeEdges S M) r T ∧
      ((r = e.type ∧ refinedAtomB S e.type = false) ∨ refinedAtomB S r = true ∨ refinedAtomB S e.type = true) := by
  generalize ht : Term.ref x = t at h
  induction h with
  | @declared y e hf hr => cases ht; exact ⟨e, _, hf, .refl, .refl, .inl ⟨rfl, hr⟩⟩
  | @baseEl y b e hf hr hb _ => cases ht; exact ⟨e, _, hf, hb, .refl, .inr (.inr hr)⟩
  | @refinedEl y r e hf hr ha _ _ _ => cases ht; exact ⟨e, _, hf, hr, .refl, .inr (.inl ha)⟩
  | sub _ he ih =>
    obtain ⟨e, r, h1, h2, h3, h4⟩ := ih ht
    exact ⟨e, r, h1, h2, .step h3 (List.mem_append_left _ he), h4⟩
  | bound _ hb ih =>
    obtain ⟨e, r, h1, h2, h3, h4⟩ := ih ht
    exact ⟨e, r, h1, h2, .step h3 (List.mem_append_right _ (mem_bindEdges.2 hb)), h4⟩
  | prim => cases ht
  | refined => cases ht

omit K hm hM hMP in
/-- With every External predicate held, an Element of a refined atom type has every type of its chain. -/
theorem chain_typed {G S : List Element} (hR : Refinement G) {M k x : Id} {e : Element}
    (hf : PS.find S x = some e)
    (ha : ∀ z, reachesRefines G e.type z → ∀ b, b ∈ bases G z ↔ b ∈ bases S z)
    (hat : refinedAtomB G e.type = true) (y : Id) :
    reachesRefines G e.type y → Typed holdsAll S M k (.ref x) y := by
  refine refines_ind hR (motive := fun y => reachesRefines G e.type y → Typed holdsAll S M k (.ref x) y) (fun y ih hy => ?_) y
  have hyS := (reach_agree ha).1 hy
  have hb0 : bases S y = [] ↔ bases G y = [] := by
    simp only [List.eq_nil_iff_forall_not_mem]
    exact forall_congr' fun b => not_congr (ha y hy b).symm
  by_cases h0 : bases G y = []
  · exact .baseEl hf (refinedAtomB_congr ha ▸ hat) hyS (hb0.2 h0)
  · have hyA : refinedAtomB G y = true := by
      obtain ⟨q, hq, hnp⟩ := refinedAtomB_iff.1 hat
      obtain ⟨q', hq'⟩ := isTerm_of_subject hR h0
      have : q' = q := hq.2.2.2 q' (Reach.trans hy hq'.2.1) hq'.2.2.1
      exact refinedAtomB_iff.2 ⟨q', hq', this ▸ hnp⟩
    refine .refinedEl hf hyS ?_ (fun b hb => ?_) (fun _ _ => rfl)
    · rw [← refinedAtomB_congr (fun z hz => ha z (Reach.trans hy hz))]; exact hyA
    · have hb := (ha y hy b).2 hb
      exact ih b hb (.step hy (mem_bases.1 hb))

omit K hm hM hMP in
/-- No touched `refines` or predicate Link hangs on the chain of a type that is not in `Δ↓`. -/
theorem chain_un {A : List Element} {x0 y : Id} (hx0 : x0 ∉ deltaDown c A) (hxy : Reach (refinesEdges A) x0 y) :
    ∀ t ∈ touchedOf c, (t.type = P.refines ∨ isPredLinkType t.type = true) → t.subject? ≠ some y := by
  intro t ht hty hs
  have hy5 : y ∈ delta5 c := by
    by_cases hsr : t.type = P.sub_of ∨ t.type = P.refines
    · simp only [Element.subject?, Option.map_eq_some_iff] at hs
      obtain ⟨⟨a, o⟩, hl, rfl⟩ := hs
      refine List.mem_flatMap.2 ⟨t, ht, ?_⟩
      have : (t.type == P.sub_of || t.type == P.refines) = true := by
        rcases hsr with h | h <;> simp [h]
      simp only [this, ite_true, hl]
      cases o <;> simp
    · exact mem_delta5_pred ht (hty.resolve_left fun h => hsr (.inr h)) hs
  refine hx0 ?_
  unfold deltaDown
  refine reachFrom_complete _ _ (Nat.le_refl _) hy5 (reach_rev (Reach.mono (fun p hp => ?_) hxy))
  exact List.mem_append_left _ hp

omit K hm hM hMP in
/-- The chain of a type that is not in `Δ↓` has the same `refines` Links before and after. -/
theorem chain_bases {A B : List Element} (F : Frame A B (touchedOf c)) {x0 y : Id} (hx0 : x0 ∉ deltaDown c A)
    (hxy : Reach (refinesEdges A) x0 y) (b : Id) : b ∈ bases A y ↔ b ∈ bases B y := by
  have hun := chain_un hx0 hxy
  have one : ∀ {A' B' : List Element}, Frame A' B' (touchedOf c) → b ∈ bases A' y → b ∈ bases B' y := by
    intro A' B' F' hb'
    rw [mem_bases, refinesEdges_eq] at hb' ⊢
    obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 hb'
    obtain ⟨hty, hl⟩ := ordFn_some (.inr hf)
    rcases F'.gp e he with hp | ht
    · exact List.mem_filterMap.2 ⟨e, hp, hf⟩
    · exact absurd (by simp [Element.subject?, hl]) (hun e ht (.inl (hty.resolve_left (by
        intro h'; simp (config := {decide := true}) [refinesFn, h'] at hf))))
  exact ⟨one F, one F.symm⟩

omit hM hMP in
/-- A type from which a path of `refines`, then of `sub_of` and Bindings, reaches a name is not in `Δ↓`. -/
theorem not_down {A : List Element} (hA : A = c.G ∨ A = c.P) (hMA : m ∈ closedContexts A) {t0 r D : Id}
    (h1 : Reach (refinesEdges A) t0 r) (h2 : Reach (typeEdges A m) r D) (hn : D ∈ contextNames A m) :
    t0 ∉ deltaDown c A := by
  intro hd
  have h1' : Reach (ordEdges A) t0 r := Reach.mono (fun p hp => List.mem_append_right _ hp) h1
  rcases reach_first_new (es := PS.subOfEdges A) h2 with h | ⟨a, p, h3, h4, h5, -⟩
  · exact K.up5d hm hA hMA hd (Reach.trans h1' (sub_ord h)) hn
  · rcases List.mem_append.1 h3 with h3 | h3
    · exact h4 h3
    · obtain ⟨_, ha⟩ := bindEdge_allowed h3
      exact K.up5d hm hA hMA hd (Reach.trans h1' (sub_ord h5)) (names_allowed ha)

/-- Typing an untouched Element by a type a rule names does not change outside the affected set. The
Element's typing starts on the `refines` chain of its declared type and goes on by `sub_of` and
Bindings (`spineEl`). That chain is untouched, since a type on it reaches the name (`not_down`,
`chain_bases`), and so is the rest of the path (`hU'`). -/
theorem tyD (hR : RefinementsOk c.G) {x k D : Id} (hx : ¬ TId (touchedOf c) x)
    (hD : (∃ r ∈ (table c.G m).rules, namedType r = some D) ∨ ∃ mc ∈ (table c.G m).memberCards, mc.type = D) :
    Typed holdsAll c.G m k (.ref x) D ↔ Typed holdsAll c.P m k (.ref x) D := by
  have hU := K.hU' hm hM hMP D hD
  have hnG : D ∈ contextNames c.G m := by
    rcases hD with ⟨r, hr, hD⟩ | ⟨mc, hmc, rfl⟩
    · exact names_rule_named hr hD
    · exact names_card hmc
  have hnP : D ∈ contextNames c.P m := by
    rcases hD with ⟨r, hr, hD⟩ | ⟨mc, hmc, rfl⟩
    · exact names_rule_named ((K.tabHyp hm).table_rules.1 hr) hD
    · exact names_card ((K.tabHyp hm).table_cards.1 hmc)
  -- a type of the chain that reaches `D` types `x` on the other side, and still reaches `D`
  have path : ∀ {A B : List Element}, Frame A B (touchedOf c) →
      (∀ q, q ∈ bindEdges A m ↔ q ∈ bindEdges B m) →
      (∀ t ∈ touchedOf c, ∀ u v, subOfFn t = some (u, v) → ¬ Reach (typeEdges B m) v D) →
      ∀ {r}, Reach (typeEdges A m) r D → Reach (typeEdges B m) r D := by
    intro A B F hb hU r hr
    refine reach_transfer (fun p hp hn w hw => ?_) hr
    rcases List.mem_append.1 hp with hp | hp
    · rw [subOfEdges_eq] at hp
      rcases F.filterMap_sub (fP := subOfFn) (fun _ _ _ => rfl) hp with h' | ⟨t, ht, -, hf⟩
      · exact absurd (List.mem_append_left _ h') hn
      · subst hw; exact hU t ht p.1 p.2 hf
    · exact absurd (List.mem_append_right _ ((hb p).1 hp)) hn
  have seed : ∀ {S : List Element} {e : Element} {r : Id}, PS.find S x = some e →
      (∀ z, reachesRefines c.G e.type z → ∀ b, b ∈ bases c.G z ↔ b ∈ bases S z) → reachesRefines c.G e.type r →
      ((r = e.type ∧ refinedAtomB c.G e.type = false) ∨ refinedAtomB c.G r = true ∨ refinedAtomB c.G e.type = true) →
      Typed holdsAll S m k (.ref x) r := by
    intro S e r hf ha hr h
    by_cases hat : refinedAtomB c.G e.type = true
    · exact chain_typed hR.1 hf ha hat r hr
    · rcases h with ⟨rfl, h0⟩ | h | h
      · exact .declared hf (refinedAtomB_congr ha ▸ h0)
      · obtain ⟨q, hq, hnp⟩ := refinedAtomB_iff.1 h
        rcases Reach.head hr with heq | ⟨y, hy, -⟩
        · rw [heq] at hat; exact absurd h hat
        · have hne := bases_ne_nil.2 ⟨y, hy⟩
          exact absurd (refinedAtomB_iff.2 ⟨q, isTerm_of_reaches hr hne hq (isTerm_of_subject hR.1 hne), hnp⟩) hat
      · exact absurd h hat
  constructor
  · intro h
    obtain ⟨e, r, hf, hr, hrD, hc⟩ := spineEl h
    have hnd := K.not_down hm (.inl rfl) hM hr hrD hnG
    exact typed_reach (path K.frame (fun _ => (K.tabHyp hm).bindEdges_iff) (fun t ht u v h => (hU t ht u v h).2) hrD)
      (seed (K.frame.find_eq hx ▸ hf) (fun z hz => chain_bases K.frame hnd hz) hr hc)
  · intro h
    obtain ⟨e, r, hf, hr, hrD, hc⟩ := spineEl h
    have hnd := K.not_down hm (.inr rfl) hMP hr hrD hnP
    have hag : ∀ z, reachesRefines c.P e.type z → ∀ b, b ∈ bases c.P z ↔ b ∈ bases c.G z :=
      fun z hz => chain_bases K.frame.symm hnd hz
    refine typed_reach (path K.frame.symm (fun _ => (K.tabHyp hm).bindEdges_iff.symm) (fun t ht u v h => (hU t ht u v h).1) hrD)
      (seed (K.frame.find_eq hx ▸ hf) (fun _ _ _ => Iff.rfl) ((reach_agree hag).1 hr) ?_)
    rw [← refinedAtomB_congr hag, ← refinedAtomB_congr (fun z hz => hag z (Reach.trans hr hz))]
    exact hc

theorem tyV (hR : RefinementsOk c.G)
    {v : Value} {k D : Id} (hD : ∃ r ∈ (table c.G m).rules, rangeOf r = some D)
    (h : Typed holdsAll c.G m k (.val v) D) : Typed holdsAll c.P m k (.val v) D := by
  have hD' : ∃ r ∈ (table c.G m).rules, namedType r = some D := by
    obtain ⟨r, hr, hD⟩ := hD
    refine ⟨r, hr, ?_⟩
    unfold rangeOf at hD; unfold namedType
    split at hD <;> simp_all
  have hnG : D ∈ contextNames c.G m := by obtain ⟨r, hr, hD⟩ := hD'; exact names_rule_named hr hD
  obtain ⟨x0, hc, hr⟩ := spine hR.1 hR.2 h
  have hdown : ∀ d ∈ deltaDown c c.G, ¬ Reach (typeEdges c.G m) d D := by
    intro d hd h
    rcases reach_first_new (es := PS.subOfEdges c.G) h with h | ⟨a, p, h1, h2, h3, -⟩
    · exact K.up5d hm (.inl rfl) hM hd (sub_ord h) hnG
    · rcases List.mem_append.1 h1 with h1 | h1
      · exact h2 h1
      · obtain ⟨_, ha⟩ := bindEdge_allowed h1
        exact K.up5d hm (.inl rfl) hM hd (sub_ord h3) (names_allowed ha)
  -- the spine is a path after
  have hU := K.hU' hm hM hMP D (.inl hD')
  have hr' : Reach (typeEdges c.P m) x0 D := by
    refine reach_transfer (fun p hp hn w hw => ?_) hr
    rcases List.mem_append.1 hp with hp | hp
    · rw [subOfEdges_eq] at hp
      rcases K.frame.filterMap_sub (fP := subOfFn) (fun _ _ _ => rfl) hp with h' | ⟨t, ht, -, hf⟩
      · exact absurd (List.mem_append_left _ h') hn
      · subst hw; exact (hU t ht p.1 p.2 hf).2
    · exact absurd (List.mem_append_right _ (((K.tabHyp hm).bindEdges_iff).1 hp)) hn
  -- the canonical typing is one after
  have hx0 : Typed holdsAll c.P m k (.val v) x0 := by
    suffices ∀ y, Canon holdsAll c.G m k v y → Reach (refinesEdges c.G) x0 y →
        Typed holdsAll c.P m k (.val v) y from this x0 hc .refl
    have hunZ : ∀ y, Reach (refinesEdges c.G) x0 y → ∀ t ∈ touchedOf c,
        (t.type = P.refines ∨ isPredLinkType t.type = true) → t.subject? ≠ some y := by
      intro y hxy t ht hty hs
      have hy5 : y ∈ delta5 c := by
        rcases hty with hty | hty
        · simp only [Element.subject?, Option.map_eq_some_iff] at hs
          obtain ⟨⟨a, o⟩, hl, rfl⟩ := hs
          cases o with
          | ref b => exact (mem_delta5_edge ht (.inr hty) hl).1
          | val w =>
            refine List.mem_flatMap.2 ⟨t, ht, ?_⟩
            have : (t.type == P.sub_of || t.type == P.refines) = true := by simp [hty]
            simp [this, hl]
        · by_cases hsr : t.type = P.sub_of ∨ t.type = P.refines
          · simp only [Element.subject?, Option.map_eq_some_iff] at hs
            obtain ⟨⟨a, o⟩, hl, rfl⟩ := hs
            refine List.mem_flatMap.2 ⟨t, ht, ?_⟩
            have : (t.type == P.sub_of || t.type == P.refines) = true := by
              rcases hsr with h | h <;> simp [h]
            simp only [this, ite_true, hl]
            cases o <;> simp
          · exact mem_delta5_pred ht hty hs
      have hx0d : x0 ∈ deltaDown c c.G := by
        unfold deltaDown
        refine reachFrom_complete _ _ (Nat.le_refl _) hy5 (reach_rev (Reach.mono (fun p hp => ?_) hxy))
        exact List.mem_append_left _ hp
      exact hdown x0 hx0d hr
    have hbasesZ : ∀ y, Reach (refinesEdges c.G) x0 y → ∀ b, b ∈ bases c.G y ↔ b ∈ bases c.P y := by
      intro y hxy b
      have hun := hunZ y hxy
      rw [mem_bases, mem_bases, refinesEdges_eq, refinesEdges_eq]
      constructor
      · intro hb'
        obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 hb'
        obtain ⟨hty, hl⟩ := ordFn_some (.inr hf)
        rcases K.frame.gp e he with hp | ht
        · exact List.mem_filterMap.2 ⟨e, hp, hf⟩
        · exact absurd (by simp [Element.subject?, hl]) (hun e ht (.inl (hty.resolve_left (by
            intro h'; simp (config := {decide := true}) [refinesFn, h'] at hf))))
      · intro hb'
        obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 hb'
        obtain ⟨hty, hl⟩ := ordFn_some (.inr hf)
        rcases K.frame.pg e he with hg | ht
        · exact List.mem_filterMap.2 ⟨e, hg, hf⟩
        · exact absurd (by simp [Element.subject?, hl]) (hun e ht (.inl (hty.resolve_left (by
            intro h'; simp (config := {decide := true}) [refinesFn, h'] at hf))))
    have hatomZ : ∀ y, Reach (refinesEdges c.G) x0 y → refinedAtomB c.G y = refinedAtomB c.P y :=
      fun y hxy => refinedAtomB_congr (fun z hz b => hbasesZ z (Reach.trans hxy hz) b)
    intro y hy
    induction hy with
    | prim => intro _; exact .prim
    | @refined y hb hna _ hp ih =>
      intro hxy
      have hun := hunZ y hxy
      have hbases := hbasesZ y hxy
      have hna' : refinedAtomB c.P y = false := (hatomZ y hxy) ▸ hna
      have hpre : ∀ p, (∀ q mo, p ≠ .external q mo) → (p ∈ preds c.G y ↔ p ∈ preds c.P y) := by
        intro p hp
        rw [mem_preds, mem_preds]
        constructor
        · rintro ⟨e, he, hf⟩
          rcases K.frame.gp e he with h' | ht
          · exact ⟨e, h', predOf_val hf hp⟩
          · exact absurd (predOf_link hf).2 (hun e ht (.inr (predOf_link hf).1))
        · rintro ⟨e, he, hf⟩
          rcases K.frame.pg e he with h' | ht
          · exact ⟨e, h', predOf_val hf hp⟩
          · exact absurd (predOf_link hf).2 (hun e ht (.inr (predOf_link hf).1))
      have hpP : predsHold holdsAll c.P m k y v := by
        obtain ⟨hp1, hp2⟩ := hp
        refine ⟨fun p hpm => ?_, ?_⟩
        · cases p with
          | external q mo => simp [predOk, holdsAll]
          | _ => exact hp1 _ ((hpre _ (by intro q mo h; cases h)).2 hpm)
        · rcases hp2 with h0 | h0
          · left
            rw [List.eq_nil_iff_forall_not_mem]; intro w hw
            rw [mem_oneOfs, ← hpre _ (by intro q mo h; cases h), ← mem_oneOfs, h0] at hw; cases hw
          · right
            rw [mem_oneOfs, ← hpre _ (by intro q mo h; cases h), ← mem_oneOfs]; exact h0
      refine .refined ?_ hna' (fun b hb' => ih b ((hbases b).2 hb') (.step hxy (mem_bases.1 ((hbases b).2 hb')))) hpP
      intro h0
      obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ hb
      have := (hbases b).1 hb'; rw [h0] at this; cases this
  exact typed_reach hr' hx0

end Closed

section Sig
variable (hsG : isSignatureB c.G m = true) (hsP : isSignatureB c.P m = true) (hsC : m ∉ c.C)

include hsG hsP in
omit K in
theorem sig_q : ∀ S, (S = c.G ∨ S = c.P) → ∀ x ∈ closure S m, x ∉ sig0 c S := by
  intro S hS x hx h0
  rcases hS with rfl | rfl
  · exact no4 hm (.inl rfl) (mem_clause4_sig (mem_signatures hsG) hx h0)
  · exact no4 hm (.inr rfl) (mem_clause4_sig (mem_signatures hsP) hx h0)

include hsG hsP hsC

theorem sHome {s' : Id} (hs' : s' ∈ closure c.G m) : ∀ t ∈ touchedOf c, t.home ≠ s' :=
  fun _ ht => K.q_hHome hsG hsC (sig_q hm hsG hsP) hs' ht

theorem own_rules {r : SigRule} : r ∈ (ownTable c.G m).rules ↔ r ∈ (ownTable c.P m).rules := by
  have hq := sig_q hm hsG hsP
  simp only [ownTable, List.mem_flatMap]
  constructor
  · rintro ⟨s', hs', hr⟩
    exact ⟨s', (K.q_closure_eq hq).1 hs', (K.frame.rules_iff K.survOk (K.sHome hm hsG hsP hsC hs')).1 hr⟩
  · rintro ⟨s', hs', hr⟩
    have hs'' := (K.q_closure_eq hq).2 hs'
    exact ⟨s', hs'', (K.frame.rules_iff K.survOk (K.sHome hm hsG hsP hsC hs'')).2 hr⟩

theorem own_cards {mc : MemberCard} : mc ∈ (ownTable c.G m).memberCards ↔ mc ∈ (ownTable c.P m).memberCards := by
  have hq := sig_q hm hsG hsP
  simp only [ownTable, List.mem_flatMap]
  constructor
  · rintro ⟨s', hs', hr⟩
    exact ⟨s', (K.q_closure_eq hq).1 hs',
      (K.frame.memberCards_iff K.survOk K.memberFrozen (K.sHome hm hsG hsP hsC hs')).1 hr⟩
  · rintro ⟨s', hs', hr⟩
    have hs'' := (K.q_closure_eq hq).2 hs'
    exact ⟨s', hs'', (K.frame.memberCards_iff K.survOk K.memberFrozen (K.sHome hm hsG hsP hsC hs'')).2 hr⟩

theorem own_untouched {r : SigRule} (hr : r ∈ (ownTable c.G m).rules) :
    ¬ TId (touchedOf c) r.lt ∧ ∀ D, namedType r = some D → ¬ TId (touchedOf c) D := by
  obtain ⟨s', hs', hr0⟩ := List.mem_flatMap.1 hr
  obtain ⟨e, he, hrl⟩ := ((decodeSig_sound c.G s').2.2.1 r).1 hr0
  have heT : e ∉ touchedOf c := fun ht => K.sHome hm hsG hsP hsC hs' e ht hrl.2.1
  have hp : e ∈ c.P := (K.frame.gp e he).resolve_right heT
  have hsv := K.survOk e he hp
  obtain ⟨-, -, -, hb⟩ := hrl
  rcases hb with ⟨-, T0, hl, hbody⟩ | ⟨-, T0, hl, hbody⟩ | ⟨-, v, lo, hi, hl, -, hbody⟩
  · refine ⟨(hsv.2.2 _ _ hl).1, fun D hD => ?_⟩
    simp only [namedType, hbody, Option.some.injEq] at hD; subst hD; exact (hsv.2.2 _ _ hl).2 _ rfl
  · refine ⟨(hsv.2.2 _ _ hl).1, fun D hD => ?_⟩
    simp only [namedType, hbody, Option.some.injEq] at hD; subst hD; exact (hsv.2.2 _ _ hl).2 _ rfl
  · exact ⟨(hsv.2.2 _ _ hl).1, fun D hD => by simp [namedType, hbody] at hD⟩

theorem own_card_untouched {mc : MemberCard} (h : mc ∈ (ownTable c.G m).memberCards) :
    ¬ TId (touchedOf c) mc.type := by
  obtain ⟨s', hs', hm0⟩ := List.mem_flatMap.1 h
  obtain ⟨e, he, hml⟩ := ((decodeSig_sound c.G s').2.2.2 mc).1 hm0
  obtain ⟨-, hh, -, ml, v, hl, hf, -, hmll, -⟩ := hml
  have heT : e ∉ touchedOf c := fun ht => K.sHome hm hsG hsP hsC hs' e ht hh
  have hp : e ∈ c.P := (K.frame.gp e he).resolve_right heT
  have hsv := K.survOk e he hp
  have hmlx := (hsv.2.2 _ _ hl).1
  have hmlG := find_mem hf
  have hmlP : ml ∈ c.P := by rw [K.frame.find_eq hmlx] at hf; exact find_mem hf
  exact ((K.survOk ml hmlG hmlP).2.2 _ _ hmll).2 mc.type rfl

set_option linter.unusedSectionVars false in
theorem up5s {S : List Element} (hS : S = c.G ∨ S = c.P) {v x : Id}
    (hv : v ∈ delta5 c) (hr : Reach (ordEdges S) v x) (hx : x ∈ sigNames S m) : False := by
  have hs : m ∈ signatures S := by rcases hS with rfl | rfl; exact mem_signatures hsG; exact mem_signatures hsP
  exact no5 hm hS (mem_clause5_sig hs hx (mem_upSet (mem_deltaDown hv) hr))

theorem sigHyp : SigHyp c.G c.P (touchedOf c) m where
  F := K.frame
  hRules := fun _ => K.own_rules hm hsG hsP hsC
  hCards := fun _ => K.own_cards hm hsG hsP hsC
  hDesc := by
    intro a r hr
    have hrP := (K.own_rules hm hsG hsP hsC).1 hr
    have one : ∀ {A B : List Element}, Frame A B (touchedOf c) → (B = c.G ∨ B = c.P) →
        r.lt ∈ sigNames B m → Reach (PS.subOfEdges A) a r.lt → Reach (PS.subOfEdges B) a r.lt := by
      intro A B F hB hn h
      refine reach_transfer (fun p hp hnp v hv hr' => ?_) h
      obtain ⟨e, he, hty, hl⟩ := mem_subOfEdges.1 hp
      have heB : e ∉ B := fun h' => hnp (mem_subOfEdges.2 ⟨e, h', hty, hl⟩)
      have heT : e ∈ touched c := (F.gp e he).resolve_left heB
      subst hv
      exact K.up5s hm hsG hsP hsC hB (mem_delta5_edge heT (.inl hty) hl).2 (sub_ord hr') hn
    cases hG : PS.descends c.G a r.lt <;> cases hP : PS.descends c.P a r.lt <;> try rfl
    · rw [descends_iff] at hP
      have := one K.frame.symm (.inl rfl) (sigNames_lt hr) hP
      rw [← descends_iff, hG] at this; cases this
    · rw [descends_iff] at hG
      have := one K.frame (.inr rfl) (sigNames_lt hrP) hG
      rw [← descends_iff, hP] at this; cases this
  hParam := fun r hr D hD => by
    rw [isParam, isParam, K.frame.typeIs_eq ((K.own_untouched hm hsG hsP hsC hr).2 D hD)]
  hCparam := fun mc hmc => by
    rw [isParam, isParam, K.frame.typeIs_eq (K.own_card_untouched hm hsG hsP hsC hmc)]
  hLe := by
    intro a r hr D hD
    have hnG := sigNames_named hr hD
    have hnP := sigNames_named ((K.own_rules hm hsG hsP hsC).1 hr) hD
    refine K.frame.typeLe_transfer (fun t ht u v hf => ?_)
    obtain ⟨hty, hl⟩ := ordFn_some hf
    have hv := (mem_delta5_edge ht hty hl).2
    exact ⟨fun h => K.up5s hm hsG hsP hsC (.inl rfl) hv h hnG, fun h => K.up5s hm hsG hsP hsC (.inr rfl) hv h hnP⟩
  hLtP := by
    intro L hL
    by_cases hT : TId (touchedOf c) L
    · right; intro r hr
      have hrP := (K.own_rules hm hsG hsP hsC).1 hr
      refine Bool.eq_false_iff.2 fun h => ?_
      rw [descends_iff] at h
      rcases Reach.head h with heq | ⟨y, hy, hyr⟩
      · exact (K.own_untouched hm hsG hsP hsC hr).1 (heq ▸ hT)
      · obtain ⟨e, he, hty, hl⟩ := mem_subOfEdges.1 hy
        have heT : e ∈ touched c := by
          rcases K.frame.pg e he with hg | ht
          · exact absurd hT ((K.survOk e hg he).2.2 _ _ hl).1
          · exact ht
        exact K.up5s hm hsG hsP hsC (.inr rfl) (mem_delta5_edge heT (.inl hty) hl).2 (sub_ord hyr) (sigNames_lt hrP)
    · left
      unfold linkTypes at hL ⊢; rw [mem_dedupIds] at hL ⊢
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hL
      have ⟨heP, hlt⟩ := List.mem_filter.1 he
      have heG : e ∈ c.G := (K.frame.pg e heP).resolve_right (fun ht => hT ⟨e, ht, rfl⟩)
      refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨heG, ?_⟩, rfl⟩
      unfold PS.isLinkType at hlt ⊢; rw [K.frame.typeIn_eq hT]; exact hlt
  hLb := by
    intro e he _ r hr D hD hle
    refine Classical.byContradiction fun hnP => ?_
    have heT : e ∈ touched c := (K.frame.gp e he).resolve_left hnP
    rcases Reach.head hle with heq | ⟨y, hy, hyr⟩
    · exact (K.own_untouched hm hsG hsP hsC hr).2 D hD ⟨e, heT, heq⟩
    · obtain ⟨l, hl, hf⟩ := mem_ordEdges.1 hy
      obtain ⟨hty, hlk⟩ := ordFn_some hf
      have hlT : l ∈ touched c := by
        rcases K.frame.gp l hl with hp | ht
        · exact absurd ⟨e, heT, rfl⟩ ((K.survOk l hl hp).2.2 _ _ hlk).1
        · exact ht
      exact K.up5s hm hsG hsP hsC (.inl rfl) (mem_delta5_edge hlT hty hlk).2 hyr (sigNames_named hr hD)
  hSurv := fun e he hp => (K.survOk e he hp).1
  hOwnRules := fun _ => K.frame.rules_iff K.survOk (K.sHome hm hsG hsP hsC (self_mem_closure _ _))
  hOwnCards := fun _ => K.frame.memberCards_iff K.survOk K.memberFrozen (K.sHome hm hsG hsP hsC (self_mem_closure _ _))
  hParams := by
    intro p
    have hq := sig_q hm hsG hsP
    simp only [params, List.mem_flatMap]
    constructor
    · rintro ⟨s', hs', hp⟩
      exact ⟨s', (K.q_closure_eq hq).1 hs',
        (K.frame.sigParams_iff (K.q_hMemS hsG hsC hq hs') (fun t ht => K.q_hMemST hsG hsC hq hs' ht)).1 hp⟩
    · rintro ⟨s', hs', hp⟩
      have hs'' := (K.q_closure_eq hq).2 hs'
      exact ⟨s', hs'',
        (K.frame.sigParams_iff (K.q_hMemS hsG hsC hq hs'') (fun t ht => K.q_hMemST hsG hsC hq hs'' ht)).2 hp⟩

end Sig

set_option linter.unusedSectionVars false in
theorem home_touched {e : Element} (he : e ∈ c.P) {x : Id} (hh : e.home = x) (hT : TId (touchedOf c) x) :
    e ∈ touched c := by
  rcases K.frame.pg e he with hg | ht
  · exfalso
    have hw := K.wfEl_G hg
    simp only [wfEl, Bool.and_eq_true] at hw
    have hho := hw.1.1.2
    unfold homeOk at hho; simp only [Bool.and_eq_true] at hho
    have hctx := hho.1
    rw [hh] at hctx
    have hpres : ∃ y ∈ c.G, y.id = x := by
      unfold PS.isContext PS.typeOf at hctx
      cases hf : PS.find c.G x with
      | none => rw [hf] at hctx; cases hctx
      | some y => exact ⟨y, find_mem hf, PS.find_id hf⟩
    have hxC : x ∈ c.C := Classical.byContradiction fun hn => K.notTId hpres hn hT
    by_cases hid : e.id = x
    · exact K.surv_C hg he (hid ▸ hxC)
    · exact K.surv_C hg he (K.hA.2.2.2.2.2.2.2.2.2.1 x hxC hctx e hg hh hid)
  · exact ht

theorem newSig (hsP : isSignatureB c.P m = true) (hT : TId (touchedOf c) m) : SigConsistent c.P m := by
  have h4 : m ∉ sig0 c c.P := fun h0 =>
    no4 hm (.inr rfl) (mem_clause4_sig (mem_signatures hsP) (self_mem_closure _ _) h0)
  have hcl : ∀ x ∈ closure c.P m, x = m := by
    intro x hx; rw [mem_closure_iff] at hx
    rcases Reach.head hx with h | ⟨y, hy, -⟩
    · exact h.symm
    · exfalso
      obtain ⟨l, hl, hty, hlk⟩ := mem_ext.1 hy
      have hlT : l ∈ touched c := by
        rcases K.frame.pg l hl with hg | ht
        · exact absurd hT ((K.survOk l hg hl).2.2 _ _ hlk).1
        · exact ht
      exact h4 (mem_sig0_ext hlT hty (by simp [Element.subject?, hlk]))
  have hhome : ∀ e ∈ c.P, e.home = m → False := by
    intro e he hh
    have heT := K.home_touched hm he hh hT
    have hmem : memberB c.P m e.id = true := by rw [← hh]; exact memberB_of_find (K.find_P he)
    exact h4 (mem_sig0 (.inl (mem_clause1 heT hmem)) hsP)
  apply sigConsistent_of_empty
  · rw [List.eq_nil_iff_forall_not_mem]; intro r hr
    obtain ⟨s', hs', hr0⟩ := List.mem_flatMap.1 hr
    rw [hcl s' hs'] at hr0
    obtain ⟨e, he, hrl⟩ := ((decodeSig_sound c.P m).2.2.1 r).1 hr0
    exact hhome e he hrl.2.1
  · rw [List.eq_nil_iff_forall_not_mem]; intro mc hmc
    obtain ⟨s', hs', hm0⟩ := List.mem_flatMap.1 hmc
    rw [hcl s' hs'] at hm0
    obtain ⟨e, he, hml⟩ := ((decodeSig_sound c.P m).2.2.2 mc).1 hm0
    exact hhome e he hml.2.1

end Aff

end Aff.Proper
namespace AffProof


end AffProof

-- @tg: verifies:: [[openspec:typing#Affected contexts]] {level: proof}
/-- Outside the affected set, the judgment of a kernel-clean candidate on a
typed-well-formed graph does not change. Without `hG` it is false (`Fx.ceGiven`), and
without `hm` too (`Fx.ccGiven`: a `Shaped` candidate whose `C` is not cascade-closed). -/
theorem affected_complete {c : Cand} {m : Id} (hk : Rules.all c = []) (hwf : WF c.H c.g) (_hc : c.Shaped)
    (hm : ∃ H g d clock, c = mkCand H g d (txTime g clock)) (hG : TypedWF holdsAll c.G)
    (h : m ∉ affected c) : judged c.G m = judged c.P m := by
  open Aff AffProof in
  have K := Proper.of_mk hk hwf hm
  rw [(typedWF_iff_judged.1 hG).1 m]; symm
  obtain ⟨hGc, hGs, hGr⟩ := hG
  unfold judged
  rw [List.append_eq_nil_iff]
  constructor
  · split
    · rename_i hcl
      obtain ⟨⟨c', s⟩, hcs⟩ : ∃ p, p ∈ conformances c.P m := by
        unfold closedB at hcl
        cases hh : conformances c.P m with
        | nil => simp [hh] at hcl
        | cons p _ => exact ⟨p, by simp⟩
      have hcsG := (K.conf_iff h).2 hcs
      have hclG : closedB c.G m = true := by
        unfold closedB; cases hh : conformances c.G m with
        | nil => simp [hh] at hcsG
        | cons _ _ => rfl
      have hM := mem_closedContexts hcsG
      have hMP := mem_closedContexts hcs
      exact contextViolations_nil ((K.ctxHyp' h hM hMP (fun _ _ _ hx hD => K.tyD h hM hMP hGr hx hD)
        (fun _ _ _ hD hty => K.tyV h hM hMP hGr hD hty)).conforms_t
        (hGc m hclG))
    · rfl
  · split
    · rename_i hsP
      by_cases hT : TId (touchedOf c) m
      · exact sigViolations_nil (K.newSig h hsP hT)
      · have hsG : isSignatureB c.G m = true := by
          unfold isSignatureB at hsP ⊢; rw [K.frame.typeIs_eq hT]; exact hsP
        have hsC : m ∉ c.C := by
          intro hC
          unfold isSignatureB PS.typeIs PS.typeOf at hsG
          cases hf : PS.find c.G m with
          | none => rw [hf] at hsG; cases hsG
          | some e =>
            exact hT ⟨e, Proper.mem_T.2 (.inr ⟨find_mem hf, by rw [PS.find_id hf]; exact hC⟩), PS.find_id hf⟩
        exact sigViolations_nil ((K.sigHyp h hsG hsP hsC).sigConsistent_t (hGs m hsG))
    · rfl

-- @tg: verifies:: [[openspec:typing#FastChecker verdict]] {level: proof}
/-- On a typed-well-formed graph, the FastChecker accepts exactly when the graph
after the delta is typed-well-formed. -/
theorem fastcheck_preserves_typedwf {c : Cand} (hk : Rules.all c = []) (hwf : WF c.H c.g) (hc : c.Shaped)
    (hm : ∃ H g d clock, c = mkCand H g d (txTime g clock)) (hG : TypedWF holdsAll c.G) : fastCheck c = [] ↔ TypedWF holdsAll c.P := by
  have hG' := typedWF_iff_judged.1 hG
  constructor
  · intro h
    have hs := fastcheck_sound h
    refine typedWF_iff_judged.2 ⟨fun m => ?_, ?_⟩
    · by_cases hm' : m ∈ affected c
      · exact hs.1 m hm'
      · unfold Judged; rw [← affected_complete hk hwf hc hm hG hm']; exact hG'.1 m
    · cases hr : refTouched c
      · rw [← refinement_untouched hc (by simp [hr])]; exact hG'.2
      · exact refinementsOk_iff_nil.1 (hs.2 hr)
  · intro hP
    have hP' := typedWF_iff_judged.1 hP
    exact fastcheck_exact ⟨fun m _ => hP'.1 m, fun _ => refinementsOk_iff_nil.2 hP'.2⟩

theorem elementObligations_ctx {S : List Element} {M x r : Id} {o : Obligation}
    (h : o ∈ elementObligations S M x r) : o.ctx = M := by
  simp only [elementObligations, List.mem_filterMap] at h
  obtain ⟨p, -, hp⟩ := h
  split at hp
  · cases hp; rfl
  · cases hp

theorem mem_contextObligations_ctx {S : List Element} {M : Id} {o : Obligation}
    (h : o ∈ contextObligations S M) : o.ctx = M := by
  have tm : ∀ k t T, o ∈ termObligations S M k t T → o.ctx = M := by
    intro k t T ht
    cases t with
    | ref x =>
      simp only [termObligations] at ht
      split at ht
      · simp only [List.mem_flatMap] at ht
        obtain ⟨r, -, hr⟩ := ht
        exact elementObligations_ctx hr
      · cases ht
    | val v =>
      simp only [termObligations, List.mem_flatMap, List.mem_filterMap] at ht
      obtain ⟨_, -, p, -, hp⟩ := ht
      split at hp
      · cases hp; rfl
      · cases hp
  simp only [contextObligations, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨p, -, hp⟩ | hm
  · split at hp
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
  · simp only [memberObligations, List.mem_flatMap] at hm
    obtain ⟨x, -, hx⟩ := hm
    split at hx
    · split at hx
      · simp only [List.mem_flatMap] at hx
        obtain ⟨r, -, hr⟩ := hx
        exact elementObligations_ctx hr
      · cases hx
    · cases hx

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
  suffices ∀ s, RunReachable H s → Reachable H s.1 ∧ WF H s.1 ∧
      (s.2 = some "fast" → TypedWF holdsAll s.1.liveSet) by
    exact ⟨(this _ h).2.1, (this _ h).2.2 rfl⟩
  intro s hs
  induction hs with
  | init => exact ⟨.base, base_wf_any H, fun h => by cases h⟩
  | step _ hst ih =>
    cases hst with
    | @fast g g' last d clock r hc =>
      obtain ⟨hk, hchk, hcm, hlive⟩ := commitChecked_ok hc
      refine ⟨.step ih.1 hcm, commit_preserves_wf ih.1 ih.2.1 hcm, fun _ => ?_⟩
      show TypedWF holdsAll g'.liveSet
      rw [hlive]
      by_cases hl : last = some "fast"
      · simp only [fastCheckAfter, hl, ite_true] at hchk
        exact (fastcheck_preserves_typedwf hk ih.2.1 (mkCand_shaped _ _ _ _) ⟨_, _, _, _, rfl⟩ (ih.2.2 hl)).1 hchk
      · simp only [fastCheckAfter, hl, ite_false] at hchk
        exact fullcheck_iff.1 hchk
    | @other g g' last d clock r chk name hc hn =>
      obtain ⟨-, -, hcm, -⟩ := commitChecked_ok hc
      refine ⟨.step ih.1 hcm, commit_preserves_wf ih.1 ih.2.1 hcm, fun h => ?_⟩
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

/-- Why `affected_complete` assumes `TypedWF holdsAll c.G`: r0 (73500) `refines` Int and
is `sub_of` the plain type b (73501), r' (73502) `refines` b and Int (two terminals, a
`refinement` violation before), Team has `age range r'`, and team42 has `age alice 5`. A `min_value 10` on r0
changes whether 5 is an r' (through b), yet `U` holds only the types at or above r0. -/
def ceGiven : List Delta :=
  [[conf42, atom 73500 lib 2, atom 73501 lib 2, atom 73502 lib 2,
    link 73503 lib 13 73500 (ref 22), link 73504 lib 12 73500 (ref 73501),
    link 73505 lib 13 73502 (ref 73501), link 73509 lib 13 73502 (ref 22),
    link 73506 team 15 age (ref 73502)],
   [link 73507 team42 age alice (int 5)]]
def ceWhen : Delta := [link 73508 lib 29 73500 (int 10)]

#guard (candOf ceGiven ceWhen).map (fun c =>
  (fullCheckS c.G == [], (affected c).contains ⟨team42⟩,
   (judged c.G ⟨team42⟩).map toV, (judged c.P ⟨team42⟩).map toV)) ==
  some (false, false, [], [v "range" [73507, 73506] (some team42)])

/-- Why `affected_complete` assumes the candidate is `mkCand`'s: team42 conforms to Team,
Team has `owner range person` and team42 has `owner owns7 alice`. A `Shaped` candidate
that retracts alice without its cascade keeps the owner Link live, is kernel-clean and
leaves team42 outside `affected`, yet team42's judgment changes; `mkCand` puts the Link in `C`. -/
def ccGiven : List Delta :=
  [[conf42, link 73600 team 15 owner (ref person)], [link 73601 team42 owner owns7 (ref alice)]]

def ccCand : Option Cand := (graphOf ccGiven).map fun g =>
  let t := txTime g (clockAfter ccGiven)
  let C : List Id := [⟨alice⟩]
  { H := blake3, g := g, t := t, d := [retract alice], R := [⟨alice⟩], C := C, N := [], noops := [],
    post := g.map (closeAt C t) ++ [] }

#guard ccCand.map (fun c => (Rules.all c == [], fullCheckS c.G == [], (affected c).contains ⟨team42⟩,
  (judged c.G ⟨team42⟩).map toV, (judged c.P ⟨team42⟩).map toV)) ==
  some (true, true, false, [], [v "range" [73601, 73600] (some team42)])
#guard (graphOf ccGiven).map (fun g =>
  (mkCand blake3 g [retract alice] (txTime g (clockAfter ccGiven))).C.map (·.raw)) == some [alice, 73601]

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
