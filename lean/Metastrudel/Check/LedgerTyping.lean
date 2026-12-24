import Metastrudel.Check.LedgerFrames
import Metastrudel.FastCheck

/-!
# Typing does not read the Ledger

Task 2.3 of `prove-checker-invariants`. For a live set `S` with an isolated, shaped Ledger (`Side S`),
every typing function gives the same list on `S` and on `S.filter cl`, which is `S` without the
Elements homed in the Ledger. A Ledger commit leaves `S.filter cl` as it is (`sim_of_commit`), so the
typing violations and the obligations are the same lists before and after.
-/
namespace Metastrudel
namespace Check
namespace LF

open Typing Typing.Aff

variable {S : List Element}

/-- The live set without the Ledger. -/
abbrev Rs (S : List Element) : List Element := S.filter cl

/-- The types an Element of the Ledger can have. -/
def vTypes : List Id := Chk.Verdict :: verdictLinkTypes

theorem Side.vt (A : Side S) {e : Element} (he : e ∈ S) (hh : e.home = ledger) : e.type ∈ vTypes := by
  rcases A.type_mem he hh with h | h
  · exact h ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ h

theorem mem_rs {e : Element} : e ∈ Rs S ↔ e ∈ S ∧ e.home ≠ ledger := by
  simp [Rs, cl]

theorem Side.sim (A : Side S) : Sim S (Rs S) := by
  have hno : ∀ x, homedLedger (Rs S) x = false := fun x => by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨e, he, -, hh⟩ := homedLedger_iff.1 h
    exact (mem_rs.1 he).2 hh
  have hb : ∀ b ∈ Metastrudel.base, b.home ≠ ledger := by decide +kernel
  refine ⟨A, ⟨A.u.filter _, fun b hbm => mem_rs.2 ⟨A.base b hbm, hb b hbm⟩,
    fun l hl => A.res l (mem_rs.1 hl).1, fun e he hh => absurd hh (mem_rs.1 he).2,
    fun _ _ _ x _ => hno x, fun e _ => hno _⟩, ?_⟩
  unfold Rs; rw [List.filter_filter]; simp

/-! ## Reading lists -/

theorem Side.filterMap_eq (_ : Side S) {β} {f f' : Element → Option β} (h0 : ∀ e ∈ S, e.home = ledger → f e = none)
    (h : ∀ e ∈ S, e.home ≠ ledger → f e = f' e) : S.filterMap f = (Rs S).filterMap f' := by
  rw [← filterMap_cl h0]
  have : ∀ l : List Element, (∀ e ∈ l, f e = f' e) → l.filterMap f = l.filterMap f' := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self, ih fun e he => h e (List.mem_cons_of_mem _ he)]
  exact this _ fun e he => h e (mem_rs.1 he).1 (mem_rs.1 he).2

theorem Side.filter_eq (_ : Side S) {q q' : Element → Bool} (h0 : ∀ e ∈ S, e.home = ledger → q e = false)
    (h : ∀ e ∈ S, e.home ≠ ledger → q e = q' e) : S.filter q = (Rs S).filter q' := by
  unfold Rs
  rw [List.filter_filter]
  refine List.filter_congr fun e he => ?_
  by_cases hl : e.home = ledger
  · simp [h0 e he hl, cl, hl]
  · simp [cl, hl, h e he hl]

theorem Side.any_eq (A : Side S) {q q' : Element → Bool} (h0 : ∀ e ∈ S, e.home = ledger → q e = false)
    (h : ∀ e ∈ S, e.home ≠ ledger → q e = q' e) : S.any q = (Rs S).any q' := by
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hq⟩
    have hl : e.home ≠ ledger := fun hl => by rw [h0 e he hl] at hq; cases hq
    exact ⟨e, mem_rs.2 ⟨he, hl⟩, by rw [← h e he hl]; exact hq⟩
  · rintro ⟨e, he, hq⟩
    obtain ⟨he, hl⟩ := mem_rs.1 he
    exact ⟨e, he, by rw [h e he hl]; exact hq⟩

/-! ## Elements and their types -/

theorem hl_rs (x : Id) : homedLedger (Rs S) x = false := by
  rw [Bool.eq_false_iff]; intro h
  obtain ⟨e, he, -, hh⟩ := homedLedger_iff.1 h
  exact (mem_rs.1 he).2 hh

theorem Side.find_rs (A : Side S) {x : Id} (hx : homedLedger S x = false) : PS.find S x = PS.find (Rs S) x :=
  A.sim.find_eq hx (hl_rs x)

theorem Side.typeOf_rs (A : Side S) (x : Id) :
    PS.typeOf S x = PS.typeOf (Rs S) x ∨ (PS.typeOf (Rs S) x = none ∧ ∃ t ∈ vTypes, PS.typeOf S x = some t) := by
  cases hx : homedLedger S x with
  | false => left; unfold PS.typeOf; rw [A.find_rs hx]
  | true =>
    right
    obtain ⟨e, he, rfl, hh⟩ := homedLedger_iff.1 hx
    constructor
    · have : PS.find (Rs S) e.id = none := by
        cases hf : PS.find (Rs S) e.id with
        | none => rfl
        | some e' =>
          obtain ⟨he', hid⟩ := (find_iff (A.u.filter _)).1 hf
          have h1 := A.find_self (mem_rs.1 he').1
          rw [hid, A.find_self he] at h1; cases h1
          exact absurd hh (mem_rs.1 he').2
      simp [PS.typeOf, this]
    · exact ⟨e.type, A.vt he hh, by simp [PS.typeOf, A.find_self he]⟩

theorem Side.typeIs_rs (A : Side S) (x : Id) {t : Id} (ht : t ∉ vTypes) : PS.typeIs S x t = PS.typeIs (Rs S) x t := by
  unfold PS.typeIs
  rcases A.typeOf_rs x with h | ⟨h1, u, hu, h2⟩
  · rw [h]
  · rw [h1, h2]
    have : u ≠ t := fun h => ht (h ▸ hu)
    simp [this]

theorem Side.typeIn_rs (A : Side S) (x : Id) {ts : List Id} (ht : ∀ t ∈ vTypes, ts.contains t = false) :
    PS.typeIn S x ts = PS.typeIn (Rs S) x ts := by
  unfold PS.typeIn
  rcases A.typeOf_rs x with h | ⟨h1, u, hu, h2⟩
  · rw [h]
  · rw [h1, h2]; exact ht u hu

theorem Side.isParam_rs (A : Side S) : isParam S = isParam (Rs S) := funext fun x => A.typeIs_rs x (by decide)
theorem Side.isLinkType_rs (A : Side S) : PS.isLinkType S = PS.isLinkType (Rs S) :=
  funext fun x => A.typeIn_rs x (by decide)
theorem Side.isType_rs (A : Side S) : PS.isType S = PS.isType (Rs S) := funext fun x => by
  unfold PS.isType PS.isAtomType; rw [A.isLinkType_rs, A.typeIs_rs x (by decide)]
theorem Side.isSignatureB_rs (A : Side S) : isSignatureB S = isSignatureB (Rs S) :=
  funext fun x => A.typeIs_rs x (by decide)

/-- A type of the Ledger's Elements, as the base declares it. -/
theorem Side.vType_decl (A : Side S) {t : Id} (ht : t ∈ vTypes) : isParam S t = false ∧ PS.isType S t = true ∧ bases S t = [] := by
  have h1 : ∀ t ∈ vTypes, ∃ b ∈ Metastrudel.base, b.id = t ∧ (b.type = P.Type_ ∨ b.type = P.LinkType ∨ b.type = P.Attribute) := by
    decide +kernel
  have hres : ∀ t ∈ vTypes, t.isReserved = true := by decide
  have hno : ∀ l ∈ Metastrudel.base, l.type = P.refines → ∀ s ∈ l.subject?, s ∉ vTypes := by decide +kernel
  obtain ⟨b, hb, rfl, hty⟩ := h1 t ht
  have hf := A.find_self (A.base b hb)
  have htp : PS.typeOf S b.id = some b.type := by simp [PS.typeOf, hf]
  refine ⟨?_, ?_, ?_⟩
  · unfold isParam PS.typeIs; rw [htp]
    rcases hty with h | h | h <;> rw [h] <;> decide
  · unfold PS.isType PS.isAtomType PS.isLinkType PS.typeIs PS.typeIn; rw [htp]
    rcases hty with h | h | h <;> rw [h] <;> decide
  · rw [List.eq_nil_iff_forall_not_mem]; intro a ha
    rw [mem_bases, refinesEdges_eq] at ha
    obtain ⟨l, hl, hf⟩ := List.mem_filterMap.1 ha
    obtain ⟨hty, hlk⟩ : l.type = P.refines ∧ l.link = some (b.id, .ref a) := by
      unfold refinesFn at hf
      split at hf
      · rename_i h; refine ⟨h, ?_⟩
        split at hf
        · rename_i heq; cases hf; exact heq
        · cases hf
      · cases hf
    exact hno l (A.res l hl _ _ hlk (hres _ ht)) hty _ (by simp [Element.subject?, hlk]) ht

/-! ## Edges -/

theorem Side.ne (A : Side S) {e : Element} (he : e ∈ S) (hh : e.home = ledger) {t : Id} (ht : t ∉ vTypes) : e.type ≠ t :=
  fun h => ht (h ▸ A.vt he hh)

theorem Side.subOf_rs (A : Side S) : PS.subOfEdges S = PS.subOfEdges (Rs S) := A.subOf.symm

theorem Side.refines_rs (A : Side S) : refinesEdges S = refinesEdges (Rs S) :=
  A.filterMap_eq (fun e he hh => by simp [A.ne he hh (t := P.refines) (by decide)]) fun _ _ _ => rfl

theorem Side.extends_rs (A : Side S) : extendsEdges S = extendsEdges (Rs S) :=
  A.filterMap_eq (fun e he hh => by simp [A.ne he hh (t := P.extends_) (by decide)]) fun _ _ _ => rfl

theorem Side.conf_rs (A : Side S) : conformances S = conformances (Rs S) := funext fun _ =>
  A.filterMap_eq (fun e he hh => by simp [A.ne he hh (t := P.conforms_to) (by decide)]) fun _ _ _ => rfl

theorem Side.descends_rs (A : Side S) : PS.descends S = PS.descends (Rs S) := by
  funext x y; unfold PS.descends; rw [Query.supers_eq A.subOf_rs x]

theorem Side.isMem_rs (A : Side S) : PS.isMembershipType S = PS.isMembershipType (Rs S) := by
  funext x; unfold PS.isMembershipType; rw [A.descends_rs]

theorem Side.bases_rs (A : Side S) : bases S = bases (Rs S) := by funext r; unfold bases; rw [A.refines_rs]
theorem Side.reachRefines_rs (A : Side S) : reachRefines S = reachRefines (Rs S) := by
  funext r; unfold reachRefines; rw [A.refines_rs]
theorem Side.termOf_rs (A : Side S) : termOf S = termOf (Rs S) := termOf_congr A.refines_rs
theorem Side.baseOf_rs (A : Side S) : baseOf S = baseOf (Rs S) := baseOf_congr A.refines_rs
theorem Side.refAtom_rs (A : Side S) : refinedAtomB S = refinedAtomB (Rs S) := by
  funext r; unfold refinedAtomB; rw [A.termOf_rs]
theorem Side.refCands_rs (A : Side S) : refCands S = refCands (Rs S) := by unfold refCands; rw [A.refines_rs]
theorem Side.leB_rs (A : Side S) : leB S = leB (Rs S) := by
  funext a b; unfold leB ordEdges; rw [A.refines_rs, A.subOf_rs]

theorem Side.closure_rs (A : Side S) : closure S = closure (Rs S) := by
  funext s
  have hlen : ∀ W : List Element, (extendsEdges W).length ≤ W.length := fun W => List.length_filterMap_le _ _
  have h1 := List.length_filter_le (fun y => !([s] : List Id).contains y) ((extendsEdges S).map (·.2))
  have h2 := hlen S
  have h3 := hlen (Rs S)
  simp only [List.length_map] at h1
  unfold closure
  rw [← A.extends_rs] at h3 ⊢
  apply Query.reachFrom_fuel <;> omega

/-! ## Signatures and rule tables -/

theorem Side.memberFast_rs (A : Side S) (m : Id) {x : Id} (hx : homedLedger S x = false) :
    memberFast S m x = memberFast (Rs S) m x := by
  rw [memberFast_eq, memberFast_eq]; exact A.sim.memberB_eq m hx (hl_rs x)

theorem Side.client (A : Side S) {e : Element} (he : e ∈ S) (hh : e.home ≠ ledger) : homedLedger S e.id = false := by
  rw [A.hl_of he]; simpa using hh

theorem Side.memberFast_ledger (A : Side S) {m : Id} (hm : m ≠ ledger) {e : Element} (he : e ∈ S)
    (hh : e.home = ledger) : memberFast S m e.id = false := by
  rw [memberFast_eq]; exact A.memberB_ledger hm he hh

theorem Side.ends (A : Side S) {e : Element} (he : e ∈ S) (hh : e.home ≠ ledger) {s : Id} {o : Term}
    (hl : e.link = some (s, o)) : homedLedger S s = false ∧ ∀ x, o = .ref x → homedLedger S x = false :=
  ⟨A.iso e he hh s (by cases o <;> simp [Element.krefs, hl]),
   fun x hx => A.iso e he hh x (by subst hx; simp [Element.krefs, hl])⟩

theorem Side.ruleOf_rs (A : Side S) (s : Id) : S.filterMap (ruleOf S s) = (Rs S).filterMap (ruleOf (Rs S) s) :=
  A.filterMap_eq
    (fun e he hh => by
      have h1 := A.ne he hh (t := P.domain) (by decide)
      have h2 := A.ne he hh (t := P.range) (by decide)
      have h3 := A.ne he hh (t := P.card) (by decide)
      unfold ruleOf
      simp only [h1, h2, h3, ite_false]
      split
      · split
        · split <;> rfl
        · rfl
      · rfl)
    fun e _ _ => by unfold ruleOf; rw [A.isLinkType_rs]

theorem Side.memberCardOf_rs (A : Side S) (s : Id) :
    S.filterMap (memberCardOf S s) = (Rs S).filterMap (memberCardOf (Rs S) s) :=
  A.filterMap_eq
    (fun e he hh => by
      have h3 := A.ne he hh (t := P.card) (by decide)
      unfold memberCardOf; simp [h3])
    fun e he hh => by
      unfold memberCardOf; rw [A.isMem_rs]
      cases hl : e.link with
      | none => rfl
      | some p =>
        obtain ⟨m, o⟩ := p
        have := A.find_rs (A.ends he hh hl).1
        cases o with
        | ref _ => rfl
        | val _ => dsimp only; rw [this]

theorem Side.decodeSig_rs (A : Side S) : decodeSig S = decodeSig (Rs S) := by
  funext s
  have ht : (S.filter fun e => memberTypeKinds.contains e.type && memberFast S s e.id) =
      (Rs S).filter fun e => memberTypeKinds.contains e.type && memberFast (Rs S) s e.id :=
    A.filter_eq
      (fun e he hh => by
        have : ∀ t ∈ vTypes, memberTypeKinds.contains t = false := by decide
        rw [this _ (A.vt he hh)]; rfl)
      fun e he hh => by rw [A.memberFast_rs s (A.client he hh)]
  have hp : (S.filter fun e => e.type == P.Parameter && memberFast S s e.id) =
      (Rs S).filter fun e => e.type == P.Parameter && memberFast (Rs S) s e.id :=
    A.filter_eq (fun e he hh => by simp [A.ne he hh (t := P.Parameter) (by decide)])
      fun e he hh => by rw [A.memberFast_rs s (A.client he hh)]
  unfold decodeSig
  rw [ht, hp, A.ruleOf_rs s, A.memberCardOf_rs s]

theorem Side.params_rs (A : Side S) : params S = params (Rs S) := by
  funext s; unfold params; rw [A.closure_rs, A.decodeSig_rs]

theorem Side.ownTable_rs (A : Side S) : ownTable S = ownTable (Rs S) := by
  funext s; unfold ownTable; rw [A.closure_rs, A.decodeSig_rs]

theorem Side.bindings_rs (A : Side S) : bindings S = bindings (Rs S) := funext fun c =>
  A.filter_eq (fun e he hh => by rw [(A.vType_decl (A.vt he hh)).1]; rfl) fun e _ _ => by rw [A.isParam_rs]

theorem Side.bindingOf_rs (A : Side S) {c : Id} (hc : homedLedger S c = false) (p : Id) :
    bindingOf S c p = bindingOf (Rs S) c p := by
  have : (S.filter fun l => l.type == p && l.subject? == some c) =
      (Rs S).filter fun l => l.type == p && l.subject? == some c :=
    A.filter_eq (fun e he hh => by
      have : (e.subject? == some c) = false := by
        rw [beq_eq_false_iff_ne]; intro hs
        rcases ledgerShape_iff.1 (A.sh e he hh) with ⟨hl, -⟩ | ⟨x, o, hl, -, hx⟩
        · simp [Element.subject?, hl] at hs
        · simp only [Element.subject?, hl, Option.map_some, Option.some.injEq] at hs
          rw [hs, hc] at hx; cases hx
      rw [this, Bool.and_false]) fun _ _ _ => rfl
  unfold bindingOf; rw [this]

/-- The conformances of a Context are outside the Ledger. -/
theorem Side.conf_client (A : Side S) {M : Id} {cs : Id × Id} (h : cs ∈ conformances S M) :
    homedLedger S cs.1 = false := by
  rw [conformances_eq] at h
  obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 h
  have hty : e.type = P.conforms_to ∧ e.id = cs.1 := by
    unfold confFn at hf
    split at hf
    · rename_i hty
      refine ⟨hty, ?_⟩
      split at hf
      · split at hf
        · cases hf; rfl
        · cases hf
      · cases hf
    · cases hf
  rw [← hty.2]
  exact A.client he fun hh => A.ne he hh (t := P.conforms_to) (by decide) hty.1

/-- A list built from the conformances reads each conformance alike. -/
theorem Side.conf_flatMap (A : Side S) {β} (M : Id) {f f' : Id × Id → List β}
    (h : ∀ cs, homedLedger S cs.1 = false → f cs = f' cs) :
    (conformances S M).flatMap f = (conformances (Rs S) M).flatMap f' := by
  rw [← A.conf_rs]
  have : ∀ l : List (Id × Id), (∀ cs ∈ l, f cs = f' cs) → l.flatMap f = l.flatMap f' := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih fun e he => h e (List.mem_cons_of_mem _ he)]
  exact this _ fun cs hcs => h cs (A.conf_client hcs)

theorem Side.resolve_rs (A : Side S) {c : Id} (hc : homedLedger S c = false) : resolve S c = resolve (Rs S) c := by
  funext x; unfold resolve; rw [A.isParam_rs, A.bindingOf_rs hc]

theorem Side.sigTable_rs (A : Side S) {c : Id} (hc : homedLedger S c = false) (s : Id) :
    sigTable S c s = sigTable (Rs S) c s := by
  have h1 : resolveRule S c = resolveRule (Rs S) c := by
    funext r; unfold resolveRule resolveBody; rw [A.resolve_rs hc]
  have h2 : resolveCard S c = resolveCard (Rs S) c := by funext r; unfold resolveCard; rw [A.resolve_rs hc]
  unfold sigTable; rw [A.closure_rs, A.decodeSig_rs, h1, h2]

theorem Side.table_rs (A : Side S) : table S = table (Rs S) := by
  funext M
  have : (conformances S M).map (fun (c, s) => sigTable S c s) =
      (conformances (Rs S) M).map fun (c, s) => sigTable (Rs S) c s := by
    rw [← A.conf_rs]
    exact List.map_congr_left fun cs hcs => A.sigTable_rs (A.conf_client hcs) cs.2
  unfold table; rw [this]

theorem Side.allowed_rs (A : Side S) : allowed S = allowed (Rs S) := by
  funext M c; unfold allowed; rw [A.conf_rs, A.closure_rs, A.decodeSig_rs, A.bindings_rs]

theorem Side.typeEdges_rs (A : Side S) : typeEdges S = typeEdges (Rs S) := by
  funext M
  have : bindEdges S M = bindEdges (Rs S) M :=
    A.conf_flatMap M fun cs hcs => by
      simp only [A.bindings_rs, A.bindingOf_rs hcs]
  unfold typeEdges; rw [this, A.subOf_rs]

theorem Side.typeReach_rs (A : Side S) : typeReach S = typeReach (Rs S) := by
  funext M s; unfold typeReach; rw [A.typeEdges_rs]

/-! ## Predicates and type sets -/

theorem Side.modeOf_rs (A : Side S) {x : Id} (hx : homedLedger S x = false) : Typing.modeOf S x = Typing.modeOf (Rs S) x := by
  have key : ∀ (l : List Element) (f : Element → Option ExtMode), (∀ e ∈ l, e.home = ledger → f e = none) →
      l.findSome? f = (l.filter cl).findSome? f := by
    intro l f
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
      by_cases hh : a.home = ledger
      · have hc : ¬ cl a = true := by simp [cl, hh]
        rw [List.filter_cons_of_neg hc, List.findSome?_cons, h a List.mem_cons_self hh, ih]
      · have hc : cl a = true := by simpa [cl] using hh
        rw [List.filter_cons_of_pos hc, List.findSome?_cons, List.findSome?_cons, ih]
  unfold Typing.modeOf
  rw [key S _ fun e he hh => ?_]
  have : (e.subject? == some x) = false := by
    rw [beq_eq_false_iff_ne]; intro hs
    rcases ledgerShape_iff.1 (A.sh e he hh) with ⟨hl, -⟩ | ⟨y, o, hl, -, hy⟩
    · simp [Element.subject?, hl] at hs
    · simp only [Element.subject?, hl, Option.map_some, Option.some.injEq] at hs
      rw [hs, hx] at hy; cases hy
  simp [this]

theorem Side.preds_rs (A : Side S) : preds S = preds (Rs S) := funext fun r =>
  A.filterMap_eq
    (fun e he hh => by
      have h1 := A.ne he hh (t := P.min_value) (by decide)
      have h2 := A.ne he hh (t := P.max_value) (by decide)
      have h3 := A.ne he hh (t := P.one_of) (by decide)
      have h4 := A.ne he hh (t := P.length) (by decide)
      have h5 := A.ne he hh (t := P.pattern) (by decide)
      have h6 := A.ne he hh (t := extLinkType) (by decide)
      unfold predOf
      split
      · split
        · rfl
        · simp [h1, h2, h3, h4, h5]
      · simp [h6]
      · rfl)
    fun e he hh => by unfold predOf; rw [A.modeOf_rs (A.client he hh)]

theorem Side.elObl_rs (A : Side S) : elementObligations S = elementObligations (Rs S) := by
  funext M x r; unfold elementObligations; rw [A.preds_rs]

theorem Side.predsB_rs (A : Side S) (ext : ExtJudge) : predsB ext S = predsB ext (Rs S) := by
  funext M k r v; unfold predsB oneOfs; rw [A.preds_rs]

theorem Side.gTypes_rs (A : Side S) : gTypes S = gTypes (Rs S) := by
  funext M seed adm
  have : ∀ n, gTypesF S M seed adm n = gTypesF (Rs S) M seed adm n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [gTypesF, gStep, typesFrom, ih, A.refCands_rs, A.typeReach_rs]
  unfold gTypes; rw [this, A.refCands_rs]

theorem Side.valTypes_rs (A : Side S) (ext : ExtJudge) : valTypes ext S = valTypes ext (Rs S) := by
  funext M k v
  have : refinedStep ext S M k v = refinedStep ext (Rs S) M k v := by
    funext T r; unfold refinedStep; rw [A.bases_rs, A.refAtom_rs, A.predsB_rs]
  unfold valTypes; rw [A.gTypes_rs, this]

theorem Side.elemTypes_rs (A : Side S) (ext : ExtJudge) : elemTypes ext S = elemTypes ext (Rs S) := by
  funext M x t0
  have h1 : elementStep ext S M x t0 = elementStep ext (Rs S) M x t0 := by
    funext T r; unfold elementStep; rw [A.bases_rs, A.refAtom_rs, A.reachRefines_rs, A.elObl_rs]
  have h2 : elemSeed S t0 = elemSeed (Rs S) t0 := by
    unfold elemSeed; rw [A.bases_rs, A.refAtom_rs, A.reachRefines_rs]
  unfold elemTypes; rw [A.gTypes_rs, h1, h2]

/-- A term that names nothing in the Ledger. -/
def Out (S : List Element) (t : Term) : Prop := ∀ x, t = .ref x → homedLedger S x = false

theorem Side.typedB_rs (A : Side S) (ext : ExtJudge) (M k : Id) {t : Term} (ht : Out S t) :
    typedB ext S M k t = typedB ext (Rs S) M k t := by
  funext T
  cases t with
  | val v => simp only [typedB, A.valTypes_rs]
  | ref x => simp only [typedB, A.elemTypes_rs, A.find_rs (ht x rfl)]

theorem Side.termObl_rs (A : Side S) (M k : Id) {t : Term} (ht : Out S t) (T : Id) :
    termObligations S M k t T = termObligations (Rs S) M k t T := by
  cases t with
  | val v => simp only [termObligations, A.valTypes_rs, A.typeReach_rs, A.bases_rs, A.reachRefines_rs, A.preds_rs]
  | ref x => simp only [termObligations, A.elemTypes_rs, A.typeReach_rs, A.refAtom_rs, A.reachRefines_rs,
      A.elObl_rs, A.find_rs (ht x rfl)]

/-! ## Violations -/

theorem violIf_congr {α} {l : List α} {b b' : α → Bool} {f f' : α → Violation} (h : ∀ x ∈ l, b x = b' x)
    (hf : ∀ x ∈ l, f x = f' x) : violIf l b f = violIf l b' f' := by
  unfold violIf
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self, hf a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) fun x hx => hf x (List.mem_cons_of_mem _ hx)]

theorem flatMap_congr' {α β} {l : List α} {f f' : α → List β} (h : ∀ x ∈ l, f x = f' x) : l.flatMap f = l.flatMap f' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem Side.appOf_rs (A : Side S) (g : SigRule → Option Id) : appOf g S = appOf g (Rs S) := by
  funext T L; unfold appOf; rw [A.descends_rs]

theorem Side.linkTypes_rs (A : Side S) : linkTypes S = linkTypes (Rs S) := by
  have : (S.filter fun e => PS.isLinkType S e.id) = (Rs S).filter fun e => PS.isLinkType (Rs S) e.id :=
    A.filter_eq
      (fun e he hh => by
        unfold PS.isLinkType PS.typeIn PS.typeOf; rw [A.find_self he]
        have : ∀ t ∈ vTypes, ([P.LinkType, P.Role, P.Attribute, P.Parameter] : List Id).contains t = false := by decide
        exact this _ (A.vt he hh))
      fun e _ _ => by rw [A.isLinkType_rs]
  unfold linkTypes; rw [this]

theorem Side.typeSetOk_rs (A : Side S) : typeSetOkB S = typeSetOkB (Rs S) := by
  funext skip rs
  have : (S.any fun e => PS.isType S e.id && rs.all fun p => leB S e.id p.2) =
      (Rs S).any fun e => PS.isType (Rs S) e.id && rs.all fun p => leB (Rs S) e.id p.2 :=
    A.any_eq
      (fun e he hh => by
        have : PS.isType S e.id = false := by
          unfold PS.isType PS.isAtomType PS.isLinkType PS.typeIs PS.typeIn PS.typeOf; rw [A.find_self he]
          have : ∀ t ∈ vTypes, (some t == some P.Type_ ||
            ([P.LinkType, P.Role, P.Attribute, P.Parameter] : List Id).contains t) = false := by decide
          exact this _ (A.vt he hh)
        rw [this]; rfl)
      fun e _ _ => by rw [A.isType_rs, A.leB_rs]
  unfold typeSetOkB; rw [this, A.isParam_rs]

theorem Side.ruleConflict_rs (A : Side S) : ruleConflict.violationsT S = ruleConflict.violationsT (Rs S) := by
  funext skip ctx T
  unfold ruleConflict.violationsT
  rw [A.linkTypes_rs, A.typeSetOk_rs, A.appOf_rs, A.appOf_rs, A.isParam_rs]

theorem Side.sigViolations_rs (A : Side S) : sigViolations S = sigViolations (Rs S) := by
  funext s
  have : foreignRule S s = foreignRule (Rs S) s := by
    funext r; unfold foreignRule; rw [A.isParam_rs, A.params_rs]
  unfold sigViolations ruleConflict.sigViolations foreignParameter.violations
  rw [A.ruleConflict_rs, A.ownTable_rs, A.decodeSig_rs, this, A.isParam_rs, A.params_rs]

section Ctx
variable {M : Id} (hM : M ≠ ledger)
include hM

theorem Side.memberLinks_rs (A : Side S) : memberLinks S M = memberLinks (Rs S) M :=
  A.filter_eq (fun e he hh => by rw [A.memberFast_ledger hM he hh, Bool.and_false])
    fun e he hh => by rw [A.memberFast_rs M (A.client he hh)]

theorem Side.memberEls_rs (A : Side S) :
    (S.filter fun e => memberFast S M e.id) = (Rs S).filter fun e => memberFast (Rs S) M e.id :=
  A.filter_eq (fun e he hh => A.memberFast_ledger hM he hh) fun e he hh => A.memberFast_rs M (A.client he hh)

theorem Side.members_rs (A : Side S) : members S M = members (Rs S) M := by
  unfold members; rw [A.memberEls_rs hM]

theorem Side.members_out (A : Side S) {x : Id} (hx : x ∈ members S M) : homedLedger S x = false := by
  rw [A.members_rs hM] at hx
  unfold members at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((mem_dedupIds _ _).1 hx)
  obtain ⟨he, hh⟩ := mem_rs.1 (List.mem_filter.1 he).1
  exact A.client he hh

theorem Side.memberLink_out (A : Side S) {l : Element} (hl : l ∈ memberLinks S M) {s : Id} {o : Term}
    (hlk : l.link = some (s, o)) : Out S (.ref s) ∧ Out S o := by
  rw [A.memberLinks_rs hM] at hl
  obtain ⟨he, hh⟩ := mem_rs.1 (List.mem_filter.1 hl).1
  have := A.ends he hh hlk
  exact ⟨fun x hx => by cases hx; exact this.1, this.2⟩

theorem Side.pairs_rs (A : Side S) (T : Table) : linkRulePairs S M T = linkRulePairs (Rs S) M T := by
  unfold linkRulePairs; rw [A.memberLinks_rs hM]

theorem mem_pairs {T : Table} {p : Element × SigRule} (h : p ∈ linkRulePairs S M T) : p.1 ∈ memberLinks S M := by
  unfold linkRulePairs at h
  obtain ⟨l, hl, h⟩ := List.mem_flatMap.1 h
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 h
  exact hl

theorem Side.domain_rs (A : Side S) (ext : ExtJudge) : domain.violations ext S M = domain.violations ext (Rs S) M := by
  unfold domain.violations domain.violationsT
  rw [← A.table_rs, ← A.pairs_rs hM]
  refine violIf_congr (fun p hp => ?_) fun _ _ => rfl
  have hl := mem_pairs hM hp
  unfold domainFails
  cases hlk : p.1.link with
  | none => rfl
  | some q =>
    obtain ⟨s, o⟩ := q
    have := A.typedB_rs ext M p.1.id (A.memberLink_out hM hl hlk).1
    cases domainOf p.2 with
    | none => rfl
    | some D => dsimp only; rw [this, A.descends_rs]

theorem Side.range_rs (A : Side S) (ext : ExtJudge) : range.violations ext S M = range.violations ext (Rs S) M := by
  unfold range.violations range.violationsT
  rw [← A.table_rs, ← A.pairs_rs hM]
  refine violIf_congr (fun p hp => ?_) fun _ _ => rfl
  have hl := mem_pairs hM hp
  unfold rangeFails
  cases hlk : p.1.link with
  | none => rfl
  | some q =>
    obtain ⟨s, o⟩ := q
    have := A.typedB_rs ext M p.1.id (A.memberLink_out hM hl hlk).2
    cases rangeOf p.2 with
    | none => rfl
    | some D => dsimp only; rw [this, A.descends_rs]

theorem Side.typed_member (A : Side S) (ext : ExtJudge) {x : Id} (hx : x ∈ members S M) :
    typedB ext S M x (.ref x) = typedB ext (Rs S) M x (.ref x) :=
  A.typedB_rs ext M x fun y hy => by cases hy; exact A.members_out hM hx

theorem Side.checkedSet_rs (A : Side S) (ext : ExtJudge) (T : Table) : checkedSet ext S M T = checkedSet ext (Rs S) M T := by
  funext L
  have hd : domainTypes S T L = domainTypes (Rs S) T L := by unfold domainTypes; rw [A.appOf_rs]
  have : ((members S M).filter fun x => (domainTypes S T L).all fun D => typedB ext S M x (.ref x) D) =
      (members (Rs S) M).filter fun x => (domainTypes (Rs S) T L).all fun D => typedB ext (Rs S) M x (.ref x) D := by
    rw [← A.members_rs hM, ← hd]
    exact List.filter_congr fun x hx => by rw [A.typed_member hM ext hx]
  unfold checkedSet; rw [this, hd, A.memberLinks_rs hM, A.descends_rs]

theorem Side.card_rs (A : Side S) (ext : ExtJudge) : card.violations ext S M = card.violations ext (Rs S) M := by
  have h1 : cardFails S M = cardFails (Rs S) M := by
    funext r x; unfold cardFails linkCount; rw [A.memberLinks_rs hM, A.descends_rs]
  unfold card.violations card.violationsT cardPairs
  rw [← A.table_rs, h1, A.checkedSet_rs hM]

theorem Side.memberCard_rs (A : Side S) (ext : ExtJudge) :
    memberCard.violations ext S M = memberCard.violations ext (Rs S) M := by
  have : memberCount ext S M = memberCount ext (Rs S) M := by
    funext Ty; unfold memberCount; rw [← A.members_rs hM]
    exact congrArg _ (List.filter_congr fun x hx => by rw [A.typed_member hM ext hx])
  unfold memberCard.violations memberCard.violationsT
  rw [← A.table_rs, this]

theorem Side.allowedType_rs (A : Side S) : allowedType.violations S M = allowedType.violations (Rs S) M := by
  have : allowedOk S M = allowedOk (Rs S) M := by
    funext e; unfold allowedOk; rw [A.isParam_rs, A.conf_rs, A.allowed_rs, A.leB_rs]
  unfold allowedType.violations; rw [A.memberEls_rs hM, this]

omit hM in
theorem Side.binding_rs (A : Side S) : binding.violations S M = binding.violations (Rs S) M := by
  have h1 : bindingsOfType S = bindingsOfType (Rs S) := by funext c p; unfold bindingsOfType; rw [A.bindings_rs]
  have h2 : bindingObjOk S = bindingObjOk (Rs S) := by funext l; unfold bindingObjOk; rw [A.isParam_rs]
  have h3 : boundTo S M = boundTo (Rs S) M := by
    funext p; unfold boundTo; rw [← A.conf_rs]
    have : ∀ l : List (Id × Id), (∀ cs ∈ l, homedLedger S cs.1 = false) →
        l.filterMap (fun cs => bindingOf S cs.1 p) = l.filterMap fun cs => bindingOf (Rs S) cs.1 p := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro h
        rw [List.filterMap_cons, List.filterMap_cons, A.bindingOf_rs (h a List.mem_cons_self),
          ih fun e he => h e (List.mem_cons_of_mem _ he)]
    exact this _ fun cs hcs => A.conf_client hcs
  have h4 : bindingLinksOn S M = bindingLinksOn (Rs S) M := by
    funext p; unfold bindingLinksOn; rw [A.conf_rs, h1]
  unfold binding.violations paramPairs bindingPairs allParams
  rw [h1, h2, h3, h4, A.conf_rs, A.params_rs, A.bindings_rs]

theorem Side.contextViolations_rs (A : Side S) (ext : ExtJudge) :
    contextViolations ext S M = contextViolations ext (Rs S) M := by
  unfold contextViolations ruleConflict.violations
  rw [A.ruleConflict_rs, A.table_rs, A.domain_rs hM, A.range_rs hM, A.card_rs hM, A.memberCard_rs hM,
    A.binding_rs, A.allowedType_rs hM]

/-- The obligations of a Context other than the Ledger. -/
theorem Side.contextObligations_rs (A : Side S) : contextObligations S M = contextObligations (Rs S) M := by
  have h1 : memberObligations S M = memberObligations (Rs S) M := by
    unfold memberObligations; rw [← A.members_rs hM]
    refine flatMap_congr' fun x hx => ?_
    rw [A.find_rs (A.members_out hM hx), A.refAtom_rs, A.reachRefines_rs, A.elObl_rs]
  unfold contextObligations
  rw [h1, ← A.table_rs, ← A.pairs_rs hM]
  congr 2
  refine flatMap_congr' fun p hp => ?_
  have hl := mem_pairs hM hp
  cases hlk : p.1.link with
  | none => rfl
  | some q =>
    obtain ⟨s, o⟩ := q
    have ho := A.memberLink_out hM hl hlk
    simp only [A.descends_rs, A.termObl_rs M p.1.id ho.1, A.termObl_rs M p.1.id ho.2]

end Ctx

theorem Side.closedB_ledger (A : Side S) : closedB S ledger = false := by
  have : conformances S ledger = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro cs h
    rw [conformances_eq] at h
    obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 h
    have hx : e.type = P.conforms_to ∧ e.subject? = some ledger := by
      unfold confFn at hf
      split at hf
      · rename_i hty
        refine ⟨hty, ?_⟩
        split at hf
        · rename_i hlk
          split at hf
          · rename_i hm; simp [Element.subject?, hlk, hm]
          · cases hf
        · cases hf
      · cases hf
    have hb : ∀ l ∈ Metastrudel.base, l.type = P.conforms_to → l.subject? ≠ some ledger := by decide +kernel
    cases hlk : e.link with
    | none => simp [Element.subject?, hlk] at hx
    | some p =>
      obtain ⟨s, o⟩ := p
      have hs : s = ledger := by simpa [Element.subject?, hlk] using hx.2
      exact hb e (A.res e he s o hlk (hs ▸ by decide)) hx.1 hx.2
  unfold closedB; rw [this]; rfl

theorem Side.judged_rs (A : Side S) (m : Id) : judged S m = judged (Rs S) m := by
  unfold judged
  rw [A.isSignatureB_rs, A.sigViolations_rs]
  by_cases hm : m = ledger
  · subst hm; rw [A.closedB_ledger, A.sim.b.closedB_ledger]; simp
  · rw [A.contextViolations_rs hm]; unfold closedB; rw [A.conf_rs]

theorem Side.refinement_rs (A : Side S) : refinementViolations S = refinementViolations (Rs S) := by
  have hv : ∀ e ∈ S, e.home = ledger → ∀ ts : List Id, (∀ t ∈ vTypes, ts.contains t = false) → ts.contains e.type = false :=
    fun e he hh ts h => h _ (A.vt he hh)
  have h1 : refSubjects S = refSubjects (Rs S) := by
    unfold refSubjects
    refine congrArg _ (A.filterMap_eq (fun e he hh => ?_) fun _ _ _ => rfl)
    have : ∀ t ∈ vTypes, (t == P.refines || predicateLinkTypes.contains t || t == extLinkType) = false := by decide
    rw [this _ (A.vt he hh)]; rfl
  have h2 : fitsB S = fitsB (Rs S) := by
    funext r p
    unfold fitsB
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    refine ⟨fun h e he => h e (mem_rs.1 he).1, fun h e he => ?_⟩
    by_cases hh : e.home = ledger
    · have : ∀ t ∈ vTypes, ([P.min_value, P.max_value, P.one_of] : List Id).contains t = false ∧
        (t != P.length) = true ∧ (t != P.pattern) = true := by decide
      obtain ⟨a, b, c⟩ := this _ (A.vt he hh)
      simp only [a, b, c, Bool.not_false, Bool.true_or, Bool.and_self, Bool.or_true]
    · exact h e (mem_rs.2 ⟨he, hh⟩)
  have h3 : refOkB S = refOkB (Rs S) := by
    funext r; unfold refOkB; rw [A.termOf_rs, h2, A.bases_rs, A.reachRefines_rs]
  have h4 : subOfOkB S = subOfOkB (Rs S) := by
    funext a r; unfold subOfOkB; rw [A.termOf_rs, A.reachRefines_rs]
  have h5 : refinedInstance.violations S = refinedInstance.violations (Rs S) := by
    unfold refinedInstance.violations violIf
    refine A.filterMap_eq (fun e he hh => ?_) fun e _ _ => by rw [A.baseOf_rs]
    have hp : ∀ t ∈ vTypes, isPrimitive t = false := by decide
    have : baseOf S e.type = none := by
      unfold baseOf termOf; rw [(A.vType_decl (A.vt he hh)).2.2]; rfl
    simp [hp _ (A.vt he hh), this]
  unfold refinementViolations refinement.violations
  rw [h1, h3, h4, h5, A.subOf_rs]

theorem Side.typedWF_rs (A : Side S) : TypedWF holdsAll S ↔ TypedWF holdsAll (Rs S) := by
  rw [typedWF_iff_judged, typedWF_iff_judged, A.refinement_rs]
  unfold Judged; simp only [A.judged_rs]

/-- An obligation of the live closed Contexts, without the order. -/
theorem mem_liveObligations {g : Graph} {o : Obligation} : o ∈ liveObligations g ↔
    ∃ M, closedB g.liveSet M = true ∧ o ∈ contextObligations g.liveSet M := by
  unfold liveObligations
  simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨M, ⟨-, h1⟩, h2⟩; exact ⟨M, h1, h2⟩
  · rintro ⟨M, h1, h2⟩
    refine ⟨M, ⟨?_, h1⟩, h2⟩
    unfold closedB at h1
    cases hc : conformances g.liveSet M with
    | nil => rw [hc] at h1; cases h1
    | cons cs _ =>
      have : cs ∈ conformances g.liveSet M := by rw [hc]; exact List.mem_cons_self
      rw [conformances_eq] at this
      obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 this
      refine List.mem_filterMap.2 ⟨e, he, ?_⟩
      unfold confFn at hf
      split at hf
      · split at hf
        · rename_i hlk
          split at hf
          · rename_i hm; simp [Element.subject?, hlk, hm]
          · cases hf
        · cases hf
      · cases hf

theorem Sim.liveObligations_iff {g g' : Graph} (h : Sim g.liveSet g'.liveSet) {o : Obligation} :
    o ∈ liveObligations g' ↔ o ∈ liveObligations g := by
  have hR : Rs g'.liveSet = Rs g.liveSet := h.eq.symm
  rw [mem_liveObligations, mem_liveObligations]
  refine exists_congr fun M => ?_
  by_cases hM : M = ledger
  · subst hM; rw [h.a.closedB_ledger, h.b.closedB_ledger]; simp
  · rw [h.a.contextObligations_rs hM, h.b.contextObligations_rs hM, hR]
    unfold closedB; rw [h.a.conf_rs, h.b.conf_rs, hR]

theorem Sim.typedWF_iff {S S' : List Element} (h : Sim S S') : TypedWF holdsAll S' ↔ TypedWF holdsAll S := by
  have hR : Rs S' = Rs S := h.eq.symm
  rw [h.a.typedWF_rs, h.b.typedWF_rs, hR]

/-! ## What a live obligation names -/

theorem external_link {S : List Element} {r p : Id} {m : ExtMode} (h : Pred.external p m ∈ preds S r) :
    ∃ e ∈ S, e.type = extLinkType ∧ e.link = some (r, .ref p) := by
  obtain ⟨e, he, hf⟩ := mem_preds.1 h
  refine ⟨e, he, ?_⟩
  unfold predOf at hf
  split at hf
  · split at hf
    · cases hf
    · repeat' split at hf
      all_goals cases hf
  · rename_i s q hlk
    split at hf
    · rename_i hc; cases hf; exact ⟨hc.2, by rw [hlk, hc.1]⟩
    · cases hf
  · cases hf

theorem elObl_link {S : List Element} {M x r : Id} {o : Obligation} (h : o ∈ elementObligations S M x r) :
    ∃ e ∈ S, e.type = extLinkType ∧ ∃ s, e.link = some (s, .ref o.pred) := by
  simp only [elementObligations, List.mem_filterMap] at h
  obtain ⟨p, hp, hp'⟩ := h
  split at hp'
  · cases hp'
    obtain ⟨e, he, h1, h2⟩ := external_link hp
    exact ⟨e, he, h1, _, h2⟩
  · cases hp'

/-- The predicate of an obligation is the object of a present `external` Link. -/
theorem obligation_link {S : List Element} {M : Id} {o : Obligation} (h : o ∈ contextObligations S M) :
    ∃ e ∈ S, e.type = extLinkType ∧ ∃ s, e.link = some (s, .ref o.pred) := by
  have tm : ∀ k t T, o ∈ termObligations S M k t T → ∃ e ∈ S, e.type = extLinkType ∧ ∃ s, e.link = some (s, .ref o.pred) := by
    intro k t T ht
    cases t with
    | ref x =>
      simp only [termObligations] at ht
      split at ht
      · simp only [List.mem_flatMap] at ht
        obtain ⟨r, -, hr⟩ := ht
        exact elObl_link hr
      · cases ht
    | val v =>
      simp only [termObligations, List.mem_flatMap, List.mem_filterMap] at ht
      obtain ⟨_, -, p, hp, hp'⟩ := ht
      split at hp'
      · cases hp'
        obtain ⟨e, he, h1, h2⟩ := external_link hp
        exact ⟨e, he, h1, _, h2⟩
      · cases hp'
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
        exact elObl_link hr
      · cases hx
    · cases hx

/-- The Context and the predicate of a live obligation are live and outside the Ledger. -/
theorem Side.obligation_out {H : Bytes → Bytes} {g : Graph} (hw : WF H g) (A : Side g.liveSet) {o : Obligation}
    (h : o ∈ liveObligations g) : o.ctx ≠ ledger ∧
      (PS.has g.liveSet o.ctx = true ∧ homedLedger g.liveSet o.ctx = false) ∧
      PS.has g.liveSet o.pred = true ∧ homedLedger g.liveSet o.pred = false := by
  have live : ∀ e ∈ g.liveSet, ∀ s o, e.link = some (s, o) →
      PS.has g.liveSet s = true ∧ ∀ x, o = .ref x → PS.has g.liveSet x = true := by
    intro e he s o hl
    have h1 := hw.2.2.1 e he
    simp only [wfEl, Bool.and_eq_true, List.isEmpty_iff] at h1
    have hd := h1.1.1.1.1.2
    unfold Rules.danglingOf at hd
    rw [List.append_eq_nil_iff, List.filter_eq_nil_iff] at hd
    constructor
    · simpa using hd.1 s (by cases o <;> simp [hl])
    · intro x hx; subst hx; simpa using hd.1 x (by simp [hl])
  obtain ⟨M, hcl, ho⟩ := mem_liveObligations.1 h
  rw [mem_contextObligations_ctx ho]
  refine ⟨fun hM => (by rw [hM, A.closedB_ledger] at hcl; cases hcl), ?_, ?_⟩
  · unfold closedB at hcl
    cases hc : conformances g.liveSet M with
    | nil => rw [hc] at hcl; cases hcl
    | cons cs _ =>
      obtain ⟨c', s⟩ := cs
      have hcs : (c', s) ∈ conformances g.liveSet M := by rw [hc]; exact List.mem_cons_self
      obtain ⟨e, he, -, hty, hlk⟩ := mem_conf.1 hcs
      have hh : e.home ≠ ledger := fun hh => A.ne he hh (t := P.conforms_to) (by decide) hty
      exact ⟨(live e he _ _ hlk).1, (A.ends he hh hlk).1⟩
  · obtain ⟨e, he, hty, s, hlk⟩ := obligation_link ho
    have hh : e.home ≠ ledger := fun hh => A.ne he hh (t := extLinkType) (by decide) hty
    exact ⟨(live e he _ _ hlk).2 _ rfl, (A.ends he hh hlk).2 _ rfl⟩

end LF

open Typing

-- @tg: verifies:: [[openspec:certified-checking#Ledger commits keep Verdicts current]] {level: proof}
/-- A Ledger commit keeps the graph typed-well-formed, changes no live obligation, and leaves the
Frame of each unchanged. -/
theorem ledger_step {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult}
    (hr : Reachable H g) (hw : WF H g) (hi : LedgerIsolated g)
    (hs : LedgerShaped g) (hT : TypedWF holdsAll g.liveSet)
    (hd : LedgerDelta g d) (hc : commit H g d clock = .ok (g', r)) :
    TypedWF holdsAll g'.liveSet ∧ ∀ o ∈ liveObligations g', o ∈ liveObligations g ∧ frame g' o = frame g o := by
  have h := LF.sim_of_commit hr hi hs hd hc
  refine ⟨h.typedWF_iff.2 hT, fun o ho => ?_⟩
  have ho := h.liveObligations_iff.1 ho
  obtain ⟨h1, h2, h3⟩ := h.a.obligation_out hw ho
  exact ⟨ho, ledger_commit_keeps_frames hr hi hs hd hc o h1 h2.1 h2.2 h3.1 h3.2⟩

end Check
end Metastrudel
