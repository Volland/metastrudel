import Metastrudel.Laws
import Metastrudel.Scenarios

/-!
# The signature view

Design D2 of `add-typing`: `decodeSig` reads a Signature's member types,
Parameters, rules and member cardinalities from a present set; `closure` is
its extension closure; `conformances`, `bindingOf` and `table` build the rule
table of a closed Context, with Parameters read through the Bindings of each
`conforms_to` Link; `allowed` is the set of types a conformance admits.

Everything is a total function over `S : List Element`, the present set (the
live set after a delta, or a view), so the typing rules of `Typing.lean` and
the queries of M3 and M4 read one definition.
-/
namespace Metastrudel
namespace Typing

/-! ## The view of one Signature -/

/-- Declared types of the member types of a Signature. -/
def memberTypeKinds : List Id := [P.Type_, P.LinkType, P.Role, P.Attribute, P.Parameter]

/-- What a rule Link says: a `domain` or `range` type, or a `card` interval. -/
inductive RuleBody
  | domain (T : Id)
  | range (T : Id)
  | card (lo : Nat) (hi : Option Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A rule of a signature view: the rule Link, the link type it constrains, and what it says. -/
structure SigRule where
  link : Id
  lt : Id
  body : RuleBody
  deriving DecidableEq, Repr, Inhabited

/-- A member cardinality: the `card` Link on a Membership Link, the Membership
Link's object, and the interval. -/
structure MemberCard where
  link : Id
  type : Id
  lo : Nat
  hi : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- The signature view of a Signature (design D2). -/
structure Sig where
  id : Id
  types : List Id
  params : List Id
  rules : List SigRule
  memberCards : List MemberCard
  deriving DecidableEq, Repr, Inhabited

/-- The rule a present Link states for the Signature `s`: a `domain`, `range`
or `card` Link homed in `s` whose subject is a link type. A `card` on a `key`
Link or on a Membership Link is not a rule: its subject is not a link type. -/
def ruleOf (S : List Element) (s : Id) (e : Element) : Option SigRule :=
  if e.home = s then
    match e.link with
    | some (l, o) =>
      if PS.isLinkType S l then
        if e.type = P.domain then match o with | .ref T => some ⟨e.id, l, .domain T⟩ | .val _ => none
        else if e.type = P.range then match o with | .ref T => some ⟨e.id, l, .range T⟩ | .val _ => none
        else if e.type = P.card then match o with
          | .val v => match parseCard v with
            | some (lo, hi) => some ⟨e.id, l, .card lo hi⟩
            | none => none
          | .ref _ => none
        else none
      else none
    | none => none
  else none

/-- The member cardinality a present Link states for `s`: a `card` Link homed
in `s` on a present Membership Link from `s`. -/
def memberCardOf (S : List Element) (s : Id) (e : Element) : Option MemberCard :=
  if e.home = s ∧ e.type = P.card then
    match e.link with
    | some (m, .val v) => match PS.find S m with
      | some me =>
        if PS.isMembershipType S me.type then
          match me.link, parseCard v with
          | some (s', .ref T), some (lo, hi) => if s' = s then some ⟨e.id, T, lo, hi⟩ else none
          | _, _ => none
        else none
      | none => none
    | _ => none
  else none

/-- `memberB` with its cheap test first (equal to it: `memberFast_eq`). -/
def memberFast (S : List Element) (m x : Id) : Bool :=
  (match PS.find S x with | some e => e.home == m | none => false) ||
  S.any fun l => l.link == some (m, .ref x) && PS.isMembershipType S l.type && PS.has S x

theorem memberFast_eq (S : List Element) (m x : Id) : memberFast S m x = memberB S m x := by
  unfold memberFast memberB
  congr 1
  congr 1; funext l
  cases PS.isMembershipType S l.type <;> cases (l.link == some (m, .ref x)) <;> rfl

-- @tg: implements:: [[decisions#Signature view and Parameters]]
/-- The signature view of `s` in the present set `S`. -/
def decodeSig (S : List Element) (s : Id) : Sig where
  id := s
  types := (S.filter fun e => memberTypeKinds.contains e.type && memberFast S s e.id).map (·.id)
  params := (S.filter fun e => e.type == P.Parameter && memberFast S s e.id).map (·.id)
  rules := S.filterMap (ruleOf S s)
  memberCards := S.filterMap (memberCardOf S s)

/-! ## Extension -/

/-- Present `extends` Links, as (extending, extended) Signature pairs. -/
def extendsEdges (S : List Element) : List (Id × Id) :=
  S.filterMap fun e => if e.type = P.extends_ then
    match e.link with | some (a, .ref b) => some (a, b) | _ => none
  else none

/-- The extension closure of `s`: `s` and every element reachable from it by
present `extends` Links, whatever their home. Cycles yield one set. -/
def closure (S : List Element) (s : Id) : List Id :=
  PS.reachFrom (extendsEdges S) (S.length + 1) [s] [s]

/-! ## Conformances, Parameters and Bindings -/

/-- `(c, s)` for each present `conforms_to` Link `c` from `M` to `s`. -/
def conformances (S : List Element) (M : Id) : List (Id × Id) :=
  S.filterMap fun e => if e.type = P.conforms_to then
    match e.link with | some (m, .ref s) => if m = M then some (e.id, s) else none | _ => none
  else none

/-- `x` is a Parameter: its declared type is Parameter. -/
def isParam (S : List Element) (x : Id) : Bool := PS.typeIs S x P.Parameter

/-- The Parameters of a conformance to `s`: those of every Signature in `closure S s`. -/
def params (S : List Element) (s : Id) : List Id :=
  (closure S s).flatMap fun s' => (decodeSig S s').params

/-- The Bindings that `c` carries: present Links from `c` whose declared type is a Parameter. -/
def bindings (S : List Element) (c : Id) : List Element :=
  S.filter fun l => isParam S l.type && l.subject? == some c

/-- `some a` exactly when `c` carries one present Binding of type `p`, with object `a`. -/
def bindingOf (S : List Element) (c p : Id) : Option Id :=
  match S.filter (fun l => l.type == p && l.subject? == some c) with
  | [l] => match l.object? with | some (.ref a) => some a | _ => none
  | _ => none

/-- A type as the conformance `c` reads it: a Parameter through its Binding on `c`. -/
def resolve (S : List Element) (c x : Id) : Option Id :=
  if isParam S x then bindingOf S c x else some x

def resolveBody (S : List Element) (c : Id) : RuleBody → Option RuleBody
  | .domain T => (resolve S c T).map .domain
  | .range T => (resolve S c T).map .range
  | .card lo hi => some (.card lo hi)

/-- A rule as the conformance `c` reads it; `none` if its Parameter has no single Binding on `c`. -/
def resolveRule (S : List Element) (c : Id) (r : SigRule) : Option SigRule :=
  (resolveBody S c r.body).map fun b => { r with body := b }

def resolveCard (S : List Element) (c : Id) (m : MemberCard) : Option MemberCard :=
  (resolve S c m.type).map fun T => { m with type := T }

/-! ## Rule tables -/

/-- A rule table: rules and member cardinalities with resolved types. -/
structure Table where
  rules : List SigRule
  memberCards : List MemberCard
  deriving DecidableEq, Repr, Inhabited

/-- The rule table that the conformance `c` to `s` brings: every Signature of the closure, resolved through `c`. -/
def sigTable (S : List Element) (c s : Id) : Table :=
  let sigs := (closure S s).map (decodeSig S)
  ⟨sigs.flatMap fun g => g.rules.filterMap (resolveRule S c),
   sigs.flatMap fun g => g.memberCards.filterMap (resolveCard S c)⟩

/-- The rule table of `M`: the union over its conformances. -/
def table (S : List Element) (M : Id) : Table :=
  let ts := (conformances S M).map fun (c, s) => sigTable S c s
  ⟨ts.flatMap (·.rules), ts.flatMap (·.memberCards)⟩

/-- The types the conformance `c` of `M` admits: the member types of its
closure and the objects of its Bindings. Empty if `c` is not a conformance of `M`. -/
def allowed (S : List Element) (M c : Id) : List Id :=
  match (conformances S M).find? (·.1 == c) with
  | some (_, s) =>
    ((closure S s).flatMap fun s' => (decodeSig S s').types) ++
    (bindings S c).filterMap fun l => match l.object? with | some (.ref a) => some a | _ => none
  | none => []

/-! ## Laws -/

/-- The Prop side of `ruleOf`: `e` is a rule Link of `s` stating `r`. -/
def RuleLink (S : List Element) (s : Id) (e : Element) (r : SigRule) : Prop :=
  r.link = e.id ∧ e.home = s ∧ PS.isLinkType S r.lt = true ∧
  ((e.type = P.domain ∧ ∃ T, e.link = some (r.lt, .ref T) ∧ r.body = .domain T) ∨
   (e.type = P.range ∧ ∃ T, e.link = some (r.lt, .ref T) ∧ r.body = .range T) ∨
   (e.type = P.card ∧ ∃ v lo hi, e.link = some (r.lt, .val v) ∧ parseCard v = some (lo, hi) ∧
     r.body = .card lo hi))

/-- The Prop side of `memberCardOf`: `e` is a `card` Link homed in `s` on a
present Membership Link `ml` from `s`, stating `m`. -/
def MemberCardLink (S : List Element) (s : Id) (e : Element) (m : MemberCard) : Prop :=
  m.link = e.id ∧ e.home = s ∧ e.type = P.card ∧
  ∃ ml v, e.link = some (ml.id, .val v) ∧ PS.find S ml.id = some ml ∧
    PS.isMembershipType S ml.type = true ∧ ml.link = some (s, .ref m.type) ∧
    parseCard v = some (m.lo, m.hi)

/-- Reachability along a list of edges: reflexive and transitive. -/
inductive Reach (es : List (Id × Id)) (s : Id) : Id → Prop
  | refl : Reach es s s
  | step {a b : Id} : Reach es s a → (a, b) ∈ es → Reach es s b

theorem mem_ruleOf {S : List Element} {s : Id} {e : Element} {r : SigRule} :
    ruleOf S s e = some r ↔ RuleLink S s e r := by
  obtain ⟨link, lt, body⟩ := r
  have h1 : P.domain ≠ P.range := by decide
  have h2 : P.domain ≠ P.card := by decide
  have h3 : P.range ≠ P.card := by decide
  unfold ruleOf RuleLink
  repeat' split
  all_goals first
    | (simp_all; done)
    | (constructor
       · intro h; simp at h; grind
       · intro h; grind)
    | (simp only [reduceCtorEq, false_iff]; rintro ⟨-, -, hlt, h⟩; simp_all
       rcases h with ⟨-, -, ⟨rfl, -⟩, -⟩ | ⟨-, -, ⟨rfl, -⟩, -⟩ | ⟨-, -, ⟨rfl, -⟩, -⟩ <;> simp_all; done)

theorem PS.find_id {S : List Element} {x : Id} {e : Element} (h : PS.find S x = some e) : e.id = x := by
  have := List.find?_some h; simpa using this

theorem mem_memberCardOf {S : List Element} {s : Id} {e : Element} {m : MemberCard} :
    memberCardOf S s e = some m ↔ MemberCardLink S s e m := by
  obtain ⟨link, type, lo, hi⟩ := m
  simp only [memberCardOf, MemberCardLink]
  by_cases hh : e.home = s ∧ e.type = P.card
  case neg =>
    rw [ite_eq_right hh]; simp only [reduceCtorEq, false_iff]; rintro ⟨-, h1, h2, -⟩; exact hh ⟨h1, h2⟩
  rw [ite_eq_left hh]
  obtain ⟨hh1, hh2⟩ := hh
  simp only [hh1, hh2, true_and]
  constructor
  · intro h
    cases hl : e.link with
    | none => simp only [hl] at h; cases h
    | some p =>
      obtain ⟨x, o⟩ := p
      cases o with
      | ref _ => simp only [hl] at h; cases h
      | val v =>
        simp only [hl] at h
        cases hf : PS.find S x with
        | none => simp only [hf] at h; cases h
        | some me =>
          simp only [hf] at h
          by_cases hm : PS.isMembershipType S me.type = true
          · rw [ite_eq_left hm] at h
            cases hml : me.link with
            | none => simp only [hml] at h; cases h
            | some q =>
              obtain ⟨s', t⟩ := q
              cases t with
              | val _ => simp only [hml] at h; cases h
              | ref T =>
                cases hp : parseCard v with
                | none => simp only [hml, hp] at h; cases h
                | some q =>
                  obtain ⟨lo', hi'⟩ := q
                  simp only [hml, hp] at h
                  by_cases hs : s' = s
                  · rw [ite_eq_left hs] at h; simp only [Option.some.injEq, MemberCard.mk.injEq] at h
                    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                    have hid := PS.find_id hf
                    exact ⟨rfl, me, v, by rw [hid], by rw [hid]; exact hf, hm, by rw [hml, hs], hp⟩
                  · rw [ite_eq_right hs] at h; cases h
          · rw [ite_eq_right hm] at h; cases h
  · rintro ⟨rfl, ml, v, hl, hf, hm, hml, hp⟩
    simp [hl, hf, hm, hml, hp]

-- @tg: verifies:: [[openspec:typing#Signature view]] {level: proof}
/-- The signature view holds exactly the member types, Parameters, rules and
member cardinalities that live Elements of `S` state for `s`. -/
theorem decodeSig_sound (S : List Element) (s : Id) :
    (∀ x, x ∈ (decodeSig S s).types ↔
      ∃ e ∈ S, e.id = x ∧ memberB S s x = true ∧ e.type ∈ memberTypeKinds) ∧
    (∀ p, p ∈ (decodeSig S s).params ↔
      ∃ e ∈ S, e.id = p ∧ memberB S s p = true ∧ e.type = P.Parameter) ∧
    (∀ r, r ∈ (decodeSig S s).rules ↔ ∃ e ∈ S, RuleLink S s e r) ∧
    (∀ m, m ∈ (decodeSig S s).memberCards ↔ ∃ e ∈ S, MemberCardLink S s e m) := by
  refine ⟨fun x => ?_, fun p => ?_, fun r => ?_, fun m => ?_⟩
  · simp only [decodeSig, List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
      memberFast_eq]
    constructor
    · rintro ⟨e, ⟨he, ht, hm⟩, rfl⟩; exact ⟨e, he, rfl, hm, ht⟩
    · rintro ⟨e, he, rfl, hm, ht⟩; exact ⟨e, ⟨he, ht, hm⟩, rfl⟩
  · simp only [decodeSig, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, memberFast_eq]
    constructor
    · rintro ⟨e, ⟨he, ht, hm⟩, rfl⟩; exact ⟨e, he, rfl, hm, ht⟩
    · rintro ⟨e, he, rfl, hm, ht⟩; exact ⟨e, ⟨he, ht, hm⟩, rfl⟩
  · simp only [decodeSig, List.mem_filterMap, mem_ruleOf]
  · simp only [decodeSig, List.mem_filterMap, mem_memberCardOf]

/-! ### Reachability with fuel -/

theorem nodup_dedupIds_aux (acc xs : List Id) (h : acc.Nodup) :
    (xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc).Nodup := by
  induction xs generalizing acc with
  | nil => simpa
  | cons z zs ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · exact h
    · rename_i hz
      simp only [List.contains_iff_mem] at hz
      rw [List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb; simp at hb; subst hb; intro hab; subst hab; exact hz ha

theorem nodup_dedupIds (l : List Id) : (dedupIds l).Nodup :=
  nodup_dedupIds_aux [] l List.nodup_nil

theorem reachFrom_sound (es : List (Id × Id)) (s : Id) :
    ∀ n F seen, (∀ y ∈ seen, Reach es s y) → (∀ y ∈ F, Reach es s y) →
      ∀ x ∈ PS.reachFrom es n F seen, Reach es s x := by
  intro n
  induction n with
  | zero => intro F seen hs _ x hx; exact hs x hx
  | succ n ih =>
    intro F seen hs hF x hx
    simp only [PS.reachFrom] at hx
    have hnext : ∀ y ∈ dedupIds ((es.filter fun p => F.contains p.1 && !seen.contains p.2).map (·.2)),
        Reach es s y := by
      intro y hy
      rw [mem_dedupIds] at hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      obtain ⟨hpe, hpc⟩ := List.mem_filter.1 hp
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hpc
      exact Reach.step (hF _ hpc.1) hpe
    split at hx
    · exact hs x hx
    · refine ih _ _ ?_ hnext x hx
      intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact hs y h
      · exact hnext y h

theorem reachFrom_closed (es : List (Id × Id)) (s : Id) :
    ∀ n F seen, F ⊆ seen → seen.Nodup → seen ⊆ s :: es.map (·.2) →
      (∀ p ∈ es, p.1 ∈ seen → p.1 ∉ F → p.2 ∈ seen) → es.length + 2 ≤ n + seen.length →
      seen ⊆ PS.reachFrom es n F seen ∧
      ∀ p ∈ es, p.1 ∈ PS.reachFrom es n F seen → p.2 ∈ PS.reachFrom es n F seen := by
  intro n
  induction n with
  | zero =>
    intro F seen _ hnd hsub _ hlen
    have := hnd.length_le_of_subset hsub
    simp at this hlen; omega
  | succ n ih =>
    intro F seen hF hnd hsub hcl hlen
    simp only [PS.reachFrom]
    have hmem : ∀ y, y ∈ dedupIds ((es.filter fun p => F.contains p.1 && !seen.contains p.2).map (·.2)) ↔
        ∃ p ∈ es, p.1 ∈ F ∧ p.2 ∉ seen ∧ p.2 = y := by
      intro y
      rw [mem_dedupIds]
      simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
        Bool.not_eq_true']
      grind
    split
    · rename_i hE
      refine ⟨fun x hx => hx, ?_⟩
      intro p hp h1
      by_cases hpF : p.1 ∈ F
      · by_cases h2 : p.2 ∈ seen
        · exact h2
        · have : p.2 ∈ dedupIds ((es.filter fun p => F.contains p.1 && !seen.contains p.2).map (·.2)) :=
            (hmem _).2 ⟨p, hp, hpF, h2, rfl⟩
          rw [List.isEmpty_iff] at hE; rw [hE] at this; cases this
      · exact hcl p hp h1 hpF
    · rename_i hE
      generalize hnx : dedupIds ((es.filter fun p => F.contains p.1 && !seen.contains p.2).map (·.2)) = next
        at hE hmem ⊢
      have hdisj : ∀ y ∈ next, y ∉ seen := by
        intro y hy; obtain ⟨p, _, _, h2, rfl⟩ := (hmem y).1 hy; exact h2
      have hne : 1 ≤ next.length := by
        cases hn : next with
        | nil => rw [hn] at hE; simp at hE
        | cons _ _ => simp
      obtain ⟨h1, h2⟩ := ih next (seen ++ next) (fun y hy => List.mem_append_right _ hy)
        (by
          rw [List.nodup_append]
          exact ⟨hnd, hnx ▸ nodup_dedupIds _, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩)
        (by
          intro y hy
          rcases List.mem_append.1 hy with h | h
          · exact hsub h
          · obtain ⟨p, hp, _, _, rfl⟩ := (hmem y).1 h
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
        (by
          intro p hp hp1 hpn
          rcases List.mem_append.1 hp1 with h | h
          · by_cases hpF : p.1 ∈ F
            · by_cases h2 : p.2 ∈ seen
              · exact List.mem_append_left _ h2
              · exact List.mem_append_right _ ((hmem _).2 ⟨p, hp, hpF, h2, rfl⟩)
            · exact List.mem_append_left _ (hcl p hp h hpF)
          · exact absurd h hpn)
        (by simp only [List.length_append]; omega)
      exact ⟨fun x hx => h1 (List.mem_append_left _ hx), h2⟩

/-- With fuel above the number of edges, `reachFrom` from `[s]` is exactly the reachable set. -/
theorem mem_reachFrom_iff (es : List (Id × Id)) (s x : Id) (n : Nat) (hn : es.length + 1 ≤ n) :
    x ∈ PS.reachFrom es n [s] [s] ↔ Reach es s x := by
  constructor
  · exact reachFrom_sound es s n [s] [s] (by simp [Reach.refl]) (by simp [Reach.refl]) x
  · obtain ⟨h1, h2⟩ := reachFrom_closed es s n [s] [s] (fun _ h => h) (by simp)
      (by intro y hy; simp at hy; simp [hy]) (by intro p _ h1 h2; exact absurd h1 h2)
      (by simp; omega)
    intro h
    induction h with
    | refl => exact h1 (by simp)
    | step _ he ih => exact h2 _ he ih

theorem length_extendsEdges (S : List Element) : (extendsEdges S).length ≤ S.length :=
  List.length_filterMap_le _ _

-- @tg: verifies:: [[openspec:typing#Signature extension]] {level: proof}
/-- The extension closure is the reachability set of present `extends` Links. -/
theorem mem_closure_iff (S : List Element) (s x : Id) :
    x ∈ closure S s ↔ Reach (extendsEdges S) s x :=
  mem_reachFrom_iff _ s x _ (by have := length_extendsEdges S; omega)

theorem self_mem_closure (S : List Element) (s : Id) : s ∈ closure S s :=
  (mem_closure_iff S s s).2 .refl

theorem Reach.mono {es es' : List (Id × Id)} (h : ∀ p ∈ es, p ∈ es') {s x : Id} :
    Reach es s x → Reach es' s x := by
  intro hr
  induction hr with
  | refl => exact .refl
  | step _ he ih => exact .step ih (h _ he)

theorem Reach.trans {es : List (Id × Id)} {s t x : Id} (h1 : Reach es s t) (h2 : Reach es t x) :
    Reach es s x := by
  induction h2 with
  | refl => exact h1
  | step _ he ih => exact .step ih he

-- @tg: verifies:: [[openspec:typing#Signature extension]] {level: proof}
/-- More `extends` Links only grow a closure; and a closure contains the
closure of each of its members, so a conformance to `s` is bound by every
Signature that `s` extends, directly or not. -/
theorem closure_mono {S S' : List Element} (h : ∀ p ∈ extendsEdges S, p ∈ extendsEdges S') (s : Id) :
    (∀ x ∈ closure S s, x ∈ closure S' s) ∧
    (∀ t ∈ closure S s, ∀ x ∈ closure S t, x ∈ closure S s) := by
  refine ⟨fun x hx => ?_, fun t ht x hx => ?_⟩
  · rw [mem_closure_iff] at hx ⊢; exact Reach.mono h hx
  · rw [mem_closure_iff] at ht hx ⊢; exact Reach.trans ht hx

theorem mem_conformances (S : List Element) (M c s : Id) :
    (c, s) ∈ conformances S M ↔
      ∃ e ∈ S, e.id = c ∧ e.type = P.conforms_to ∧ e.link = some (M, .ref s) := by
  simp only [conformances, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i ht
      split at h
      · rename_i m s' hl
        split at h
        · rename_i hm; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨e, he, rfl, ht, by rw [hl, hm]⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨e, he, rfl, ht, hl⟩
    exact ⟨e, he, by simp [ht, hl]⟩

theorem mem_sigTable (S : List Element) (c s : Id) :
    (∀ r, r ∈ (sigTable S c s).rules ↔
      ∃ s' ∈ closure S s, ∃ r0 ∈ (decodeSig S s').rules, resolveRule S c r0 = some r) ∧
    (∀ m, m ∈ (sigTable S c s).memberCards ↔
      ∃ s' ∈ closure S s, ∃ m0 ∈ (decodeSig S s').memberCards, resolveCard S c m0 = some m) := by
  constructor <;> intro x <;> simp only [sigTable, List.mem_flatMap, List.mem_map, List.mem_filterMap] <;>
    exact ⟨fun ⟨_, ⟨s', hs', hg⟩, h⟩ => ⟨s', hs', hg ▸ h⟩, fun ⟨s', hs', h⟩ => ⟨_, ⟨s', hs', rfl⟩, h⟩⟩

-- @tg: verifies:: [[openspec:typing#Rule applicability]] {level: proof}
/-- A Context's rule table is the union, over its `conforms_to` Links, of the
rules and member cardinalities of each closure, with Parameters read through
that Link's Bindings. -/
theorem ruleTable_union (S : List Element) (M : Id) :
    (∀ r, r ∈ (table S M).rules ↔
      ∃ c s, (c, s) ∈ conformances S M ∧ ∃ s' ∈ closure S s, ∃ r0 ∈ (decodeSig S s').rules,
        resolveRule S c r0 = some r) ∧
    (∀ m, m ∈ (table S M).memberCards ↔
      ∃ c s, (c, s) ∈ conformances S M ∧ ∃ s' ∈ closure S s, ∃ m0 ∈ (decodeSig S s').memberCards,
        resolveCard S c m0 = some m) := by
  constructor
  · intro r
    simp only [table, List.mem_flatMap, List.mem_map, Prod.exists]
    constructor
    · rintro ⟨t, ⟨c, s, hcs, rfl⟩, hr⟩
      exact ⟨c, s, hcs, ((mem_sigTable S c s).1 r).1 hr⟩
    · rintro ⟨c, s, hcs, h⟩
      exact ⟨_, ⟨c, s, hcs, rfl⟩, ((mem_sigTable S c s).1 r).2 h⟩
  · intro m
    simp only [table, List.mem_flatMap, List.mem_map, Prod.exists]
    constructor
    · rintro ⟨t, ⟨c, s, hcs, rfl⟩, hm⟩
      exact ⟨c, s, hcs, ((mem_sigTable S c s).2 m).1 hm⟩
    · rintro ⟨c, s, hcs, h⟩
      exact ⟨_, ⟨c, s, hcs, rfl⟩, ((mem_sigTable S c s).2 m).2 h⟩

/-! ## Checks

One `#guard` per scenario of [[openspec:typing#Signature view]] and
[[openspec:typing#Signature extension]], over the scenario fixture of
`specs/typing` (Purpose, "Scenario fixture") committed through the kernel.
The typing violations themselves are checked in `Typing.lean`.
-/

namespace Fx
open Sc

def lib := 71000
def person := 71001
def robot := 71002
def owns := 71003
def employee := 71004
def owner := 71010
def coOwner := 71011
def name := 71012
def email := 71013
def age := 71014
def team := 71020
def org := 71021
def fleet := 71022
def audit := 71023
def squad := 71024
def hr := 71040
def team7 := 71041
def team42 := 71042
def alice := 71050
def bob := 71051
def r2d2 := 71052
def owns7 := 71053
/-- Team's Membership Link to Person. -/
def teamPerson := 71030

/-- The scenario fixture of `specs/typing`. -/
def fixture : Delta :=
  [atom lib 1 10,
   atom person lib 2, atom robot lib 2, atom owns lib 2, atom employee lib 2,
   link 71005 lib 12 employee (ref person),
   atom owner lib 3, atom coOwner lib 3, atom name lib 3, atom email lib 3, atom age lib 3,
   link 71015 lib 12 coOwner (ref owner),
   atom team lib 4, atom org lib 4, atom fleet lib 4, atom audit lib 4, atom squad lib 4,
   link teamPerson lib 11 team (ref person), link 71031 lib 11 team (ref owns),
   link 71032 lib 11 team (ref owner), link 71033 lib 11 team (ref name),
   link 71034 lib 11 team (ref email), link 71035 lib 11 team (ref age),
   atom hr lib 10, atom team7 lib 10, atom team42 lib 10,
   atom alice hr person, atom bob hr employee, atom r2d2 hr robot, atom owns7 hr owns]

/-- Replay `steps` after the fixture; the live set if every commit is accepted. -/
def live (steps : List Delta) : Option (List Element) :=
  let (g, outs) := Sc.run ((fixture :: steps).zipIdx.map fun (d, i) => (d, (100 * (i + 1) : Int)))
  if outs.all Sc.isOk then some g.liveSet else none

def str (s : String) : Term := .val (.ofString s)
def ids (l : List Nat) : List Id := l.map (⟨·⟩)

#guard (live []).isSome
#guard (live []).map (fun S => (decodeSig S ⟨team⟩).types) ==
  some (ids [person, owns, owner, name, email, age])

-- @tg: verifies:: [[openspec:typing#Signature view#Rules are found by home]] {level: unit}
#guard (live [[atom 71101 lib 4, link 71100 team 16 owner (str "1..1"), link 71102 71101 16 owner (str "0..3")]]).map
    (fun S => ((decodeSig S ⟨team⟩).rules, (decodeSig S ⟨71101⟩).rules)) ==
  some ([⟨⟨71100⟩, ⟨owner⟩, .card 1 (some 1)⟩], [⟨⟨71102⟩, ⟨owner⟩, .card 0 (some 3)⟩])

-- @tg: verifies:: [[openspec:typing#Signature view#Member cardinality is decoded from the membership link]] {level: unit}
#guard (live [[link 71110 team 16 teamPerson (str "1..*")]]).map
    (fun S => ((decodeSig S ⟨team⟩).memberCards, (decodeSig S ⟨team⟩).rules)) ==
  some ([⟨⟨71110⟩, ⟨person⟩, 1, none⟩], [])

-- @tg: verifies:: [[openspec:typing#Signature view#A key mark card is not a rule]] {level: unit}
#guard (live [[atom 71120 lib 2, atom 71121 lib 7, link 71122 lib 17 71120 (ref 71121),
               link 71123 team 16 71122 (str "1..2")]]).map
    (fun S => ((decodeSig S ⟨team⟩).rules, (decodeSig S ⟨team⟩).memberCards)) ==
  some ([], [])

-- @tg: verifies:: [[openspec:typing#Signature extension#Extended rules apply]] {level: unit}
#guard (live [[link 71130 org 15 owner (ref person), link 71131 lib 19 team (ref org),
               link 71132 team42 18 team42 (ref team)]]).map
    (fun S => (sortIds (closure S ⟨team⟩), conformances S ⟨team42⟩, (table S ⟨team42⟩).rules)) ==
  some (ids [team, org], [(⟨71132⟩, ⟨team⟩)], [⟨⟨71130⟩, ⟨owner⟩, .range ⟨person⟩⟩])

-- @tg: verifies:: [[openspec:typing#Signature extension#Cyclic extension is one closure]] {level: unit}
#guard (live [[atom 71140 lib 4, atom 71141 lib 4, link 71142 lib 19 71140 (ref 71141),
               link 71143 lib 19 71141 (ref 71140), link 71144 71140 14 owner (ref person),
               link 71145 71141 16 name (str "0..1"), atom 71146 lib 10,
               link 71147 71146 18 71146 (ref 71140)]]).map
    (fun S => (sortIds (closure S ⟨71140⟩), sortIds (closure S ⟨71141⟩), (table S ⟨71146⟩).rules)) ==
  some (ids [71140, 71141], ids [71140, 71141],
    [⟨⟨71144⟩, ⟨owner⟩, .domain ⟨person⟩⟩, ⟨⟨71145⟩, ⟨name⟩, .card 0 (some 1)⟩])

-- Parameters are read through the Binding on the `conforms_to` Link, and inherited through `extends`
#guard (live [[atom 71150 team 5, link 71151 team 15 owner (ref 71150),
               link 71152 team42 18 team42 (ref team), link 71153 team42 71150 71152 (ref person)]]).map
    (fun S => (params S ⟨team⟩, bindingOf S ⟨71152⟩ ⟨71150⟩, (table S ⟨team42⟩).rules,
      (allowed S ⟨team42⟩ ⟨71152⟩).contains ⟨person⟩)) ==
  some (ids [71150], some ⟨person⟩, [⟨⟨71151⟩, ⟨owner⟩, .range ⟨person⟩⟩], true)
#guard (live [[atom 71150 org 5, link 71151 org 15 owner (ref 71150), link 71131 lib 19 team (ref org),
               link 71152 team42 18 team42 (ref team), link 71153 team42 71150 71152 (ref person)]]).map
    (fun S => (params S ⟨team⟩, (table S ⟨team42⟩).rules)) ==
  some (ids [71150], [⟨⟨71151⟩, ⟨owner⟩, .range ⟨person⟩⟩])
-- A rule whose Parameter has no Binding on the conformance is dropped from the table
#guard (live [[atom 71150 team 5, link 71151 team 15 owner (ref 71150),
               link 71152 team42 18 team42 (ref team)]]).map
    (fun S => (bindingOf S ⟨71152⟩ ⟨71150⟩, (table S ⟨team42⟩).rules)) ==
  some (none, [])
-- A rule Link homed in a Context that is not a Signature binds nothing
#guard (live [[link 71160 team7 16 owner (str "1..1"), link 71152 team42 18 team42 (ref team)]]).map
    (fun S => (table S ⟨team42⟩).rules) == some []

end Fx

end Typing
end Metastrudel
