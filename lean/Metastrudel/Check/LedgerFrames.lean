import Metastrudel.Check.LedgerIsolation
import Metastrudel.CodecCommit
import Metastrudel.Check.DecodeSame

/-!
# A Ledger commit leaves the rest of the graph as it was

Task 2.2 of `prove-checker-invariants`. `Side S` collects what is known of the live Elements of a
reachable graph about the Ledger; `Sim S S'` says that two of them agree outside the Ledger. Layers,
Memberships and Links on a Context then agree on every Element outside the Ledger, and no Element
homed in the Ledger is in a judging view of another Context (`frame_eq_of_homes`).
-/
namespace Metastrudel
namespace Check
namespace LF

open Typing Typing.Aff Walk

/-- Homed outside the Ledger. -/
def cl (e : Element) : Bool := e.home != ledger

structure Side (S : List Element) : Prop where
  u : Uniq S
  base : ∀ b ∈ base, b ∈ S
  res : ∀ l ∈ S, ∀ s o, l.link = some (s, o) → s.isReserved = true → l ∈ Metastrudel.base
  sh : ∀ e ∈ S, e.home = ledger → ledgerShape (homedLedger S) e.type e.link = true
  iso : ∀ l ∈ S, l.home ≠ ledger → ∀ x ∈ l.krefs, homedLedger S x = false
  ty : ∀ e ∈ S, homedLedger S e.type = false

namespace Side
variable {S : List Element} (A : Side S)
include A

theorem hl_of {e : Element} (he : e ∈ S) : homedLedger S e.id = (e.home == ledger) := by
  by_cases hh : e.home = ledger
  · rw [homedLedger_iff.2 ⟨e, he, rfl, hh⟩]; simp [hh]
  · have : homedLedger S e.id = false := by
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨e', he', hid, hh'⟩ := homedLedger_iff.1 h
      have h1 := (find_iff A.u).2 ⟨he', hid⟩
      rw [(find_iff A.u).2 ⟨he, rfl⟩] at h1; cases h1; exact hh hh'
    rw [this]; simp [hh]

theorem find_self {e : Element} (he : e ∈ S) : PS.find S e.id = some e := (find_iff A.u).2 ⟨he, rfl⟩

/-- A Verdict's link types are not Membership types: no `sub_of` Link leaves them. -/
theorem not_membership {t : Id} (ht : t ∈ verdictLinkTypes) : PS.isMembershipType S t = false := by
  rw [Bool.eq_false_iff]; intro h
  have hr := (descends_iff S t P.Membership).1 h
  rcases Reach.head hr with heq | ⟨y, hy, -⟩
  · exact absurd (heq ▸ ht) (by decide)
  · obtain ⟨l, hl, hty, hlk⟩ := CommitWf.mem_subOfEdges.1 hy
    have hres : t.isReserved = true := by
      have : ∀ t ∈ verdictLinkTypes, t.isReserved = true := by decide
      exact this t ht
    have hb := A.res l hl _ _ hlk hres
    have hno : ∀ l ∈ Metastrudel.base, l.type = P.sub_of → ∀ s ∈ l.subject?, s ∉ verdictLinkTypes := by decide +kernel
    exact hno l hb hty t (by simp [Element.subject?, hlk]) ht

end Side

/-- Two graphs that agree outside the Ledger. -/
structure Sim (S S' : List Element) : Prop where
  a : Side S
  b : Side S'
  eq : S.filter cl = S'.filter cl

theorem Sim.symm {S S' : List Element} (h : Sim S S') : Sim S' S := ⟨h.b, h.a, h.eq.symm⟩

variable {S S' : List Element}

theorem Sim.mem (h : Sim S S') {e : Element} (he : e ∈ S) (hc : e.home ≠ ledger) : e ∈ S' := by
  have : e ∈ S.filter cl := List.mem_filter.2 ⟨he, by simpa [cl] using hc⟩
  rw [h.eq] at this; exact (List.mem_filter.1 this).1

theorem Sim.find_some (h : Sim S S') {x : Id} (hx : homedLedger S x = false) {e : Element}
    (hf : PS.find S x = some e) : PS.find S' x = some e := by
  obtain ⟨he, rfl⟩ := (find_iff h.a.u).1 hf
  rw [h.a.hl_of he] at hx
  exact h.b.find_self (h.mem he (by simpa using hx))

theorem Sim.find_eq (h : Sim S S') {x : Id} (hx : homedLedger S x = false) (hx' : homedLedger S' x = false) :
    PS.find S x = PS.find S' x := by
  cases hf : PS.find S x with
  | some e => exact (h.find_some hx hf).symm
  | none =>
    cases hf' : PS.find S' x with
    | none => rfl
    | some e => rw [h.symm.find_some hx' hf'] at hf; cases hf

/-- A list reads the same without the Elements a function skips. -/
theorem filterMap_cl {β} {f : Element → Option β} (hf : ∀ e ∈ S, e.home = ledger → f e = none) :
    (S.filter cl).filterMap f = S.filterMap f := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    have ih := ih fun e he => hf e (List.mem_cons_of_mem _ he)
    by_cases hh : a.home = ledger
    · simp [cl, hh, hf a List.mem_cons_self hh, List.filterMap_cons] at ih ⊢; exact ih
    · have hc : cl a = true := by simpa [cl] using hh
      rw [List.filter_cons_of_pos hc, List.filterMap_cons, List.filterMap_cons, ih]

theorem any_cl {p : Element → Bool} (hp : ∀ e ∈ S, e.home = ledger → p e = false) :
    (S.filter cl).any p = S.any p := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, -⟩, h⟩; exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩
    refine ⟨e, ⟨he, ?_⟩, h⟩
    by_cases hh : e.home = ledger
    · rw [hp e he hh] at h; cases h
    · simpa [cl] using hh

theorem Side.type_mem {S : List Element} (A : Side S) {e : Element} (he : e ∈ S) (hh : e.home = ledger) :
    e.type = Chk.Verdict ∨ e.type ∈ verdictLinkTypes := by
  rcases ledgerShape_iff.1 (A.sh e he hh) with ⟨-, h⟩ | ⟨_, _, -, h, -⟩
  · exact .inl h
  · exact .inr h

theorem Side.type_ne {S : List Element} (A : Side S) {e : Element} (he : e ∈ S) (hh : e.home = ledger) {t : Id}
    (ht : t ≠ Chk.Verdict) (ht' : t ∉ verdictLinkTypes) : e.type ≠ t := by
  rcases A.type_mem he hh with h | h
  · rw [h]; exact ht.symm
  · intro h'; exact ht' (h' ▸ h)

theorem Side.subOf {S : List Element} (A : Side S) : PS.subOfEdges (S.filter cl) = PS.subOfEdges S :=
  filterMap_cl fun e he hh => by
    simp [A.type_ne he hh (t := P.sub_of) (by decide) (by decide)]

theorem Sim.membership (h : Sim S S') (t : Id) : PS.isMembershipType S t = PS.isMembershipType S' t := by
  unfold PS.isMembershipType PS.descends
  have he : PS.subOfEdges S = PS.subOfEdges S' := by rw [← h.a.subOf, h.eq, h.b.subOf]
  rw [Query.supers_eq he t]

theorem Side.any_member {S : List Element} (A : Side S) (m x : Id) (b : Bool) :
    (S.filter cl).any (fun l => PS.isMembershipType S l.type && l.link == some (m, .ref x) && b) =
      S.any (fun l => PS.isMembershipType S l.type && l.link == some (m, .ref x) && b) :=
  any_cl fun e he hh => by
    rcases ledgerShape_iff.1 (A.sh e he hh) with ⟨hl, -⟩ | ⟨_, _, -, ht, -⟩
    · simp [hl]
    · simp [A.not_membership ht]

theorem Sim.memberB_eq (h : Sim S S') (m : Id) {x : Id} (hx : homedLedger S x = false)
    (hx' : homedLedger S' x = false) : memberB S m x = memberB S' m x := by
  have hhas : PS.has S x = PS.has S' x := by
    rw [Bool.eq_iff_iff, has_iff, has_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [h.a.hl_of he] at hx; exact ⟨e, h.mem he (by simpa using hx), rfl⟩
    · rintro ⟨e, he, rfl⟩
      rw [h.b.hl_of he] at hx'; exact ⟨e, h.symm.mem he (by simpa using hx'), rfl⟩
  unfold memberB
  rw [h.find_eq hx hx', ← h.a.any_member, ← h.b.any_member, h.eq, hhas]
  simp only [h.membership]

/-- An Element homed in the Ledger is a Member of the Ledger only. -/
theorem Side.memberB_ledger {S : List Element} (A : Side S) {m : Id} (hm : m ≠ ledger) {e : Element} (he : e ∈ S)
    (hh : e.home = ledger) : memberB S m e.id = false := by
  unfold memberB
  rw [A.find_self he]
  have h1 : (e.home == m) = false := by rw [hh]; simpa using hm.symm
  simp only [h1, Bool.false_or]
  rw [Bool.eq_false_iff]; intro h
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨l, hl, ⟨hmt, hlk⟩, -⟩ := h
  by_cases hlh : l.home = ledger
  · rcases ledgerShape_iff.1 (A.sh l hl hlh) with ⟨hn, -⟩ | ⟨_, _, -, ht, -⟩
    · rw [hn] at hlk; cases hlk
    · rw [A.not_membership ht] at hmt; cases hmt
  · have := A.iso l hl hlh e.id (by simp [Element.krefs, hlk])
    rw [homedLedger_iff.2 ⟨e, he, rfl, hh⟩] at this; cases this

/-! ## Layers -/

theorem Sim.layerF_t (h : Sim S S') : ∀ n (e : Element) l, e ∈ S → e.home ≠ ledger →
    layerF S n e = some l → layerF S' n e = some l
  | 0, _, _, _, _, hl => by simp [layerF] at hl
  | n + 1, e, l, he, hh, hl => by
    have step : ∀ x l', homedLedger S x = false → (match PS.find S x with
        | some y => layerF S n y | none => none) = some l' →
        (match PS.find S' x with | some y => layerF S' n y | none => none) = some l' := by
      intro x l' hx hl
      cases hf : PS.find S x with
      | none => rw [hf] at hl; cases hl
      | some y =>
        rw [hf] at hl; simp only at hl
        rw [h.find_some hx hf]; simp only
        obtain ⟨hy, rfl⟩ := (find_iff h.a.u).1 hf
        rw [h.a.hl_of hy] at hx
        exact Sim.layerF_t h n y l' hy (by simpa using hx) hl
    simp only [layerF] at hl ⊢
    by_cases hp : isMetaId e.id = true
    · simpa [hp] using hl
    · simp only [hp, Bool.false_eq_true, ite_false] at hl ⊢
      cases hlk : e.link with
      | some p =>
        obtain ⟨s, o⟩ := p
        rw [hlk] at hl; simp only at hl ⊢
        have hs := h.a.iso e he hh s (by cases o <;> simp [Element.krefs, hlk])
        have := step s l hs (by cases hf : PS.find S s <;> rw [hf] at hl <;> simpa using hl)
        cases hf : PS.find S' s <;> rw [hf] at this <;> simpa using this
      | none =>
        rw [hlk] at hl; simp only at hl ⊢
        by_cases h1 : schemaTypes.contains e.type = true
        · rw [if_pos h1] at hl ⊢; exact hl
        · by_cases h2 : dataTypes.contains e.type = true
          · rw [if_neg h1, if_pos h2] at hl ⊢; exact hl
          · rw [if_neg h1, if_neg h2] at hl ⊢
            cases hf : PS.find S e.type with
            | none => rw [hf] at hl; cases hl
            | some te =>
              rw [hf] at hl; simp only at hl
              split at hl
              · rename_i hs
                have := step e.type .schema (h.a.ty e he) (by rw [hf]; simpa using hs)
                cases hf' : PS.find S' e.type with
                | none => rw [hf'] at this; cases this
                | some te' => rw [hf'] at this; simp only at this ⊢; simpa [this] using hl
              · cases hl

theorem Sim.layer_eq (h : Sim S S') {e : Element} (he : e ∈ S) (hh : e.home ≠ ledger) : layer S e = layer S' e := by
  have he' := h.mem he hh
  cases hl : layer S e with
  | some l => exact (layerF_fuel he' (h.layerF_t _ e l he hh hl)).symm
  | none =>
    cases hl' : layer S' e with
    | none => rfl
    | some l => rw [layer, layerF_fuel he (h.symm.layerF_t _ e l he' hh hl')] at hl; cases hl

theorem Side.not_meta (A : Side S) {e : Element} (he : e ∈ S) (hh : e.home = ledger) : isMetaId e.id = false := by
  rw [Bool.eq_false_iff]; intro hm
  have hb : ∃ b ∈ Metastrudel.base, b.id = e.id := by
    unfold isMetaId at hm
    rcases Bool.or_eq_true_iff.1 hm with hm | hm
    · obtain ⟨b, hb, hid⟩ := List.mem_map.1 (List.contains_iff_mem.1 hm)
      exact ⟨b, List.mem_append_left _ hb, hid⟩
    · have key : ∀ n < 40977, isShippedLinkTypeId ⟨n⟩ = true → (32800 ≤ n) := by
        intro n _ h; simp [isShippedLinkTypeId] at h; omega
      have all : ∀ k < 25, (Metastrudel.base.any fun b => b.id == ⟨32800 + k⟩) = true := by decide +kernel
      have all' : ∀ k < 15, (Metastrudel.base.any fun b => b.id == ⟨40962 + k⟩) = true := by decide +kernel
      obtain ⟨n, hn⟩ : ∃ n, e.id = ⟨n⟩ := ⟨e.id.raw, rfl⟩
      rw [hn] at hm ⊢
      simp only [isShippedLinkTypeId, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
      rcases hm with hm | hm
      · obtain ⟨b, hb, hid⟩ := List.any_eq_true.1 (all (n - 32800) (by omega))
        refine ⟨b, hb, ?_⟩
        rw [show 32800 + (n - 32800) = n by omega] at hid; simpa using hid
      · obtain ⟨b, hb, hid⟩ := List.any_eq_true.1 (all' (n - 40962) (by omega))
        refine ⟨b, hb, ?_⟩
        rw [show 40962 + (n - 40962) = n by omega] at hid; simpa using hid
  obtain ⟨b, hb, hid⟩ := hb
  have h1 := A.find_self (A.base b hb)
  rw [hid, A.find_self he] at h1; cases h1
  have : ∀ b ∈ Metastrudel.base, b.home ≠ ledger := by decide +kernel
  exact this e hb hh

/-- An Element homed in the Ledger is in the Data Layer. -/
theorem Side.layerF_ledger (A : Side S) : ∀ n (e : Element) l, e ∈ S → e.home = ledger →
    layerF S n e = some l → l = .data
  | 0, _, _, _, _, hl => by simp [layerF] at hl
  | n + 1, e, l, he, hh, hl => by
    simp only [layerF, A.not_meta he hh, Bool.false_eq_true, ite_false] at hl
    rcases ledgerShape_iff.1 (A.sh e he hh) with ⟨hlk, hty⟩ | ⟨s, o, hlk, -, hs⟩
    · rw [hlk] at hl
      simp only [hty] at hl
      have h1 : schemaTypes.contains Chk.Verdict = false := by decide
      have h2 : dataTypes.contains Chk.Verdict = false := by decide
      simp only [h1, h2, Bool.false_eq_true, ite_false] at hl
      split at hl
      · split at hl
        · cases hl; rfl
        · cases hl
      · cases hl
    · rw [hlk] at hl; simp only at hl
      obtain ⟨e', he', rfl, hh'⟩ := homedLedger_iff.1 hs
      rw [A.find_self he'] at hl; simp only at hl
      exact A.layerF_ledger n e' l he' hh' hl

/-! ## Links on a Context -/

def linkNxt (S : List Element) (M : Id) (e : Element) : Option Element :=
  match e.link with
  | none => none
  | some (s, _) => if s == M then none else PS.find S s

theorem linkOnF_stops {M : Id} : ∀ n (e : Element), linkOnF S M n e = true →
    ∃ k < n, ∃ y, it (linkNxt S M) k e = some y ∧ y.subject? = some M
  | 0, _, h => by simp [linkOnF] at h
  | n + 1, e, h => by
    simp only [linkOnF] at h
    cases hl : e.link with
    | none => rw [hl] at h; cases h
    | some p =>
      obtain ⟨s, o⟩ := p
      rw [hl] at h; simp only at h
      by_cases hs : s = M
      · exact ⟨0, by omega, e, rfl, by simp [Element.subject?, hl, hs]⟩
      · have hs' : (s == M) = false := by simpa using hs
        simp only [hs', Bool.false_or] at h
        cases hf : PS.find S s with
        | none => rw [hf] at h; cases h
        | some se =>
          rw [hf] at h; simp only at h
          obtain ⟨k, hk, y, h1, h2⟩ := linkOnF_stops n se h
          exact ⟨k + 1, by omega, y, by simp [it, linkNxt, hl, hs, hf, h1], h2⟩

theorem linkOnF_eval {M : Id} : ∀ k (e y : Element), it (linkNxt S M) k e = some y → y.subject? = some M →
    ∀ n > k, linkOnF S M n e = true
  | 0, e, y, h, hy, n, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [it, Option.some.injEq] at h; subst h
    unfold Element.subject? at hy
    cases hl : e.link with
    | none => simp [hl] at hy
    | some p => simp [hl] at hy; simp [linkOnF, hl, hy]
  | k + 1, e, y, h, hy, n, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [it] at h
    cases hl : e.link with
    | none => simp [linkNxt, hl] at h
    | some p =>
      obtain ⟨s, o⟩ := p
      by_cases hs : s = M
      · simp [linkOnF, hl, hs]
      · cases hf : PS.find S s with
        | none => simp [linkNxt, hl, hs, hf] at h
        | some se =>
          simp only [linkNxt, hl, beq_iff_eq, hs, ite_false, hf, Option.bind_some] at h
          simp [linkOnF, hl, hf, linkOnF_eval k se y h hy n (by omega)]

theorem linkOnF_fuel {M : Id} {n : Nat} {e : Element} (he : e ∈ S) (h : linkOnF S M n e = true) :
    linkOnB S M e = true := by
  obtain ⟨k, -, y, h1, h2⟩ := linkOnF_stops n e h
  have hmem : ∀ i z, it (linkNxt S M) i e = some z → z ∈ S := by
    intro i
    induction i with
    | zero => intro z hz; simp only [it, Option.some.injEq] at hz; subst hz; exact he
    | succ i ih =>
      intro z hz
      rw [it_succ] at hz
      cases hw : it (linkNxt S M) i e with
      | none => simp [hw] at hz
      | some w =>
        simp only [hw, Option.bind_some] at hz
        unfold linkNxt at hz
        split at hz
        · cases hz
        · split at hz
          · cases hz
          · exact List.mem_of_find?_eq_some hz
  have hstop : linkNxt S M y = none := by
    unfold Element.subject? at h2
    cases hl : y.link with
    | none => simp [hl] at h2
    | some p => simp [hl] at h2; simp [linkNxt, hl, h2]
  have hle : k ≤ S.length := stop_le (linkNxt S M) S h1 hstop (fun i z _ hz => hmem i z hz)
  exact linkOnF_eval k e y h1 h2 _ (by omega)

theorem Sim.linkOnF_t (h : Sim S S') {M : Id} : ∀ n (e : Element), e ∈ S → e.home ≠ ledger →
    linkOnF S M n e = true → linkOnF S' M n e = true
  | 0, _, _, _, hl => by simp [linkOnF] at hl
  | n + 1, e, he, hh, hl => by
    simp only [linkOnF] at hl ⊢
    cases hlk : e.link with
    | none => rw [hlk] at hl; cases hl
    | some p =>
      obtain ⟨s, o⟩ := p
      rw [hlk] at hl; simp only [Bool.or_eq_true] at hl ⊢
      rcases hl with hl | hl
      · exact .inl hl
      refine .inr ?_
      have hs := h.a.iso e he hh s (by cases o <;> simp [Element.krefs, hlk])
      cases hf : PS.find S s with
      | none => rw [hf] at hl; cases hl
      | some y =>
        rw [hf] at hl; simp only at hl
        rw [h.find_some hs hf]; simp only
        obtain ⟨hy, rfl⟩ := (find_iff h.a.u).1 hf
        rw [h.a.hl_of hy] at hs
        exact Sim.linkOnF_t h n y hy (by simpa using hs) hl

theorem Sim.linkOnB_eq (h : Sim S S') (M : Id) {e : Element} (he : e ∈ S) (hh : e.home ≠ ledger) :
    linkOnB S M e = linkOnB S' M e := by
  have he' := h.mem he hh
  rw [Bool.eq_iff_iff]
  exact ⟨fun hl => linkOnF_fuel he' (h.linkOnF_t _ e he hh hl),
    fun hl => linkOnF_fuel he (h.symm.linkOnF_t _ e he' hh hl)⟩

theorem Side.linkOnF_ledger (A : Side S) {M : Id} (hM : homedLedger S M = false) : ∀ n (e : Element), e ∈ S →
    e.home = ledger → linkOnF S M n e = false
  | 0, _, _, _ => rfl
  | n + 1, e, he, hh => by
    simp only [linkOnF]
    rcases ledgerShape_iff.1 (A.sh e he hh) with ⟨hlk, -⟩ | ⟨s, o, hlk, -, hs⟩
    · rw [hlk]
    · rw [hlk]; simp only
      have hsM : (s == M) = false := by
        rw [beq_eq_false_iff_ne]; intro h; rw [h, hM] at hs; cases hs
      obtain ⟨e', he', rfl, hh'⟩ := homedLedger_iff.1 hs
      rw [A.find_self he', hsM]; simp only [Bool.false_or]
      exact A.linkOnF_ledger hM n e' he' hh'

/-! ## The judging view -/

/-- Whether `e` is in the judging view of the Context `M` with the rule-base homes `hs`. -/
def inFrame (S : List Element) (M : Id) (hs : List Id) (e : Element) : Bool :=
  (match layer S e with | some .meta_ => true | some .schema => true | _ => false)
    || memberB S M e.id || linkOnB S M e || hs.any (memberB S · e.id)

theorem frame_def (g : Graph) (o : Obligation) : frame g o =
    ((g.liveSet.filter (inFrame g.liveSet o.ctx (ruleHomes g o.pred))).map FrameEl.ofElement).mergeSort
      (fun a b => decide (a.id.raw ≤ b.id.raw)) := rfl

theorem Side.inFrame_ledger (A : Side S) {M : Id} {hs : List Id} (hM : M ≠ ledger)
    (hM' : homedLedger S M = false) (hh : ledger ∉ hs) {e : Element} (he : e ∈ S) (hl : e.home = ledger) :
    inFrame S M hs e = false := by
  unfold inFrame linkOnB
  rw [A.memberB_ledger hM he hl, A.linkOnF_ledger hM' _ e he hl]
  have h3 : hs.any (memberB S · e.id) = false := by
    rw [List.any_eq_false]; intro m hm
    rw [A.memberB_ledger (fun h => hh (h ▸ hm)) he hl]; simp
  rw [h3]
  cases hy : layer S e with
  | none => rfl
  | some l => rw [A.layerF_ledger _ e l he hl hy]; rfl

theorem Sim.inFrame_eq (h : Sim S S') (M : Id) (hs : List Id) {e : Element} (he : e ∈ S) (hl : e.home ≠ ledger) :
    inFrame S M hs e = inFrame S' M hs e := by
  have h1 : homedLedger S e.id = false := by rw [h.a.hl_of he]; simpa using hl
  have h2 : homedLedger S' e.id = false := by rw [h.b.hl_of (h.mem he hl)]; simpa using hl
  unfold inFrame
  rw [h.layer_eq he hl, h.memberB_eq M h1 h2, h.linkOnB_eq M he hl]
  simp only [fun m => h.memberB_eq m h1 h2]

/-- Two graphs that agree outside the Ledger give an obligation the same Frame, when its Context is
neither the Ledger nor homed there and its rule base has the same homes in both, none the Ledger. -/
theorem frame_eq_of_homes {g g' : Graph} (h : Sim g.liveSet g'.liveSet) {o : Obligation}
    (hM : o.ctx ≠ ledger) (hG : homedLedger g.liveSet o.ctx = false) (hP : homedLedger g'.liveSet o.ctx = false)
    (hr : ruleHomes g' o.pred = ruleHomes g o.pred) (hh : ledger ∉ ruleHomes g o.pred) :
    frame g' o = frame g o := by
  have skip : ∀ {S : List Element} {q : Element → Bool}, (∀ e ∈ S, e.home = ledger → q e = false) →
      S.filter q = (S.filter cl).filter q := by
    intro S q hq
    rw [List.filter_filter]
    refine List.filter_congr fun e he => ?_
    by_cases hl : e.home = ledger
    · simp [hq e he hl]
    · simp [cl, hl]
  rw [frame_def, frame_def, hr, skip (fun e he hl => h.b.inFrame_ledger hM hP hh he hl),
    skip (fun e he hl => h.a.inFrame_ledger hM hG hh he hl), ← h.eq]
  congr 2
  refine List.filter_congr fun e he => ?_
  obtain ⟨he, hl⟩ := List.mem_filter.1 he
  exact (h.inFrame_eq _ _ he (by simpa [cl] using hl)).symm

/-! ## A Ledger commit gives two such graphs -/

/-- The base is live, and only base Links leave a reserved id. -/
structure BaseKept (g : Graph) : Prop where
  base : ∀ b ∈ Metastrudel.base, b ∈ g.liveSet
  res : ∀ l ∈ g.liveSet, ∀ s o, l.link = some (s, o) → s.isReserved = true → l ∈ Metastrudel.base

theorem baseKept {H : Bytes → Bytes} {g : Graph} (h : Reachable H g) : BaseKept g := by
  induction h with
  | base => exact ⟨by decide +kernel, fun l hl _ _ _ _ => (List.mem_filter.1 hl).1⟩
  | @step g g' d clock r hr hc ih =>
    rcases CommitWf.commit_ok_cases hc with rfl | ⟨hA, rfl⟩
    · exact ih
    · have k := commit_K (reachable_inv hr).1 hA
      have hp : Rules.Prelude_ (mkCand H g d (txTime g clock)) := hA.2.2.2.2.2.1
      refine ⟨fun b hb => (CI.mem_P' k).2 (.inl ⟨ih.base b hb, fun hC => ?_⟩), fun l hl s o hlk hs => ?_⟩
      · have : ∀ b ∈ Metastrudel.base, b.id.isReserved = true := by decide +kernel
        exact absurd (this b hb) (by rw [hp.1 _ hC]; simp)
      · rcases (CI.mem_P' k).1 hl with ⟨hG, -⟩ | ⟨hN, -⟩
        · exact ih.res l hG s o hlk hs
        · rw [(hp.2 l (k.nN l hN)).2 s o hlk] at hs; cases hs

/-- What a graph reached with an isolated, shaped Ledger satisfies. -/
theorem side_of {H : Bytes → Bytes} {g : Graph} (hr : Reachable H g) (hi : LedgerIsolated g)
    (hs : LedgerShaped g) : Side g.liveSet := by
  have hw := (reachable_inv hr).1
  have hb := baseKept hr
  refine ⟨uniq_liveSet hw, hb.base, hb.res, hs, hi, fun e he => ?_⟩
  rw [Bool.eq_false_iff]; intro h
  obtain ⟨t, ht, hid, hh⟩ := homedLedger_iff.1 h
  have hty : PS.isType g.liveSet e.type = true := by
    have h1 := hw.2.2.1 e he
    unfold wfEl at h1
    simp only [Bool.and_eq_true] at h1
    obtain ⟨_, -, h3, -⟩ := (layer_check_iff _ _).1 h1.1.1.1.2
    unfold PS.isType
    split at h3 <;> simp [h3]
  have hf := (find_iff (uniq_liveSet hw)).2 ⟨ht, hid⟩
  have h2 : t.type = Chk.Verdict ∨ t.type ∈ verdictLinkTypes := by
    rcases ledgerShape_iff.1 (hs t ht hh) with ⟨-, h⟩ | ⟨_, _, -, h, -⟩
    · exact .inl h
    · exact .inr h
  simp only [PS.isType, PS.isAtomType, PS.isLinkType, PS.typeIs, PS.typeIn, PS.typeOf, hf, Option.map_some,
    Bool.or_eq_true, beq_iff_eq, Option.some.injEq] at hty
  have h3 : ∀ x ∈ Chk.Verdict :: verdictLinkTypes, x ≠ P.Type_ ∧
      ([P.LinkType, P.Role, P.Attribute, P.Parameter] : List Id).contains x = false := by decide
  have := h3 t.type (by simpa using h2)
  rcases hty with hty | hty
  · exact this.1 hty
  · rw [this.2] at hty; cases hty

theorem cascadeF_ledger {L : List Element} (hi : ∀ l ∈ L, l.home ≠ ledger → ∀ x ∈ l.krefs, homedLedger L x = false) :
    ∀ n R, (∀ x ∈ R, homedLedger L x = true) → ∀ x ∈ cascadeF L n R, homedLedger L x = true
  | 0, _, h => h
  | n + 1, R, h => by
    simp only [cascadeF]
    split
    · exact h
    · refine cascadeF_ledger hi n _ fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact h x hx
      · have hx := (mem_dedupIds _ _).1 hx
        unfold cascadeStep at hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
        obtain ⟨hl, hc⟩ := List.mem_filter.1 hl
        refine homedLedger_iff.2 ⟨l, hl, rfl, Classical.byContradiction fun hh => ?_⟩
        have hk := hi l hl hh
        simp only [Bool.and_eq_true] at hc
        cases hlk : l.link with
        | none => rw [hlk] at hc; simp at hc
        | some p =>
          obtain ⟨s, o⟩ := p
          rw [hlk] at hc
          simp only [Bool.or_eq_true] at hc
          rcases hc.2 with hc | hc
          · have := h s (List.contains_iff_mem.1 hc)
            rw [hk s (by cases o <;> simp [Element.krefs, hlk])] at this; cases this
          · cases o with
            | val v => cases hc
            | ref x =>
              simp only [Bool.and_eq_true] at hc
              have := h x (List.contains_iff_mem.1 hc.1)
              rw [hk x (by simp [Element.krefs, hlk])] at this; cases this

/-- A Ledger commit retracts only Elements homed in the Ledger, its cascade included. -/
theorem C_ledger {H : Bytes → Bytes} {g : Graph} {d : Delta} {t : Timestamp} (hi : LedgerIsolated g)
    (hd : LedgerDelta g d) : ∀ x ∈ (mkCand H g d t).C, homedLedger g.liveSet x = true := by
  intro x hx
  have hx : x ∈ cascade g (d.normalize.filterMap fun | .retract i => some i | .assert _ => none) := hx
  unfold cascade at hx
  refine cascadeF_ledger hi _ _ (fun y hy => ?_) x ((CascadeL.mem_sortIds _ _).1 hx)
  have hy := (List.mem_filter.1 ((mem_dedupIds _ _).1 hy)).1
  obtain ⟨op, hop, ho⟩ := List.mem_filterMap.1 hy
  cases op with
  | assert n => cases ho
  | retract i =>
    cases ho
    obtain ⟨e, he, hid, hh⟩ := hd _ hop
    exact homedLedger_iff.2 ⟨e, he, hid, hh⟩

/-- A Ledger commit leaves the live Elements outside the Ledger as they are, in order. -/
theorem sim_of_commit {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult}
    (hr : Reachable H g) (hi : LedgerIsolated g) (hs : LedgerShaped g) (hd : LedgerDelta g d)
    (hc : commit H g d clock = .ok (g', r)) : Sim g.liveSet g'.liveSet := by
  have hw := (reachable_inv hr).1
  refine ⟨side_of hr hi hs, side_of (.step hr hc) (isolated_commit hr hi hc (safe_of_ledgerDelta hd))
    (shaped_ledger_commit hw hs hd hc), ?_⟩
  rcases CommitWf.commit_ok_cases hc with rfl | ⟨hA, rfl⟩
  · rfl
  · have k := commit_K hw hA
    change g.liveSet.filter cl = (mkCand H g d (txTime g clock)).P.filter cl
    rw [CommitWf.P_eq k.shp k.nl, List.filter_append]
    have hN : (mkCand H g d (txTime g clock)).N.filter cl = [] := by
      rw [List.filter_eq_nil_iff]; intro e he
      obtain ⟨n, hn, -, hh⟩ := mkCand_N_src he
      simp [cl, hh, (hd _ hn).1]
    rw [hN, List.append_nil, List.filter_filter]
    refine (List.filter_congr fun e he => ?_).symm
    by_cases hh : e.home = ledger
    · simp [cl, hh]
    · have : e.id ∉ (mkCand H g d (txTime g clock)).C := fun hC => by
        have h1 := C_ledger hi hd _ hC
        rw [(side_of hr hi hs).hl_of he] at h1; exact hh (by simpa using h1)
      simp [cl, hh, this]

/-! ## Rule homes -/

/-- What the codec needs of the Ledger, closed under leaving out Elements by id. -/
structure DS (V V' : List Element) : Prop where
  u : Uniq V
  u' : Uniq V'
  sj : ∀ s ∈ V, s.home = ledger → ∀ e ∈ V, s.subject? = some e.id → e.home = ledger
  sj' : ∀ s ∈ V', s.home = ledger → ∀ e ∈ V', s.subject? = some e.id → e.home = ledger
  eq : V.filter cl = V'.filter cl

theorem DS.symm {V V' : List Element} (h : DS V V') : DS V' V := ⟨h.u', h.u, h.sj', h.sj, h.eq.symm⟩

theorem DS.filter {V V' : List Element} (h : DS V V') (p : Element → Bool) : DS (V.filter p) (V'.filter p) := by
  refine ⟨h.u.filter p, h.u'.filter p,
    fun s hs hh e he => h.sj s (List.mem_filter.1 hs).1 hh e (List.mem_filter.1 he).1,
    fun s hs hh e he => h.sj' s (List.mem_filter.1 hs).1 hh e (List.mem_filter.1 he).1, ?_⟩
  have : ∀ W : List Element, (W.filter p).filter cl = (W.filter cl).filter p := fun W => by
    rw [List.filter_filter, List.filter_filter]; exact List.filter_congr fun e _ => Bool.and_comm _ _
  rw [this, this, h.eq]

theorem DS.mem {V V' : List Element} (h : DS V V') {e : Element} (he : e ∈ V) (hh : e.home ≠ ledger) : e ∈ V' := by
  have : e ∈ V.filter cl := List.mem_filter.2 ⟨he, by simpa [cl] using hh⟩
  rw [h.eq] at this; exact (List.mem_filter.1 this).1

theorem DS.rd {V V' : List Element} (h : DS V V') {m : Id} (hm : m ≠ ledger) : Query.Same.Rd m V V' := by
  have skip : ∀ {W : List Element} {q : Element → Bool}, (∀ e ∈ W, e.home = ledger → q e = false) →
      W.filter q = (W.filter cl).filter q := by
    intro W q hq
    rw [List.filter_filter]
    refine List.filter_congr fun e he => ?_
    by_cases hl : e.home = ledger
    · simp [hq e he hl]
    · simp [cl, hl]
  have fw : ∀ {W W' : List Element}, DS W W' → ∀ x e, Query.findEl W x = some e → e.home = m → Query.findEl W' x = some e := by
    intro W W' h x e hf hh
    obtain ⟨he, hid⟩ := (find_iff h.u).1 (show PS.find W x = some e from hf)
    exact (find_iff h.u').2 ⟨h.mem he (hh ▸ hm), hid⟩
  refine ⟨fw h, fw h.symm, fun q => ?_, fun e he hh q => ?_⟩
  · have no : ∀ W : List Element, ∀ e ∈ W, e.home = ledger → (e.home == m && q e) = false := by
      intro W e _ hl
      have : (e.home == m) = false := by rw [hl]; simpa using hm.symm
      simp [this]
    rw [skip (no V), skip (no V'), h.eq]
  · have no : ∀ {W W' : List Element}, DS W W' → e ∈ W → ∀ s ∈ W, s.home = ledger → (s.subject? == some e.id && q s) = false := by
      intro W W' h he s hs hl
      have : (s.subject? == some e.id) = false := by
        rw [beq_eq_false_iff_ne]; intro hsub
        exact hm (hh ▸ h.sj s hs hl e he hsub)
      simp [this]
    rw [skip (no h he), skip (no h.symm (h.mem he (hh ▸ hm))), h.eq]

theorem Side.subj (A : Side S) : ∀ s ∈ S, s.home = ledger → ∀ e ∈ S, s.subject? = some e.id → e.home = ledger := by
  intro s hs hh e he hsub
  rcases ledgerShape_iff.1 (A.sh s hs hh) with ⟨hl, -⟩ | ⟨x, o, hl, -, hx⟩
  · simp [Element.subject?, hl] at hsub
  · simp only [Element.subject?, hl, Option.map_some, Option.some.injEq] at hsub
    subst hsub
    rw [A.hl_of he] at hx; simpa using hx

theorem Sim.ds (h : Sim S S') : DS S S' := ⟨h.a.u, h.b.u, h.a.subj, h.b.subj, h.eq⟩

open Query.Same (Imp)

theorem Side.typeOf_pred (A : Side S) {p : Id} (hp : Datalog.isRulePred S p = true) :
    ∃ e, PS.find S p = some e ∧ e.home ≠ ledger ∧ homedLedger S p = false := by
  simp only [Datalog.isRulePred, PS.typeOf, beq_iff_eq, Option.map_eq_some_iff] at hp
  obtain ⟨e, hf, ht⟩ := hp
  obtain ⟨he, rfl⟩ := (find_iff A.u).1 hf
  have hh : e.home ≠ ledger := fun hh => A.type_ne he hh (t := Q.Pred) (by decide) (by decide) ht
  exact ⟨e, hf, hh, by rw [A.hl_of he]; simpa using hh⟩

theorem Sim.isRulePred_t (h : Sim S S') {p : Id} (hp : Datalog.isRulePred S p = true) :
    Datalog.isRulePred S' p = true ∧ PS.find S' p = PS.find S p := by
  obtain ⟨e, hf, -, hx⟩ := h.a.typeOf_pred hp
  have hf' := h.find_some hx hf
  refine ⟨?_, by rw [hf, hf']⟩
  unfold Datalog.isRulePred PS.typeOf at hp ⊢
  rw [hf', ← hf]; exact hp

theorem Sim.isRulePred_eq (h : Sim S S') (p : Id) : Datalog.isRulePred S p = Datalog.isRulePred S' p := by
  rw [Bool.eq_iff_iff]; exact ⟨fun hp => (h.isRulePred_t hp).1, fun hp => (h.symm.isRulePred_t hp).1⟩

theorem Sim.predHome_eq (h : Sim S S') (p : Id) : Datalog.predHome S [] p = Datalog.predHome S' [] p := by
  unfold Datalog.predHome
  rw [← h.isRulePred_eq p]
  split
  · rename_i hp; rw [(h.isRulePred_t hp).2]
  · rfl

theorem Side.predHome_ne (A : Side S) {p m : Id} (hp : Datalog.predHome S [] p = some m) : m ≠ ledger := by
  unfold Datalog.predHome at hp
  split at hp
  · rename_i hr
    obtain ⟨e, hf, hh, -⟩ := A.typeOf_pred hr
    rw [hf] at hp; simp only [Option.map_some, Option.some.injEq] at hp
    exact hp ▸ hh
  · simp at hp

theorem Sim.clausesOfPred_imp (h : Sim S S') {m : Id} (hm : m ≠ ledger) (p : Id) :
    Imp (Datalog.clausesOfPred S m p) (Datalog.clausesOfPred S' m p) := by
  unfold Datalog.clausesOfPred
  rw [Query.Same.clauseHeads_eq (h.ds.rd hm) (h.symm.ds.rd hm)]
  exact Query.Same.clausesOf_imp ((h.ds.filter _).rd hm) p

theorem imp_foldlM {ε α β : Type} {f g : β → α → Except ε β} (h : ∀ b a, Imp (f b a) (g b a)) :
    ∀ (l : List α) (b : β), Imp (l.foldlM f b) (l.foldlM g b)
  | [], _ => Imp.refl _
  | a :: l, b => by simp only [List.foldlM_cons]; exact Imp.bind (h b a) fun b' => imp_foldlM h l b'

theorem Sim.collectRound_imp (h : Sim S S') (todo : List Id) :
    Imp (Datalog.collectRound S [] todo) (Datalog.collectRound S' [] todo) := by
  unfold Datalog.collectRound
  refine imp_foldlM (fun acc p => ?_) todo []
  rw [← h.predHome_eq p, ← h.isRulePred_eq p]
  cases hp : Datalog.predHome S [] p with
  | none => exact Imp.refl _
  | some m =>
    dsimp only
    split
    · exact Imp.bind (h.clausesOfPred_imp (h.a.predHome_ne hp) p) fun _ => Imp.refl _
    · exact Imp.refl _

theorem Sim.collect_imp (h : Sim S S') : ∀ n todo done acc,
    Imp (Datalog.collect S [] n todo done acc) (Datalog.collect S' [] n todo done acc)
  | 0, _, _, _ => Imp.refl _
  | n + 1, todo, done, acc => by
    simp only [Datalog.collect]
    have : ∀ p, Datalog.isRulePredWith S [] p = Datalog.isRulePredWith S' [] p := fun p => by
      unfold Datalog.isRulePredWith; rw [h.isRulePred_eq p]
    simp only [this]
    split
    · exact Imp.refl _
    · exact Imp.bind (h.collectRound_imp _) fun _ => h.collect_imp n _ _ _

/-- The homes of the collected clauses. -/
def clauseHomesOf (S : List Element) (q : Query.Clause) : List Id :=
  match Datalog.collect S [] ((S.filter fun e => e.type == Q.Pred).length + 0 + 1) (Datalog.clauseCalls q) [] [] with
  | .ok r => r.1.map (·.home)
  | .error _ => []

theorem ruleBaseV_homes (S : List Element) (q : Query.Clause) :
    (match Datalog.ruleBaseV S q with | .ok rb => rb.clauses.map (·.home) | .error _ => []) = clauseHomesOf S q := by
  unfold Datalog.ruleBaseV Datalog.ruleBaseVWith clauseHomesOf
  simp only [List.length_nil]
  cases Datalog.collect S [] ((S.filter fun e => e.type == Q.Pred).length + 0 + 1) (Datalog.clauseCalls q) [] [] <;> rfl

theorem Sim.clauseHomesOf_eq (h : Sim S S') (q : Query.Clause) : clauseHomesOf S q = clauseHomesOf S' q := by
  have hlen : ∀ {W : List Element}, Side W → (W.filter fun e => e.type == Q.Pred) = (W.filter cl).filter fun e => e.type == Q.Pred := by
    intro W A
    rw [List.filter_filter]
    refine List.filter_congr fun e he => ?_
    by_cases hl : e.home = ledger
    · simp [A.type_ne he hl (t := Q.Pred) (by decide) (by decide)]
    · simp [cl, hl]
  unfold clauseHomesOf
  rw [hlen h.a, hlen h.b, h.eq]
  have h1 := h.collect_imp (((S'.filter cl).filter fun e => e.type == Q.Pred).length + 0 + 1) (Datalog.clauseCalls q) [] []
  have h2 := h.symm.collect_imp (((S'.filter cl).filter fun e => e.type == Q.Pred).length + 0 + 1) (Datalog.clauseCalls q) [] []
  generalize Datalog.collect S [] _ _ _ _ = a at h1 h2
  generalize Datalog.collect S' [] _ _ _ _ = b at h1 h2
  cases a with
  | ok v => rw [h1 v rfl]
  | error e =>
    cases b with
    | ok v => cases h2 v rfl
    | error e' => rfl

theorem Side.clauseHomesOf_ne (A : Side S) (q : Query.Clause) : ledger ∉ clauseHomesOf S q := by
  unfold clauseHomesOf
  split
  · rename_i r hr
    intro hm
    obtain ⟨c, hc, hh⟩ := List.mem_map.1 hm
    exact Datalog.collect_good S (fun c => c.home ≠ ledger)
      (fun p m cs c0 hp _ _ _ => A.predHome_ne hp) _ _ _ _ r.1 r.2 (by simp) hr c hc hh
  · simp

theorem ruleHomes_def (g : Graph) (p : Id) : ruleHomes g p =
    (((PS.find g.liveSet p).map (·.home)).toList ++ clauseHomesOf g.liveSet (.mk Datalog.supplied [] [.call p []])).eraseDups := by
  rw [← ruleBaseV_homes]; rfl

theorem ruleHomes_same {g g' : Graph} (h : Sim g.liveSet g'.liveSet) {p : Id}
    (hp : homedLedger g.liveSet p = false) (hp' : homedLedger g'.liveSet p = false) :
    ruleHomes g' p = ruleHomes g p ∧ ledger ∉ ruleHomes g p := by
  rw [ruleHomes_def, ruleHomes_def, h.find_eq hp hp', h.clauseHomesOf_eq]
  refine ⟨rfl, fun hm => ?_⟩
  rw [List.mem_eraseDups, List.mem_append] at hm
  rcases hm with hm | hm
  · cases hf : PS.find g'.liveSet p with
    | none => rw [hf] at hm; simp at hm
    | some e =>
      rw [hf] at hm; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hm
      obtain ⟨he, hid⟩ := (find_iff h.b.u).1 hf
      rw [homedLedger_iff.2 ⟨e, he, hid, hm.symm⟩] at hp'; cases hp'
  · exact h.b.clauseHomesOf_ne _ hm

/-- A live id outside the Ledger stays outside it. -/
theorem Sim.homed_keep (h : Sim S S') {x : Id} (hl : PS.has S x = true) (hx : homedLedger S x = false) :
    homedLedger S' x = false := by
  obtain ⟨e, he, rfl⟩ := has_iff.1 hl
  rw [h.a.hl_of he] at hx
  have := h.mem he (by simpa using hx)
  rw [h.b.hl_of this]; exact hx

end LF

-- @tg: verifies:: [[openspec:certified-checking#Ledger commits keep Verdicts current]] {level: proof}
/-- A Ledger commit leaves the Frame of an obligation unchanged, when its Context and its predicate
are live and outside the Ledger, as those of a stored obligation are. Without that the statement is
false: an id that this commit gives to a new Verdict has no Frame before it and one after it. That no
rule home is the Ledger is part of the proof (`LF.ruleHomes_same`). -/
theorem ledger_commit_keeps_frames {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (hr : Reachable H g) (hi : LedgerIsolated g) (hs : LedgerShaped g)
    (hd : LedgerDelta g d) (hc : commit H g d clock = .ok (g', r)) (o : Typing.Obligation) (hctx : o.ctx ≠ ledger)
    (hcl : PS.has g.liveSet o.ctx = true) (hch : homedLedger g.liveSet o.ctx = false)
    (hpl : PS.has g.liveSet o.pred = true) (hph : homedLedger g.liveSet o.pred = false) :
    frame g' o = frame g o := by
  have h := LF.sim_of_commit hr hi hs hd hc
  obtain ⟨h1, h2⟩ := LF.ruleHomes_same h hph (h.homed_keep hpl hph)
  exact LF.frame_eq_of_homes h hctx hch (h.homed_keep hcl hch) h1 h2

end Check
end Metastrudel
