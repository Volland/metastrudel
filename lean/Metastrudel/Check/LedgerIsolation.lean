import Metastrudel.Check.Ledger
import Metastrudel.Cascade

/-!
# The Ledger is isolated

Design D6 of `add-certified-checking` (task 3.2). `ledgerWrite` is the tx guard's client rule
(CC-04); `LedgerIsolated` says no live Link outside `chk:Ledger` names a Ledger-homed Element;
`LedgerDelta` is a Ledger commit. `ledger_isolated` is proved for the graphs reached by commits
whose Checker passes `ledgerWrite` (client) or whose delta is a `LedgerDelta` (Ledger): the
composed `txCheck` of task 1.3 instantiates the client hypothesis.
-/
namespace Metastrudel
namespace Check

open Typing

/-- Some live Element of `S` with id `x` is homed in `chk:Ledger`. -/
def homedLedger (S : List Element) (x : Id) : Bool := S.any fun e => e.id == x && e.home == ledger

def txSource : Source := .checker "tx"

def ledgerViolation (id : Id) : Violation := ⟨txSource, .tx .ledgerWrite, [id], none⟩

/-- A client commit asserts nothing homed in the Ledger and no Link with a Ledger-homed subject or
object, retracts no Ledger-homed Atom, and retracts a Ledger-homed Link only with its subject
and object (CC-04). A cascade (`c.C`) is not an explicit retract, so it is allowed. -/
def ledgerWrite (c : Cand) : List Violation :=
  (c.N.filter fun e => e.home == ledger || e.krefs.any (homedLedger c.P)).map (ledgerViolation ·.id) ++
  (c.R.filter fun r => c.G.any fun e => e.id == r && e.home == ledger &&
      (e.isAtom || !(e.krefs.all fun x => c.R.contains x))).map ledgerViolation

/-- No live Link outside `chk:Ledger` names a Ledger-homed Element. -/
def LedgerIsolated (g : Graph) : Prop :=
  ∀ l ∈ g.liveSet, l.home ≠ ledger → ∀ x ∈ l.krefs, homedLedger g.liveSet x = false

/-- The link types of a Verdict's own Links: the `chk:` link types without `chk:mode` and
`chk:lfSource`, whose subjects are not Verdicts. -/
def verdictLinkTypes : List Id :=
  [Chk.carrier, Chk.subject, Chk.context, Chk.refined, Chk.predicate, Chk.judgedAt, Chk.outcome,
   Chk.steps, Chk.stepLimit, Chk.engine, Chk.certificate, Chk.note, Chk.frameDigest]

/-- What a Ledger commit may assert, by type: an Atom of type `chk:Verdict`, or a Verdict's own
Link on a subject for which `onLedger` holds. Any other Element homed in the Ledger could change a
judging view: a Type is in the Schema Layer, and a Link can be a Membership in, or a Link on, a
client Context. -/
def ledgerShape (onLedger : Id → Bool) (type : Id) (link : Option (Id × Term)) : Bool :=
  match link with
  | none => type == Chk.Verdict
  | some (s, _) => verdictLinkTypes.contains type && onLedger s

/-- A Ledger commit: every assert is homed in `chk:Ledger` with an id no version of `g` has, and is
a Verdict Atom or a Verdict's own Link whose subject is homed there (live in `g`, or asserted by
the same delta); every retract is of a live Element homed there. -/
def LedgerDelta (g : Graph) (d : Delta) : Prop :=
  ∀ op ∈ d.normalize, match op with
    | .assert n => n.home = ledger ∧ (∀ v ∈ g, v.id ≠ n.id) ∧
        ledgerShape (fun s => homedLedger g.liveSet s || d.normalize.any fun
          | .assert m => m.id == s && m.home == ledger
          | .retract _ => false) n.type n.link = true
    | .retract r => ∃ e ∈ g.liveSet, e.id = r ∧ e.home = ledger

theorem homedLedger_false {S : List Element} (h : ∀ e ∈ S, e.home ≠ ledger) (x : Id) :
    homedLedger S x = false := by
  simp only [homedLedger, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
  intro e he _ hh; exact h e he (by simpa using hh)

theorem base_isolated : LedgerIsolated base := by
  intro l hl hlh x hx
  have h : ∀ e ∈ base, e.home ≠ ledger := by decide +kernel
  exact homedLedger_false (fun e he => h e (List.mem_filter.1 he).1) x

/-- What one commit needs for isolation, about its asserts: all client-safe, or all Ledger-homed
with fresh ids. -/
def SafeAsserts (c : Cand) : Prop :=
  (∀ e ∈ c.N, e.home ≠ ledger ∧ ∀ x ∈ e.krefs, homedLedger c.P x = false) ∨
  (∀ e ∈ c.N, e.home = ledger ∧ ∀ v ∈ c.g, v.id ≠ e.id)

/-- One kernel-clean commit keeps the Ledger isolated. -/
theorem iso_post {c : Cand} (k : CommitWf.K c) (hri : CI.RI c.g) (hi : LedgerIsolated c.g)
    (hs : SafeAsserts c) : LedgerIsolated c.post := by
  intro l hl hlh x hx
  have hl' : l ∈ c.P := hl
  by_cases hne : homedLedger c.P x = false
  · exact hne
  exfalso
  have hany : homedLedger c.P x = true := by simpa using hne
  obtain ⟨e, he, hex⟩ := List.any_eq_true.1 hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hex
  obtain ⟨hex1, hex2⟩ := hex
  rcases (CI.mem_P' k).1 hl' with ⟨hlG, _⟩ | ⟨hlN, _⟩
  · rcases (CI.mem_P' k).1 he with ⟨heG, _⟩ | ⟨heN, _⟩
    · have := hi l hlG hlh x hx
      simp only [homedLedger, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and] at this
      exact this e heG hex1 (by simpa using hex2)
    · rcases hs with hs | hs
      · exact (hs e heN).1 hex2
      · have hlg : l ∈ c.g := (List.mem_filter.1 hlG).1
        obtain ⟨e', he', hid, -⟩ := hri.refs l hlg x hx
        exact (hs e heN).2 e' he' (by rw [hid, hex1])
  · rcases hs with hs | hs
    · have := (hs l hlN).2 x hx
      rw [this] at hany; cases hany
    · exact hlh (hs l hlN).1

/-- One successful commit whose asserts are safe keeps the Ledger isolated. -/
theorem isolated_commit {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (hr : Reachable H g) (hi : LedgerIsolated g)
    (hc : commit H g d clock = .ok (g', r))
    (hs : SafeAsserts (mkCand H g d (txTime g clock))) : LedgerIsolated g' := by
  rcases CommitWf.commit_ok_cases hc with rfl | ⟨hA, rfl⟩
  · exact hi
  · obtain ⟨hw, hI⟩ := reachable_inv hr
    exact iso_post (commit_K hw hA) hI.ri hi hs

theorem mkCand_N_src {H : Bytes → Bytes} {g : Graph} {d : Delta} {t : Timestamp} {e : Element}
    (h : e ∈ (mkCand H g d t).N) :
    ∃ n, Op.assert n ∈ d.normalize ∧ e.id = n.id ∧ e.home = n.home := by
  simp only [mkCand, List.mem_eraseDups, List.mem_filter, List.mem_map, List.mem_filterMap] at h
  obtain ⟨⟨n0, ⟨op, hop, hn⟩, rfl⟩, -⟩ := h
  cases op with
  | assert n' =>
    simp only [Option.some.injEq] at hn; cases hn
    exact ⟨_, hop, rfl, rfl⟩
  | retract _ => simp at hn

theorem safe_of_ledgerWrite {c : Cand} (h : ledgerWrite c = []) :
    ∀ e ∈ c.N, e.home ≠ ledger ∧ ∀ x ∈ e.krefs, homedLedger c.P x = false := by
  intro e he
  have h1 : ((c.N.filter fun e => e.home == ledger || e.krefs.any (homedLedger c.P)).map
      (ledgerViolation ·.id)) = [] := (List.append_eq_nil_iff.1 h).1
  have h2 := List.map_eq_nil_iff.1 h1
  have h3 := List.filter_eq_nil_iff.1 h2 e he
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, not_or, not_exists, not_and] at h3
  refine ⟨h3.1, fun x hx => ?_⟩
  have := h3.2 x hx
  simpa using this

theorem safe_of_ledgerDelta {H : Bytes → Bytes} {g : Graph} {d : Delta} {t : Timestamp}
    (h : LedgerDelta g d) : SafeAsserts (mkCand H g d t) := by
  refine .inr fun e he => ?_
  obtain ⟨n, hn, hid, hh⟩ := mkCand_N_src he
  have := h _ hn
  simp only at this
  exact ⟨hh.trans this.1, fun v hv => hid ▸ this.2.1 v hv⟩

/-- The graphs a store reaches with a Checker that rejects what `ledgerWrite` rejects for client
commits, and Ledger commits for the offline checker. -/
inductive ReachableTx (H : Bytes → Bytes) : Graph → Prop
  | init : ReachableTx H base
  | client {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult}
      (chk : Cand → List Violation) :
      ReachableTx H g → (∀ c, chk c = [] → ledgerWrite c = []) →
      commitChecked chk H g d clock = .ok (g', r) → ReachableTx H g'
  | ledger {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult} :
      ReachableTx H g → LedgerDelta g d → commit H g d clock = .ok (g', r) → ReachableTx H g'

theorem ReachableTx.reachable {H : Bytes → Bytes} {g : Graph} (h : ReachableTx H g) : Reachable H g := by
  induction h with
  | init => exact .base
  | client chk _ _ hc ih => exact .step ih (commitChecked_ok hc).2.2.1
  | ledger _ _ hc ih => exact .step ih hc

-- @tg: verifies:: [[openspec:certified-checking#The Ledger is written only by the offline checker]] {level: proof}
/-- Graphs reached by client commits that `ledgerWrite` clears and by Ledger commits keep the
Ledger isolated. -/
theorem ledger_isolated {H : Bytes → Bytes} {g : Graph} (h : ReachableTx H g) : LedgerIsolated g := by
  induction h with
  | init => exact base_isolated
  | client chk hg hchk hc ih =>
    obtain ⟨-, hz, hcm, -⟩ := commitChecked_ok hc
    exact isolated_commit hg.reachable ih hcm (.inl (safe_of_ledgerWrite (hchk _ hz)))
  | ledger hg hd hc ih => exact isolated_commit hg.reachable ih hc (safe_of_ledgerDelta hd)

/-! ## The Ledger holds only Verdicts -/

/-- Every live Element homed in the Ledger is a Verdict Atom or a Verdict's own Link on a subject
homed there. `Reachable` alone does not give this (a client Checker could be anything), and
without it a Ledger commit could retract, say, a Type homed in the Ledger, which changes the
Schema Layer of every judging view (`LedgerCommitTests`). -/
def LedgerShaped (g : Graph) : Prop :=
  ∀ e ∈ g.liveSet, e.home = ledger → ledgerShape (homedLedger g.liveSet) e.type e.link = true

theorem base_shaped : LedgerShaped base := by
  have h : ∀ e ∈ base, e.home ≠ ledger := by decide +kernel
  exact fun e he hh => absurd hh (h e (List.mem_filter.1 he).1)

theorem homedLedger_iff {S : List Element} {x : Id} :
    homedLedger S x = true ↔ ∃ e ∈ S, e.id = x ∧ e.home = ledger := by
  simp [homedLedger, List.any_eq_true]

theorem ledgerShape_iff {f : Id → Bool} {ty : Id} {lk : Option (Id × Term)} :
    ledgerShape f ty lk = true ↔
      (lk = none ∧ ty = Chk.Verdict) ∨ ∃ s o, lk = some (s, o) ∧ ty ∈ verdictLinkTypes ∧ f s = true := by
  unfold ledgerShape
  rcases lk with _ | ⟨s, o⟩ <;> simp

/-- One kernel-clean commit keeps the shape when its Ledger-homed asserts have it. -/
theorem shaped_post {c : Cand} (k : CommitWf.K c) (hs : LedgerShaped c.g)
    (hN : ∀ e ∈ c.N, e.home = ledger → ledgerShape (homedLedger c.P) e.type e.link = true) :
    LedgerShaped c.post := by
  intro e he hh
  have he' : e ∈ c.P := he
  change ledgerShape (homedLedger c.P) e.type e.link = true
  rcases (CI.mem_P' k).1 he' with ⟨heG, hC⟩ | ⟨heN, -⟩
  · rcases ledgerShape_iff.1 (hs e heG hh) with h | ⟨s, o, hl, ht, hf⟩
    · exact ledgerShape_iff.2 (.inl h)
    · obtain ⟨e', he'G, hid, hh'⟩ := homedLedger_iff.1 hf
      have hsC := (k.cas e heG hC s o hl).1
      exact ledgerShape_iff.2 (.inr ⟨s, o, hl, ht,
        homedLedger_iff.2 ⟨e', (CI.mem_P' k).2 (.inl ⟨he'G, hid ▸ hsC⟩), hid, hh'⟩⟩)
  · exact hN e heN hh

/-- The subject of an asserted Link is live after the commit. -/
theorem N_subject {c : Cand} (k : CommitWf.K c) {e : Element} (he : e ∈ c.N) {s : Id} {o : Term}
    (hl : e.link = some (s, o)) : ∃ e' ∈ c.P, e'.id = s := by
  have h := (List.mem_filter.1 (k.nN e he)).2
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  have hG := h.2
  unfold Rules.danglingOf at hG
  rw [hl] at hG
  have hh : PS.has c.P s = true := by
    cases o <;> simp only [List.append_eq_nil_iff, List.filter_eq_nil_iff] at hG <;>
      simpa using hG.1 s (by simp)
  simpa [PS.has, List.any_eq_true] using hh

theorem mkCand_N_full {H : Bytes → Bytes} {g : Graph} {d : Delta} {t : Timestamp} {e : Element}
    (h : e ∈ (mkCand H g d t).N) :
    ∃ n, Op.assert n ∈ d.normalize ∧ e.id = n.id ∧ e.home = n.home ∧ e.type = n.type ∧ e.link = n.link := by
  simp only [mkCand, List.mem_eraseDups, List.mem_filter, List.mem_map, List.mem_filterMap] at h
  obtain ⟨⟨n0, ⟨op, hop, hn⟩, rfl⟩, -⟩ := h
  cases op with
  | assert n' =>
    simp only [Option.some.injEq] at hn; cases hn
    exact ⟨_, hop, rfl, rfl, rfl, rfl⟩
  | retract _ => simp at hn

/-- The asserts of a Ledger commit have the shape in the graph after it. -/
theorem N_shape_of_ledgerDelta {H : Bytes → Bytes} {g : Graph} {d : Delta} {t : Timestamp}
    (h : LedgerDelta g d) (k : CommitWf.K (mkCand H g d t)) :
    ∀ e ∈ (mkCand H g d t).N,
      ledgerShape (homedLedger (mkCand H g d t).P) e.type e.link = true := by
  intro e he
  obtain ⟨n, hn, -, -, hty, hlk⟩ := mkCand_N_full he
  have hs := (h _ hn).2.2
  rw [← hty, ← hlk] at hs
  rcases ledgerShape_iff.1 hs with hs | ⟨s, o, hl, ht, hf⟩
  · exact ledgerShape_iff.2 (.inl hs)
  refine ledgerShape_iff.2 (.inr ⟨s, o, hl, ht, homedLedger_iff.2 ?_⟩)
  obtain ⟨e', he', hid⟩ := N_subject k he hl
  refine ⟨e', he', hid, ?_⟩
  rcases (CI.mem_P' k).1 he' with ⟨heG, -⟩ | ⟨heN, -⟩
  · simp only [Bool.or_eq_true, List.any_eq_true] at hf
    rcases hf with hf | ⟨op, hop, hm⟩
    · obtain ⟨e2, he2, hid2, hh2⟩ := homedLedger_iff.1 hf
      have : e' = e2 := k.uniq heG he2 (hid.trans hid2.symm)
      exact this ▸ hh2
    · cases op with
      | retract _ => simp at hm
      | assert m =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact absurd (hid.trans hm.1.symm) ((h _ hop).2.1 e' (List.mem_filter.1 heG).1)
  · obtain ⟨n', hn', -, hh', -⟩ := mkCand_N_full heN
    exact hh'.trans (h _ hn').1

/-- A Ledger commit keeps the shape. -/
theorem shaped_ledger_commit {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (hw : WF H g) (hs : LedgerShaped g) (hd : LedgerDelta g d)
    (hc : commit H g d clock = .ok (g', r)) : LedgerShaped g' := by
  rcases CommitWf.commit_ok_cases hc with rfl | ⟨hA, rfl⟩
  · exact hs
  · have k := commit_K hw hA
    exact shaped_post k hs fun e he _ => N_shape_of_ledgerDelta hd k e he

-- @tg: verifies:: [[openspec:certified-checking#The Ledger is written only by the offline checker]] {level: proof}
/-- In every graph reached by client commits that `ledgerWrite` clears and by Ledger commits, the
Ledger holds only Verdicts and their own Links. -/
theorem ledger_shaped {H : Bytes → Bytes} {g : Graph} (h : ReachableTx H g) : LedgerShaped g := by
  induction h with
  | init => exact base_shaped
  | client chk hg hchk hc ih =>
    obtain ⟨-, hz, hcm, -⟩ := commitChecked_ok hc
    rcases CommitWf.commit_ok_cases hcm with rfl | ⟨hA, rfl⟩
    · exact ih
    · exact shaped_post (commit_K (reachable_inv hg.reachable).1 hA) ih fun e he hh =>
        absurd hh (safe_of_ledgerWrite (hchk _ hz) e he).1
  | ledger hg hd hc ih => exact shaped_ledger_commit (reachable_inv hg.reachable).1 ih hd hc

end Check
end Metastrudel
