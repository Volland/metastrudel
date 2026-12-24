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

-- @tg: verifies:: [[openspec:certified-checking#Ledger commits keep Verdicts current]] {level: proof}
/-- A Ledger commit leaves the Frame of every obligation unchanged, for an obligation whose Context
and rule-base homes are not the Ledger. Tracked open proof (task 3.2): the proof needs that
Ledger-homed Elements are Data-layer, Members only of `chk:Ledger`, and not Links on a Context;
that a Ledger retract cascades only within the Ledger (by `LedgerIsolated`); and that a Ledger
commit does not add a predicate or clause homed in the Ledger to a rule base. -/
theorem ledger_commit_keeps_frames {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (hr : Reachable H g) (hi : LedgerIsolated g) (hd : LedgerDelta g d)
    (hc : commit H g d clock = .ok (g', r)) (o : Obligation) (hctx : o.ctx ≠ ledger)
    (hrh : ledger ∉ ruleHomes g o.pred) : frame g' o = frame g o := by
  sorry

end Check
end Metastrudel
