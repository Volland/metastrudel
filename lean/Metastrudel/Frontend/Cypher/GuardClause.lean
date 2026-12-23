import Metastrudel.Frontend.Cypher.GuardPath

/-!
# Cypher clauses are guarded

`add-query-frontends-proofs` 2.1. What the checker's test for well-designed queries says about the
environment of the translation: a variable that may be unbound occurs in no later pattern and in no
path predicate. The keys of anonymous elements are positions, so no two clauses share one
(`AnonApart`).
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Slot Clause)

variable {env : Sparql.Env}

/-! ## Well-designed patterns without a union -/

/-- The patterns of Cypher clauses. -/
def Plain : Pat → Prop
  | .triple .. | .empty => True
  | .join a b | .opt a b _ => Plain a ∧ Plain b
  | .filter p _ => Plain p
  | .exists p _ _ => Plain p
  | _ => False

/-- A variable that also occurs outside a well-designed pattern is certain in it. -/
theorem WD.certain : ∀ {p : Pat} {o : List (Var × Span)}, WD o p → Plain p → ∀ x ∈ Frontend.names p.occ, x ∈ Frontend.names o → x ∈ p.certain
  | .triple vs sp, o, _, _, x, hx, _ => by simpa [Frontend.names, Pat.occ, Pat.certain, Function.comp_def] using hx
  | .empty, _, _, _, x, hx, _ => by simp [Frontend.names, Pat.occ] at hx
  | .join a b, o, h, hp, x, hx, ho => by
    simp only [Frontend.names, Pat.occ, List.map_append, List.mem_append, Pat.certain] at hx ho ⊢
    refine hx.imp (fun hx => WD.certain h.1 hp.1 x hx ?_) fun hx => WD.certain h.2 hp.2 x hx ?_ <;>
      simp only [Frontend.names, List.map_append, List.mem_append] <;> exact Or.inl ho
  | .opt a b sp, o, h, hp, x, hx, ho => by
    simp only [Pat.certain]
    have ha : x ∈ Frontend.names a.occ := by
      simp only [Frontend.names, Pat.occ, List.map_append, List.mem_append, List.map_map] at hx
      rcases hx with hx | hx
      · exact hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h.1 y hy ho
    refine WD.certain h.2.1 hp.1 x ha ?_
    simp only [Frontend.names, List.map_append, List.mem_append]; exact Or.inl ho
  | .filter p _, o, h, hp, x, hx, ho => WD.certain (p := p) h hp x hx ho
  | .exists p q _, o, h, hp, x, hx, ho => WD.certain (p := p) h.1 hp x hx ho

/-- Fewer occurrences outside ask for less. -/
theorem WD.anti : ∀ {p : Pat} {o o' : List (Var × Span)}, (∀ x ∈ Frontend.names o, x ∈ Frontend.names o') → WD o' p → WD o p
  | .triple .., _, _, _, _ => trivial
  | .empty, _, _, _, _ => trivial
  | .join a b, o, o', s, h => ⟨WD.anti (app s) h.1, WD.anti (app s) h.2⟩
  | .opt a b sp, o, o', s, h => ⟨fun x hx hn => h.1 x hx (s _ hn), WD.anti (app s) h.2.1, WD.anti (app s) h.2.2⟩
  | .union a b, _, _, s, h => ⟨WD.anti s h.1, WD.anti s h.2⟩
  | .graph g sp p, _, _, s, h => WD.anti (p := p) (app s) h
  | .minus a b _, _, _, s, h => ⟨WD.anti s h.1, WD.anti (app s) h.2⟩
  | .filter p _, _, _, s, h => WD.anti (p := p) s h
  | .exists p q _, _, _, s, h => ⟨WD.anti s h.1, WD.anti (app s) h.2⟩
where
  app {o o' : List (Var × Span)} (s : ∀ x ∈ Frontend.names o, x ∈ Frontend.names o') {c : List (Var × Span)} :
      ∀ x ∈ Frontend.names (o ++ c), x ∈ Frontend.names (o' ++ c) := fun x hx => by
    simp only [Frontend.names, List.map_append, List.mem_append] at hx s ⊢
    exact hx.imp (s x) id

/-! ## The pattern of a clause -/

def PV (ps : List PathPat) : List Var := ps.flatMap fun p => names (pathVars p)

theorem foldl_paths : ∀ (ps : List PathPat) (a : Pat), Plain a →
    let r := ps.foldl (fun acc p => Pat.join acc (.triple (names (pathVars p)) p.head.span)) a
    Frontend.names r.occ = Frontend.names a.occ ++ PV ps ∧ r.certain = a.certain ++ PV ps ∧ Plain r
  | [], a, h => by simp [PV, h]
  | p :: ps, a, h => by
    obtain ⟨h1, h2, h3⟩ := foldl_paths ps (.join a (.triple (names (pathVars p)) p.head.span)) ⟨h, trivial⟩
    refine ⟨?_, ?_, h3⟩
    · rw [List.foldl_cons, h1]; simp [PV, Frontend.names, Pat.occ, Function.comp_def]
    · rw [List.foldl_cons, h2]; simp [PV, Pat.certain]

theorem patOfPaths_facts (ps : List PathPat) :
    Frontend.names (patOfPaths ps).occ = PV ps ∧ (patOfPaths ps).certain = PV ps ∧ Plain (patOfPaths ps) := by
  have := foldl_paths ps .empty trivial
  simp only [Pat.occ, Pat.certain, List.nil_append] at this
  exact this

theorem foldl_exists : ∀ (qs : List PathPat) (a : Pat),
    let r := qs.foldl (fun acc q => Pat.exists acc (.triple (names (pathVars q)) q.head.span) q.head.span) a
    r.occ = a.occ ∧ r.certain = a.certain ∧ (Plain a → Plain r) ∧ (∀ o, WD o r → WD o a) ∧
      ∀ mu, AbsOk mu r → AbsOk mu a ∧ ∀ q ∈ qs, ∀ v ∈ names (pathVars q), v ∉ maybeAfter mu a
  | [], a => by simp
  | q :: qs, a => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := foldl_exists qs (.exists a (.triple (names (pathVars q)) q.head.span) q.head.span)
    refine ⟨h1, h2, h3, fun o h => (h4 o h).1, fun mu h => ?_⟩
    obtain ⟨k1, k2⟩ := h5 mu h
    refine ⟨k1.1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact k1.2.1
    · exact k2 p hp

/-- The path predicates of a clause. -/
def preds (m : MatchClause) : List PathPat := (m.cond.map exprPaths).getD []

/-- What the checker's tests give for one more clause `m` after the pattern `P`. -/
structure CH (P : Pat) (m : MatchClause) : Prop where
  pat : ∀ u ∈ PV m.pats, u ∈ Frontend.names P.occ → u ∈ P.certain
  abs : ∀ q ∈ preds m, ∀ u ∈ names (pathVars q), u ∈ Frontend.names P.occ → u ∈ P.certain ∨ u ∈ PV m.pats

theorem mem_maybe {mu : List Var} {p : Pat} {v : Var} : v ∈ maybeAfter mu p ↔ (v ∈ mu ∨ v ∈ Frontend.names p.occ) ∧ v ∉ p.certain := by
  simp [maybeAfter, or_and_right]

theorem clause_facts (P : Pat) (m : MatchClause) (hP : Plain P) :
    let r := patOfClause P m
    (∀ u, u ∈ Frontend.names r.occ ↔ u ∈ Frontend.names P.occ ∨ u ∈ PV m.pats) ∧
    (∀ u, u ∈ r.certain ↔ u ∈ P.certain ∨ (m.optional = false ∧ u ∈ PV m.pats)) ∧ Plain r ∧
    (WD [] r → WD [] P ∧ ∀ u ∈ PV m.pats, u ∈ Frontend.names P.occ → u ∈ P.certain) ∧
    (AbsOk [] r → AbsOk [] P ∧ ∀ q ∈ preds m, ∀ u ∈ names (pathVars q), u ∈ Frontend.names P.occ → u ∈ P.certain ∨ u ∈ PV m.pats) := by
  obtain ⟨o1, c1, p1⟩ := patOfPaths_facts m.pats
  -- the pattern of a filter on `a`
  have filt : ∀ (a : Pat) (e : Expr), (patFilter a e).occ = a.occ ∧ (patFilter a e).certain = a.certain ∧ (Plain a → Plain (patFilter a e)) ∧
      (∀ o, WD o (patFilter a e) → WD o a) ∧
      ∀ mu, AbsOk mu (patFilter a e) → AbsOk mu a ∧ ∀ q ∈ exprPaths e, ∀ v ∈ names (pathVars q), v ∉ maybeAfter mu a := fun a e =>
    foldl_exists (exprPaths e) a
  -- with or without a filter
  have cond : ∀ a : Pat, ∃ b : Pat, (match m.cond with | some e => patFilter a e | none => a) = b ∧ b.occ = a.occ ∧ b.certain = a.certain ∧
      (Plain a → Plain b) ∧ (∀ o, WD o b → WD o a) ∧
      ∀ mu, AbsOk mu b → AbsOk mu a ∧ ∀ q ∈ preds m, ∀ v ∈ names (pathVars q), v ∉ maybeAfter mu a := fun a => by
    unfold preds
    cases m.cond with
    | none => exact ⟨a, rfl, rfl, rfl, id, fun _ => id, fun _ h => ⟨h, by simp⟩⟩
    | some e => exact ⟨_, rfl, filt a e⟩
  cases ho : m.optional with
  | true =>
    obtain ⟨b, eb, b1, b2, b3, b4, b5⟩ := cond (patOfPaths m.pats)
    have er : patOfClause P m = .opt P b m.span := by unfold patOfClause; rw [ho, ← eb]; cases m.cond <;> rfl
    dsimp only
    rw [er]
    refine ⟨fun u => ?_, fun u => by simp [Pat.certain], ⟨hP, b3 p1⟩, fun h => ⟨WD.anti (by simp [Frontend.names]) h.2.1, fun u hu hn => ?_⟩, fun h => ⟨h.1, fun q hq u hu hn => ?_⟩⟩
    · rw [← o1, ← b1]; simp [Frontend.names, Pat.occ, Function.comp_def]
    · refine WD.certain h.2.1 hP u hn ?_
      rw [← o1, ← b1] at hu
      simpa [Frontend.names, Function.comp_def] using hu
    · have := (b5 _ h.2).2 q hq u hu
      rw [mem_maybe, mem_maybe, c1] at this
      by_cases k : u ∈ P.certain
      · exact Or.inl k
      · by_cases k' : u ∈ PV m.pats
        · exact Or.inr k'
        · exact absurd ⟨Or.inl ⟨Or.inr hn, k⟩, k'⟩ this
  | false =>
    obtain ⟨b, eb, b1, b2, b3, b4, b5⟩ := cond (.join P (patOfPaths m.pats))
    have er : patOfClause P m = b := by unfold patOfClause; rw [ho, ← eb]; cases m.cond <;> rfl
    dsimp only
    rw [er]
    refine ⟨fun u => ?_, fun u => by rw [b2]; simp [Pat.certain, c1], b3 ⟨hP, p1⟩, fun h => ?_, fun h => ⟨(b5 _ h).1.1, fun q hq u hu hn => ?_⟩⟩
    · rw [b1, ← o1]; simp [Frontend.names, Pat.occ]
    · have h := (b4 _ h).1
      refine ⟨WD.anti (by simp [Frontend.names]) h, fun u hu hn => WD.certain h hP u hn ?_⟩
      rw [← o1] at hu; simpa [Frontend.names] using hu
    · have := (b5 _ h).2 q hq u hu
      rw [mem_maybe] at this
      simp only [Pat.certain, c1, List.mem_append, not_and, Classical.not_not, List.not_mem_nil, false_or] at this
      refine this ?_
      simp only [Frontend.names, Pat.occ, List.map_append, List.mem_append]; exact Or.inl hn

theorem foldl_wd : ∀ (ms : List MatchClause) (P : Pat), Plain P → WD [] (ms.foldl patOfClause P) → WD [] P
  | [], _, _, h => h
  | m :: ms, P, hP, h => by
    obtain ⟨_, _, p, w, _⟩ := clause_facts P m hP
    exact (w (foldl_wd ms _ p h)).1

theorem foldl_abs : ∀ (ms : List MatchClause) (P : Pat), Plain P → AbsOk [] (ms.foldl patOfClause P) → AbsOk [] P
  | [], _, _, h => h
  | m :: ms, P, hP, h => by
    obtain ⟨_, _, p, _, a⟩ := clause_facts P m hP
    exact (a (foldl_abs ms _ p h)).1

/-! ## Keys -/

/-- The variables, anonymous elements and path predicates of two clauses share no anonymous key. -/
def AnonApart (s : Single) : Prop :=
  s.clauses.Pairwise fun a b => ∀ v ∈ a.pats.flatMap pathNames', isBlank v = true → v ∉ clauseVars b

instance (s : Single) : Decidable (AnonApart s) := by unfold AnonApart; infer_instance

theorem key_cases (p : PathPat) : ∀ v ∈ pathNames' p, (∃ u ∈ names (pathVars p), v = varKey u) ∨ isBlank v = true := by
  intro v hv
  unfold pathNames' at hv
  have nn : ∀ n : NodePat, (∃ i, n.var = some i ∧ nodeName n = varKey i.name) ∨ isBlank (nodeName n) = true := fun n => by
    unfold nodeName; cases n.var with
    | none => exact Or.inr (anonName_blank _)
    | some i => exact Or.inl ⟨i, rfl, rfl⟩
  have rn : ∀ n : RelPat, (∃ i, n.var = some i ∧ relName n = varKey i.name) ∨ isBlank (relName n) = true := fun n => by
    unfold relName; cases n.var with
    | none => exact Or.inr (anonName_blank _)
    | some i => exact Or.inl ⟨i, rfl, rfl⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · exact (nn p.head).imp (fun ⟨i, h, e⟩ => ⟨i.name, by simp [names, pathVars, h], e⟩) id
  · obtain ⟨q, hq, hv⟩ := List.mem_flatMap.mp hv
    have sub : ∀ i, q.1.var = some i ∨ q.2.var = some i → i.name ∈ names (pathVars p) := fun i h => by
      unfold names pathVars
      refine List.mem_map.mpr ⟨i, List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, ?_⟩), rfl⟩
      rcases h with h | h <;> simp [h]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (rn q.1).imp (fun ⟨i, h, e⟩ => ⟨i.name, sub i (Or.inl h), e⟩) id
    · exact (nn q.2).imp (fun ⟨i, h, e⟩ => ⟨i.name, sub i (Or.inr h), e⟩) id

theorem key_of_var (p : PathPat) : ∀ u ∈ names (pathVars p), varKey u ∈ pathNames' p := by
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
  unfold pathVars at hi
  unfold pathNames'
  rcases List.mem_append.mp hi with hi | hi
  · have : p.head.var = some i := by simpa using hi
    refine List.mem_cons.mpr (Or.inl ?_); unfold nodeName; rw [this]
  · obtain ⟨q, hq, hi⟩ := List.mem_flatMap.mp hi
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, hq, ?_⟩)
    rcases List.mem_append.mp hi with hi | hi
    · have : q.1.var = some i := by simpa using hi
      have e : relName q.1 = varKey i.name := by unfold relName; rw [this]
      simp [e]
    · have : q.2.var = some i := by simpa using hi
      have e : nodeName q.2 = varKey i.name := by unfold nodeName; rw [this]
      simp [e]

/-- What the environment `fe` after the clauses with pattern `P` says about its keys; `seen` are the
keys of their patterns. -/
structure Env' (P : Pat) (seen : List String) (fe : FEnv) : Prop where
  sure : ∀ u ∈ P.certain, List.lookup (varKey u) fe = some tt
  flag : ∀ v b, List.lookup v fe = some (.var b) → isPropKey v = true ∨ (isBlank v = true ∧ v ∈ seen) ∨
    ∃ u, v = varKey u ∧ u ∈ Frontend.names P.occ

theorem pats_keys {ps : List PathPat} {v : String} (h : v ∈ ps.flatMap pathNames') : (∃ u ∈ PV ps, v = varKey u) ∨ isBlank v = true := by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
  exact (key_cases p v h).imp (fun ⟨u, hu, e⟩ => ⟨u, List.mem_flatMap.mpr ⟨p, hp, hu⟩, e⟩) id

theorem pats_not_prop {ps : List PathPat} {v : String} (h : v ∈ ps.flatMap pathNames') : isPropKey v = false := by
  obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h; exact pathNames_not_prop p v h

theorem flag_or {w : W} {fe : FEnv} (hf : FeOk w fe) {v : String} {f : QTerm} (l : List.lookup v fe = some f) : f = tt ∨ ∃ b, f = .var b :=
  hf.flag l

/-- No variable of the clause's patterns is maybe-unbound before it. -/
theorem Env'.clear {P : Pat} {seen : List String} {fe : FEnv} {m : MatchClause} {w : W} (hf : FeOk w fe) (h : Env' P seen fe) (c : CH P m)
    (ha : ∀ v ∈ seen, isBlank v = true → v ∉ clauseVars m) : Clear fe (m.pats.flatMap pathNames') := fun v hv f l => by
  rcases hf.flag l with rfl | ⟨b, rfl⟩
  · rfl
  · rcases h.flag v b l with hp | ⟨hb, hs⟩ | ⟨u, rfl, hu⟩
    · rw [pats_not_prop hv] at hp; cases hp
    · exact absurd (List.mem_append_left _ hv) (ha v hs hb)
    · rcases pats_keys hv with ⟨u', hu', e⟩ | hb
      · cases varKey_inj e
        rw [h.sure u (c.pat u hu' hu)] at l; exact Option.some.inj l |>.symm
      · rw [varKey_blank] at hb; cases hb

theorem preds_vars {m : MatchClause} {q : PathPat} (hq : q ∈ preds m) {v : String} (hv : v ∈ pathNames' q) : v ∈ clauseVars m := by
  unfold preds at hq; unfold clauseVars
  cases hc : m.cond with
  | none => rw [hc] at hq; simp at hq
  | some e =>
    rw [hc] at hq
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, hv⟩))

/-- What a path predicate of the clause shares with a part `fe0` of the environment is bound for
certain once the clause's patterns are. -/
theorem Env'.pred {P : Pat} {seen : List String} {fe fe0 : FEnv} {m : MatchClause} {w : W} (hf : FeOk w fe) (h : Env' P seen fe) (c : CH P m)
    (ha : ∀ v ∈ seen, isBlank v = true → v ∉ clauseVars m) (h0 : ∀ v f, List.lookup v fe0 = some f → List.lookup v fe = some f) :
    ∀ q ∈ preds m, PredOk (addCertain fe0 (m.pats.flatMap pathNames')) q := fun q hq v hv f l => by
  have cl := h.clear hf c ha
  rw [lookup_addCertain] at l
  cases e : List.lookup v fe0 with
  | none => rw [e] at l; split at l <;> simp at l; exact l.symm
  | some f' =>
    rw [e] at l; simp at l; subst l
    have l := h0 v _ e
    rcases hf.flag l with rfl | ⟨b, rfl⟩
    · rfl
    · rcases h.flag v b l with hp | ⟨hb, hs⟩ | ⟨u, rfl, hu⟩
      · rw [pathNames_not_prop q v hv] at hp; cases hp
      · exact absurd (preds_vars hq hv) (ha v hs hb)
      · rcases key_cases q _ hv with ⟨u', hu', e'⟩ | hb
        · cases varKey_inj e'
          rcases c.abs q hq u hu' hu with k | k
          · rw [h.sure u k] at l; exact (Option.some.inj l).symm
          · obtain ⟨p, hp, k⟩ := List.mem_flatMap.mp k
            exact cl _ (List.mem_flatMap.mpr ⟨p, hp, key_of_var p u k⟩) _ l
        · rw [varKey_blank] at hb; cases hb

/-! ## Clauses -/

theorem look_certain {fe : FEnv} {vs : List String} (h : Clear fe vs) : ∀ v ∈ vs, List.lookup v (addCertain fe vs) = some tt := fun v hv => by
  rw [lookup_addCertain, if_pos hv]
  cases e : List.lookup v fe with
  | none => rfl
  | some f => rw [h v hv f e]; rfl

theorem matchPlain_guard {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) (m : MatchClause)
    (hc : Clear fe (m.pats.flatMap pathNames')) (hq : ∀ q ∈ preds m, PredOk (addCertain fe (m.pats.flatMap pathNames')) q) :
    Run env w (trMatchPlain fe pre acc m) fun w1 q => CP w1 pre (addCertain fe (m.pats.flatMap pathNames')) q := by
  unfold trMatchPlain
  dsimp only
  rw [guards_nil hc]
  have look := look_certain hc
  generalize hfe : addCertain fe (m.pats.flatMap pathNames') = fe' at look hq
  refine Run.bind (Run.forIn _ (fun d w1 (st : List Goal × List Nat) => RG w1 fe' st.1 ∧ (∀ x ∈ st.2, RT w1 fe' (.var x)) ∧
    ∀ v ∈ d.flatMap pathNames', ∃ x, Named w1 v x) m.pats [] w ([], []) hw ⟨RG.nil, by simp, by simp⟩ ?_) fun w1 st h1 le1 q => ?_
  · rintro w1 d p ⟨gs, rs⟩ h1 _ ⟨r, hr⟩ ⟨i1, i2, i3⟩
    refine Run.bind (path_guard fe' p h1 fun v hv => look v (List.mem_flatMap.mpr ⟨p, by rw [show m.pats = d ++ p :: r by simpa using hr]; simp, hv⟩))
      fun w2 a h2 le2 q2 => Run.pure h2 _ ⟨_, rfl, (i1.le h1 h2 le2).append q2.1, fun x hx => ?_, fun v hv => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact (i2 x hx).le h1 h2 le2
      · exact q2.2.1 x hx
    · rw [List.flatMap_append] at hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨x, n⟩ := i3 v hv; exact ⟨x, n.le le2⟩
      · exact q2.2.2 v (by simpa using hv)
  · obtain ⟨gs, rs⟩ := st
    obtain ⟨q1, q2, q3⟩ := q
    dsimp only at q1 q2 q3 ⊢
    have g1 := g.le hw h1 le1
    have back : ∀ v b, List.lookup v fe' = some (.var b) → List.lookup v fe = some (.var b) := fun v b h => by
      rw [← hfe, lookup_addCertain] at h
      cases e : List.lookup v fe with
      | some f => rw [e] at h; exact h
      | none => rw [e] at h; split at h <;> simp [tt] at h
    have gi : GI w1 pre (acc ++ [] ++ gs ++ uniqueness rs) fe' := by
      rw [List.append_nil, List.append_assoc]
      exact g1.add h1 (hfe ▸ Ext.addCertain fe _) (hfe ▸ g1.eo.addCertain _ (by simpa using q3)) back (q1.append (uniqueness_guard _ q2))
    unfold preds at hq
    cases hcond : m.cond with
    | none => exact Run.pure h1 _ ⟨gi.done.finish (Or.inl rfl), Ext.refl _, fun _ h => Or.inl h⟩
    | some e => rw [hcond] at hq; exact applyCond_guard h1 gi e hq

theorem GR.toGI {w : W} {acc : List Goal} {fe : FEnv} (r : GR w [] acc fe) : GI w [] acc fe where
  eo := r.eo
  on := r.on
  onp := On.nil
  vs := r.vs
  vsp := Vs.nil
  cov := fun v b x l n => ⟨fun _ => r.cov v b x l n, Or.inl (r.cov v b x l n)⟩

/-- One clause keeps the goals guarded, and the environment in step with the checker's pattern. -/
theorem clause_guard {w : W} (hw : w.Ok) {acc : List Goal} {fe : FEnv} (g : GI w [] acc fe) {P : Pat} (hP : Plain P) {seen : List String}
    (h : Env' P seen fe) (m : MatchClause) (c : CH P m) (ha : ∀ v ∈ seen, isBlank v = true → v ∉ clauseVars m) :
    Run env w (trClause fe acc m) fun w1 q => GI w1 [] q.1 q.2 ∧ Env' (patOfClause P m) (seen ++ m.pats.flatMap pathNames') q.2 := by
  obtain ⟨f1, f2, _⟩ := clause_facts P m hP
  have hf := g.eo
  have cl := h.clear hf c ha
  unfold trClause
  cases ho : m.optional with
  | false =>
    simp only [Bool.not_false, if_true]
    refine (matchPlain_guard hw g m cl (h.pred hf c ha fun _ _ h => h)).post fun w1 q h1 _ r => ⟨GR.toGI r.gr, ⟨fun u hu => ?_, fun v b l => ?_⟩⟩
    · rcases (f2 u).mp hu with hu | ⟨_, hu⟩
      · exact r.ext _ _ (Ext.addCertain fe _ _ _ (h.sure u hu))
      · obtain ⟨p, hp, hu⟩ := List.mem_flatMap.mp hu
        exact r.ext _ _ (look_certain cl _ (List.mem_flatMap.mpr ⟨p, hp, key_of_var p u hu⟩))
    · rcases r.new v (has_iff.mpr ⟨_, l⟩) with hn | hn
      · obtain ⟨f, l'⟩ := has_iff.mp hn
        have e := r.ext _ _ l'
        rw [l] at e; cases e
        rw [lookup_addCertain] at l'
        cases e : List.lookup v fe with
        | none => rw [e] at l'; split at l' <;> simp [tt] at l'
        | some f =>
          rw [e] at l'; simp at l'; subst l'
          exact (h.flag v b e).imp id (Or.imp (fun k => ⟨k.1, List.mem_append_left _ k.2⟩) fun ⟨u, e, k⟩ => ⟨u, e, (f1 u).mpr (Or.inl k)⟩)
      · exact Or.inl hn
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    have nd : ((fe.map (·.1)).filter (clauseVars m).contains).Nodup := hf.nd.filter _
    have sF : ∀ v ∈ (fe.map (·.1)).filter (clauseVars m).contains, fe.has v = true := fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
      exact has_iff.mpr ⟨_, hf.self p hp⟩
    generalize (fe.map (·.1)).filter (clauseVars m).contains = s at *
    have hPk := hf.pick sF nd
    have hPe : ∀ v f, List.lookup v (fe.pick s) = some f → List.lookup v fe = some f := fun v f l => by
      rw [lookup_pick] at l; split at l
      · exact l
      · cases l
    show Run env w (do let sArgs ← envArgsOf fe s
                       let left ← newDef [(sArgs, orderGoals acc)] sArgs.length
                       let q ← trMatchPlain (fe.pick s) [callDef left sArgs] [] m
                       optionalCore fe acc sArgs left ((m.pats.flatMap pathNames').eraseDups.filter fun v => !fe.has v) (callDef left sArgs :: q.1) q.2) _
    refine Run.bind (Run.envArgsOf hw hf s sF) fun w1 sArgs h1 le1 e1 => ?_
    subst e1
    have hP1 := hPk.le hw h1 le1
    have g1 := g.le hw h1 le1
    rw [← pairs_le le1 hPk]
    have fit : Fits w1 fe (pairs w1.s (fe.pick s)) := pairs_fits hP1 fun p hp => hPe _ _ (hP1.self p hp)
    refine Run.bind (Run.newDef h1 _ fit.wf _ _ fun k hk => ?_) fun w2 left h2 le2 dl => ?_
    · rw [List.mem_singleton] at hk; subst hk
      have := g1.close h1 fit
      unfold closeWith at this
      simpa using this
    have hP2 := hP1.le h1 h2 le2
    rw [← pairs_le le2 hP1] at dl ⊢
    have le12 := le1.trans le2
    have fit2 : Fits w2 (fe.pick s) (pairs w2.s (fe.pick s)) := pairs_fits hP2 hP2.self
    have g0 : GI w2 [callDef left ((pairs w2.s (fe.pick s)).map (·.2))] [] (fe.pick s) :=
      ⟨hP2, On.nil, fit2.on h2 dl _, Vs.nil, fun x hx => fit2.vars h2 x (by rwa [gvars_callDef] at hx), fun v b x l n =>
        ⟨fun hx => by simp [gvars, flatPos] at hx, Or.inr (cov_pairs dl (by rw [flatPos_callDef]; simp) v b x l n)⟩⟩
    have clP : Clear (fe.pick s) (m.pats.flatMap pathNames') := fun v hv f l => cl v hv f (hPe v f l)
    refine Run.bind (matchPlain_guard h2 g0 m clP (h.pred hf c ha hPe)) fun w3 q h3 le3 r => ?_
    obtain ⟨qg, feQ⟩ := q
    dsimp only at r ⊢
    have hP3 := hP2.le h2 h3 le3
    have gr := r.gr
    have d3 := dl.le le3
    rw [← pairs_le le3 hP2] at gr d3 ⊢
    have g3 := g.le hw h3 (le12.trans le3)
    have xQ : Ext (fe.pick s) feQ := (Ext.addCertain (fe.pick s) _).trans r.ext
    have body : GR w3 [] (callDef left ((pairs w3.s (fe.pick s)).map (·.2)) :: qg) feQ :=
      GR.withLeft h3 hP3 xQ.keep (fun _ h => xQ.has h) d3 gr
    refine (optionalCore_guard (N := w3.s.next) (w0 := w3) (scope := m.pats.flatMap pathNames') h3 g3 hP3 hPe d3 body
      List.mem_cons_self xQ.keep ((eraseDups_nodup _ _ (Nat.le_refl _)).filter _)
      (fun v hv => by simpa using (List.mem_filter.mp hv).2) (fun v hv => List.mem_eraseDups.mp (List.mem_filter.mp hv).1) (fun v b l => ?_)
      (fun v hv b l => ?_) (Nat.le_refl _) (Nat.le_refl _)).post fun w4 q h4 _ e => ⟨e.gi, ⟨fun u hu => ?_, fun v b l => ?_⟩⟩
    · obtain ⟨_, _, e | ⟨b', e, kb⟩⟩ := g3.eo.look l
      · simp [tt] at e
      · cases e; exact kb.lt
    · have := r.ext _ _ (look_certain clP v (List.mem_eraseDups.mp (List.mem_filter.mp hv).1))
      dsimp only at this; rw [l] at this; simp [tt] at this
    · rcases (f2 u).mp hu with hu | ⟨hu, _⟩
      · exact e.ext _ _ (h.sure u hu)
      · rw [ho] at hu; cases hu
    · rcases e.new v (has_iff.mpr ⟨_, l⟩) with hn | hn
      · obtain ⟨f, l'⟩ := has_iff.mp hn
        have e := e.ext _ _ l'
        rw [l] at e; cases e
        exact (h.flag v b l').imp id (Or.imp (fun k => ⟨k.1, List.mem_append_left _ k.2⟩) fun ⟨u, e, k⟩ => ⟨u, e, (f1 u).mpr (Or.inl k)⟩)
      · refine Or.inr ?_
        rcases pats_keys hn with ⟨u, hu, e⟩ | hb
        · exact Or.inr ⟨u, e, (f1 u).mpr (Or.inr hu)⟩
        · exact Or.inl ⟨hb, List.mem_append_right _ hn⟩

/-- The clauses of a part. -/
theorem clauses_guard : ∀ (ms : List MatchClause) {w : W} {acc : List Goal} {fe : FEnv} {P : Pat} {seen : List String}, w.Ok →
    GI w [] acc fe → Plain P → Env' P seen fe → WD [] (ms.foldl patOfClause P) → AbsOk [] (ms.foldl patOfClause P) →
    (∀ v ∈ seen, isBlank v = true → ∀ m ∈ ms, v ∉ clauseVars m) →
    (ms.Pairwise fun a b => ∀ v ∈ a.pats.flatMap pathNames', isBlank v = true → v ∉ clauseVars b) →
    Run env w (forIn ms (acc, fe) fun m (r : List Goal × FEnv) => do let q ← trClause r.2 r.1 m; pure (ForInStep.yield (q.1, q.2)))
      fun w1 q => GI w1 [] q.1 q.2
  | [], w, acc, fe, P, seen, hw, g, _, _, _, _, _, _ => by rw [List.forIn_nil]; exact Run.pure hw _ g
  | m :: ms, w, acc, fe, P, seen, hw, g, hP, h, hwd, hab, hs, hpw => by
    obtain ⟨_, _, pl, wd, ab⟩ := clause_facts P m hP
    have c : CH P m := ⟨(wd (foldl_wd ms _ pl hwd)).2, (ab (foldl_abs ms _ pl hab)).2⟩
    obtain ⟨hpw1, hpw2⟩ := List.pairwise_cons.mp hpw
    rw [List.forIn_cons]
    refine Run.bind (Q := fun w1 r => ∃ q : List Goal × FEnv, r = .yield q ∧ GI w1 [] q.1 q.2 ∧ Env' (patOfClause P m) (seen ++ m.pats.flatMap pathNames') q.2)
      (Run.bind (clause_guard hw g hP h m c fun v hv hb => hs v hv hb m (by simp)) fun w1 q h1 _ r => Run.pure h1 _ ⟨_, rfl, r⟩) fun w1 r h1 _ hr => ?_
    obtain ⟨⟨a, f⟩, rfl, r1, r2⟩ := hr
    refine clauses_guard ms h1 r1 pl r2 hwd hab (fun v hv hb m' hm => ?_) hpw2
    rcases List.mem_append.mp hv with hv | hv
    · exact hs v hv hb m' (List.mem_cons_of_mem _ hm)
    · exact hpw1 m' hm v hv hb

theorem body_guard {w : W} (hw : w.Ok) (s : Single) (hd : WellDesigned (patOfSingle s)) (ha : AnonApart s) :
    Run env w (trBody s) fun w1 q => GR w1 [] q.1 q.2 := by
  unfold trBody
  have g0 : GI w [] [] [] := ⟨FeOk.nil w, On.nil, On.nil, Vs.nil, Vs.nil, fun v b x l _ => by simp at l⟩
  refine Run.bind (clauses_guard s.clauses (P := .empty) (seen := []) hw g0 trivial ⟨by simp [Pat.certain], fun v b l => by simp at l⟩ hd.1 hd.2 (by simp) ha)
    fun w1 q h1 _ g1 => (accessAll_guard h1 g1 _).post fun w2 r _ _ a => a.gi.done

end Metastrudel.Frontend.Cypher
