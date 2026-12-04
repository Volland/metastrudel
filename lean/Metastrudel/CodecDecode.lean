import Metastrudel.Codec

/-!
# Decode inverts encode

Completeness of the decoders on encoded programs (task 3.3): `decode_encode`,
`decodeLocals_encode` and `decodeClause_encode`. The walk reads back every node
of an encoding (`readNode_enc`, `decGoal_enc`, `decClauseNode_enc`), within the
fuel `g.length + 1` (`clause_ht_le`, by counting the distinct ids of a clause's
nodes), and the whole-program checks accept the result (`checkDecoded_enc`).
-/

namespace Metastrudel.Query

theorem firstById_loop (seen : List Id) :
    ∀ (l acc : List Element), (∀ e ∈ l, e.id ∉ seen) → (l.map (·.id)).Nodup →
      (l.foldl (fun (seen, acc) e => if seen.contains e.id then (seen, acc) else (e.id :: seen, e :: acc))
        (seen, acc)).2 = l.reverse ++ acc
  | [], acc, _, _ => by simp
  | e :: l, acc, hs, hn => by
    simp only [List.foldl_cons]
    have he : seen.contains e.id = false := by simpa using hs e (List.mem_cons_self ..)
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rw [firstById_loop (e.id :: seen) l (e :: acc) (fun x hx hx' => ?_) hn.2]
    · simp
    · rcases List.mem_cons.1 hx' with h1 | h1
      · exact hn.1 ⟨x, hx, h1⟩
      · exact hs x (List.mem_cons_of_mem _ hx) h1

theorem firstById_eq {l : List Element} (hn : (l.map (·.id)).Nodup) : firstById l = l := by
  unfold firstById
  rw [firstById_loop [] l [] (by simp) hn]
  simp

theorem mapM_ok_map {ε α β} {F : α → Except ε β} {φ : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, F a = .ok (φ a)) → l.mapM F = .ok (l.map φ)
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, h a (List.mem_cons_self ..), mapM_ok_map (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- `mapM` over a permutation of `es.map G`, where `F` inverts `G` on `es`. -/
theorem mapM_perm {ε α β} [Inhabited β] {F : α → Except ε β} {G : β → α} {ks : List α} {es : List β}
    (hp : ks.Perm (es.map G)) (hF : ∀ k ∈ es, F (G k) = .ok k) :
    ∃ es', ks.mapM F = .ok es' ∧ es'.Perm es := by
  let ψ : α → β := fun a => match F a with | .ok b => b | .error _ => default
  have h1 : ∀ a ∈ ks, F a = .ok (ψ a) := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (hp.subset ha)
    simp only [ψ, hF k hk]
  refine ⟨ks.map ψ, mapM_ok_map h1, ?_⟩
  refine (hp.map ψ).trans ?_
  rw [List.map_map]
  conv => rhs; rw [← List.map_id es]
  exact .of_eq (List.map_congr_left fun k hk => by simp only [Function.comp, ψ, hF k hk, id])

theorem mapM_perm' {ε α β} [Inhabited β] {F : α → Except ε β} {G : β → α} {ks : List α} {es : List β}
    (hp : ks.Perm (es.map G)) (hF : ∀ k ∈ es, F (G k) = .ok k) (hu : ∀ es', es'.Perm es → es' = es) :
    ks.mapM F = .ok es := by
  obtain ⟨es', hm, hpe⟩ := mapM_perm hp hF
  rw [hm, hu es' hpe]

theorem perm_le1 {α} {l : List α} (hl : l.length ≤ 1) : ∀ l', l'.Perm l → l' = l := by
  intro l' hp
  match l, hl with
  | [], _ => exact List.Perm.nil_eq hp.symm |>.symm
  | [a], _ => exact List.perm_singleton.1 hp

theorem bind_mapM_perm {ε α β γ} [Inhabited β] {F : α → Except ε β} {G : β → α} {K : List β → Except ε γ}
    {r : List β → γ} {ks : List α} {es : List β}
    (hp : ks.Perm (es.map G)) (hF : ∀ k ∈ es, F (G k) = .ok k) (hK : ∀ es', es'.Perm es → K es' = .ok (r es')) :
    ∃ es', (ks.mapM F >>= K) = .ok (r es') ∧ es'.Perm es := by
  obtain ⟨es', hm, hpe⟩ := mapM_perm hp hF
  exact ⟨es', by rw [hm]; exact hK es' hpe, hpe⟩

section Dec
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

theorem g_ids_nodup (hcf : CollisionFree H h q ls) {l : List Element}
    (hl : l.Sublist ((encode H h q ls).map toElement)) : (l.map (·.id)).Nodup := by
  have hn := (nodup_g hcf).sublist hl
  refine nodup_map_on (fun a ha b hb he => ?_) hn
  obtain ⟨x, hx, rfl⟩ := mem_g (hl.subset ha)
  obtain ⟨y, hy, rfl⟩ := mem_g (hl.subset hb)
  rw [(cf_eq hcf hx hy he).1]

theorem findEl_g (hcf : CollisionFree H h q ls) {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) :
    findEl ((encode H h q ls).map toElement) a.1.id = some (toElement a.1) := by
  unfold findEl
  cases hf : ((encode H h q ls).map toElement).find? (·.id == a.1.id) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [toElement]) (hf (toElement a.1) (List.mem_map.2 ⟨a.1, mem_encode.2 ⟨a, ha, rfl⟩, rfl⟩))
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    have hid : y.id = a.1.id := by simpa using List.find?_some hf
    obtain ⟨b, hb, rfl⟩ := mem_g hy
    rw [(cf_eq hcf hb ha hid).1]

theorem qMarks_KOk {k : KeyEntry} (hk : KOk k) : qMarks k.type = PS.marks base k.type := by
  obtain ⟨-, -, ⟨-, h1, h2⟩ | ⟨-, -, h1, h2, -⟩⟩ := hk <;> rw [h1, h2]

/-- The marked links on an item, as `readNode` and `readSubs` list them. -/
theorem firstById_links (hcf : CollisionFree H h q ls) {p : NewElement × List KeyEntry}
    (hp : p ∈ encodeItems H h q ls) (hq : qMarks p.1.type = PS.marks base p.1.type) :
    (firstById (((encode H h q ls).map toElement).filter fun l =>
        l.subject? == some p.1.id && (qMarks p.1.type).contains l.type)).Perm
      (p.2.map fun k => toElement (linkOf H h p.1.id k)) := by
  rw [hq, firstById_eq (g_ids_nodup hcf List.filter_sublist)]
  exact filter_links hcf hp

theorem readSubs_enc (hcf : CollisionFree H h q ls) {p : NewElement × List KeyEntry}
    (hp : p ∈ encodeItems H h q ls) {k : KeyEntry} (hk : k ∈ p.2) (x : Id) :
    readSubs H h x ((encode H h q ls).map toElement) (toElement (linkOf H h p.1.id k)) = .ok k.subs := by
  have hkok : KOk k := ((items_ok p hp).2.2.2.2.1 k hk).2
  have hc := items_kids p hp k hk
  have hl := firstById_links hcf hc (qMarks_KOk hkok)
  unfold readSubs
  have e1 : (toElement (linkOf H h p.1.id k)).id = (linkOf H h p.1.id k, k.subs).1.id := rfl
  have e2 : (toElement (linkOf H h p.1.id k)).type = (linkOf H h p.1.id k, k.subs).1.type := rfl
  rw [e1, e2]
  have hsub : ∀ j ∈ k.subs, j.subs = [] := by
    intro j hj; obtain ⟨-, -, ⟨h1, -⟩ | ⟨m, h1, -⟩⟩ := hkok <;> rw [h1] at hj <;> simp at hj; subst hj; rfl
  have hlen : k.subs.length ≤ 1 := by
    obtain ⟨-, -, ⟨h1, -⟩ | ⟨m, h1, -⟩⟩ := hkok <;> simp [h1]
  apply mapM_perm' hl _ (perm_le1 hlen)
  intro j hj
  obtain ⟨jt, jo, js⟩ := j
  have : js = [] := hsub _ hj
  subst this
  simp [toElement, linkOf]
  rfl

theorem readNode_enc (hcf : CollisionFree H h q ls) {n : Node} (hn : n ∈ encodeNodes H h q ls)
    {p : Id} {ts : List Id} (ht : n.1 ∈ ts) :
    ∃ es', readNode H h ((encode H h q ls).map toElement) p (contentId H h n.1 n.2) ts = .ok (n.1, es') ∧
      es'.Perm n.2 := by
  have ha : (atomOf H h n, n.2) ∈ encodeItems H h q ls :=
    List.mem_flatMap.2 ⟨n, hn, by simp [nodeKs, atomOf]⟩
  have hq : qMarks n.1 = PS.marks base n.1 := (NodeForm.props (nf_encode H h q ls n hn)).2.2.2.1
  have hl := firstById_links hcf ha hq
  have hf := findEl_g hcf ha
  simp only [atomOf] at hl hf
  unfold readNode
  rw [hf]
  simp only [toElement, List.contains_iff_mem, ht, beq_self_eq_true, Option.isNone_none, Bool.and_self,
    not_true_eq_false, decide_true, ↓reduceIte]
  refine bind_mapM_perm (r := fun es' => (n.1, es')) hl ?_ ?_
  · intro k hk
    rw [show (n.1, n.2).1 = n.1 from rfl] at *
    have := readSubs_enc hcf ha hk (contentId H h n.1 n.2)
    simp only [atomOf] at this
    simp only [toElement, linkOf] at this ⊢
    rw [this]
    obtain ⟨kt, ko, ks⟩ := k
    show (Except.ok ks >>= _) = _
    simp only [bind, Except.bind, beq_self_eq_true, Bool.true_and, ↓reduceIte]
    rfl
  · intro es' hpe
    rw [← contentId_perm_any H h n.1 hpe]
    simp; rfl

end Dec

/-! Reading entries back -/

theorem one_enc {x T : Id} {es es' : List KeyEntry} {o : Metastrudel.Term} (hp : es'.Perm es)
    (h1 : ofType T es = [⟨T, o, []⟩]) : one x T es' = .ok o := by
  have : ofType T es' = [⟨T, o, []⟩] := List.perm_singleton.1 (h1 ▸ hp.filter _)
  simp [one, this]; rfl

theorem opt_enc {x T : Id} {es es' : List KeyEntry} {r : Option Metastrudel.Term} (hp : es'.Perm es)
    (h1 : ofType T es = (r.map fun o => (⟨T, o, []⟩ : KeyEntry)).toList) : opt x T es' = .ok r := by
  have hp' : (ofType T es').Perm ((r.map fun o => (⟨T, o, []⟩ : KeyEntry)).toList) := h1 ▸ hp.filter _
  cases r with
  | none =>
    have : ofType T es' = [] := List.Perm.nil_eq hp'.symm |>.symm
    simp [opt, this]; rfl
  | some o =>
    have : ofType T es' = [⟨T, o, []⟩] := List.perm_singleton.1 hp'
    simp [opt, this]; rfl

def pairsFrom : Nat → List Metastrudel.Term → List (Nat × Metastrudel.Term)
  | _, [] => []
  | n, o :: os => (n, o) :: pairsFrom (n + 1) os

theorem pairsFrom_fst : ∀ (n : Nat) (os : List Metastrudel.Term), (pairsFrom n os).map (·.1) = List.range' n os.length
  | _, [] => rfl
  | n, o :: os => by simp [pairsFrom, pairsFrom_fst (n + 1) os, List.range'_succ]

theorem pairsFrom_snd : ∀ (n : Nat) (os : List Metastrudel.Term), (pairsFrom n os).map (·.2) = os
  | _, [] => rfl
  | n, o :: os => by simp [pairsFrom, pairsFrom_snd (n + 1) os]

theorem pairsFrom_ge : ∀ {n : Nat} {os : List Metastrudel.Term} {a}, a ∈ pairsFrom n os → n ≤ a.1
  | _, [], _, ha => by simp [pairsFrom] at ha
  | n, o :: os, a, ha => by
    simp only [pairsFrom, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Nat.le_refl _
    · have := pairsFrom_ge ha; omega

theorem pairsFrom_sorted : ∀ (n : Nat) (os : List Metastrudel.Term), (pairsFrom n os).Pairwise (fun a b => a.1 < b.1)
  | _, [] => by simp [pairsFrom]
  | n, o :: os => by
    simp only [pairsFrom, List.pairwise_cons]
    exact ⟨fun a ha => by have := pairsFrom_ge ha; omega, pairsFrom_sorted (n + 1) os⟩

theorem pairsFrom_key : ∀ {n : Nat} {os : List Metastrudel.Term} {a b : Nat × Metastrudel.Term},
    a ∈ pairsFrom n os → b ∈ pairsFrom n os → a.1 = b.1 → a = b
  | _, [], _, _, ha, _, _ => by simp [pairsFrom] at ha
  | n, o :: os, a, b, ha, hb, he => by
    simp only [pairsFrom, List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · have := pairsFrom_ge hb; simp only at he; omega
    · have := pairsFrom_ge ha; simp only at he; omega
    · exact pairsFrom_key ha hb he

theorem mapM_bind_eq {ε α β γ} {F : α → Except ε β} {K : List β → Except ε γ} {φ : α → β} {l : List α} {r : Except ε γ}
    (hF : ∀ a ∈ l, F a = .ok (φ a)) (hK : K (l.map φ) = r) : (l.mapM F >>= K) = r := by
  rw [mapM_ok_map hF]; exact hK

def posPair (e : KeyEntry) : Nat × Metastrudel.Term := ((posOf e).getD 0, e.object)

theorem posEnts_pairs (T : Id) : ∀ (n : Nat) (os : List Metastrudel.Term), 1 ≤ n →
    (posEnts T n os).map posPair = pairsFrom n os ∧ ∀ e ∈ posEnts T n os, posOf e = some (posPair e).1
  | _, [], _ => by simp [posEnts, pairsFrom]
  | n, o :: os, hn => by
    obtain ⟨ih1, ih2⟩ := posEnts_pairs T (n + 1) os (by omega)
    have hp : posOf ⟨T, o, [posE n]⟩ = some n := by
      simp [posOf, posE]; omega
    refine ⟨?_, ?_⟩
    · simp only [posEnts, List.map_cons, ih1, pairsFrom, posPair, hp, Option.getD_some]
    · intro e he
      simp only [posEnts, List.mem_cons] at he
      rcases he with rfl | he
      · simp [posPair, hp]
      · exact ih2 e he

theorem seq_enc {x T : Id} {es es' : List KeyEntry} {os : List Metastrudel.Term} (hp : es'.Perm es)
    (h1 : ofType T es = posEnts T 1 os) : seq x T es' = .ok os := by
  have hp' : (ofType T es').Perm (posEnts T 1 os) := h1 ▸ hp.filter _
  obtain ⟨hm, hpos⟩ := posEnts_pairs T 1 os (Nat.le_refl _)
  unfold seq
  refine mapM_bind_eq (φ := posPair) (fun e he => by rw [hpos e (hp'.subset he)]; rfl) ?_
  have hps : ((ofType T es').map posPair).Perm (pairsFrom 1 os) := hm ▸ hp'.map posPair
  have hsort : ((ofType T es').map posPair).mergeSort (fun a b => decide (a.1 ≤ b.1)) = pairsFrom 1 os := by
    apply List.Perm.eq_of_pairwise (le := fun a b => decide (a.1 ≤ b.1) = true)
    · intro a b ha hb h1 h2
      simp only [decide_eq_true_eq] at h1 h2
      exact pairsFrom_key ((List.mergeSort_perm _ _).trans hps |>.subset ha) hb (by omega)
    · exact List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
    · exact (pairsFrom_sorted 1 os).imp fun h => by simp only [decide_eq_true_eq]; omega
    · exact (List.mergeSort_perm _ _).trans hps
  rw [hsort]
  have hl : (pairsFrom 1 os).length = os.length := by
    rw [← List.length_map (f := (·.1)), pairsFrom_fst, List.length_range']
  simp only [pairsFrom_fst, hl, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pairsFrom_snd]
  rfl


theorem ofType_cons_eq {T : Id} {o : Metastrudel.Term} {s es : List KeyEntry} :
    ofType T (⟨T, o, s⟩ :: es) = ⟨T, o, s⟩ :: ofType T es := by simp [ofType]
theorem ofType_cons_ne {T T' : Id} {o : Metastrudel.Term} {s es : List KeyEntry} (h : T' ≠ T) :
    ofType T (⟨T', o, s⟩ :: es) = ofType T es := by simp [ofType, h]
theorem ofType_nil' {T : Id} : ofType T [] = [] := rfl
theorem ofType_append' {T : Id} {a b : List KeyEntry} : ofType T (a ++ b) = ofType T a ++ ofType T b := by
  simp [ofType]
theorem ofType_posEnts_eq {T : Id} {n : Nat} {os : List Metastrudel.Term} : ofType T (posEnts T n os) = posEnts T n os :=
  List.filter_eq_self.2 fun k hk => by simp [(mem_posEnts hk).1]
theorem ofType_posEnts_ne {T T' : Id} {n : Nat} {os : List Metastrudel.Term} (h : T' ≠ T) :
    ofType T (posEnts T' n os) = [] :=
  List.filter_eq_nil_iff.2 fun k hk => by simp [(mem_posEnts hk).1, h]

/-! Heights: the fuel a decoder needs -/

mutual
def Term.ht : Term → Nat
  | .var _ | .const _ | .val _ => 1
  | .app _ args => Term.htL args + 1
  | .lam _ t => Term.ht t + 1
def Term.htL : List Term → Nat
  | [] => 0
  | t :: ts => max (Term.ht t) (Term.htL ts)
end

section Dec2
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

def Sub (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) (L : List Node) : Prop :=
  ∀ n ∈ L, n ∈ encodeNodes H h q ls

theorem Sub.app {L1 L2 : List Node} (hs : Sub H h q ls (L1 ++ L2)) : Sub H h q ls L1 ∧ Sub H h q ls L2 :=
  ⟨fun n hn => hs n (List.mem_append_left _ hn), fun n hn => hs n (List.mem_append_right _ hn)⟩
theorem Sub.cons {n : Node} {L : List Node} (hs : Sub H h q ls (n :: L)) : n ∈ encodeNodes H h q ls ∧ Sub H h q ls L :=
  ⟨hs n (List.mem_cons_self ..), fun m hm => hs m (List.mem_cons_of_mem _ hm)⟩

theorem read_enc (hcf : CollisionFree H h q ls) (root : Id) {t : Id} {es : List KeyEntry}
    (hn : (t, es) ∈ encodeNodes H h q ls) {p : Id} {ts : List Id} (ht : t ∈ ts) :
    ∃ es', Ctx.read ⟨H, h, (encode H h q ls).map toElement, root⟩ p (contentId H h t es) ts = .ok (t, es') ∧
      es'.Perm es :=
  readNode_enc hcf hn ht

theorem decVar_enc (hcf : CollisionFree H h q ls) (root : Id) {i : Nat} {p : Id}
    (hn : Sub H h q ls (varNs i)) :
    decVar ⟨H, h, (encode H h q ls).map toElement, root⟩ p (varId H h i) = .ok i := by
  obtain ⟨es', hr, hpe⟩ := read_enc hcf root (t := Q.Var) (hn.cons.1) (p := p) (ts := [Q.Var]) (by simp)
  unfold decVar
  rw [varId, hr]
  simp only [bind, Except.bind]
  rw [one_enc hpe (o := .val (.int i)) (by simp [ofType])]
  simp [natOf]; rfl

theorem decConst_read (hcf : CollisionFree H h q ls) (root : Id) {x p : Id} {ts : List Id} (ht : Q.Const ∈ ts)
    (hn : Sub H h q ls (constNs x)) :
    ∃ es', Ctx.read ⟨H, h, (encode H h q ls).map toElement, root⟩ p (constId H h x) ts = .ok (Q.Const, es') ∧
      one (constId H h x) Q.target es' = .ok (.ref x) := by
  obtain ⟨es', hr, hpe⟩ := read_enc hcf root (t := Q.Const) (hn.cons.1) (p := p) ht
  exact ⟨es', hr, one_enc hpe (by simp [ofType, refE])⟩

theorem decVar_read (hcf : CollisionFree H h q ls) (root : Id) {i : Nat} {p : Id} {ts : List Id} (ht : Q.Var ∈ ts)
    (hn : Sub H h q ls (varNs i)) :
    ∃ es', Ctx.read ⟨H, h, (encode H h q ls).map toElement, root⟩ p (varId H h i) ts = .ok (Q.Var, es') ∧
      one (varId H h i) Q.index es' = .ok (.val (.int i)) := by
  obtain ⟨es', hr, hpe⟩ := read_enc hcf root (t := Q.Var) (hn.cons.1) (p := p) ht
  exact ⟨es', hr, one_enc hpe (by simp [ofType])⟩

theorem natOf_int (x : Id) (i : Nat) : natOf x (.val (.int i)) = .ok i := by simp [natOf]; rfl

theorem mapM_map_ok {ε α β γ} {F : β → Except ε γ} {G : α → β} {φ : α → γ} :
    ∀ {l : List α}, (∀ a ∈ l, F (G a) = .ok (φ a)) → (l.map G).mapM F = .ok (l.map φ)
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_map_ok (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

mutual
theorem decTerm_enc (hcf : CollisionFree H h q ls) (root : Id) : ∀ (t : Term) (f d : Nat) (p : Id),
    Sub H h q ls (termNs H h t) → Term.ok d t = true → t.ht ≤ f →
    decTerm ⟨H, h, (encode H h q ls).map toElement, root⟩ f d p (termObj H h t) = .ok t
  | .val v, f, d, p, _, hok, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [Term.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Term.ok]⟩
    simp only [Term.ok] at hok
    simp [termObj, decTerm, hok]; rfl
  | .var i, f, d, p, hs, hok, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [Term.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Term.ok]⟩
    obtain ⟨es', hr, ho⟩ := decVar_read hcf root (p := p) (ts := [Q.Var, Q.Const, Q.App, Q.Lam]) (by simp) hs
    simp only [termObj, decTerm]
    rw [hr]
    simp only [bind, Except.bind, beq_self_eq_true, ↓reduceIte, ho, natOf_int]; rfl
  | .const x, f, d, p, hs, hok, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [Term.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Term.ok]⟩
    obtain ⟨es', hr, ho⟩ := decConst_read hcf root (p := p) (ts := [Q.Var, Q.Const, Q.App, Q.Lam]) (by simp) hs
    simp only [termObj, decTerm]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, beq_self_eq_true, ↓reduceIte, ho, refOf]; rfl
  | .app fn args, f, d, p, hs, hok, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [Term.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Term.ok]⟩
    simp only [Term.ok, Bool.and_eq_true] at hok
    simp only [Term.ht] at hf
    obtain ⟨hn, hs'⟩ := Sub.cons hs
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := [Q.Var, Q.Const, Q.App, Q.Lam]) (by simp)
    have h1 : one (contentId H h Q.App (refE Q.fun_ fn :: argEntries H h 1 args)) Q.fun_ es' = .ok (.ref fn) :=
      one_enc hpe (by simp (config := { decide := true }) only [refE, argEntries_eq, ofType_cons_eq, ofType_cons_ne, ofType_posEnts_ne, List.append_nil])
    have h2 : seq (contentId H h Q.App (refE Q.fun_ fn :: argEntries H h 1 args)) Q.arg es' =
        .ok (args.map (termObj H h)) :=
      seq_enc hpe (by simp (config := { decide := true }) only [refE, argEntries_eq, ofType_cons_eq, ofType_cons_ne, ofType_posEnts_eq, List.nil_append])
    have h3 := decTermL_enc hcf root args f d (contentId H h Q.App (refE Q.fun_ fn :: argEntries H h 1 args))
      hs' hok.2 (by omega)
    simp only [termObj, decTerm]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, beq_self_eq_true, ↓reduceIte, h1, h2, h3, refOf]
    rfl
  | .lam b t, f, d, p, hs, hok, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [Term.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Term.ok]⟩
    simp only [Term.ok, Bool.and_eq_true] at hok
    simp only [Term.ht] at hf
    obtain ⟨hn, hs'⟩ := Sub.cons hs
    obtain ⟨hv, ht⟩ := Sub.app hs'
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := [Q.Var, Q.Const, Q.App, Q.Lam]) (by simp)
    have h1 := one_enc (x := contentId H h Q.Lam [refE Q.binder (varId H h b), ⟨Q.term, termObj H h t, []⟩])
      (T := Q.binder) (o := .ref (varId H h b)) hpe (by simp (config := { decide := true }) only [refE, ofType_cons_eq, ofType_cons_ne, ofType_nil'])
    have h2 := one_enc (x := contentId H h Q.Lam [refE Q.binder (varId H h b), ⟨Q.term, termObj H h t, []⟩])
      (T := Q.term) (o := termObj H h t) hpe (by simp (config := { decide := true }) only [refE, ofType_cons_eq, ofType_cons_ne, ofType_nil'])
    have h3 := decVar_enc hcf root (p := contentId H h Q.Lam [refE Q.binder (varId H h b), ⟨Q.term, termObj H h t, []⟩]) hv
    have h4 := decTerm_enc hcf root t f d (contentId H h Q.Lam [refE Q.binder (varId H h b), ⟨Q.term, termObj H h t, []⟩]) ht hok.2 (by omega)
    simp only [termObj, decTerm]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, ↓reduceIte, h1, h2, refOf, pure, Except.pure, h3, h4]
theorem decTermL_enc (hcf : CollisionFree H h q ls) (root : Id) : ∀ (ts : List Term) (f d : Nat) (p : Id),
    Sub H h q ls (termNsL H h ts) → ts.all (Term.ok d) = true → Term.htL ts ≤ f →
    (ts.map (termObj H h)).mapM (decTerm ⟨H, h, (encode H h q ls).map toElement, root⟩ f d p) = .ok ts
  | [], _, _, _, _, _, _ => rfl
  | t :: ts, f, d, p, hs, hok, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    simp only [Term.htL] at hf
    obtain ⟨h1, h2⟩ := Sub.app hs
    simp only [List.map_cons, List.mapM_cons, decTerm_enc hcf root t f d p h1 hok.1 (by omega),
      decTermL_enc hcf root ts f d p h2 hok.2 (by omega)]
    rfl
end

theorem decSlot_enc (hcf : CollisionFree H h q ls) (root : Id) (s : Slot) (os : Bool) (p : Id)
    (hs : Sub H h q ls (slotNs s)) (hok : s.ok os = true) :
    decSlot ⟨H, h, (encode H h q ls).map toElement, root⟩ p os (slotObj H h s) = .ok s := by
  cases s with
  | var i =>
    obtain ⟨es', hr, ho⟩ := decVar_read hcf root (p := p) (ts := [Q.Var, Q.Const]) (by simp) hs
    simp only [slotObj, decSlot]
    rw [hr]
    simp only [bind, Except.bind, beq_self_eq_true, ↓reduceIte, ho, natOf_int]; rfl
  | const x =>
    obtain ⟨es', hr, ho⟩ := decConst_read hcf root (p := p) (ts := [Q.Var, Q.Const]) (by simp) hs
    simp only [slotObj, decSlot]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, ↓reduceIte, ho, refOf]; rfl
  | val v =>
    simp only [Slot.ok] at hok
    simp [slotObj, decSlot, hok]; rfl

theorem decOptSlot_enc (hcf : CollisionFree H h q ls) (root : Id) {x T : Id} {os : Bool}
    {es es' : List KeyEntry} (hp : es'.Perm es) {r : Option Slot}
    (h1 : ofType T es = optE H h T r) (hs : Sub H h q ls (optSlotNs r))
    (hok : (match r with | some s => s.ok os | none => true) = true) :
    decOptSlot ⟨H, h, (encode H h q ls).map toElement, root⟩ x T os es' = .ok r := by
  unfold decOptSlot
  rw [opt_enc (r := r.map (slotObj H h)) hp (by rw [h1]; cases r <;> rfl)]
  cases r with
  | none => rfl
  | some s =>
    simp only [bind, Except.bind, Option.map_some]
    rw [decSlot_enc hcf root s os x hs hok]; rfl

theorem ofType_optE_eq {T : Id} {r : Option Slot} : ofType T (optE H h T r) = optE H h T r := by
  cases r <;> simp [optE, ofType]
theorem ofType_optE_ne {T T' : Id} {r : Option Slot} (hne : T' ≠ T) : ofType T (optE H h T' r) = [] := by
  cases r <;> simp [optE, ofType, hne]
theorem ofType_shape_ne {T : Id} {sh : Option Shape} (hne : Q.shape ≠ T) :
    ofType T (sh.map fun s => refE Q.shape s.id).toList = [] := by
  cases sh <;> simp [ofType, refE, hne]
theorem ofType_shape_eq {sh : Option Shape} :
    ofType Q.shape (sh.map fun s => refE Q.shape s.id).toList = (sh.map fun s => refE Q.shape s.id).toList := by
  cases sh <;> simp [ofType, refE]

theorem decMatch_enc (hcf : CollisionFree H h q ls) (root : Id) {x : Id} {m : MatchPat}
    {es' : List KeyEntry} (hp : es'.Perm (m.entries H h)) (hs : Sub H h q ls (matchNs H h m).tail)
    (hok : m.ok = true) (hsub : (!m.withSubtypes || m.ty.isSome) = true) :
    decMatch ⟨H, h, (encode H h q ls).map toElement, root⟩ x es' = .ok m := by
  obtain ⟨mid, mhome, mty, msub, mobj, ws, msh⟩ := m
  simp only [matchNs, List.tail_cons] at hs
  obtain ⟨hs, hso⟩ := Sub.app hs
  obtain ⟨hs, hss⟩ := Sub.app hs
  obtain ⟨hs, hst⟩ := Sub.app hs
  obtain ⟨hsi, hsh⟩ := Sub.app hs
  simp only [MatchPat.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hoki, hokh⟩, hokt⟩, hoks⟩, hoko⟩ := hok
  rw [entries_eq] at hp
  simp only at hp
  have E : ∀ T, ofType T (optE H h Q.id_ mid ++ optE H h Q.home_ mhome ++ optE H h (if ws then Q.isa else Q.type_) mty ++
      optE H h Q.subject msub ++ optE H h Q.object mobj ++ (msh.map fun s => refE Q.shape s.id).toList) =
      ofType T (optE H h Q.id_ mid) ++ ofType T (optE H h Q.home_ mhome) ++
        ofType T (optE H h (if ws then Q.isa else Q.type_) mty) ++ ofType T (optE H h Q.subject msub) ++
        ofType T (optE H h Q.object mobj) ++ ofType T (msh.map fun s => refE Q.shape s.id).toList := by
    intro T; simp only [ofType_append']
  have nn : ∀ (r : Option Slot) (T : Id), optE H h T r = optE H h T r := fun _ _ => rfl
  have hid := decOptSlot_enc hcf root (x := x) (os := false) hp (T := Q.id_) (r := mid)
    (by rw [E]; simp (config := { decide := true }) only [ofType_optE_eq, ofType_optE_ne, ofType_shape_ne,
      List.append_nil, List.nil_append]; cases ws <;> simp (config := { decide := true }) [ofType_optE_ne]) hsi (by cases mid <;> simp_all)
  have hhome := decOptSlot_enc hcf root (x := x) (os := false) hp (T := Q.home_) (r := mhome)
    (by rw [E]; simp (config := { decide := true }) only [ofType_optE_eq, ofType_optE_ne, ofType_shape_ne,
      List.append_nil, List.nil_append]; cases ws <;> simp (config := { decide := true }) [ofType_optE_ne]) hsh (by cases mhome <;> simp_all)
  have hsubj := decOptSlot_enc hcf root (x := x) (os := false) hp (T := Q.subject) (r := msub)
    (by rw [E]; simp (config := { decide := true }) only [ofType_optE_eq, ofType_optE_ne, ofType_shape_ne,
      List.append_nil, List.nil_append]; cases ws <;> simp (config := { decide := true }) [ofType_optE_ne]) hss (by cases msub <;> simp_all)
  have hobj := decOptSlot_enc hcf root (x := x) (os := true) hp (T := Q.object) (r := mobj)
    (by rw [E]; simp (config := { decide := true }) only [ofType_optE_eq, ofType_optE_ne, ofType_shape_ne,
      List.append_nil, List.nil_append]; cases ws <;> simp (config := { decide := true }) [ofType_optE_ne]) hso (by cases mobj <;> simp_all)
  have hshape := opt_enc (x := x) (T := Q.shape) (r := msh.map fun s => .ref s.id) hp
    (by rw [E]; simp (config := { decide := true }) only [ofType_optE_ne, ofType_shape_eq, List.nil_append];
        cases ws <;> simp (config := { decide := true }) only [ofType_optE_ne, ↓reduceIte, Bool.false_eq_true, List.nil_append] <;>
        cases msh <;> rfl)
  cases ws with
  | true =>
    have hty := decOptSlot_enc hcf root (x := x) (os := false) hp (T := Q.type_) (r := none)
      (by rw [E]; simp (config := { decide := true }) only [ofType_optE_ne, ofType_shape_ne, ↓reduceIte,
        List.append_nil, List.nil_append]; rfl) (by simp [Sub, optSlotNs]) rfl
    have hisa := decOptSlot_enc hcf root (x := x) (os := false) hp (T := Q.isa) (r := mty)
      (by rw [E]; simp (config := { decide := true }) only [ofType_optE_ne, ofType_optE_eq, ofType_shape_ne, ↓reduceIte,
        List.append_nil, List.nil_append]) hst (by cases mty <;> simp_all)
    unfold decMatch
    simp only [bind, Except.bind, hty, hisa, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hshape, hid, hhome, hsubj, hobj]
    simp only at hsub
    cases msh with
    | none => simp [Option.or, pure, Except.pure]; simp_all
    | some s => cases s <;> simp (config := { decide := true }) [Option.or, pure, Except.pure, Shape.id] <;> simp_all
  | false =>
    have hty := decOptSlot_enc hcf root (x := x) (os := false) hp (T := Q.type_) (r := mty)
      (by rw [E]; simp (config := { decide := true }) only [ofType_optE_ne, ofType_optE_eq, ofType_shape_ne, ↓reduceIte,
        Bool.false_eq_true, List.append_nil, List.nil_append]) hst (by cases mty <;> simp_all)
    have hisa := decOptSlot_enc hcf root (x := x) (os := false) hp (T := Q.isa) (r := none)
      (by rw [E]; simp (config := { decide := true }) only [ofType_optE_ne, ofType_shape_ne, ↓reduceIte,
        Bool.false_eq_true, List.append_nil, List.nil_append]; rfl) (by simp [Sub, optSlotNs]) rfl
    unfold decMatch
    simp only [bind, Except.bind, hty, hisa, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      hshape, hid, hhome, hsubj, hobj]
    cases msh with
    | none => simp [Option.or, pure, Except.pure]; cases mty <;> rfl
    | some s => cases s <;> simp (config := { decide := true }) [Option.or, pure, Except.pure, Shape.id] <;> cases mty <;> rfl

end Dec2
/-! Calls -/

theorem localId_hashed (H : Bytes → Bytes) (h : Id) (l : Local) : (localId H h l).isHashed = true := by
  cases l <;> exact hashToId_isHashed _
theorem ne_of_isHashed {a b : Id} (ha : a.isHashed = true) (hb : b.isHashed = false) : a ≠ b := by
  intro h; rw [h] at ha; rw [ha] at hb; cases hb
set_option maxHeartbeats 30000 in
theorem find_pred_eq {L : Local → Id} {ls : List Local} {p : Id} {n : String} {k : Nat}
    (hf : ls.find? (fun l => match l with | .pred _ _ => L l == p | .sym _ => false) = some (.pred n k)) :
    L (.pred n k) = p := by
  have := List.find?_some hf
  exact beq_iff_eq.1 this
set_option maxHeartbeats 30000 in
theorem arityOf_unhashed {H : Bytes → Bytes} {h : Id} {ls : List Local} {p : Id} (hp : p.isHashed = false) :
    arityOf H h ls p = (builtinArity.find? (·.1 == p)).map (·.2) := by
  unfold arityOf
  have hl := localId_hashed H h
  generalize localId H h = L at hl ⊢
  split
  · rename_i n k hf
    exact absurd (find_pred_eq hf) (ne_of_isHashed (hl _) hp)
  · rfl
theorem builtin_not_hashed : ∀ e ∈ builtinArity, e.1.isHashed = false := by
  intro e he
  simp only [builtinArity, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
set_option maxHeartbeats 30000 in
theorem checkCall_ok {H : Bytes → Bytes} {h : Id} {ls : List Local} {x p : Id} {n : Nat}
    (hc : callOk H h ls p n = true) : checkCall x p n = .ok () := by
  simp only [callOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨hpa, hk⟩ := hc
  have hpa' : (p == answer) = false := by simpa using hpa
  unfold checkCall
  rw [hpa']
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i e1 e2 hb
    have hp0 := List.find?_some hb
    have hp : e1 = p := beq_iff_eq.1 hp0
    have hmem := List.mem_of_find?_eq_some hb
    have hph : p.isHashed = false := by rw [← hp]; exact builtin_not_hashed (e1, e2) hmem
    rw [arityOf_unhashed hph, hb] at hk
    have hk' : e2 = n := beq_iff_eq.1 hk
    subst hk'
    simp only [beq_self_eq_true, ↓reduceIte]; rfl
  · rfl

mutual
def Goal.ht : Goal → Nat
  | .match_ _ => 1
  | .call _ args => Term.htL args + 1
  | .or l r => max (Goal.htL l) (Goal.htL r) + 1
  | .not b => Goal.htL b + 1
  | .pi _ b => Goal.htL b + 1
  | .sigma _ b => Goal.htL b + 1
  | .hyp a b => max (Clause.htL a) (Goal.htL b) + 1
  | .within _ b => Goal.htL b + 1
def Goal.htL : List Goal → Nat
  | [] => 0
  | g :: gs => max (Goal.ht g) (Goal.htL gs)
def Clause.ht : Clause → Nat
  | .mk _ args body => max (Term.htL args) (Goal.htL body) + 1
def Clause.htL : List Clause → Nat
  | [] => 0
  | c :: cs => max (Clause.ht c) (Clause.htL cs)
end

/-- What `decClauseNode` needs of a clause at depth budget `d`. -/
def ClDec (H : Bytes → Bytes) (h : Id) (ls : List Local) : Nat → Clause → Bool
  | 0, _ => false
  | d + 1, .mk _ args body => args.all (Term.ok d) && Goal.okL H h ls d body

theorem clDec_of_ok {H : Bytes → Bytes} {h : Id} {ls : List Local} :
    ∀ {d : Nat} {c : Clause}, Clause.ok H h ls d c = true → ClDec H h ls d c = true
  | 0, _, hc => by simp [Clause.ok] at hc
  | d + 1, .mk p args body, hc => by
    simp only [Clause.ok, Bool.and_eq_true] at hc
    simp only [ClDec, hc.1.2, hc.2, Bool.and_self]

/-! Goals and clauses -/

theorem refOf_ref {x y : Id} : refOf x (.ref y) = .ok y := rfl

section DG
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

set_option maxHeartbeats 400000 in
mutual
theorem decGoal_enc (hcf : CollisionFree H h q ls) (root : Id) : ∀ (gl : Goal) (f d : Nat) (p : Id),
    Sub H h q ls (goalNs H h gl) → Goal.ok H h ls d gl = true → gl.subtypesOk = true → gl.ht ≤ f →
    decGoal ⟨H, h, (encode H h q ls).map toElement, root⟩ f d p (goalId H h gl) = .ok gl
  | .match_ m, f, d, p, hs, hok, hsub, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [Goal.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok] at hok
    simp only [Goal.subtypesOk] at hsub
    simp only [goalNs, matchNs] at hs
    obtain ⟨hn, hs'⟩ := Sub.cons hs
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := goalTypes) (by simp [goalTypes])
    simp only [goalId, decGoal]
    rw [hr]
    simp only [bind, Except.bind, beq_self_eq_true, ↓reduceIte]
    rw [decMatch_enc hcf root hpe hs' hok hsub]; rfl
  | .call pr args, f, d, p, hs, hok, hsub, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [Goal.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.ht] at hf
    simp only [goalNs, callNs] at hs
    obtain ⟨hn, hs'⟩ := Sub.cons hs
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := goalTypes) (by simp [goalTypes])
    have h1 : one (contentId H h Q.Call (refE Q.pred pr :: argEntries H h 1 args)) Q.pred es' = .ok (.ref pr) :=
      one_enc hpe (by simp (config := { decide := true }) only [refE, argEntries_eq, ofType_cons_eq, ofType_cons_ne, ofType_posEnts_ne, List.append_nil])
    have h2 : seq (contentId H h Q.Call (refE Q.pred pr :: argEntries H h 1 args)) Q.arg es' =
        .ok (args.map (termObj H h)) :=
      seq_enc hpe (by simp (config := { decide := true }) only [refE, argEntries_eq, ofType_cons_eq, ofType_cons_ne, ofType_posEnts_eq, List.nil_append])
    have h3 := decTermL_enc hcf root args f d (contentId H h Q.Call (refE Q.pred pr :: argEntries H h 1 args))
      hs' hok.2 (by omega)
    have h4 := checkCall_ok (x := contentId H h Q.Call (refE Q.pred pr :: argEntries H h 1 args)) hok.1.1
    simp only [goalId, decGoal]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, beq_self_eq_true, ↓reduceIte, h1, h2, h3, refOf_ref, pure, Except.pure, h4]
  | .or l r, f, d, p, hs, hok, hsub, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [Goal.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [Goal.ht] at hf
    simp only [goalNs] at hs
    obtain ⟨hn, hs⟩ := Sub.cons hs
    obtain ⟨hnl, hs⟩ := Sub.cons hs
    obtain ⟨hnr, hs⟩ := Sub.cons hs
    obtain ⟨hsl, hsr⟩ := Sub.app hs
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := goalTypes) (by simp [goalTypes])
    have h1 := one_enc (x := goalId H h (.or l r)) (T := Q.left)
      (o := .ref (contentId H h Q.And (bodyEntries H h 1 l))) hpe
      (by simp (config := { decide := true }) only [refE, ofType_cons_eq, ofType_cons_ne, ofType_nil'])
    have h2 := one_enc (x := goalId H h (.or l r)) (T := Q.right)
      (o := .ref (contentId H h Q.And (bodyEntries H h 1 r))) hpe
      (by simp (config := { decide := true }) only [refE, ofType_cons_eq, ofType_cons_ne, ofType_nil'])
    obtain ⟨les, hrl, hpl⟩ := read_enc hcf root hnl (p := goalId H h (.or l r)) (ts := [Q.And]) (by simp)
    obtain ⟨res, hrr, hpr⟩ := read_enc hcf root hnr (p := goalId H h (.or l r)) (ts := [Q.And]) (by simp)
    have h3 := seq_enc (x := contentId H h Q.And (bodyEntries H h 1 l)) (T := Q.body) hpl
      (os := l.map fun g => .ref (goalId H h g)) (by rw [bodyEntries_eq]; exact ofType_posEnts_eq)
    have h4 := seq_enc (x := contentId H h Q.And (bodyEntries H h 1 r)) (T := Q.body) hpr
      (os := r.map fun g => .ref (goalId H h g)) (by rw [bodyEntries_eq]; exact ofType_posEnts_eq)
    have h5 := decGoalL_enc hcf root l f d (contentId H h Q.And (bodyEntries H h 1 l)) hsl hok.1.2 hsub.1 (by omega)
    have h6 := decGoalL_enc hcf root r f d (contentId H h Q.And (bodyEntries H h 1 r)) hsr hok.2 hsub.2 (by omega)
    simp only [goalId] at h1 h2 hrl hrr
    simp only [goalId, decGoal]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, ↓reduceIte, h1, h2, refOf_ref, pure, Except.pure, hrl, hrr, h3, h4] at h5 h6 ⊢
    rw [h5, h6]; try rfl
  | .not b, f, d, p, hs, hok, hsub, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [Goal.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk] at hsub
    simp only [Goal.ht] at hf
    simp only [goalNs] at hs
    obtain ⟨hn, hsb⟩ := Sub.cons hs
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := goalTypes) (by simp [goalTypes])
    have h3 := seq_enc (x := goalId H h (.not b)) (T := Q.body) hpe
      (os := b.map fun g => .ref (goalId H h g)) (by rw [bodyEntries_eq]; exact ofType_posEnts_eq)
    have h5 := decGoalL_enc hcf root b f d (goalId H h (.not b)) hsb hok.2 hsub (by omega)
    simp only [goalId] at h3 h5
    simp only [goalId, decGoal]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, ↓reduceIte, h3] at h5 ⊢
    rw [h5]; try rfl
  | .pi x b, f, d, p, hs, hok, hsub, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [Goal.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk] at hsub
    simp only [Goal.ht] at hf
    simp only [goalNs] at hs
    obtain ⟨hn, hs⟩ := Sub.cons hs
    obtain ⟨hv, hsb⟩ := Sub.app hs
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := goalTypes) (by simp [goalTypes])
    have h1 := one_enc (x := goalId H h (.pi x b)) (T := Q.binder) (o := .ref (varId H h x)) hpe
      (by simp (config := { decide := true }) only [refE, bodyEntries_eq, ofType_cons_eq, ofType_posEnts_ne, ofType_nil'])
    have h2 := decVar_enc hcf root (p := goalId H h (.pi x b)) hv
    have h3 := seq_enc (x := goalId H h (.pi x b)) (T := Q.body) hpe
      (os := b.map fun g => .ref (goalId H h g))
      (by simp (config := { decide := true }) only [refE, bodyEntries_eq, ofType_cons_ne, ofType_posEnts_eq])
    have h5 := decGoalL_enc hcf root b f d (goalId H h (.pi x b)) hsb hok.2 hsub (by omega)
    simp only [goalId] at h1 h2 h3 h5
    simp only [goalId, decGoal]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, ↓reduceIte, h1, h2, h3, refOf_ref, pure, Except.pure] at h5 ⊢
    rw [h5]; try rfl
  | .sigma x b, f, d, p, hs, hok, hsub, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [Goal.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk] at hsub
    simp only [Goal.ht] at hf
    simp only [goalNs] at hs
    obtain ⟨hn, hs⟩ := Sub.cons hs
    obtain ⟨hv, hsb⟩ := Sub.app hs
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := goalTypes) (by simp [goalTypes])
    have h1 := one_enc (x := goalId H h (.sigma x b)) (T := Q.binder) (o := .ref (varId H h x)) hpe
      (by simp (config := { decide := true }) only [refE, bodyEntries_eq, ofType_cons_eq, ofType_posEnts_ne, ofType_nil'])
    have h2 := decVar_enc hcf root (p := goalId H h (.sigma x b)) hv
    have h3 := seq_enc (x := goalId H h (.sigma x b)) (T := Q.body) hpe
      (os := b.map fun g => .ref (goalId H h g))
      (by simp (config := { decide := true }) only [refE, bodyEntries_eq, ofType_cons_ne, ofType_posEnts_eq])
    have h5 := decGoalL_enc hcf root b f d (goalId H h (.sigma x b)) hsb hok.2 hsub (by omega)
    simp only [goalId] at h1 h2 h3 h5
    simp only [goalId, decGoal]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, ↓reduceIte, h1, h2, h3, refOf_ref, pure, Except.pure] at h5 ⊢
    rw [h5]; try rfl
  | .hyp a b, f, d, p, hs, hok, hsub, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [Goal.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [Goal.ht] at hf
    simp only [goalNs] at hs
    obtain ⟨hn, hs⟩ := Sub.cons hs
    obtain ⟨hsa, hsb⟩ := Sub.app hs
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := goalTypes) (by simp [goalTypes])
    have h3 := seq_enc (x := goalId H h (.hyp a b)) (T := Q.body) hpe
      (os := b.map fun g => .ref (goalId H h g))
      (by simp (config := { decide := true }) only [assumeEntries_eq, bodyEntries_eq, ofType_append', ofType_posEnts_ne, ofType_posEnts_eq, List.nil_append])
    have h4 := seq_enc (x := goalId H h (.hyp a b)) (T := Q.assume) hpe
      (os := a.map fun c => .ref (clauseNodeId H h Q.HypClause c))
      (by simp (config := { decide := true }) only [assumeEntries_eq, bodyEntries_eq, ofType_append', ofType_posEnts_ne, ofType_posEnts_eq, List.append_nil])
    have h5 := decGoalL_enc hcf root b f d (goalId H h (.hyp a b)) hsb hok.2 hsub.2 (by omega)
    have h6 := decClauseL_enc hcf root a f d (goalId H h (.hyp a b)) hsa hok.1.2 hsub.1 (by omega)
    simp only [goalId] at h3 h4 h5 h6
    simp only [goalId, decGoal]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, ↓reduceIte, h3, h4] at h5 h6 ⊢
    rw [h5, h6]; try rfl
  | .within s b, f, d, p, hs, hok, hsub, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [Goal.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk] at hsub
    simp only [Goal.ht] at hf
    simp only [goalNs] at hs
    obtain ⟨hn, hs⟩ := Sub.cons hs
    obtain ⟨hss, hsb⟩ := Sub.app hs
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := goalTypes) (by simp [goalTypes])
    have h1 := one_enc (x := goalId H h (.within s b)) (T := Q.scope) (o := slotObj H h s) hpe
      (by simp (config := { decide := true }) only [bodyEntries_eq, ofType_cons_eq, ofType_posEnts_ne])
    have h2 := decSlot_enc hcf root s false (goalId H h (.within s b)) hss hok.1.1
    have h3 := seq_enc (x := goalId H h (.within s b)) (T := Q.body) hpe
      (os := b.map fun g => .ref (goalId H h g))
      (by simp (config := { decide := true }) only [bodyEntries_eq, ofType_cons_ne, ofType_posEnts_eq])
    have h5 := decGoalL_enc hcf root b f d (goalId H h (.within s b)) hsb hok.2 hsub (by omega)
    simp only [goalId] at h1 h2 h3 h5
    simp only [goalId, decGoal]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, ↓reduceIte, h1, h2, h3] at h5 ⊢
    rw [h5]; try rfl
theorem decGoalL_enc (hcf : CollisionFree H h q ls) (root : Id) : ∀ (b : List Goal) (f d : Nat) (x : Id),
    Sub H h q ls (goalNsL H h b) → Goal.okL H h ls d b = true → Goal.subtypesOkL b = true → Goal.htL b ≤ f →
    (b.map fun g => Metastrudel.Term.ref (goalId H h g)).mapM
      (fun o => do decGoal ⟨H, h, (encode H h q ls).map toElement, root⟩ f d x (← refOf x o)) = .ok b
  | [], _, _, _, _, _, _, _ => rfl
  | g :: gs, f, d, x, hs, hok, hsub, hf => by
    simp only [Goal.okL, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOkL, Bool.and_eq_true] at hsub
    simp only [Goal.htL] at hf
    simp only [goalNsL] at hs
    obtain ⟨h1, h2⟩ := Sub.app hs
    have e1 := decGoal_enc hcf root g f d x h1 hok.1 hsub.1 (by omega)
    have e2 := decGoalL_enc hcf root gs f d x h2 hok.2 hsub.2 (by omega)
    simp only [List.map_cons, List.mapM_cons]
    rw [e2, refOf_ref]
    simp only [bind, Except.bind, e1]; rfl
theorem decClauseNode_enc (hcf : CollisionFree H h q ls) (root : Id) : ∀ (c : Clause) (T : Id) (f d : Nat) (p : Id),
    Sub H h q ls (clauseNs H h T c) → ClDec H h ls d c = true → c.subtypesOk = true → c.ht ≤ f →
    decClauseNode ⟨H, h, (encode H h q ls).map toElement, root⟩ f d p (clauseNodeId H h T c) T = .ok c
  | .mk pr args body, T, f, d, p, hs, hok, hsub, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [Clause.ht] at hf; omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by cases d <;> simp_all [ClDec]⟩
    simp only [ClDec, Bool.and_eq_true] at hok
    simp only [Clause.subtypesOk] at hsub
    simp only [Clause.ht] at hf
    simp only [clauseNs, callNs] at hs
    obtain ⟨hn, hs⟩ := Sub.cons hs
    obtain ⟨hs1, hsb⟩ := Sub.app hs
    obtain ⟨hnc, hsa⟩ := Sub.cons hs1
    obtain ⟨es', hr, hpe⟩ := read_enc hcf root hn (p := p) (ts := [T]) (by simp)
    have h1 := one_enc (x := clauseNodeId H h T (.mk pr args body)) (T := Q.head)
      (o := .ref (contentId H h Q.Call (refE Q.pred pr :: argEntries H h 1 args))) hpe
      (by simp (config := { decide := true }) only [refE, bodyEntries_eq, ofType_cons_eq, ofType_posEnts_ne])
    obtain ⟨hes, hrc, hpc⟩ := read_enc hcf root hnc (p := clauseNodeId H h T (.mk pr args body)) (ts := [Q.Call]) (by simp)
    have h2 : one (contentId H h Q.Call (refE Q.pred pr :: argEntries H h 1 args)) Q.pred hes = .ok (.ref pr) :=
      one_enc hpc (by simp (config := { decide := true }) only [refE, argEntries_eq, ofType_cons_eq, ofType_cons_ne, ofType_posEnts_ne, List.append_nil])
    have h3 : seq (contentId H h Q.Call (refE Q.pred pr :: argEntries H h 1 args)) Q.arg hes =
        .ok (args.map (termObj H h)) :=
      seq_enc hpc (by simp (config := { decide := true }) only [refE, argEntries_eq, ofType_cons_eq, ofType_cons_ne, ofType_posEnts_eq, List.nil_append])
    have h4 := decTermL_enc hcf root args f d (contentId H h Q.Call (refE Q.pred pr :: argEntries H h 1 args))
      hsa hok.1 (by omega)
    have h5 := seq_enc (x := clauseNodeId H h T (.mk pr args body)) (T := Q.body) hpe
      (os := body.map fun g => .ref (goalId H h g))
      (by simp (config := { decide := true }) only [refE, bodyEntries_eq, ofType_cons_ne, ofType_posEnts_eq])
    have h6 := decGoalL_enc hcf root body f d (clauseNodeId H h T (.mk pr args body)) hsb hok.2 hsub (by omega)
    simp only [clauseNodeId] at h1 h5 h6 hrc
    simp only [clauseNodeId, decClauseNode]
    rw [hr]
    simp (config := { decide := true }) only [bind, Except.bind, h1, refOf_ref, pure, Except.pure, hrc, h2, h3, h4, h5] at h6 ⊢
    rw [h6]; try rfl
theorem decClauseL_enc (hcf : CollisionFree H h q ls) (root : Id) : ∀ (a : List Clause) (f d : Nat) (x : Id),
    Sub H h q ls (clauseNsL H h Q.HypClause a) → Clause.okL H h ls d a = true → Clause.subtypesOkL a = true →
    Clause.htL a ≤ f →
    (a.map fun c => Metastrudel.Term.ref (clauseNodeId H h Q.HypClause c)).mapM
      (fun o => do decClauseNode ⟨H, h, (encode H h q ls).map toElement, root⟩ f d x (← refOf x o) Q.HypClause) = .ok a
  | [], _, _, _, _, _, _, _ => rfl
  | c :: cs, f, d, x, hs, hok, hsub, hf => by
    simp only [Clause.okL, Bool.and_eq_true] at hok
    simp only [Clause.subtypesOkL, Bool.and_eq_true] at hsub
    simp only [Clause.htL] at hf
    simp only [clauseNsL] at hs
    obtain ⟨h1, h2⟩ := Sub.app hs
    have e1 := decClauseNode_enc hcf root c Q.HypClause f d x h1 (clDec_of_ok hok.1) hsub.1 (by omega)
    have e2 := decClauseL_enc hcf root cs f d x h2 hok.2 hsub.2 (by omega)
    simp only [List.map_cons, List.mapM_cons]
    rw [e2, refOf_ref]
    simp only [bind, Except.bind, e1]; rfl
end
end DG
/-! The fuel bound -/

theorem card_mono {L1 L2 : List Id} (hs : ∀ a ∈ L1, a ∈ L2) : L1.eraseDups.length ≤ L2.eraseDups.length :=
  (nodup_eraseDups L1).length_le_of_subset fun a ha => List.mem_eraseDups.2 (hs a (List.mem_eraseDups.1 ha))

theorem card_cons {a : Id} {L : List Id} (ha : a ∉ L) : (a :: L).eraseDups.length = L.eraseDups.length + 1 := by
  rw [List.eraseDups_cons]
  have : L.filter (fun b => !b == a) = L := List.filter_eq_self.2 fun b hb => by
    have : b ≠ a := fun e => ha (e ▸ hb)
    simpa using this
  rw [this]; rfl

theorem card_le {L E : List Id} (hs : ∀ a ∈ L, a ∈ E) : L.eraseDups.length ≤ E.length :=
  (nodup_eraseDups L).length_le_of_subset fun a ha => hs a (List.mem_eraseDups.1 ha)

mutual
theorem Term.ok_mono : ∀ (t : Term) {d d' : Nat}, d ≤ d' → Term.ok d t = true → Term.ok d' t = true
  | .var i, d, d', hd, h => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Term.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simpa [Term.ok] using h
  | .const x, d, d', hd, h => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Term.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp [Term.ok]
  | .val v, d, d', hd, h => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Term.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simpa [Term.ok] using h
  | .app f args, d, d', hd, h => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Term.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [Term.ok, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, Term.okL_mono args (by omega) h.2⟩
  | .lam b t, d, d', hd, h => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Term.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [Term.ok, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, Term.ok_mono t (by omega) h.2⟩
theorem Term.okL_mono : ∀ (ts : List Term) {d d' : Nat}, d ≤ d' → ts.all (Term.ok d) = true →
    ts.all (Term.ok d') = true
  | [], _, _, _, _ => rfl
  | t :: ts, d, d', hd, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨Term.ok_mono t hd h.1, Term.okL_mono ts hd h.2⟩
end

section M
variable {H : Bytes → Bytes} {h : Id} {ls : List Local}
mutual
theorem Goal.ok_mono : ∀ (g : Goal) {d d' : Nat}, d ≤ d' → Goal.ok H h ls d g = true → Goal.ok H h ls d' g = true
  | .match_ m, d, d', hd, hg => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simpa [Goal.ok] using hg
  | .call p args, d, d', hd, hg => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [Goal.ok, Bool.and_eq_true] at hg ⊢
    exact ⟨hg.1, Term.okL_mono args (by omega) hg.2⟩
  | .or l r, d, d', hd, hg => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [Goal.ok, Bool.and_eq_true] at hg ⊢
    exact ⟨⟨hg.1.1, Goal.okL_mono l (by omega) hg.1.2⟩, Goal.okL_mono r (by omega) hg.2⟩
  | .not b, d, d', hd, hg => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [Goal.ok, Bool.and_eq_true] at hg ⊢
    exact ⟨hg.1, Goal.okL_mono b (by omega) hg.2⟩
  | .pi x b, d, d', hd, hg => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [Goal.ok, Bool.and_eq_true] at hg ⊢
    exact ⟨hg.1, Goal.okL_mono b (by omega) hg.2⟩
  | .sigma x b, d, d', hd, hg => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [Goal.ok, Bool.and_eq_true] at hg ⊢
    exact ⟨hg.1, Goal.okL_mono b (by omega) hg.2⟩
  | .hyp a b, d, d', hd, hg => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [Goal.ok, Bool.and_eq_true] at hg ⊢
    exact ⟨⟨hg.1.1, Clause.okL_mono a (by omega) hg.1.2⟩, Goal.okL_mono b (by omega) hg.2⟩
  | .within s b, d, d', hd, hg => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Goal.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [Goal.ok, Bool.and_eq_true] at hg ⊢
    exact ⟨hg.1, Goal.okL_mono b (by omega) hg.2⟩
theorem Goal.okL_mono : ∀ (b : List Goal) {d d' : Nat}, d ≤ d' → Goal.okL H h ls d b = true →
    Goal.okL H h ls d' b = true
  | [], _, _, _, _ => rfl
  | g :: gs, d, d', hd, hg => by
    simp only [Goal.okL, Bool.and_eq_true] at hg ⊢
    exact ⟨Goal.ok_mono g hd hg.1, Goal.okL_mono gs hd hg.2⟩
theorem Clause.ok_mono : ∀ (c : Clause) {d d' : Nat}, d ≤ d' → Clause.ok H h ls d c = true →
    Clause.ok H h ls d' c = true
  | .mk p args body, d, d', hd, hc => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [Clause.ok]⟩
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [Clause.ok, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨hc.1.1, Term.okL_mono args (by omega) hc.1.2⟩, Goal.okL_mono body (by omega) hc.2⟩
theorem Clause.okL_mono : ∀ (a : List Clause) {d d' : Nat}, d ≤ d' → Clause.okL H h ls d a = true →
    Clause.okL H h ls d' a = true
  | [], _, _, _, _ => rfl
  | c :: cs, d, d', hd, hc => by
    simp only [Clause.okL, Bool.and_eq_true] at hc ⊢
    exact ⟨Clause.ok_mono c hd hc.1, Clause.okL_mono cs hd hc.2⟩
end

theorem ClDec_mono {c : Clause} {d d' : Nat} (hd : d ≤ d') (hc : ClDec H h ls d c = true) :
    ClDec H h ls d' c = true := by
  obtain ⟨p, args, body⟩ := c
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by cases d <;> simp_all [ClDec]⟩
  obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
  simp only [ClDec, Bool.and_eq_true] at hc ⊢
  exact ⟨Term.okL_mono args (by omega) hc.1, Goal.okL_mono body (by omega) hc.2⟩
end M


/-! Objects a decoder spends fuel on -/

inductive Obj
  | t (t : Term)
  | g (g : Goal)
  | c (T : Id) (c : Clause)

mutual
def descT : Term → List Obj
  | .var i => [.t (.var i)]
  | .const x => [.t (.const x)]
  | .val _ => []
  | .app f args => .t (.app f args) :: descTL args
  | .lam b t => .t (.lam b t) :: descT t
def descTL : List Term → List Obj
  | [] => []
  | t :: ts => descT t ++ descTL ts
end

mutual
def descG : Goal → List Obj
  | .match_ m => [.g (.match_ m)]
  | .call p args => .g (.call p args) :: descTL args
  | .or l r => .g (.or l r) :: (descGL l ++ descGL r)
  | .not b => .g (.not b) :: descGL b
  | .pi x b => .g (.pi x b) :: descGL b
  | .sigma x b => .g (.sigma x b) :: descGL b
  | .hyp a b => .g (.hyp a b) :: (descCL a ++ descGL b)
  | .within s b => .g (.within s b) :: descGL b
def descGL : List Goal → List Obj
  | [] => []
  | g :: gs => descG g ++ descGL gs
def descC (T : Id) : Clause → List Obj
  | .mk p args body => .c T (.mk p args body) :: (descTL args ++ descGL body)
def descCL : List Clause → List Obj
  | [] => []
  | c :: cs => descC Q.HypClause c ++ descCL cs
end

def Obj.ht : Obj → Nat
  | .t tm => tm.ht
  | .g gl => gl.ht
  | .c _ cl => cl.ht

def Obj.nv : Obj → Prop
  | .t (.val _) => False
  | _ => True

def Obj.id (H : Bytes → Bytes) (h : Id) : Obj → Id
  | .t tm => match termObj H h tm with
    | .ref i => i
    | .val _ => ⟨0⟩
  | .g gl => goalId H h gl
  | .c T cl => clauseNodeId H h T cl

def Obj.ns (H : Bytes → Bytes) (h : Id) : Obj → List Node
  | .t tm => termNs H h tm
  | .g gl => goalNs H h gl
  | .c T cl => clauseNs H h T cl

def Obj.types : Obj → List Id
  | .t _ => [Q.Var, Q.Const, Q.App, Q.Lam]
  | .g _ => goalTypes
  | .c T _ => [T]

/-- What lets the decoders read an object back at depth budget `D`. -/
def Obj.Good (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) (D : Nat) : Obj → Prop
  | .t tm => Sub H h q ls (termNs H h tm) ∧ Term.ok D tm = true
  | .g gl => Sub H h q ls (goalNs H h gl) ∧ Goal.ok H h ls D gl = true ∧ gl.subtypesOk = true
  | .c T cl => Sub H h q ls (clauseNs H h T cl) ∧ ClDec H h ls D cl = true ∧ cl.subtypesOk = true ∧
      (T = Q.Clause ∨ T = Q.HypClause)

theorem Obj.head (H : Bytes → Bytes) (h : Id) : ∀ (x : Obj), x.nv →
    ∃ n ∈ x.ns H h, contentId H h n.1 n.2 = x.id H h ∧ n.1 ∈ x.types
  | .t (.var i), _ => ⟨(Q.Var, [⟨Q.index, .val (.int i), []⟩]), by simp [Obj.ns, termNs, varNs], rfl, by simp [Obj.types]⟩
  | .t (.const x), _ => ⟨(Q.Const, [refE Q.target x]), by simp [Obj.ns, termNs, constNs], rfl, by simp [Obj.types]⟩
  | .t (.app f args), _ => ⟨(Q.App, refE Q.fun_ f :: argEntries H h 1 args), by simp [Obj.ns, termNs], rfl, by simp [Obj.types]⟩
  | .t (.lam b u), _ => ⟨(Q.Lam, [refE Q.binder (varId H h b), ⟨Q.term, termObj H h u, []⟩]), by simp [Obj.ns, termNs], rfl, by simp [Obj.types]⟩
  | .g (.match_ m), _ => ⟨(Q.Match, m.entries H h), by simp [Obj.ns, goalNs, matchNs], rfl, by simp [Obj.types, goalTypes]⟩
  | .g (.call p args), _ => ⟨(Q.Call, refE Q.pred p :: argEntries H h 1 args), by simp [Obj.ns, goalNs, callNs], rfl, by simp [Obj.types, goalTypes]⟩
  | .g (.or l r), _ => ⟨(Q.Or, [refE Q.left (contentId H h Q.And (bodyEntries H h 1 l)), refE Q.right (contentId H h Q.And (bodyEntries H h 1 r))]), by simp [Obj.ns, goalNs], rfl, by simp [Obj.types, goalTypes]⟩
  | .g (.not b), _ => ⟨(Q.Not, bodyEntries H h 1 b), by simp [Obj.ns, goalNs], rfl, by simp [Obj.types, goalTypes]⟩
  | .g (.pi x b), _ => ⟨(Q.Pi, refE Q.binder (varId H h x) :: bodyEntries H h 1 b), by simp [Obj.ns, goalNs], rfl, by simp [Obj.types, goalTypes]⟩
  | .g (.sigma x b), _ => ⟨(Q.Sigma, refE Q.binder (varId H h x) :: bodyEntries H h 1 b), by simp [Obj.ns, goalNs], rfl, by simp [Obj.types, goalTypes]⟩
  | .g (.hyp a b), _ => ⟨(Q.Hyp, assumeEntries H h 1 a ++ bodyEntries H h 1 b), by simp [Obj.ns, goalNs], rfl, by simp [Obj.types, goalTypes]⟩
  | .g (.within s b), _ => ⟨(Q.Within, ⟨Q.scope, slotObj H h s, []⟩ :: bodyEntries H h 1 b), by simp [Obj.ns, goalNs], rfl, by simp [Obj.types, goalTypes]⟩
  | .c T (.mk p args body), _ => ⟨(T, refE Q.head (contentId H h Q.Call (refE Q.pred p :: argEntries H h 1 args)) :: bodyEntries H h 1 body), by simp [Obj.ns, clauseNs], rfl, by simp [Obj.types]⟩

theorem termObj_nv {H : Bytes → Bytes} {h : Id} : ∀ (t : Term), (Obj.t t).nv → termObj H h t = .ref ((Obj.t t).id H h)
  | .var _, _ | .const _, _ | .app _ _, _ | .lam _ _, _ => rfl

section I
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

theorem node_type_eq (hcf : CollisionFree H h q ls) {n1 n2 : Node} (h1 : n1 ∈ encodeNodes H h q ls)
    (h2 : n2 ∈ encodeNodes H h q ls) (he : contentId H h n1.1 n1.2 = contentId H h n2.1 n2.2) : n1.1 = n2.1 := by
  have a1 : (atomOf H h n1, n1.2) ∈ encodeItems H h q ls :=
    List.mem_flatMap.2 ⟨n1, h1, by simp [nodeKs, atomOf]⟩
  have a2 : (atomOf H h n2, n2.2) ∈ encodeItems H h q ls :=
    List.mem_flatMap.2 ⟨n2, h2, by simp [nodeKs, atomOf]⟩
  have := (cf_eq hcf a1 a2 he).1
  simp only [atomOf] at this
  exact (NewElement.mk.inj this).2.2.1

theorem types_disj_tg : ∀ a ∈ [Q.Var, Q.Const, Q.App, Q.Lam], a ∉ goalTypes := by decide
theorem types_disj_tc : ∀ a ∈ [Q.Var, Q.Const, Q.App, Q.Lam], a ≠ Q.Clause ∧ a ≠ Q.HypClause := by decide
theorem types_disj_gc : ∀ a ∈ goalTypes, a ≠ Q.Clause ∧ a ≠ Q.HypClause := by decide

theorem obj_inj (hcf : CollisionFree H h q ls) (root : Id) {D : Nat} :
    ∀ {x y : Obj}, x.nv → y.nv → x.Good H h q ls D → y.Good H h q ls D → x.id H h = y.id H h → x = y := by
  intro x y hx hy gx gy he
  obtain ⟨nx, hnx, ix, tx⟩ := Obj.head H h x hx
  obtain ⟨ny, hny, iy, ty⟩ := Obj.head H h y hy
  have sx : nx ∈ encodeNodes H h q ls := by
    cases x <;> simp only [Obj.Good] at gx <;> exact gx.1 _ hnx
  have sy : ny ∈ encodeNodes H h q ls := by
    cases y <;> simp only [Obj.Good] at gy <;> exact gy.1 _ hny
  have hty := node_type_eq hcf sx sy (by rw [ix, iy, he])
  let F := max x.ht y.ht
  have fx : x.ht ≤ F := Nat.le_max_left _ _
  have fy : y.ht ≤ F := Nat.le_max_right _ _
  cases x with
  | t t =>
    cases y with
    | t t' =>
      have e1 := decTerm_enc hcf root t F D root gx.1 gx.2 fx
      have e2 := decTerm_enc hcf root t' F D root gy.1 gy.2 fy
      rw [termObj_nv t hx, he, ← termObj_nv t' hy, e2] at e1
      cases e1; rfl
    | g g' => exact absurd (hty ▸ ty) (types_disj_tg _ tx)
    | c T c' =>
      simp only [Obj.types, List.mem_singleton] at ty
      rcases gy.2.2.2 with rfl | rfl
      · exact absurd (hty.trans ty) (types_disj_tc _ tx).1
      · exact absurd (hty.trans ty) (types_disj_tc _ tx).2
  | g g =>
    cases y with
    | t t' => exact absurd (hty ▸ tx) (types_disj_tg _ ty)
    | g g' =>
      have e1 := decGoal_enc hcf root g F D root gx.1 gx.2.1 gx.2.2 fx
      have e2 := decGoal_enc hcf root g' F D root gy.1 gy.2.1 gy.2.2 fy
      simp only [Obj.id] at he
      rw [he, e2] at e1
      cases e1; rfl
    | c T c' =>
      simp only [Obj.types, List.mem_singleton] at ty
      rcases gy.2.2.2 with rfl | rfl
      · exact absurd (hty.trans ty) (types_disj_gc _ tx).1
      · exact absurd (hty.trans ty) (types_disj_gc _ tx).2
  | c T c =>
    cases y with
    | t t' =>
      simp only [Obj.types, List.mem_singleton] at tx
      rcases gx.2.2.2 with rfl | rfl
      · exact absurd (hty.symm.trans tx) (types_disj_tc _ ty).1
      · exact absurd (hty.symm.trans tx) (types_disj_tc _ ty).2
    | g g' =>
      simp only [Obj.types, List.mem_singleton] at tx
      rcases gx.2.2.2 with rfl | rfl
      · exact absurd (hty.symm.trans tx) (types_disj_gc _ ty).1
      · exact absurd (hty.symm.trans tx) (types_disj_gc _ ty).2
    | c T' c' =>
      simp only [Obj.types, List.mem_singleton] at tx ty
      have hT : T = T' := tx.symm.trans (hty.trans ty)
      subst hT
      have e1 := decClauseNode_enc hcf root c T F D root gx.1 gx.2.1 gx.2.2.1 fx
      have e2 := decClauseNode_enc hcf root c' T F D root gy.1 gy.2.1 gy.2.2.1 fy
      simp only [Obj.id] at he
      rw [he, e2] at e1
      cases e1; rfl
end I


section C
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

/-- Every object below `x` is one a decoder reads, no taller than `x`. -/
def Closed (H : Bytes → Bytes) (h : Id) (q : Program) (ls : List Local) (D k : Nat) (L : List Obj) : Prop :=
  ∀ y ∈ L, y.nv ∧ y.ht ≤ k ∧ y.Good H h q ls D

theorem Closed.app {D k : Nat} {L1 L2 : List Obj} (h1 : Closed H h q ls D k L1) (h2 : Closed H h q ls D k L2) :
    Closed H h q ls D k (L1 ++ L2) := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact h1 y hy
  · exact h2 y hy

theorem Closed.mono {D k k' : Nat} {L : List Obj} (hc : Closed H h q ls D k L) (hk : k ≤ k') :
    Closed H h q ls D k' L := fun y hy => ⟨(hc y hy).1, Nat.le_trans (hc y hy).2.1 hk, (hc y hy).2.2⟩

theorem Closed.cons {D k : Nat} {x : Obj} {L : List Obj} (hx : x.nv) (hxk : x.ht ≤ k) (gx : x.Good H h q ls D)
    (hc : Closed H h q ls D k L) : Closed H h q ls D k (x :: L) := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨hx, hxk, gx⟩
  · exact hc y hy

theorem Closed.nil {D k : Nat} : Closed H h q ls D k [] := fun _ h => by cases h

mutual
theorem descT_closed : ∀ (t : Term) {D : Nat}, (Obj.t t).Good H h q ls D → Closed H h q ls D t.ht (descT t)
  | .var i, D, g => Closed.cons trivial (Nat.le_refl _) g Closed.nil
  | .const x, D, g => Closed.cons trivial (Nat.le_refl _) g Closed.nil
  | .val _, D, _ => Closed.nil
  | .app f args, D, g => by
    have g' := g
    obtain ⟨hs, hok⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Term.ok]⟩
    simp only [Term.ok, Bool.and_eq_true] at hok
    simp only [termNs] at hs
    refine Closed.cons trivial (Nat.le_refl _) g' ?_
    refine (descTL_closed args (Sub.cons hs).2 (Term.okL_mono args (Nat.le_succ d) hok.2)).mono ?_
    simp only [Obj.ht, Term.ht]; omega
  | .lam b u, D, g => by
    have g' := g
    obtain ⟨hs, hok⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Term.ok]⟩
    simp only [Term.ok, Bool.and_eq_true] at hok
    simp only [termNs] at hs
    refine Closed.cons trivial (Nat.le_refl _) g' ?_
    refine (descT_closed u ⟨(Sub.app (Sub.cons hs).2).2, Term.ok_mono u (Nat.le_succ d) hok.2⟩).mono ?_
    simp only [Obj.ht, Term.ht]; omega
theorem descTL_closed : ∀ (ts : List Term) {D : Nat}, Sub H h q ls (termNsL H h ts) → ts.all (Term.ok D) = true →
    Closed H h q ls D (Term.htL ts) (descTL ts)
  | [], _, _, _ => Closed.nil
  | t :: ts, D, hs, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    simp only [termNsL] at hs
    simp only [descTL, Term.htL]
    exact Closed.app ((descT_closed t ⟨(Sub.app hs).1, hok.1⟩).mono (Nat.le_max_left _ _))
      ((descTL_closed ts (Sub.app hs).2 hok.2).mono (Nat.le_max_right _ _))
end


mutual
theorem descG_closed : ∀ (gl : Goal) {D : Nat}, (Obj.g gl).Good H h q ls D → Closed H h q ls D gl.ht (descG gl)
  | .match_ m, D, g => Closed.cons trivial (Nat.le_refl _) g Closed.nil
  | .call p args, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs, callNs] at hs
    refine Closed.cons trivial (Nat.le_refl _) g' ?_
    refine (descTL_closed args (Sub.cons hs).2 (Term.okL_mono args (Nat.le_succ d) hok.2)).mono ?_
    simp only [Obj.ht, Goal.ht]; omega
  | .or l r, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    refine Closed.cons trivial (Nat.le_refl _) g' ?_
    have hs' := (Sub.cons (Sub.cons (Sub.cons hs).2).2).2
    refine Closed.app ((descGL_closed l (Sub.app hs').1 (Goal.okL_mono l (Nat.le_succ d) hok.1.2) hsub.1).mono ?_)
      ((descGL_closed r (Sub.app hs').2 (Goal.okL_mono r (Nat.le_succ d) hok.2) hsub.2).mono ?_)
    · simp only [Obj.ht, Goal.ht]; omega
    · simp only [Obj.ht, Goal.ht]; omega
  | .not b, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    refine Closed.cons trivial (Nat.le_refl _) g' ?_
    refine (descGL_closed b ((Sub.cons hs).2) (Goal.okL_mono b (Nat.le_succ d) hok.2) hsub).mono ?_
    simp only [Obj.ht, Goal.ht]; omega
  | .pi x b, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    refine Closed.cons trivial (Nat.le_refl _) g' ?_
    refine (descGL_closed b ((Sub.app (Sub.cons hs).2).2) (Goal.okL_mono b (Nat.le_succ d) hok.2) hsub).mono ?_
    simp only [Obj.ht, Goal.ht]; omega
  | .sigma x b, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    refine Closed.cons trivial (Nat.le_refl _) g' ?_
    refine (descGL_closed b ((Sub.app (Sub.cons hs).2).2) (Goal.okL_mono b (Nat.le_succ d) hok.2) hsub).mono ?_
    simp only [Obj.ht, Goal.ht]; omega
  | .hyp a b, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    refine Closed.cons trivial (Nat.le_refl _) g' ?_
    have hs' := (Sub.cons hs).2
    refine Closed.app ((descCL_closed a (Sub.app hs').1 (Clause.okL_mono a (Nat.le_succ d) hok.1.2) hsub.1).mono ?_)
      ((descGL_closed b (Sub.app hs').2 (Goal.okL_mono b (Nat.le_succ d) hok.2) hsub.2).mono ?_)
    · simp only [Obj.ht, Goal.ht]; omega
    · simp only [Obj.ht, Goal.ht]; omega
  | .within s b, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    refine Closed.cons trivial (Nat.le_refl _) g' ?_
    refine (descGL_closed b ((Sub.app (Sub.cons hs).2).2) (Goal.okL_mono b (Nat.le_succ d) hok.2) hsub).mono ?_
    simp only [Obj.ht, Goal.ht]; omega
theorem descGL_closed : ∀ (b : List Goal) {D : Nat}, Sub H h q ls (goalNsL H h b) → Goal.okL H h ls D b = true →
    Goal.subtypesOkL b = true → Closed H h q ls D (Goal.htL b) (descGL b)
  | [], _, _, _, _ => Closed.nil
  | g :: gs, D, hs, hok, hsub => by
    simp only [Goal.okL, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOkL, Bool.and_eq_true] at hsub
    simp only [goalNsL] at hs
    simp only [descGL, Goal.htL]
    exact Closed.app ((descG_closed g ⟨(Sub.app hs).1, hok.1, hsub.1⟩).mono (Nat.le_max_left _ _))
      ((descGL_closed gs (Sub.app hs).2 hok.2 hsub.2).mono (Nat.le_max_right _ _))
theorem descC_closed : ∀ (c : Clause) (T : Id) {D : Nat}, (Obj.c T c).Good H h q ls D →
    Closed H h q ls D c.ht (descC T c)
  | .mk p args body, T, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub, hT⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [ClDec]⟩
    simp only [ClDec, Bool.and_eq_true] at hok
    simp only [Clause.subtypesOk] at hsub
    simp only [clauseNs, callNs] at hs
    refine Closed.cons trivial (Nat.le_refl _) g' ?_
    have hs' := (Sub.cons hs).2
    refine Closed.app ((descTL_closed args (Sub.cons (Sub.app hs').1).2 (Term.okL_mono args (Nat.le_succ d) hok.1)).mono ?_)
      ((descGL_closed body (Sub.app hs').2 (Goal.okL_mono body (Nat.le_succ d) hok.2) hsub).mono ?_)
    · simp only [Obj.ht, Clause.ht]; omega
    · simp only [Obj.ht, Clause.ht]; omega
theorem descCL_closed : ∀ (a : List Clause) {D : Nat}, Sub H h q ls (clauseNsL H h Q.HypClause a) →
    Clause.okL H h ls D a = true → Clause.subtypesOkL a = true → Closed H h q ls D (Clause.htL a) (descCL a)
  | [], _, _, _, _ => Closed.nil
  | c :: cs, D, hs, hok, hsub => by
    simp only [Clause.okL, Bool.and_eq_true] at hok
    simp only [Clause.subtypesOkL, Bool.and_eq_true] at hsub
    simp only [clauseNsL] at hs
    simp only [descCL, Clause.htL]
    exact Closed.app ((descC_closed c Q.HypClause ⟨(Sub.app hs).1, clDec_of_ok hok.1, hsub.1, Or.inr rfl⟩).mono
        (Nat.le_max_left _ _))
      ((descCL_closed cs (Sub.app hs).2 hok.2 hsub.2).mono (Nat.le_max_right _ _))
end


/-- The number of distinct ids of a list of objects. -/
def cardO (H : Bytes → Bytes) (h : Id) (L : List Obj) : Nat := ((L.map (Obj.id H h)).eraseDups.length)

theorem cardO_l (L1 L2 : List Obj) : cardO H h L1 ≤ cardO H h (L1 ++ L2) :=
  card_mono fun a ha => by rw [List.map_append]; exact List.mem_append_left _ ha
theorem cardO_r (L1 L2 : List Obj) : cardO H h L2 ≤ cardO H h (L1 ++ L2) :=
  card_mono fun a ha => by rw [List.map_append]; exact List.mem_append_right _ ha

theorem card_finish (hcf : CollisionFree H h q ls) {D k : Nat} {x : Obj} {L : List Obj}
    (gx : x.Good H h q ls D) (hx : x.nv) (hk : x.ht = k + 1) (hc : Closed H h q ls D k L) (hn : k ≤ cardO H h L + 1) :
    x.ht ≤ cardO H h (x :: L) + 1 := by
  have hnot : x.id H h ∉ L.map (Obj.id H h) := by
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    obtain ⟨ny, hty, gy⟩ := hc y hy
    have := obj_inj hcf ⟨0⟩ ny hx gy gx he
    subst this; omega
  unfold cardO
  rw [List.map_cons, card_cons hnot]
  unfold cardO at hn
  omega

theorem two {k1 k2 : Nat} {L1 L2 : List Obj} (h1 : k1 ≤ cardO H h L1 + 1) (h2 : k2 ≤ cardO H h L2 + 1) :
    max k1 k2 ≤ cardO H h (L1 ++ L2) + 1 := by
  have := cardO_l (H := H) (h := h) L1 L2
  have := cardO_r (H := H) (h := h) L1 L2
  omega

mutual
theorem cntT (hcf : CollisionFree H h q ls) : ∀ (t : Term) {D : Nat}, (Obj.t t).Good H h q ls D →
    t.ht ≤ cardO H h (descT t) + 1
  | .var i, D, g => by simp only [Term.ht]; omega
  | .const x, D, g => by simp only [Term.ht]; omega
  | .val _, D, g => by simp only [Term.ht]; omega
  | .app f args, D, g => by
    have g' := g
    obtain ⟨hs, hok⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Term.ok]⟩
    simp only [Term.ok, Bool.and_eq_true] at hok
    simp only [termNs] at hs
    have ho := Term.okL_mono args (Nat.le_succ d) hok.2
    exact card_finish hcf g' trivial (by simp only [Obj.ht, Term.ht]) (descTL_closed args (Sub.cons hs).2 ho)
      (cntTL hcf args (Sub.cons hs).2 ho)
  | .lam b u, D, g => by
    have g' := g
    obtain ⟨hs, hok⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Term.ok]⟩
    simp only [Term.ok, Bool.and_eq_true] at hok
    simp only [termNs] at hs
    have gu : (Obj.t u).Good H h q ls (d + 1) := ⟨(Sub.app (Sub.cons hs).2).2, Term.ok_mono u (Nat.le_succ d) hok.2⟩
    exact card_finish hcf g' trivial (by simp only [Obj.ht, Term.ht]) (descT_closed u gu) (cntT hcf u gu)
theorem cntTL (hcf : CollisionFree H h q ls) : ∀ (ts : List Term) {D : Nat}, Sub H h q ls (termNsL H h ts) →
    ts.all (Term.ok D) = true → Term.htL ts ≤ cardO H h (descTL ts) + 1
  | [], _, _, _ => by simp [Term.htL]
  | t :: ts, D, hs, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    simp only [termNsL] at hs
    simp only [descTL, Term.htL]
    exact two (cntT hcf t ⟨(Sub.app hs).1, hok.1⟩) (cntTL hcf ts (Sub.app hs).2 hok.2)
end


mutual
theorem cntG (hcf : CollisionFree H h q ls) : ∀ (gl : Goal) {D : Nat}, (Obj.g gl).Good H h q ls D →
    gl.ht ≤ cardO H h (descG gl) + 1
  | .match_ m, D, g => by simp only [Goal.ht]; omega
  | .call p args, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs, callNs] at hs
    have ho := Term.okL_mono args (Nat.le_succ d) hok.2
    exact card_finish hcf g' trivial (by simp only [Obj.ht, Goal.ht]) (descTL_closed args (Sub.cons hs).2 ho)
      (cntTL hcf args (Sub.cons hs).2 ho)
  | .or l r, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    have hs' := (Sub.cons (Sub.cons (Sub.cons hs).2).2).2
    have hl := Goal.okL_mono l (Nat.le_succ d) hok.1.2
    have hr := Goal.okL_mono r (Nat.le_succ d) hok.2
    exact card_finish hcf g' trivial (by simp only [Obj.ht, Goal.ht])
      (Closed.app ((descGL_closed l (Sub.app hs').1 hl hsub.1).mono (Nat.le_max_left _ _))
        ((descGL_closed r (Sub.app hs').2 hr hsub.2).mono (Nat.le_max_right _ _)))
      (two (cntGL hcf l (Sub.app hs').1 hl hsub.1) (cntGL hcf r (Sub.app hs').2 hr hsub.2))
  | .not b, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    have hb := Goal.okL_mono b (Nat.le_succ d) hok.2
    exact card_finish hcf g' trivial (by simp only [Obj.ht, Goal.ht]) (descGL_closed b ((Sub.cons hs).2) hb hsub)
      (cntGL hcf b ((Sub.cons hs).2) hb hsub)
  | .pi x b, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    have hb := Goal.okL_mono b (Nat.le_succ d) hok.2
    exact card_finish hcf g' trivial (by simp only [Obj.ht, Goal.ht]) (descGL_closed b ((Sub.app (Sub.cons hs).2).2) hb hsub)
      (cntGL hcf b ((Sub.app (Sub.cons hs).2).2) hb hsub)
  | .sigma x b, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    have hb := Goal.okL_mono b (Nat.le_succ d) hok.2
    exact card_finish hcf g' trivial (by simp only [Obj.ht, Goal.ht]) (descGL_closed b ((Sub.app (Sub.cons hs).2).2) hb hsub)
      (cntGL hcf b ((Sub.app (Sub.cons hs).2).2) hb hsub)
  | .hyp a b, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    have hs' := (Sub.cons hs).2
    have ha := Clause.okL_mono a (Nat.le_succ d) hok.1.2
    have hb := Goal.okL_mono b (Nat.le_succ d) hok.2
    exact card_finish hcf g' trivial (by simp only [Obj.ht, Goal.ht])
      (Closed.app ((descCL_closed a (Sub.app hs').1 ha hsub.1).mono (Nat.le_max_left _ _))
        ((descGL_closed b (Sub.app hs').2 hb hsub.2).mono (Nat.le_max_right _ _)))
      (two (cntCL hcf a (Sub.app hs').1 ha hsub.1) (cntGL hcf b (Sub.app hs').2 hb hsub.2))
  | .within s b, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [Goal.ok]⟩
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [goalNs] at hs
    have hb := Goal.okL_mono b (Nat.le_succ d) hok.2
    exact card_finish hcf g' trivial (by simp only [Obj.ht, Goal.ht]) (descGL_closed b ((Sub.app (Sub.cons hs).2).2) hb hsub)
      (cntGL hcf b ((Sub.app (Sub.cons hs).2).2) hb hsub)
theorem cntGL (hcf : CollisionFree H h q ls) : ∀ (b : List Goal) {D : Nat}, Sub H h q ls (goalNsL H h b) →
    Goal.okL H h ls D b = true → Goal.subtypesOkL b = true → Goal.htL b ≤ cardO H h (descGL b) + 1
  | [], _, _, _, _ => by simp [Goal.htL]
  | g :: gs, D, hs, hok, hsub => by
    simp only [Goal.okL, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOkL, Bool.and_eq_true] at hsub
    simp only [goalNsL] at hs
    simp only [descGL, Goal.htL]
    exact two (cntG hcf g ⟨(Sub.app hs).1, hok.1, hsub.1⟩) (cntGL hcf gs (Sub.app hs).2 hok.2 hsub.2)
theorem cntC (hcf : CollisionFree H h q ls) : ∀ (c : Clause) (T : Id) {D : Nat}, (Obj.c T c).Good H h q ls D →
    c.ht ≤ cardO H h (descC T c) + 1
  | .mk p args body, T, D, g => by
    have g' := g
    obtain ⟨hs, hok, hsub, hT⟩ := g
    obtain ⟨d, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by cases D <;> simp_all [ClDec]⟩
    simp only [ClDec, Bool.and_eq_true] at hok
    simp only [Clause.subtypesOk] at hsub
    simp only [clauseNs, callNs] at hs
    have hs' := (Sub.cons hs).2
    have ha := Term.okL_mono args (Nat.le_succ d) hok.1
    have hb := Goal.okL_mono body (Nat.le_succ d) hok.2
    exact card_finish hcf g' trivial (by simp only [Obj.ht, Clause.ht])
      (Closed.app ((descTL_closed args (Sub.cons (Sub.app hs').1).2 ha).mono (Nat.le_max_left _ _))
        ((descGL_closed body (Sub.app hs').2 hb hsub).mono (Nat.le_max_right _ _)))
      (two (cntTL hcf args (Sub.cons (Sub.app hs').1).2 ha) (cntGL hcf body (Sub.app hs').2 hb hsub))
theorem cntCL (hcf : CollisionFree H h q ls) : ∀ (a : List Clause) {D : Nat}, Sub H h q ls (clauseNsL H h Q.HypClause a) →
    Clause.okL H h ls D a = true → Clause.subtypesOkL a = true → Clause.htL a ≤ cardO H h (descCL a) + 1
  | [], _, _, _, _ => by simp [Clause.htL]
  | c :: cs, D, hs, hok, hsub => by
    simp only [Clause.okL, Bool.and_eq_true] at hok
    simp only [Clause.subtypesOkL, Bool.and_eq_true] at hsub
    simp only [clauseNsL] at hs
    simp only [descCL, Clause.htL]
    exact two (cntC hcf c Q.HypClause ⟨(Sub.app hs).1, clDec_of_ok hok.1, hsub.1, Or.inr rfl⟩)
      (cntCL hcf cs (Sub.app hs).2 hok.2 hsub.2)
end


theorem obj_id_mem {D : Nat} {y : Obj} (hy : y.nv) (gy : y.Good H h q ls D) :
    y.id H h ∈ ((encode H h q ls).map toElement).map (·.id) := by
  obtain ⟨n, hn, hid, -⟩ := Obj.head H h y hy
  have sn : n ∈ encodeNodes H h q ls := by
    cases y <;> simp only [Obj.Good] at gy <;> exact gy.1 _ hn
  have ha : (atomOf H h n, n.2) ∈ encodeItems H h q ls :=
    List.mem_flatMap.2 ⟨n, sn, by simp [nodeKs, atomOf]⟩
  refine List.mem_map.2 ⟨toElement (atomOf H h n), List.mem_map.2 ⟨_, mem_encode.2 ⟨_, ha, rfl⟩, rfl⟩, ?_⟩
  rw [← hid]; rfl

/-- The fuel bound: a clause the encoding emits is no taller than its graph. -/
theorem clause_ht_le (hcf : CollisionFree H h q ls) {D : Nat} {c : Clause} {T : Id}
    (gc : (Obj.c T c).Good H h q ls D) : c.ht ≤ ((encode H h q ls).map toElement).length + 1 := by
  have h1 := cntC hcf c T gc
  have hcl : Closed H h q ls D c.ht (descC T c) := descC_closed c T gc
  have h2 : cardO H h (descC T c) ≤ (((encode H h q ls).map toElement).map (·.id)).length :=
    card_le fun a ha => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      exact obj_id_mem (hcl y hy).1 (hcl y hy).2.2
  rw [List.length_map] at h2
  omega

end C
/-! Symbols -/

theorem fromUTF8_toByteArray (s : String) : String.fromUTF8? s.toByteArray = some s := by
  unfold String.fromUTF8?
  rw [dite_eq_left_of_eq_true (eq_true s.isValidUTF8)]
  rfl
theorem bsize_eq (bs : ByteArray) : bs.size = bs.data.toList.length := by
  cases bs; simp [ByteArray.size]
theorem toList_loop (bs : ByteArray) : ∀ (n i : Nat) (r : List UInt8), bs.size - i = n →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, hn => by
    unfold ByteArray.toList.loop
    have h1 : ¬ i < bs.size := by omega
    have h2 : bs.data.toList.length ≤ i := by rw [← bsize_eq]; omega
    simp only [h1, ↓reduceIte, List.drop_eq_nil_of_le h2, List.append_nil]
  | n + 1, i, r, hn => by
    unfold ByteArray.toList.loop
    have hi : i < bs.size := by omega
    have hi' : i < bs.data.toList.length := by rw [← bsize_eq]; exact hi
    simp only [hi, ↓reduceIte]
    rw [toList_loop bs n (i + 1) _ (by omega), List.drop_eq_getElem_cons hi']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    cases bs
    simp only [ByteArray.get!]
    exact getElem!_pos _ _ (by simpa [ByteArray.size] using hi)
theorem bytes_rt (b : ByteArray) : (⟨b.toList.toArray⟩ : ByteArray) = b := by
  have : b.toList = b.data.toList := by
    unfold ByteArray.toList; rw [toList_loop b _ 0 [] rfl]; simp
  rw [this]

/-! Locals -/

set_option maxHeartbeats 100000 in
theorem strOf_strV (x : Id) (s : String) : strOf x (.val (strV s)) = .ok s := by
  simp only [strOf, strV, String.toUTF8_eq_toByteArray]
  rw [bytes_rt, fromUTF8_toByteArray]
  simp only [beq_self_eq_true, ↓reduceIte]; rfl

/-- No node of a clause is a local's. -/
def NT (L : List Node) : Prop := ∀ n ∈ L, n.1 ≠ Q.Pred ∧ n.1 ≠ Q.Sym

theorem NT.nil : NT [] := fun _ h => by cases h
theorem NT.app {L1 L2 : List Node} (h1 : NT L1) (h2 : NT L2) : NT (L1 ++ L2) := by
  intro n hn; rcases List.mem_append.1 hn with hn | hn
  · exact h1 n hn
  · exact h2 n hn
theorem NT.cons {t : Id} {es : List KeyEntry} {L : List Node} (h1 : t ≠ Q.Pred ∧ t ≠ Q.Sym) (h2 : NT L) :
    NT ((t, es) :: L) := by
  intro m hm; rcases List.mem_cons.1 hm with rfl | hm
  · exact h1
  · exact h2 m hm

theorem NT.varNs (i : Nat) : NT (varNs i) := NT.cons (by decide) NT.nil
theorem NT.constNs (x : Id) : NT (constNs x) := NT.cons (by decide) NT.nil
theorem NT.slotNs : ∀ s : Slot, NT (slotNs s)
  | .var i => NT.varNs i
  | .const x => NT.constNs x
  | .val _ => NT.nil
theorem NT.optSlotNs : ∀ s : Option Slot, NT (optSlotNs s)
  | some s => NT.slotNs s
  | none => NT.nil

section
variable (H : Bytes → Bytes) (h : Id)
mutual
theorem NT.termNs : ∀ t : Term, NT (termNs H h t)
  | .var i => NT.varNs i
  | .const x => NT.constNs x
  | .val _ => NT.nil
  | .app f args => NT.cons (by decide) (NT.termNsL args)
  | .lam b t => NT.cons (by decide) (NT.app (NT.varNs b) (NT.termNs t))
theorem NT.termNsL : ∀ ts : List Term, NT (termNsL H h ts)
  | [] => NT.nil
  | t :: ts => NT.app (NT.termNs t) (NT.termNsL ts)
end

theorem NT.callNs (p : Id) (args : List Term) : NT (callNs H h p args) :=
  NT.cons (by decide) (NT.termNsL H h args)

mutual
theorem NT.goalNs : ∀ g : Goal, NT (goalNs H h g)
  | .match_ m => NT.cons (by decide) (NT.app (NT.app (NT.app (NT.app (NT.optSlotNs _) (NT.optSlotNs _))
      (NT.optSlotNs _)) (NT.optSlotNs _)) (NT.optSlotNs _))
  | .call p args => NT.callNs H h p args
  | .or l r => NT.cons (by decide) (NT.cons (by decide) (NT.cons (by decide) (NT.app (NT.goalNsL l) (NT.goalNsL r))))
  | .not b => NT.cons (by decide) (NT.goalNsL b)
  | .pi x b => NT.cons (by decide) (NT.app (NT.varNs x) (NT.goalNsL b))
  | .sigma x b => NT.cons (by decide) (NT.app (NT.varNs x) (NT.goalNsL b))
  | .hyp a b => NT.cons (by decide) (NT.app (NT.clauseNsL Q.HypClause (by decide) a) (NT.goalNsL b))
  | .within s b => NT.cons (by decide) (NT.app (NT.slotNs s) (NT.goalNsL b))
theorem NT.goalNsL : ∀ b : List Goal, NT (goalNsL H h b)
  | [] => NT.nil
  | g :: gs => NT.app (NT.goalNs g) (NT.goalNsL gs)
theorem NT.clauseNs (T : Id) (hT : T ≠ Q.Pred ∧ T ≠ Q.Sym) : ∀ c : Clause, NT (clauseNs H h T c)
  | .mk p args body => NT.cons hT (NT.app (NT.callNs H h p args) (NT.goalNsL body))
theorem NT.clauseNsL (T : Id) (hT : T ≠ Q.Pred ∧ T ≠ Q.Sym) : ∀ cs : List Clause, NT (clauseNsL H h T cs)
  | [] => NT.nil
  | c :: cs => NT.app (NT.clauseNs T hT c) (NT.clauseNsL T hT cs)
end
end


section L
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

theorem localNode_mem {l : Local} (hl : l ∈ ls) {n : Node} (hn : n ∈ localNs l) : n ∈ encodeNodes H h q ls :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, hn⟩))

theorem atom_mem {n : Node} (hn : n ∈ encodeNodes H h q ls) : (atomOf H h n, n.2) ∈ encodeItems H h q ls :=
  List.mem_flatMap.2 ⟨n, hn, by simp [nodeKs, atomOf]⟩

set_option maxHeartbeats 400000 in
theorem rl_in (hcf : CollisionFree H h q ls) {l : Local} (hl : l ∈ ls) :
    readLocal H h ((encode H h q ls).map toElement) (localId H h l) = .ok (some l) := by
  cases l with
  | pred n k =>
    have hn := localNode_mem (H := H) (h := h) (q := q) hl (n := (Q.Pred, [⟨Q.symbol, .val (strV n), []⟩,
      ⟨Q.arity, .val (.int k), []⟩])) (by simp [localNs])
    have ha := atom_mem hn
    have hf := findEl_g hcf ha
    obtain ⟨es', hr, hpe⟩ := readNode_enc hcf hn (p := localId H h (.pred n k)) (ts := [Q.Pred, Q.Sym]) (by simp)
    have h1 := one_enc (x := localId H h (.pred n k)) (T := Q.symbol) (o := .val (strV n)) hpe
      (by simp (config := { decide := true }) only [ofType_cons_eq, ofType_cons_ne, ofType_nil'])
    have h2 := one_enc (x := localId H h (.pred n k)) (T := Q.arity) (o := .val (.int k)) hpe
      (by simp (config := { decide := true }) only [ofType_cons_eq, ofType_cons_ne, ofType_nil'])
    unfold readLocal
    rw [show localId H h (.pred n k) = (atomOf H h (Q.Pred, [⟨Q.symbol, .val (strV n), []⟩,
      ⟨Q.arity, .val (.int k), []⟩])).id from rfl, hf]
    rw [show (atomOf H h (Q.Pred, [⟨Q.symbol, .val (strV n), []⟩, ⟨Q.arity, .val (.int k), []⟩])).id =
      localId H h (.pred n k) from rfl]
    simp (config := { decide := true }) only [toElement, atomOf, beq_self_eq_true, Option.isNone_none,
      Bool.true_and, Bool.true_or, ↓reduceIte]
    have hr' : readNode H h ((encode H h q ls).map toElement) (localId H h (.pred n k)) (localId H h (.pred n k))
      [Q.Pred, Q.Sym] = .ok (Q.Pred, es') := hr
    rw [hr']
    simp only [bind, Except.bind, h1, strOf_strV, beq_self_eq_true, ↓reduceIte, h2, natOf_int, pure, Except.pure]
  | sym n =>
    have hn := localNode_mem (H := H) (h := h) (q := q) hl (n := (Q.Sym, [⟨Q.symbol, .val (strV n), []⟩]))
      (by simp [localNs])
    have ha := atom_mem hn
    have hf := findEl_g hcf ha
    obtain ⟨es', hr, hpe⟩ := readNode_enc hcf hn (p := localId H h (.sym n)) (ts := [Q.Pred, Q.Sym]) (by simp)
    have h1 := one_enc (x := localId H h (.sym n)) (T := Q.symbol) (o := .val (strV n)) hpe
      (by simp (config := { decide := true }) only [ofType_cons_eq, ofType_cons_ne, ofType_nil'])
    unfold readLocal
    rw [show localId H h (.sym n) = (atomOf H h (Q.Sym, [⟨Q.symbol, .val (strV n), []⟩])).id from rfl, hf]
    rw [show (atomOf H h (Q.Sym, [⟨Q.symbol, .val (strV n), []⟩])).id = localId H h (.sym n) from rfl]
    simp (config := { decide := true }) only [toElement, atomOf, beq_self_eq_true, Option.isNone_none,
      Bool.true_and, Bool.or_true, ↓reduceIte]
    have hr' : readNode H h ((encode H h q ls).map toElement) (localId H h (.sym n)) (localId H h (.sym n))
      [Q.Pred, Q.Sym] = .ok (Q.Sym, es') := hr
    rw [hr']
    simp (config := { decide := true }) only [bind, Except.bind, h1, strOf_strV, ↓reduceIte, pure, Except.pure]


theorem localNs_id {l : Local} {n : Node} (hn : n ∈ localNs l) : contentId H h n.1 n.2 = localId H h l := by
  cases l <;> simp only [localNs, List.mem_singleton] at hn <;> subst hn <;> rfl

set_option maxHeartbeats 400000 in
theorem rl_out {x : Id} (hx : ∀ l ∈ ls, localId H h l ≠ x) :
    readLocal H h ((encode H h q ls).map toElement) x = .ok none := by
  unfold readLocal
  split
  · rename_i e he
    unfold findEl at he
    have hmem := List.mem_of_find?_eq_some he
    have hid0 := List.find?_some he
    have hid : e.id = x := beq_iff_eq.1 hid0
    split
    · rename_i hc
      exfalso
      obtain ⟨a, ha, rfl⟩ := mem_g hmem
      simp only [toElement, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
      rcases items_struct a ha with ⟨n, hn, rfl⟩ | ⟨p, -, k, -, rfl⟩
      · simp only [atomOf] at hc hid
        simp only [encodeNodes, List.mem_cons, List.mem_append] at hn
        rcases hn with rfl | hn | hn
        · rcases hc.2 with hc | hc
          · exact (by decide : Q.Program ≠ Q.Pred) hc
          · exact (by decide : Q.Program ≠ Q.Sym) hc
        · obtain ⟨h1, h2⟩ := NT.clauseNsL H h Q.Clause (by decide) q.clauses n hn
          rcases hc.2 with hc | hc
          · exact h1 hc
          · exact h2 hc
        · obtain ⟨l, hl, hnl⟩ := List.mem_flatMap.1 hn
          exact hx l hl ((localNs_id hnl).symm.trans hid)
      · simp [linkOf] at hc
    · rfl
  · rfl

end L
/-! The walk and the whole-program checks -/

theorem filterMapM_ok {ε α β} {R : α → Except ε (Option β)} {φ : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, R x = .ok (φ x)) → xs.filterMapM R = .ok (xs.filterMap φ)
  | [], _ => rfl
  | x :: xs, hR => by
    rw [List.filterMapM_cons, hR x (List.mem_cons_self ..),
      filterMapM_ok (fun y hy => hR y (List.mem_cons_of_mem _ hy))]
    cases hφ : φ x <;> simp only [List.filterMap_cons, hφ] <;> rfl

theorem eraseDups_filter {α} [BEq α] [LawfulBEq α] (P : α → Bool) :
    ∀ (n : Nat) (L : List α), L.length ≤ n → (L.filter P).eraseDups = L.eraseDups.filter P
  | 0, [], _ => rfl
  | n, [], _ => rfl
  | n + 1, a :: as, hl => by
    have ih := eraseDups_filter P n (as.filter fun b => !b == a)
      (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
    rw [List.eraseDups_cons]
    cases hp : P a
    · rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_neg (by simp [hp]), ← ih]
      congr 1
      rw [List.filter_filter]
      apply List.filter_congr
      intro b _
      cases hb : P b
      · simp
      · have : b ≠ a := fun e => by subst e; rw [hp] at hb; cases hb
        simp [this]
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hp, List.eraseDups_cons, ← ih]
      rw [List.filter_filter, List.filter_filter]
      congr 2
      apply List.filter_congr
      intro b _
      exact Bool.and_comm _ _
  | 0, _ :: _, hl => by simp at hl

theorem filterMap_filter_none {α β} {φ : α → Option β} {P : α → Bool} (h : ∀ x, P x = false → φ x = none) :
    ∀ L : List α, (L.filter P).filterMap φ = L.filterMap φ
  | [] => rfl
  | a :: as => by
    cases hp : P a
    · rw [List.filter_cons_of_neg (by simp [hp]), List.filterMap_cons, h a hp, filterMap_filter_none h as]
    · rw [List.filter_cons_of_pos hp, List.filterMap_cons, List.filterMap_cons, filterMap_filter_none h as]

theorem inj_of_nodup_map {α β} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => by cases ha
  | c :: l, hn, a, ha, b, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact h1.trans h2.symm
    · subst h1; exact absurd ⟨b, h2, he.symm⟩ hn.1
    · subst h2; exact absurd ⟨a, h1, he⟩ hn.1
    · exact inj_of_nodup_map hn.2 a h1 b h2 he


theorem filterMap_self {α} {f : α → Option α} : ∀ {l : List α}, (∀ a ∈ l, f a = some a) → l.filterMap f = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, h a (List.mem_cons_self ..), filterMap_self (fun b hb => h b (List.mem_cons_of_mem _ hb))]

section A
variable {ε : Type} {ls : List Local} {L : Local → Id}

theorem find_loc_of {x : Id} {l : Local} (hl : l ∈ ls) (hx : L l = x) :
    ∃ l', ls.find? (fun l => L l == x) = some l' ∧ l' ∈ ls ∧ L l' = x := by
  cases hf : ls.find? (fun l => L l == x) with
  | none =>
    have := List.find?_eq_none.1 hf l hl
    simp [hx] at this
  | some l' =>
    have h1 := List.find?_some hf
    exact ⟨l', rfl, List.mem_of_find?_eq_some hf, beq_iff_eq.1 h1⟩

theorem find_loc_none {x : Id} (hx : ∀ l ∈ ls, L l ≠ x) : ls.find? (fun l => L l == x) = none :=
  List.find?_eq_none.2 fun l hl h => hx l hl (beq_iff_eq.1 h)

theorem read_abs {R : Id → Except ε (Option Local)} (h1 : ∀ l ∈ ls, R (L l) = .ok (some l))
    (h2 : ∀ x, (∀ l ∈ ls, L l ≠ x) → R x = .ok none) (x : Id) : R x = .ok (ls.find? (fun l => L l == x)) := by
  by_cases hx : ∃ l ∈ ls, L l = x
  · obtain ⟨l, hl, hlx⟩ := hx
    obtain ⟨l', hf, hl', hx'⟩ := find_loc_of hl hlx
    rw [hf, ← hx']; exact h1 l' hl'
  · have hx' : ∀ l ∈ ls, L l ≠ x := fun l hl e => hx ⟨l, hl, e⟩
    rw [find_loc_none hx']; exact h2 x hx'

theorem locals_abs {refs : List Id} (hn : (ls.map L).Nodup)
    (he : (refs.filter fun x => (ls.map L).contains x).eraseDups = ls.map L) :
    refs.eraseDups.filterMap (fun x => ls.find? (fun l => L l == x)) = ls := by
  rw [← filterMap_filter_none (P := fun x => (ls.map L).contains x) (fun x hx => find_loc_none fun l hl e => by
    subst e; simp [List.contains_iff_mem] at hx; exact hx l hl rfl)]
  rw [← eraseDups_filter _ _ _ (Nat.le_refl _), he, List.filterMap_map]
  apply filterMap_self
  intro l hl
  obtain ⟨l', hf, hl', hx'⟩ := find_loc_of (x := L l) hl rfl
  simp only [Function.comp] at hf ⊢
  rw [hf, inj_of_nodup_map hn l' hl' l hl hx']
end A


section W
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

theorem localsOf_eq (hcf : CollisionFree H h q ls) (q' : Program) :
    localsOf H h ((encode H h q ls).map toElement) q' =
      .ok (q'.refs.eraseDups.filterMap fun x => ls.find? fun l => localId H h l == x) :=
  filterMapM_ok fun x _ => read_abs (fun l hl => rl_in hcf hl) (fun _ hx => rl_out hx) x

theorem localsOf_enc (hcf : CollisionFree H h q ls) (hlo : LocalsOk H h ls q) :
    localsOf H h ((encode H h q ls).map toElement) q = .ok ls := by
  rw [localsOf_eq hcf]
  simp only [LocalsOk, isLocalsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlo
  rw [locals_abs hlo.1.1.2 hlo.2]

theorem okL_mem {d : Nat} : ∀ {cs : List Clause} {c : Clause}, Clause.okL H h ls d cs = true → c ∈ cs →
    Clause.ok H h ls d c = true
  | [], _, _, hc => by cases hc
  | c' :: cs, c, h1, hc => by
    simp only [Clause.okL, Bool.and_eq_true] at h1
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h1.1
    · exact okL_mem h1.2 hc

theorem clDec_of_enc (henc : Encodable H h ls q) {c : Clause} (hc : c ∈ q.clauses) :
    ClDec H h ls (maxDepth + 1) c = true := by
  simp only [Encodable, isEncodable, Bool.and_eq_true] at henc
  obtain ⟨-, hif⟩ := henc
  split at hif
  · have := List.all_eq_true.1 hif c hc
    obtain ⟨p, args, body⟩ := c
    simp only [Bool.and_eq_true, Clause.body, Clause.args] at this
    simp only [ClDec, this.1, this.2, Bool.and_self]
  · exact clDec_of_ok (okL_mem hif hc)

theorem clauseNsL_sub {T : Id} : ∀ {cs : List Clause} {c : Clause}, c ∈ cs → ∀ n ∈ clauseNs H h T c,
    n ∈ clauseNsL H h T cs
  | [], _, hc, _, _ => by cases hc
  | c' :: cs, c, hc, n, hn => by
    simp only [clauseNsL]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (clauseNsL_sub hc n hn)

theorem clause_good (hg : Good H h ls q) {c : Clause} (hc : c ∈ q.clauses) :
    (Obj.c Q.Clause c).Good H h q ls (maxDepth + 1) := by
  refine ⟨fun n hn => List.mem_cons_of_mem _ (List.mem_append_left _ (clauseNsL_sub hc n hn)),
    clDec_of_enc hg.2.1 hc, (hg.1 c hc).2, Or.inl rfl⟩

set_option maxHeartbeats 400000 in
theorem decodeWalk_enc (hcf : CollisionFree H h q ls) (hg : Good H h ls q) :
    decodeWalk H h (rootId H h q) ((encode H h q ls).map toElement) = .ok q.clauses := by
  have hn : (Q.Program, (numbered q.clauses).map fun (c, n) => refAt Q.clause (clauseId H h c) n) ∈
      encodeNodes H h q ls := List.mem_cons_self ..
  have hf := findEl_g hcf (atom_mem hn)
  obtain ⟨es', hr, hpe⟩ := readNode_enc hcf hn (p := rootId H h q) (ts := [Q.Program]) (by simp)
  have hr' : readNode H h ((encode H h q ls).map toElement) (rootId H h q) (rootId H h q) [Q.Program] =
      .ok (Q.Program, es') := hr
  have hseq := seq_enc (x := rootId H h q) (T := Q.clause) hpe
    (os := q.clauses.map fun c => .ref (clauseId H h c))
    (by simp only [numbered]; rw [posEnts_zipIdx]; exact ofType_posEnts_eq)
  unfold decodeWalk
  rw [show rootId H h q = (atomOf H h (Q.Program, (numbered q.clauses).map fun (c, n) =>
    refAt Q.clause (clauseId H h c) n), ((numbered q.clauses).map fun (c, n) =>
    refAt Q.clause (clauseId H h c) n)).1.id from rfl, hf]
  rw [show (atomOf H h (Q.Program, (numbered q.clauses).map fun (c, n) =>
    refAt Q.clause (clauseId H h c) n), ((numbered q.clauses).map fun (c, n) =>
    refAt Q.clause (clauseId H h c) n)).1.id = rootId H h q from rfl]
  simp (config := { decide := true }) only [toElement, atomOf, beq_self_eq_true, Option.isNone_none,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [bind, Except.bind, Ctx.read, hr', hseq, pure, Except.pure]
  refine (mapM_map_ok (φ := fun c => c) fun c hc => ?_).trans (by rw [List.map_id'])
  simp only [refOf_ref]
  exact decClauseNode_enc hcf (rootId H h q) c Q.Clause _ _ (rootId H h q) (clause_good hg hc).1
      (clause_good hg hc).2.1 (clause_good hg hc).2.2.1 (clause_ht_le hcf (clause_good hg hc))


theorem find_none_of_all {α} {P : α → Bool} {l : List α} (h : ∀ a ∈ l, P a = false) : l.find? P = none :=
  List.find?_eq_none.2 fun a ha e => by rw [h a ha] at e; cases e

set_option maxHeartbeats 400000 in
theorem checkDecoded_enc {root : Id} {g : List Element} (hg : Good H h ls q) (hloc : localsOf H h g q = .ok ls) :
    checkDecoded H h root g q = .ok (q, ls) := by
  have hn : q.isNormal = true := (isNormal_iff q).2 hg.1
  unfold checkDecoded
  rw [find_none_of_all fun c hc => by
    have := List.all_eq_true.1 hn c hc
    simp [this]]
  simp only [hloc]
  have hsplit : (if adHoc q then none else q.clauses.find? fun c => !Clause.ok H h ls (maxDepth + 1) c) = none := by
    split
    · rfl
    · rename_i had
      have he := hg.2.1
      simp only [Encodable, isEncodable, Bool.and_eq_true, had, Bool.false_eq_true, ↓reduceIte] at he
      exact find_none_of_all fun c hc => by simp [okL_mem he.2 hc]
  rw [hsplit]
  have hall : (q.isNormal && isEncodable H h ls q && isLocalsOk H h ls q) = true := by
    simp only [hn, Bool.true_and, Bool.and_eq_true]
    exact ⟨hg.2.1, hg.2.2⟩
  simp only [hall, ↓reduceIte]

theorem decodeAll_enc (hcf : CollisionFree H h q ls) (hg : Good H h ls q) :
    decodeAll H h (rootId H h q) ((encode H h q ls).map toElement) = .ok (q, ls) := by
  unfold decodeAll
  rw [decodeWalk_enc hcf hg]
  show checkDecoded H h (rootId H h q) _ ⟨q.clauses⟩ = _
  exact checkDecoded_enc hg (localsOf_enc hcf hg.2.2)

end W
/-! ### Decode inverts encode (task 3.3) -/

section
variable {H : Bytes → Bytes} {h : Id} {ls : List Local} {q : Program}

-- @tg: verifies:: [[openspec:query-codec#Decode inverts encode]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Program and clause structure]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Goal blocks]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Match atoms]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Call atoms and argument positions]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Terms are nodes]] {level: proof}
theorem decode_encode : Good H h ls q → CollisionFree H h q ls →
    decode H h (rootId H h q) ((encode H h q ls).map toElement) = .ok q := fun hg hcf => by
  unfold decode; rw [decodeAll_enc hcf hg]; rfl

-- @tg: verifies:: [[openspec:query-codec#Program locals]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Predicates and function symbols]] {level: proof}
theorem decodeLocals_encode : Good H h ls q → CollisionFree H h q ls →
    decodeLocals H h (rootId H h q) ((encode H h q ls).map toElement) = .ok ls := fun hg hcf => by
  unfold decodeLocals; rw [decodeAll_enc hcf hg]; rfl

end

/-! ### Decoding one clause (task 3.3)

The locals of the one-clause program `⟨[c]⟩` are the locals of `q` that `c`
refers to; arities and heads agree on them, so `c` stays encodable. -/

section Sub
variable {ls : List Local} {L : Local → Id}

theorem phi_some {x : Id} {l : Local} (h : ls.find? (fun l => L l == x) = some l) : l ∈ ls ∧ L l = x := by
  have h0 := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.1 h0⟩

theorem phi_of (hn : (ls.map L).Nodup) {l : Local} (hl : l ∈ ls) : ls.find? (fun l' => L l' == L l) = some l := by
  obtain ⟨l', hf, hl', hx'⟩ := find_loc_of (L := L) hl rfl
  rw [hf, inj_of_nodup_map hn l' hl' l hl hx']

theorem mem_sub (hn : (ls.map L).Nodup) {R : List Id} {l : Local} :
    l ∈ R.eraseDups.filterMap (fun x => ls.find? fun l => L l == x) ↔ l ∈ ls ∧ L l ∈ R := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hf⟩
    obtain ⟨h1, h2⟩ := phi_some hf
    exact ⟨h1, h2 ▸ List.mem_eraseDups.1 hx⟩
  · rintro ⟨h1, h2⟩
    exact ⟨L l, List.mem_eraseDups.2 h2, phi_of hn h1⟩

theorem ids_sub (hn : (ls.map L).Nodup) (R : List Id) :
    (R.eraseDups.filterMap (fun x => ls.find? fun l => L l == x)).map L =
      (R.filter fun x => (ls.map L).contains x).eraseDups := by
  rw [List.map_filterMap, eraseDups_filter _ _ _ (Nat.le_refl _), ← List.filterMap_eq_filter]
  congr 1
  funext x
  cases hf : ls.find? (fun l => L l == x) with
  | none =>
    have : (ls.map L).contains x = false := by
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
      rw [phi_of hn hl] at hf; cases hf
    simp [Option.guard]
    intro l hl e; subst e; rw [phi_of hn hl] at hf; cases hf
  | some l =>
    obtain ⟨h1, h2⟩ := phi_some hf
    have : (ls.map L).contains x = true := List.contains_iff_mem.2 (List.mem_map.2 ⟨l, h1, h2⟩)
    simp [Option.guard, h2]
    exact ⟨l, h1, h2⟩

/-- `find?` agrees on two lists that hold the same `P`-elements, each at most once. -/
theorem find_agree {α} {P : α → Bool} {X Y : List α} (hXY : ∀ a, P a = true → (a ∈ X ↔ a ∈ Y))
    (uY : ∀ a ∈ Y, ∀ b ∈ Y, P a = true → P b = true → a = b) : X.find? P = Y.find? P := by
  cases hx : X.find? P with
  | some a =>
    have ha := List.mem_of_find?_eq_some hx
    have hp := List.find?_some hx
    cases hy : Y.find? P with
    | some b =>
      have hb := List.mem_of_find?_eq_some hy
      have hpb := List.find?_some hy
      rw [uY a ((hXY a hp).1 ha) b hb hp hpb]
    | none => exact absurd hp (List.find?_eq_none.1 hy a ((hXY a hp).1 ha))
  | none =>
    cases hy : Y.find? P with
    | some b =>
      have hb := List.mem_of_find?_eq_some hy
      have hpb := List.find?_some hy
      exact absurd hpb (List.find?_eq_none.1 hx b ((hXY b hpb).2 hb))
    | none => rfl

end Sub

set_option maxHeartbeats 100000 in
theorem predP {L : Local → Id} {p : Id} : ∀ {a : Local},
    (fun l => match l with | .pred _ _ => L l == p | .sym _ => false) a = true → L a = p
  | .pred n k, h => beq_iff_eq.1 h
  | .sym n, h => by cases h

set_option maxHeartbeats 100000 in
theorem headQ {L : Local → Id} {p : Id} {n : Nat} : ∀ {a : Local},
    (fun l => match l with | .pred _ k => L l == p && k == n | .sym _ => false) a = true → L a = p
  | .pred _ k, h => by
    have := h
    simp only [Bool.and_eq_true] at this
    exact beq_iff_eq.1 this.1
  | .sym _, h => by cases h

theorem sub_facts {ls : List Local} {L : Local → Id} (hn : (ls.map L).Nodup) {R : List Id} {p : Id} (hp : p ∈ R) :
    (∀ a, L a = p → (a ∈ R.eraseDups.filterMap (fun x => ls.find? fun l => L l == x) ↔ a ∈ ls)) ∧
    (∀ a ∈ ls, ∀ b ∈ ls, L a = p → L b = p → a = b) :=
  ⟨fun a ha => by rw [mem_sub hn]; exact ⟨fun h => h.1, fun h => ⟨h, ha ▸ hp⟩⟩,
   fun a ha b hb e1 e2 => inj_of_nodup_map hn a ha b hb (e1.trans e2.symm)⟩

theorem arity_abs {ls : List Local} {L : Local → Id} (hn : (ls.map L).Nodup) {R : List Id} {p : Id} (hp : p ∈ R) :
    (R.eraseDups.filterMap fun x => ls.find? fun l => L l == x).find?
        (fun l => match l with | .pred _ _ => L l == p | .sym _ => false) =
      ls.find? (fun l => match l with | .pred _ _ => L l == p | .sym _ => false) := by
  obtain ⟨hsub, uls⟩ := sub_facts hn hp
  exact find_agree (fun a ha => hsub a (predP ha)) (fun a ha b hb pa pb => uls a ha b hb (predP pa) (predP pb))

theorem head_abs {ls : List Local} {L : Local → Id} (hn : (ls.map L).Nodup) {R : List Id} {p : Id} (hp : p ∈ R) (n : Nat) :
    (R.eraseDups.filterMap fun x => ls.find? fun l => L l == x).any
        (fun l => match l with | .pred _ k => L l == p && k == n | .sym _ => false) =
      ls.any (fun l => match l with | .pred _ k => L l == p && k == n | .sym _ => false) := by
  obtain ⟨hsub, _⟩ := sub_facts hn hp
  apply Bool.eq_iff_iff.2
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hq⟩; exact ⟨a, (hsub a (headQ hq)).1 ha, hq⟩
  · rintro ⟨a, ha, hq⟩; exact ⟨a, (hsub a (headQ hq)).2 ha, hq⟩

set_option maxHeartbeats 200000 in
theorem agree {H : Bytes → Bytes} {h : Id} {ls : List Local} (hn : (ls.map (localId H h)).Nodup) {R : List Id}
    {p : Id} (hp : p ∈ R) :
    arityOf H h (R.eraseDups.filterMap fun x => ls.find? fun l => localId H h l == x) p = arityOf H h ls p ∧
    ∀ n, headOk H h (R.eraseDups.filterMap fun x => ls.find? fun l => localId H h l == x) p n = headOk H h ls p n := by
  refine ⟨?_, fun n => ?_⟩
  · unfold arityOf
    generalize localId H h = L at hn ⊢
    congr 1
    exact arity_abs hn hp
  · unfold headOk; exact head_abs hn hp n

section Tr
variable {H : Bytes → Bytes} {h : Id} {A B : List Local} {R : List Id}

set_option maxHeartbeats 400000 in
mutual
theorem goal_ok_tr (hA : ∀ p ∈ R, arityOf H h A p = arityOf H h B p ∧ ∀ n, headOk H h A p n = headOk H h B p n) :
    ∀ (d : Nat) (gl : Goal), (∀ p ∈ gl.refs, p ∈ R) → Goal.ok H h A d gl = Goal.ok H h B d gl
  | 0, _, _ => by simp only [Goal.ok]
  | _ + 1, .match_ _, _ => by simp only [Goal.ok]
  | d + 1, .call p args, hr => by
    have e := (hA p (hr p (by simp only [Goal.refs]; exact List.mem_cons_self ..))).1
    simp only [Goal.ok, callOk, e]
  | d + 1, .or l r, hr => by
    simp only [Goal.refs] at hr
    simp only [Goal.ok, goalL_ok_tr hA d l (fun p hp => hr p (List.mem_append_left _ hp)),
      goalL_ok_tr hA d r (fun p hp => hr p (List.mem_append_right _ hp))]
  | d + 1, .not b, hr => by
    simp only [Goal.refs] at hr
    simp only [Goal.ok, goalL_ok_tr hA d b hr]
  | d + 1, .pi _ b, hr => by
    simp only [Goal.refs] at hr
    simp only [Goal.ok, goalL_ok_tr hA d b hr]
  | d + 1, .sigma _ b, hr => by
    simp only [Goal.refs] at hr
    simp only [Goal.ok, goalL_ok_tr hA d b hr]
  | d + 1, .hyp a b, hr => by
    simp only [Goal.refs] at hr
    simp only [Goal.ok, clauseL_ok_tr hA d a (fun p hp => hr p (List.mem_append_left _ hp)),
      goalL_ok_tr hA d b (fun p hp => hr p (List.mem_append_right _ hp))]
  | d + 1, .within s b, hr => by
    simp only [Goal.refs] at hr
    simp only [Goal.ok, goalL_ok_tr hA d b (fun p hp => hr p (List.mem_append_right _ hp))]
theorem goalL_ok_tr (hA : ∀ p ∈ R, arityOf H h A p = arityOf H h B p ∧ ∀ n, headOk H h A p n = headOk H h B p n) :
    ∀ (d : Nat) (gs : List Goal), (∀ p ∈ Goal.refsL gs, p ∈ R) → Goal.okL H h A d gs = Goal.okL H h B d gs
  | _, [], _ => by simp only [Goal.okL]
  | d, g :: gs, hr => by
    simp only [Goal.refsL] at hr
    simp only [Goal.okL, goal_ok_tr hA d g (fun p hp => hr p (List.mem_append_left _ hp)),
      goalL_ok_tr hA d gs (fun p hp => hr p (List.mem_append_right _ hp))]
theorem clause_ok_tr (hA : ∀ p ∈ R, arityOf H h A p = arityOf H h B p ∧ ∀ n, headOk H h A p n = headOk H h B p n) :
    ∀ (d : Nat) (c : Clause), (∀ p ∈ c.refs, p ∈ R) → Clause.ok H h A d c = Clause.ok H h B d c
  | 0, _, _ => by simp only [Clause.ok]
  | d + 1, .mk p args body, hr => by
    simp only [Clause.refs] at hr
    have e := (hA p (hr p (List.mem_cons_self ..))).2 args.length
    simp only [Clause.ok, e, goalL_ok_tr hA d body (fun x hx => hr x (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))]
theorem clauseL_ok_tr (hA : ∀ p ∈ R, arityOf H h A p = arityOf H h B p ∧ ∀ n, headOk H h A p n = headOk H h B p n) :
    ∀ (d : Nat) (cs : List Clause), (∀ p ∈ Clause.refsL cs, p ∈ R) → Clause.okL H h A d cs = Clause.okL H h B d cs
  | _, [], _ => by simp only [Clause.okL]
  | d, c :: cs, hr => by
    simp only [Clause.refsL] at hr
    simp only [Clause.okL, clause_ok_tr hA d c (fun p hp => hr p (List.mem_append_left _ hp)),
      clauseL_ok_tr hA d cs (fun p hp => hr p (List.mem_append_right _ hp))]
end

end Tr

theorem locals_sub_ok {ls : List Local} {L : Local → Id} (hn : (ls.map L).Nodup) (R : List Id) :
    let ls' := R.eraseDups.filterMap fun x => ls.find? fun l => L l == x
    ls'.Nodup ∧ (ls'.map L).Nodup ∧ (ls'.map L).all (R.contains ·) = true ∧
      (R.filter ((ls'.map L).contains ·)).eraseDups = ls'.map L := by
  intro ls'
  have hi : ls'.map L = (R.filter fun x => (ls.map L).contains x).eraseDups := ids_sub hn R
  have hnd : (ls'.map L).Nodup := hi ▸ nodup_eraseDups _
  refine ⟨nodup_of_map hnd, hnd, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    rw [hi, List.mem_eraseDups, List.mem_filter] at hx
    exact List.contains_iff_mem.2 hx.1
  · rw [hi]
    congr 1
    apply List.filter_congr
    intro x hx
    apply Bool.eq_iff_iff.2
    rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_eraseDups, List.mem_filter, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

section C
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

set_option maxHeartbeats 400000 in
theorem decodeClauseWalk_enc (hcf : CollisionFree H h q ls) (hg : Good H h ls q) {c : Clause} (hc : c ∈ q.clauses) :
    decodeClauseWalk H h (clauseId H h c) ((encode H h q ls).map toElement) = .ok c := by
  have gc := clause_good hg hc
  have hcl := decClauseNode_enc hcf (clauseId H h c) c Q.Clause _ _ (clauseId H h c) gc.1 gc.2.1 gc.2.2.1
    (clause_ht_le hcf gc)
  obtain ⟨pr, args, body⟩ := c
  have hn : (Q.Clause, refE Q.head (contentId H h Q.Call (refE Q.pred pr :: argEntries H h 1 args)) ::
      bodyEntries H h 1 body) ∈ encodeNodes H h q ls := gc.1 _ (List.mem_cons_self ..)
  have hf := findEl_g hcf (atom_mem hn)
  unfold decodeClauseWalk
  rw [show clauseId H h (.mk pr args body) = (atomOf H h (Q.Clause, refE Q.head (contentId H h Q.Call
    (refE Q.pred pr :: argEntries H h 1 args)) :: bodyEntries H h 1 body), refE Q.head (contentId H h Q.Call
    (refE Q.pred pr :: argEntries H h 1 args)) :: bodyEntries H h 1 body).1.id from rfl, hf]
  simp (config := { decide := true }) only [toElement, atomOf, beq_self_eq_true, ↓reduceIte]
  exact hcl

theorem adHoc_single {q : Program} (ha : adHoc q = true) : ∃ c, q.clauses = [c] := by
  match q, ha with
  | ⟨[c]⟩, _ => exact ⟨c, rfl⟩
  | ⟨[]⟩, h => simp [adHoc] at h
  | ⟨_ :: _ :: _⟩, h => simp [adHoc] at h

theorem refs_single {c : Clause} : (⟨[c]⟩ : Program).refs = c.refs := by
  simp [Program.refs, Clause.refsL]

theorem refsL_sub : ∀ {cs : List Clause} {c : Clause}, c ∈ cs → ∀ x ∈ c.refs, x ∈ Clause.refsL cs
  | [], _, hc, _, _ => by cases hc
  | c' :: cs, c, hc, x, hx => by
    simp only [Clause.refsL]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (refsL_sub hc x hx)

set_option maxHeartbeats 400000 in
theorem good_single (hg : Good H h ls q) {c : Clause} (hc : c ∈ q.clauses) :
    Good H h ((Program.refs ⟨[c]⟩).eraseDups.filterMap fun x => ls.find? fun l => localId H h l == x) ⟨[c]⟩ := by
  obtain ⟨hnorm, henc, hlo⟩ := hg
  have hlo' := hlo
  simp only [LocalsOk, isLocalsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlo'
  have hn : (ls.map (localId H h)).Nodup := hlo'.1.1.2
  have hA : ∀ p ∈ Program.refs ⟨[c]⟩, _ := fun p hp => agree (ls := ls) hn hp
  have hsub : ∀ x ∈ Program.refs ⟨[c]⟩, x ∈ q.refs := fun x hx => by
    rw [refs_single] at hx; exact refsL_sub hc x hx
  have hcr : ∀ p ∈ c.refs, p ∈ Program.refs ⟨[c]⟩ := fun p hp => by rw [refs_single]; exact hp
  refine ⟨fun c' hc' => ?_, ?_, ?_⟩
  · rcases List.mem_singleton.1 hc' with rfl; exact hnorm c' hc
  · simp only [Encodable, isEncodable, Bool.and_eq_true] at henc ⊢
    obtain ⟨⟨-, hb⟩, hif⟩ := henc
    refine ⟨⟨by simp [u32Ok], ?_⟩, ?_⟩
    · exact List.all_eq_true.2 fun x hx => List.all_eq_true.1 hb x (hsub x hx)
    · obtain ⟨pr, args, body⟩ := c
      have hbody : ∀ p ∈ Goal.refsL body, p ∈ Program.refs ⟨[.mk pr args body]⟩ := fun p hp =>
        hcr p (by simp only [Clause.refs]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hp))
      split
      · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Clause.body, Clause.args]
        rw [goalL_ok_tr hA _ _ hbody]
        split at hif
        · have := List.all_eq_true.1 hif _ hc
          simpa only [Bool.and_eq_true, Clause.body, Clause.args] using this
        · have := okL_mem hif hc
          simp only [Clause.ok, Bool.and_eq_true] at this
          exact ⟨this.2, this.1.2⟩
      · rename_i had
        simp only [Clause.okL, Bool.and_true]
        rw [clause_ok_tr hA _ _ hcr]
        split at hif
        · rename_i hq
          obtain ⟨c0, hc0⟩ := adHoc_single hq
          rw [hc0, List.mem_singleton] at hc
          subst hc
          have : q = ⟨[.mk pr args body]⟩ := by cases q; simp_all
          subst this; exact absurd hq had
        · exact okL_mem hif hc
  · obtain ⟨h1, h2, h3, h4⟩ := locals_sub_ok (L := localId H h) hn (Program.refs ⟨[c]⟩)
    simp only [LocalsOk, isLocalsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

-- @tg: verifies:: [[openspec:query-codec#Decoding one clause]] {level: proof}
set_option maxHeartbeats 400000 in
theorem decodeClause_encode {c : Clause} : Good H h ls q → CollisionFree H h q ls → c ∈ q.clauses →
    decodeClause H h (clauseId H h c) ((encode H h q ls).map toElement) = .ok c := fun hg hcf hc => by
  unfold decodeClause
  rw [decodeClauseWalk_enc hcf hg hc]
  show Except.map _ (checkDecoded H h (clauseId H h c) _ ⟨[c]⟩) = _
  rw [checkDecoded_enc (good_single hg hc) (localsOf_eq hcf _)]
  rfl

end C


end Metastrudel.Query
