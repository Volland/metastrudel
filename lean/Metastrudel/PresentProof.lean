import Metastrudel.Present
import Metastrudel.Wire

/-!
# `normalize` reads a presented program back

The proof of `normalize_present`: a simulation of `normalize` over the AST
`present` writes. Within a clause the variable named for index `i` gets the
temporary id `i` itself (the program is `Normal`, so the walk meets the
binding sites in index order), and `canonClause` renumbers by the identity.
-/
namespace Metastrudel.Query.PresentProof

open Metastrudel

/-! ## Binding sites as a fold -/

def sstep (acc : List Nat) : Ev → List Nat
  | .bind i => acc ++ [i]
  | .use i => if acc.contains i then acc else acc ++ [i]

theorem sites_eq (es : List Ev) : sites es = es.foldl sstep [] := by
  unfold sites
  congr

theorem prefix_sstep (acc : List Nat) (e : Ev) : acc <+: sstep acc e := by
  cases e with
  | bind i => exact List.prefix_append _ _
  | use i =>
    simp only [sstep]
    split
    · exact List.prefix_refl _
    · exact List.prefix_append _ _

theorem prefix_fold (acc : List Nat) (es : List Ev) : acc <+: es.foldl sstep acc := by
  induction es generalizing acc with
  | nil => exact List.prefix_refl _
  | cons e es ih => exact (prefix_sstep acc e).trans (ih _)

theorem range_of_prefix {l : List Nat} {n : Nat} (h : l <+: List.range n) : l = List.range l.length := by
  obtain ⟨t, ht⟩ := h
  have hl : l.length ≤ n := by
    have := congrArg List.length ht
    simp at this
    omega
  have : l = (List.range n).take l.length := by
    rw [← ht]; simp
  rw [this, List.take_range]
  simp [Nat.min_eq_left hl]

/-- From `fold acc (es ++ rest) = range n`: `acc` is a range. -/
theorem acc_range {acc : List Nat} {es : List Ev} {n : Nat}
    (h : es.foldl sstep acc = List.range n) : acc = List.range acc.length :=
  range_of_prefix (h ▸ prefix_fold acc es)

theorem mem_acc_lt {acc : List Nat} {es : List Ev} {n : Nat}
    (h : es.foldl sstep acc = List.range n) {i : Nat} (hi : i ∈ acc) : i < n := by
  have := (prefix_fold acc es).subset hi
  rw [h] at this
  simpa using this

/-- A new site is the next index. -/
theorem new_site {acc : List Nat} {i : Nat} {es : List Ev} {n : Nat}
    (h : es.foldl sstep (acc ++ [i]) = List.range n) : i = acc.length ∧ i < n := by
  have h1 := acc_range h
  have h2 : (acc ++ [i])[acc.length]? = some i := by simp
  rw [h1] at h2
  simp at h2
  refine ⟨?_, ?_⟩
  · omega
  · exact mem_acc_lt h (by simp)

/-! ## The simulation context -/

/-- Names `goalOfTerm` reads specially. -/
def specialGoal : List String := [",", ";", "not", "\\+", "pi", "sigma", "=>", "<=", "true", "fail", "!"]

/-- Names `goalOfTerm` and `hypsOfTerm` read specially. -/
def hypSpecial : List String := specialGoal ++ ["::", "[]", ":-"]


/-- What stays fixed while one clause is walked. -/
structure Ctx where
  H : Bytes → Bytes
  N : NameTable
  h : Id
  ls : List Local
  b : String → Bool
  vn : Nat → String
  n : Nat
  bs : List Nat
  inj : ∀ i j, i < n → j < n → vn i = vn j → i = j
  us : ∀ i, i < n → vn i ≠ "_"
  vnok : ∀ i, vn i ∉ hypSpecial
  nodup : (ls.map (localId H h)).Nodup
  shadow : ∀ l ∈ ls, List.lookup l.name shippedNames = none ∧ N.any (·.1 == l.name) = false ∧
    isTagged l.name = false ∧ (∀ m k, l = .pred m k → m ≠ "," ∧ m ≠ ":-")

namespace Ctx

def lsIds (C : Ctx) : List Id := C.ls.map (localId C.H C.h)

def penv (C : Ctx) : PEnv := { H := C.H, N := C.N, h := C.h, ls := C.ls, vname := C.vn, isBuiltin := C.b }

def env (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) : NEnv :=
  { H := C.H, N := C.N, h := C.h, binders := bound.map (fun b => (C.vn b, b)), scope := sc, pos := ps }

def pc (C : Ctx) (bound : List Nat) : PCheck :=
  { N := C.N, lsIds := C.lsIds, binders := C.bs, bound,
    symIds := C.ls.filterMap fun l => match l with
      | .sym _ => some (localId C.H C.h l) | .pred _ _ => none }

end Ctx

def keys (s : NState) : List Id := s.locals.map Prod.fst

/-- The state after the sites `acc`: the counter, the named variables met, and
locals that are entries of `ls`. -/
structure Inv (C : Ctx) (acc : List Nat) (s : NState) : Prop where
  next : s.next = acc.length
  names : ∀ j, j < C.n → j ∉ C.bs → List.lookup (C.vn j) s.names = if j ∈ acc then some j else none
  locs : ∀ p ∈ s.locals, p.2 ∈ C.ls ∧ localId C.H C.h p.2 = p.1

def Cov (C : Ctx) (R : List Id) (s : NState) : Prop := ∀ x ∈ R, x ∈ C.lsIds → x ∈ keys s

/-- `m` returns `x`, moving the sites from `acc` to `acc'`, keeping the locals
met and meeting those of `R` that are locals. -/
def Sim (C : Ctx) (acc acc' : List Nat) (R : List Id) {α} (m : NM α) (x : α) : Prop :=
  ∀ s, Inv C acc s → ∃ s', m.run s = .ok (x, s') ∧ Inv C acc' s' ∧ (∀ y ∈ keys s, y ∈ keys s') ∧ Cov C R s'

namespace Sim

theorem pure {C : Ctx} {acc : List Nat} {α} (x : α) : Sim C acc acc [] (Pure.pure x : NM α) x := by
  intro s hs
  exact ⟨s, rfl, hs, fun _ h => h, fun _ h => by simp at h⟩

theorem bind {C : Ctx} {acc acc1 acc2 : List Nat} {R1 R2 : List Id} {α β} {m : NM α} {f : α → NM β}
    {x : α} {y : β} (h1 : Sim C acc acc1 R1 m x) (h2 : Sim C acc1 acc2 R2 (f x) y) :
    Sim C acc acc2 (R1 ++ R2) (m >>= f) y := by
  intro s hs
  obtain ⟨s1, e1, i1, k1, c1⟩ := h1 s hs
  obtain ⟨s2, e2, i2, k2, c2⟩ := h2 s1 i1
  refine ⟨s2, ?_, i2, fun y hy => k2 _ (k1 _ hy), ?_⟩
  · simp only [StateT.run_bind, e1]
    exact e2
  · intro z hz hl
    rcases List.mem_append.1 hz with hz | hz
    · exact k2 _ (c1 z hz hl)
    · exact c2 z hz hl

theorem weaken {C : Ctx} {acc acc' : List Nat} {R R' : List Id} {α} {m : NM α} {x : α}
    (hR : ∀ z ∈ R, z ∈ C.lsIds → z ∈ R') (h : Sim C acc acc' R' m x) : Sim C acc acc' R m x := by
  intro s hs
  obtain ⟨s', e, i, k, c⟩ := h s hs
  exact ⟨s', e, i, k, fun z hz hl => c z (hR z hz hl) hl⟩

theorem congr_acc {C : Ctx} {acc acc' acc'' : List Nat} {R : List Id} {α} {m : NM α} {x : α}
    (e : acc' = acc'') (h : Sim C acc acc' R m x) : Sim C acc acc'' R m x := e ▸ h

end Sim

/-! ## Variables and locals -/

theorem lookup_cons_ne {α β} [BEq α] [LawfulBEq α] {a b : α} {v : β} {l : List (α × β)} (h : a ≠ b) :
    List.lookup a ((b, v) :: l) = List.lookup a l := by
  simp [List.lookup, beq_false_of_ne h]

theorem lookup_cons_self {α β} [BEq α] [LawfulBEq α] {a : α} {v : β} {l : List (α × β)} :
    List.lookup a ((a, v) :: l) = some v := by
  simp [List.lookup]

/-- A binder: a fresh variable at the next index. -/
theorem sim_freshVar_binder {C : Ctx} {acc : List Nat} {i : Nat} (x : String)
    (hi : i = acc.length) (hb : i ∈ C.bs) : Sim C acc (acc ++ [i]) [] (freshVar x) i := by
  intro s hs
  refine ⟨{ s with next := s.next + 1, display := (s.next, x) :: s.display }, ?_, ?_, fun _ h => h,
    fun _ h => by simp at h⟩
  · simp [freshVar, hs.next, hi, StateT.run, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
      bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]
  · refine ⟨by simp [hs.next, hi], fun j hj hjb => ?_, hs.locs⟩
    rw [hs.names j hj hjb]
    have : j ≠ i := fun e => hjb (e ▸ hb)
    simp [this]

theorem sim_namedVar_old {C : Ctx} {acc : List Nat} {i : Nat}
    (hn : i < C.n) (hb : i ∉ C.bs) (ha : i ∈ acc) : Sim C acc acc [] (namedVar (C.vn i)) i := by
  intro s hs
  have hl := hs.names i hn hb
  simp only [ha, ite_true] at hl
  refine ⟨s, ?_, hs, fun _ h => h, fun _ h => by simp at h⟩
  simp [namedVar, hl, StateT.run, get, getThe, MonadStateOf.get, StateT.get,
      bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem sim_namedVar_new {C : Ctx} {acc : List Nat} {i : Nat}
    (hn : i < C.n) (hb : i ∉ C.bs) (ha : i ∉ acc) (hi : i = acc.length) :
    Sim C acc (acc ++ [i]) [] (namedVar (C.vn i)) i := by
  subst hi
  intro s hs
  have hl := hs.names _ hn hb
  simp only [ha, ite_false] at hl
  refine ⟨{ s with next := s.next + 1, display := (s.next, C.vn acc.length) :: s.display, names := (C.vn acc.length, s.next) :: s.names }, ?_, ?_, fun _ h => h, fun _ h => by simp at h⟩
  · simp [namedVar, freshVar, hl, hs.next, StateT.run, get, getThe, MonadStateOf.get, StateT.get,
      set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]
  · refine ⟨by simp [hs.next], fun j hj hjb => ?_, hs.locs⟩
    by_cases hji : j = acc.length
    · subst hji
      simp [hs.next]
    · have hne : C.vn j ≠ C.vn acc.length := fun e => hji (C.inj _ _ hj hn e)
      simp only
      rw [lookup_cons_ne hne, hs.names j hj hjb]
      simp [hji]

theorem sim_addLocal {C : Ctx} {acc : List Nat} {l : Local} (env : NEnv) (hl : l ∈ C.ls)
    (hH : env.H = C.H) (hh : env.h = C.h) :
    Sim C acc acc [localId C.H C.h l] (addLocal env l) (localId C.H C.h l) := by
  intro s hs
  by_cases hk : s.locals.any (·.1 == localId C.H C.h l)
  · refine ⟨s, ?_, hs, fun _ h => h, ?_⟩
    · simp [addLocal, hH, hh, hk, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]
    · intro z hz _
      simp at hz
      subst hz
      simp only [List.any_eq_true, beq_iff_eq] at hk
      obtain ⟨p, hp, e⟩ := hk
      exact List.mem_map.2 ⟨p, hp, e⟩
  · refine ⟨{ s with locals := s.locals ++ [(localId C.H C.h l, l)] }, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.not_eq_true] at hk
      simp [addLocal, hH, hh, hk, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]
    · refine ⟨hs.next, hs.names, fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact hs.locs p hp
      · simp at hp; subst hp; exact ⟨hl, rfl⟩
    · intro y hy; simp [keys] at hy ⊢; obtain ⟨a, ha⟩ := hy; exact Or.inl ⟨a, ha⟩
    · intro z hz _; simp at hz; subst hz; simp [keys]

/-! ## Value spellings -/

theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  have hsz : bs.size = bs.data.toList.length := by
    show bs.data.size = _; simp
  have key : ∀ k i r, bs.size - i = k → ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i r hk
      rw [ByteArray.toList.loop]
      have : ¬ i < bs.size := by omega
      rw [if_neg this]
      have : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le (by omega)
      rw [this, List.append_nil]
    | succ k ih =>
      intro i r hk
      rw [ByteArray.toList.loop]
      have hi : i < bs.size := by omega
      rw [if_pos hi, ih (i+1) _ (by omega)]
      have hi' : i < bs.data.toList.length := by omega
      rw [List.drop_eq_getElem_cons hi']
      have : bs.get! i = bs.data.toList[i] := by
        show bs.data[i]! = _
        rw [getElem!_pos bs.data i (by simpa using hi')]
        simp
      rw [this]
      simp
  show ByteArray.toList.loop bs 0 [] = _
  simpa using key _ 0 [] rfl



theorem isDigit_iff (c : Char) : isDigit c = c.isDigit := rfl

theorem toDigits_all (n : Nat) : (Nat.toDigits 10 n).all isDigit = true := by
  rw [List.all_eq_true]
  intro c hc
  rw [isDigit_iff]
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem toDigits_head (n : Nat) : ∀ c cs, Nat.toDigits 10 n = c :: cs → c = '0' → n = 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c cs h hc
    rw [Nat.toDigits_eq_ite (by decide)] at h
    split at h
    · rename_i hn
      simp at h
      obtain ⟨h1, -⟩ := h
      subst hc
      have key : ∀ k, k < 10 → k.digitChar = '0' → k = 0 := by decide
      exact key n hn h1
    · rename_i hn
      obtain ⟨d, ds, hd⟩ : ∃ d ds, Nat.toDigits 10 (n / 10) = d :: ds := by
        cases e : Nat.toDigits 10 (n / 10) with
        | nil => exact absurd e Nat.toDigits_ne_nil
        | cons d ds => exact ⟨d, ds, rfl⟩
      rw [hd] at h
      simp at h
      have := ih (n / 10) (by omega) d ds hd (h.1 ▸ hc)
      omega

theorem natDigitsOk_toDigits (n : Nat) : natDigitsOk (Nat.toDigits 10 n) = true := by
  unfold natDigitsOk
  rw [toDigits_all]
  cases e : Nat.toDigits 10 n with
  | nil => exact absurd e Nat.toDigits_ne_nil
  | cons c cs =>
    by_cases hc : c = '0'
    · have := toDigits_head n c cs e hc
      subst this
      rw [Nat.toDigits_zero] at e
      simp at e
      obtain ⟨rfl, rfl⟩ := e
      decide
    · simp [hc]

theorem digitsNat_toDigits (n : Nat) : digitsNat (Nat.toDigits 10 n) = n :=
  Nat.ofDigitChars_ten_toDigits

theorem toDigits_ne_minus (n : Nat) : ∀ cs, Nat.toDigits 10 n ≠ '-' :: cs := by
  intro cs h
  have := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (c := '-') (by decide) (by decide) (by rw [h]; simp)
  exact absurd this (by decide)

theorem parseIntText_plain (s : String) (c : Char) (r : List Char) (hs : s.toList = c :: r) (hc : c ≠ '-') :
    parseIntText s = if natDigitsOk (c :: r) then some (digitsNat (c :: r) : Int) else none := by
  unfold parseIntText
  rw [hs]
  split
  · rename_i neg cs h
    split at h
    · rename_i rest h2; simp at h2; exact absurd h2.1 hc
    · simp at h; obtain ⟨rfl, rfl⟩ := h; simp

theorem parseIntText_toString (i : Int) : parseIntText (toString i) = some i := by
  cases i with
  | ofNat m =>
    have e : (toString (Int.ofNat m)).toList = Nat.toDigits 10 m := Nat.toList_repr
    obtain ⟨c, cs, hcs⟩ : ∃ c cs, Nat.toDigits 10 m = c :: cs := by
      cases e : Nat.toDigits 10 m with
      | nil => exact absurd e Nat.toDigits_ne_nil
      | cons d ds => exact ⟨d, ds, rfl⟩
    have hc : c ≠ '-' := fun h => toDigits_ne_minus m cs (h ▸ hcs)
    rw [parseIntText_plain _ c cs (e.trans hcs) hc, ← hcs]
    simp [natDigitsOk_toDigits, digitsNat_toDigits]
  | negSucc m =>
    have e : (toString (Int.negSucc m)).toList = '-' :: Nat.toDigits 10 (m + 1) := by
      show ("-" ++ Nat.repr (m+1)).toList = _
      simp [Nat.toList_repr]
    unfold parseIntText
    rw [e]
    simp [natDigitsOk_toDigits, digitsNat_toDigits]
    rfl


/-- The digits `decText` writes, before the point is placed. -/
def decDigits (m : Int) (s : Nat) : List Char :=
  List.replicate (s + 1 - (Nat.toDigits 10 m.natAbs).length) '0' ++ Nat.toDigits 10 m.natAbs

theorem decDigits_length (m : Int) (s : Nat) : s + 1 ≤ (decDigits m s).length := by
  simp [decDigits]; omega

theorem decDigits_all (m : Int) (s : Nat) : ∀ c ∈ decDigits m s, isDigit c = true := by
  intro c hc
  simp only [decDigits, List.mem_append, List.mem_replicate] at hc
  rcases hc with ⟨-, rfl⟩ | hc
  · decide
  · have := toDigits_all m.natAbs; rw [List.all_eq_true] at this; exact this c hc

theorem digitsNat_decDigits (m : Int) (s : Nat) : digitsNat (decDigits m s) = m.natAbs := by
  show Nat.ofDigitChars 10 _ 0 = _
  simp [decDigits, Nat.ofDigitChars_append]

theorem decText_toList (m : Int) (s : Nat) :
    (decText m s).toList = (if m < 0 then ['-'] else []) ++
      (if s = 0 then decDigits m s
       else (decDigits m s).take ((decDigits m s).length - s) ++ '.' :: (decDigits m s).drop ((decDigits m s).length - s)) := by
  have e : (String.ofList (List.replicate (s + 1 - (toString m.natAbs).length) '0') ++ toString m.natAbs).toList
      = decDigits m s := by
    simp [decDigits, Nat.toString_eq_repr, Nat.toList_repr, ← String.length_toList]
  unfold decText
  simp only
  split <;> split <;> simp_all [← String.length_toList]

theorem natDigitsOk_ip (m : Int) (s : Nat) :
    natDigitsOk ((decDigits m s).take ((decDigits m s).length - s)) = true := by
  have hL := decDigits_length m s
  have hall := decDigits_all m s
  unfold natDigitsOk
  have h1 : ((decDigits m s).take ((decDigits m s).length - s)).isEmpty = false := by
    cases e : (decDigits m s).take ((decDigits m s).length - s) with
    | nil => have := congrArg List.length e; simp at this; omega
    | cons _ _ => rfl
  have h2 : ((decDigits m s).take ((decDigits m s).length - s)).all isDigit = true := by
    rw [List.all_eq_true]; intro c hc; exact hall c (List.mem_of_mem_take hc)
  rw [h1, h2]
  simp only [Bool.not_false, Bool.true_and]
  by_cases hp : s + 1 - (Nat.toDigits 10 m.natAbs).length = 0
  · have hD : decDigits m s = Nat.toDigits 10 m.natAbs := by simp [decDigits, hp]
    rw [hD] at hL ⊢
    cases e : Nat.toDigits 10 m.natAbs with
    | nil => exact absurd e Nat.toDigits_ne_nil
    | cons c cs =>
      rw [e] at hL
      by_cases hc : c = '0'
      · have h0 := toDigits_head _ c cs e hc
        rw [h0, Nat.toDigits_zero] at e
        simp at e
        obtain ⟨rfl, rfl⟩ := e
        have hs0 : s = 0 := by simp at hL; omega
        subst hs0
        rfl
      · obtain ⟨k, hk⟩ : ∃ k, (c :: cs).length - s = k + 1 :=
          ⟨(c :: cs).length - s - 1, by omega⟩
        rw [hk]
        simp [List.take_succ_cons, hc]
  · have hlen : (decDigits m s).length = s + 1 := by simp [decDigits]; omega
    rw [hlen, show s + 1 - s = 1 by omega]
    have : (decDigits m s).take 1 = ['0'] := by
      obtain ⟨p, hp'⟩ : ∃ p, s + 1 - (Nat.toDigits 10 m.natAbs).length = p + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hp).symm⟩
      simp only [decDigits, hp', List.replicate_succ, List.cons_append, List.take_succ_cons, List.take_zero]
    rw [this]; rfl

/-- `parseDecText` after the sign. -/
def decF (neg : Bool) (cs : List Char) : Option Value :=
  let ip := cs.takeWhile (· != '.')
  let rest := cs.drop ip.length
  let fp? : Option (List Char) := match rest with
    | [] => some []
    | '.' :: fs => if !fs.isEmpty && fs.all isDigit then some fs else none
    | _ => none
  match fp? with
  | none => none
  | some fp =>
    if natDigitsOk ip then
      let m : Int := digitsNat (ip ++ fp)
      some (Value.mkDec (if neg then -m else m) fp.length)
    else none

theorem parseDecText_plain (str : String) (c : Char) (r : List Char) (hs : str.toList = c :: r) (hc : c ≠ '-') :
    parseDecText str = decF false (c :: r) := by
  unfold parseDecText
  rw [hs]
  split
  · rename_i neg cs h
    split at h
    · rename_i rest h2; simp at h2; exact absurd h2.1 hc
    · simp at h; obtain ⟨rfl, rfl⟩ := h; rfl

theorem parseDecText_minus (str : String) (r : List Char) (hs : str.toList = '-' :: r) :
    parseDecText str = decF true r := by
  unfold parseDecText
  rw [hs]
  rfl

theorem takeWhile_digits (D : List Char) (hD : ∀ c ∈ D, isDigit c = true) (rest : List Char) :
    (D ++ rest).takeWhile (· != '.') = D ++ rest.takeWhile (· != '.') := by
  apply List.takeWhile_append_of_pos
  intro a ha
  have := hD a ha
  simp only [bne_iff_ne, ne_eq]
  intro h
  subst h
  exact absurd this (by decide)

theorem decF_body (neg : Bool) (m : Int) (s : Nat) :
    decF neg (if s = 0 then decDigits m s
       else (decDigits m s).take ((decDigits m s).length - s) ++ '.' :: (decDigits m s).drop ((decDigits m s).length - s))
      = some (Value.mkDec (if neg then -(m.natAbs : Int) else m.natAbs) s) := by
  have hall := decDigits_all m s
  have hL := decDigits_length m s
  have hip := natDigitsOk_ip m s
  split
  · rename_i hs0
    subst hs0
    have hD : (decDigits m 0).take ((decDigits m 0).length - 0) = decDigits m 0 := by simp
    rw [hD] at hip
    unfold decF
    have e1 := takeWhile_digits (decDigits m 0) hall []
    simp only [List.append_nil, List.takeWhile_nil] at e1
    simp only [e1, List.drop_length, hip, ite_true, List.append_nil, List.length_nil, digitsNat_decDigits]
  · rename_i hs0
    have hall1 : ∀ c ∈ (decDigits m s).take ((decDigits m s).length - s), isDigit c = true :=
      fun c hc => hall c (List.mem_of_mem_take hc)
    have hall2 : ∀ c ∈ (decDigits m s).drop ((decDigits m s).length - s), isDigit c = true :=
      fun c hc => hall c (List.mem_of_mem_drop hc)
    unfold decF
    rw [takeWhile_digits _ hall1]
    have : ('.' :: (decDigits m s).drop ((decDigits m s).length - s)).takeWhile (· != '.') = [] := by
      simp
    rw [this, List.append_nil]
    dsimp only
    rw [List.drop_left]
    have hne : ((decDigits m s).drop ((decDigits m s).length - s)).isEmpty = false := by
      cases e : (decDigits m s).drop ((decDigits m s).length - s) with
      | nil => have := congrArg List.length e; simp at this; omega
      | cons _ _ => rfl
    have hall2' : ((decDigits m s).drop ((decDigits m s).length - s)).all isDigit = true :=
      List.all_eq_true.2 hall2
    simp only [hne, hall2', Bool.not_false, Bool.true_and, ite_true, hip]
    rw [List.take_append_drop, digitsNat_decDigits, List.length_drop,
      show (decDigits m s).length - ((decDigits m s).length - s) = s by omega]

theorem parseDecText_decText (m : Int) (s : Nat) : parseDecText (decText m s) = some (Value.mkDec m s) := by
  have hb := decText_toList m s
  have hall := decDigits_all m s
  have hL := decDigits_length m s
  generalize hB : (if s = 0 then decDigits m s
       else (decDigits m s).take ((decDigits m s).length - s) ++ '.' :: (decDigits m s).drop ((decDigits m s).length - s)) = B at hb
  have hF := fun neg => decF_body neg m s
  simp only [hB] at hF
  by_cases hm : m < 0
  · simp only [hm, ite_true, List.cons_append, List.nil_append] at hb
    rw [parseDecText_minus _ _ hb, hF]
    simp only [ite_true]
    congr 2
    omega
  · simp only [hm, ite_false, List.nil_append] at hb
    have hne : ∀ c ∈ B, c ≠ '-' := by
      intro c hc h
      subst h
      rw [← hB] at hc
      split at hc
      · exact absurd (hall _ hc) (by decide)
      · simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hc | hc | hc
        · exact absurd (hall _ (List.mem_of_mem_take hc)) (by decide)
        · exact absurd hc (by decide)
        · exact absurd (hall _ (List.mem_of_mem_drop hc)) (by decide)
    cases B with
    | nil =>
      exfalso
      rw [← List.length_eq_zero_iff] at hB
      split at hB
      · omega
      · simp at hB
    | cons c r =>
      rw [parseDecText_plain _ c r hb (hne c (by simp)), hF]
      simp only [Bool.false_eq_true, ite_false]
      congr 2
      omega

theorem mkDec_ok {m : Int} {s : Nat} (h : Value.decOk m s = true) : Value.mkDec m s = .dec m s := by
  cases s with
  | zero => rfl
  | succ s =>
    have h2 : m % 10 ≠ 0 := by
      simp only [Value.decOk] at h
      simp at h
      exact h.2
    simp [Value.mkDec, Value.normDec, h2]

theorem hexVal_hexChar : ∀ d, d < 16 → hexVal (hexChar d) = some d := by decide

theorem parseHexBytes_bytesHex (b : List UInt8) : parseHexBytes (bytesHex b).toList = some b := by
  simp only [bytesHex, String.toList_ofList]
  induction b with
  | nil => rfl
  | cons x b ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, parseHexBytes]
    have h1 := hexVal_hexChar (x.toNat / 16) (by have := x.toNat_lt; omega)
    have h2 := hexVal_hexChar (x.toNat % 16) (by omega)
    have : (16 * (x.toNat / 16) + x.toNat % 16).toUInt8 = x := by
      rw [show 16 * (x.toNat / 16) + x.toNat % 16 = x.toNat by omega]
      simp
    simp only [h1, h2, ih]
    show some ((16 * (x.toNat / 16) + x.toNat % 16).toUInt8 :: b) = _
    rw [this]

theorem fold_hex (m x : Nat) :
    ((List.range m).map fun k => x / 16 ^ (m - 1 - k) % 16).foldl (fun n d => 16 * n + d) 0 = x % 16 ^ m := by
  induction m generalizing x with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    have e : ((List.range m).map fun k => x / 16 ^ (m + 1 - 1 - k) % 16) =
        ((List.range m).map fun k => (x / 16) / 16 ^ (m - 1 - k) % 16) := by
      apply List.map_congr_left
      intro k hk
      simp at hk
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      congr 3
      omega
    rw [e, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [show m + 1 - 1 - m = 0 by omega, Nat.pow_zero, Nat.div_one]
    rw [Nat.pow_succ, Nat.mul_comm (16 ^ m) 16, Nat.mod_mul]
    omega

theorem mapM_hex (l : List Nat) (h : ∀ d ∈ l, d < 16) : (l.map hexChar).mapM hexVal = some l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [List.map_cons, List.mapM_cons]
    rw [hexVal_hexChar d (h d (by simp)), ih (fun e he => h e (by simp [he]))]
    rfl

theorem parseRefText_idHex (x : Id) (hx : x.raw < 2 ^ 128) : parseRefText (idHex x) = some x := by
  have hd : ∀ k ∈ List.range 32, x.raw / 16 ^ (31 - k) % 16 < 16 := fun k _ => Nat.mod_lt _ (by decide)
  have hm : ((List.range 32).map fun k => hexChar (x.raw / 16 ^ (31 - k) % 16)).mapM hexVal =
      some ((List.range 32).map fun k => x.raw / 16 ^ (31 - k) % 16) := by
    have := mapM_hex ((List.range 32).map fun k => x.raw / 16 ^ (31 - k) % 16)
      (fun d hd => by simp at hd; obtain ⟨k, -, rfl⟩ := hd; exact Nat.mod_lt _ (by decide))
    rw [List.map_map] at this
    exact this
  simp only [parseRefText, idHex, String.toList_ofList, List.length_map, List.length_range]
  simp only [beq_self_eq_true, ite_true]
  rw [hm]
  simp only [Option.map_some]
  congr 1
  have := fold_hex 32 x.raw
  simp only [show 32 - 1 = 31 from rfl] at this
  rw [this, Nat.mod_eq_of_lt (by simpa using hx)]


theorem utf8Text_bytes {b : List UInt8} (h : Value.utf8Ok b = true) : (utf8Text b).toUTF8.toList = b := by
  have hs : ∃ s, String.fromUTF8? ⟨b.toArray⟩ = some s := by
    simp only [Value.utf8Ok] at h
    simp [String.fromUTF8?, h]
    exact ⟨_, ByteArray.validateUTF8_eq_true_iff.1 h, rfl⟩
  obtain ⟨s, hs⟩ := hs
  simp only [utf8Text, hs, Option.getD_some, String.toUTF8_eq_toByteArray, byteArray_toList]
  exact Wire.toByteArray_of_utf8 hs


theorem tagged_app (env : NEnv) (f : String) (p : Elpi.Host.Ast.Term) (v : Value) (s : NState)
    (hb : List.lookup f env.binders = none) (hf : f ≠ "metastrudel.ref") (ht : isTagged f = true)
    (hv : taggedValue ((f.drop 12).copy) p = some v) (hin : v.inBounds = true) :
    (normTerm env (.app (.const f) [p])).run s = .ok (.val v, s) := by
  simp [normTerm, hb, hf, ht, hv, hin, StateT.run]
  rfl

theorem hb1 {env : NEnv} {f : String} {a : Elpi.Host.Ast.Term}
    (hb : ∀ x ∈ termNames (.app (.const f) [a]), List.lookup x env.binders = none) :
    List.lookup f env.binders = none := hb _ (by simp [termNames, termNamesL])

theorem normTerm_valueTerm (env : NEnv) (v : Value) (s : NState) (hin : v.inBounds = true)
    (hb : ∀ x ∈ termNames (valueTerm v), List.lookup x env.binders = none) :
    (normTerm env (valueTerm v)).run s = .ok (.val v, s) := by
  cases v with
  | int i =>
    by_cases h0 : 0 ≤ i
    · simp only [valueTerm, h0, ite_true]
      simp only [Value.inBounds] at hin
      simp [normTerm, h0, hin, StateT.run]
      rfl
    · simp only [valueTerm, h0, ite_false] at hb ⊢
      apply tagged_app _ _ _ _ _ (hb1 hb) (by decide) (by simp [isTagged]) _ hin
      show taggedValue "int" _ = _
      simp only [taggedValue]
      rw [parseIntText_toString]; rfl
  | bool b =>
    simp only [valueTerm] at hb ⊢
    apply tagged_app _ _ _ _ _ (hb1 hb) (by decide) (by simp [isTagged]) _ hin
    show taggedValue "bool" _ = _
    cases b <;> rfl
  | dec m sc =>
    simp only [valueTerm] at hb ⊢
    apply tagged_app _ _ _ _ _ (hb1 hb) (by decide) (by simp [isTagged]) _ hin
    show taggedValue "dec" _ = _
    simp only [taggedValue, parseDecText_decText]
    rw [mkDec_ok hin]
  | str b =>
    simp only [valueTerm]
    simp only [Value.inBounds, Bool.and_eq_true] at hin
    have e : strV (utf8Text b) = .str b := by
      simp only [strV]
      rw [utf8Text_bytes hin.2]
    simp [normTerm, StateT.run, e, Value.inBounds, hin]
    rfl
  | bytes b =>
    simp only [valueTerm] at hb ⊢
    apply tagged_app _ _ _ _ _ (hb1 hb) (by decide) (by simp [isTagged]) _ hin
    show taggedValue "bytes" _ = _
    simp only [taggedValue, parseHexBytes_bytesHex]; rfl
  | iri b =>
    simp only [valueTerm] at hb ⊢
    apply tagged_app _ _ _ _ _ (hb1 hb) (by decide) (by simp [isTagged]) _ hin
    show taggedValue "iri" _ = _
    simp only [Value.inBounds, Bool.and_eq_true] at hin
    simp only [taggedValue, Value.iriOf]
    rw [utf8Text_bytes hin.1.2]
  | time t =>
    simp only [valueTerm] at hb ⊢
    apply tagged_app _ _ _ _ _ (hb1 hb) (by decide) (by simp [isTagged]) _ hin
    show taggedValue "time" _ = _
    by_cases h0 : 0 ≤ t
    · simp [h0, taggedValue]
    · simp only [h0, ite_false, taggedValue]
      rw [parseIntText_toString]; rfl
  | duration t =>
    simp only [valueTerm] at hb ⊢
    apply tagged_app _ _ _ _ _ (hb1 hb) (by decide) (by simp [isTagged]) _ hin
    show taggedValue "duration" _ = _
    by_cases h0 : 0 ≤ t
    · simp [h0, taggedValue]
    · simp only [h0, ite_false, taggedValue]
      rw [parseIntText_toString]; rfl

/-! ## Names -/

theorem normTerm_app_plain (env : NEnv) (f : String) (args : List Elpi.Host.Ast.Term)
    (hb : List.lookup f env.binders = none) (hf : f ≠ "metastrudel.ref") (ht : isTagged f = false) :
    normTerm env (.app (.const f) args) = (do
      let fx ← (do match ← resolveName env f with
        | some (x, _) => pure x
        | none => addLocal env (.sym f))
      let as ← normTerms env args
      pure (Term.app fx as)) := by
  have hf' : (f == "metastrudel.ref") = false := by simpa using hf
  have fin : ∀ X : NM Query.Term, (if (List.lookup f env.binders).isSome = true then
      env.err CodecErrorCode.unsupportedConstruct "a term headed by a bound variable" else X) = X := by
    intro X; simp [hb]
  rcases args with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · rw [normTerm.eq_def]; simp only [fin, hf', ht, Bool.false_eq_true, ite_false, bind_assoc]
    congr 1; funext r; rcases r with _ | ⟨x, _⟩ <;> simp
  · cases p <;>
    · rw [normTerm.eq_def]; simp only [fin, hf', ht, Bool.false_eq_true, ite_false, bind_assoc]
      congr 1; funext r; rcases r with _ | ⟨x, _⟩ <;> simp
  · rw [normTerm.eq_def]; simp only [fin, hf', ht, Bool.false_eq_true, ite_false, bind_assoc]
    congr 1; funext r; rcases r with _ | ⟨x, _⟩ <;> simp

/-! ## Names -/

theorem not_tagged_meta (t : String) : isTagged ("meta." ++ t) = false := by
  unfold isTagged
  rw [String.startsWith_string_eq_false_iff, String.toList_append]
  intro ⟨r, hr⟩
  have := congrArg (·[4]?) hr
  simp at this

theorem not_tagged_q (t : String) : isTagged ("q." ++ t) = false := by
  unfold isTagged
  rw [String.startsWith_string_eq_false_iff, String.toList_append]
  intro ⟨r, hr⟩
  have := congrArg (·[0]?) hr
  simp at this

theorem builtin_not_tagged : builtinSpellings.all (fun p => !isTagged p.2) = true := by decide

theorem shipped_not_tagged : ∀ p ∈ shippedNames, isTagged p.1 = false := by
  intro p hp
  simp only [shippedNames, List.mem_append, List.mem_map] at hp
  rcases hp with (⟨⟨x, n⟩, -, rfl⟩ | ⟨⟨x, n⟩, -, rfl⟩) | ⟨⟨x, n⟩, hm, rfl⟩
  · exact not_tagged_meta _
  · exact not_tagged_q _
  · have := List.all_eq_true.1 builtin_not_tagged _ hm
    simpa using this

theorem lookup_isSome_of_mem {α β} [BEq α] [LawfulBEq α] {a : α} {b : β}
    {l : List (α × β)} (h : (a, b) ∈ l) : (List.lookup a l).isSome = true := by
  have : ∃ x, (a, x) ∈ l := ⟨b, h⟩
  simpa using this

theorem builtin_mem {x : Id} {n : String} (h : (x, n) ∈ builtinSpellings) : (List.lookup n shippedNames).isSome = true :=
  lookup_isSome_of_mem (b := x) (by simp only [shippedNames, List.mem_append, List.mem_map]; exact Or.inr ⟨(x, n), h, rfl⟩)

theorem qanswer_shipped : (List.lookup "q.answer" shippedNames).isSome = true := builtin_mem (x := 32899) (by decide)
theorem nil_shipped : (List.lookup "[]" shippedNames).isSome = true := builtin_mem (x := 32915) (by decide)
theorem cons_shipped : (List.lookup "::" shippedNames).isSome = true := builtin_mem (x := 32916) (by decide)

theorem resolveName_shipped (env : NEnv) {n : String} {x : Id} (h : List.lookup n shippedNames = some x) :
    resolveName env n = pure (some (x, shippedType x)) := by
  simp [resolveName, h]

theorem resolveName_none (env : NEnv) {n : String} (h1 : List.lookup n shippedNames = none)
    (h2 : env.N.any (·.1 == n) = false) : resolveName env n = pure none := by
  have : env.N.filter (·.1 == n) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha; simpa using List.any_eq_false.1 h2 a ha
  simp [resolveName, h1, this]

theorem resolveName_table (env : NEnv) {n : String} {x d : Id} (h : tableNameOf env.N x = some (n, d)) :
    resolveName env n = pure (some (x, d)) := by
  unfold tableNameOf at h; dsimp only at h
  split at h
  · rename_i n' a b hf
    have hf' := List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hf'
    obtain ⟨hx, hok⟩ := hf'
    simp only [constLike, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
    obtain ⟨⟨_, hship⟩, hall⟩ := hok
    rw [Option.map_eq_some_iff] at h
    obtain ⟨e, he, hed⟩ := h
    simp only [Prod.mk.injEq] at hed
    obtain ⟨rfl, rfl⟩ := hed
    have hhead : (env.N.filter (·.1 == n')).head? = some e := by rw [List.head?_filter]; exact he
    unfold resolveName
    simp only [hship]
    cases hfl : env.N.filter (·.1 == n') with
    | nil => rw [hfl] at hhead; simp at hhead
    | cons e' rest =>
      rw [hfl] at hhead hall
      simp at hhead
      subst hhead
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
      obtain ⟨he1, hrest⟩ := hall
      subst hx
      simp [he1]
      intro a b c hm hne
      exact absurd (by simpa using List.all_eq_true.1 hrest _ hm) hne
  · simp at h

theorem constLike_not_tagged {n : String} (h : constLike n = true) : isTagged n = false := by
  unfold constLike at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
  · simp at h

theorem nameOf_resolve (env : NEnv) {x d : Id} {n : String} (h : nameOf env.N x = some (n, d)) :
    resolveName env n = pure (some (x, d)) ∧ isTagged n = false := by
  unfold nameOf at h
  split at h
  · rename_i n' hs
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    unfold shippedNameOf at hs
    split at hs
    · rename_i a b hf
      split at hs
      · rename_i hl
        simp at hs; subst hs
        simp only [beq_iff_eq] at hl
        refine ⟨resolveName_shipped env hl, ?_⟩
        exact shipped_not_tagged _ (List.mem_of_find?_eq_some hf)
      · simp at hs
    · simp at hs
  · refine ⟨resolveName_table env h, ?_⟩
    unfold tableNameOf at h; dsimp only at h
    split at h
    · rename_i n' a b hf
      have hf' := List.find?_some hf
      simp only [Bool.and_eq_true] at hf'
      rw [Option.map_eq_some_iff] at h
      obtain ⟨e, -, hed⟩ := h
      simp only [Prod.mk.injEq] at hed
      obtain ⟨rfl, -⟩ := hed
      exact constLike_not_tagged hf'.2.1.1
    · simp at h

/-! ## Leaves of the walk -/

theorem Sim.of_run {C : Ctx} {acc : List Nat} {α} {m : NM α} {x : α} (h : ∀ s, m.run s = .ok (x, s)) :
    Sim C acc acc [] m x := fun s hs => ⟨s, h s, hs, fun _ h => h, fun _ h => by simp at h⟩

theorem lookup_binders (C : Ctx) {i : Nat} (hi : i < C.n) :
    ∀ (bound : List Nat), (∀ b ∈ bound, b < C.n) →
      List.lookup (C.vn i) (bound.map fun b => (C.vn b, b)) = if i ∈ bound then some i else none
  | [], _ => by simp
  | b :: bound, hb => by
    simp only [List.map_cons]
    by_cases e : i = b
    · subst e; simp [List.lookup]
    · have hne : C.vn i ≠ C.vn b := fun h => e (C.inj _ _ hi (hb b (by simp)) h)
      rw [lookup_cons_ne hne, lookup_binders C hi bound (fun b' h => hb b' (by simp [h]))]
      simp [e]

theorem lookup_binders_fresh (C : Ctx) {x : String} (hx : ∀ j, j < C.n → C.vn j ≠ x) :
    ∀ (bound : List Nat), (∀ b ∈ bound, b < C.n) → List.lookup x (bound.map fun b => (C.vn b, b)) = none
  | [], _ => by simp
  | b :: bound, hb => by
    simp only [List.map_cons]
    have hne : x ≠ C.vn b := fun h => hx b (hb b (by simp)) h.symm
    rw [lookup_cons_ne hne]
    exact lookup_binders_fresh C hx bound (fun b' h => hb b' (by simp [h]))

theorem inj_of_nodup_map {α β} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, hn, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hx, hn⟩ := hn
    simp only [List.mem_cons] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ha.trans hb.symm
    · subst ha; exact absurd (List.mem_map.2 ⟨b, hb, e.symm⟩) hx
    · subst hb; exact absurd (List.mem_map.2 ⟨a, ha, e⟩) hx
    · exact inj_of_nodup_map hn ha hb e

theorem localOf_of_mem (C : Ctx) {l : Local} (hl : l ∈ C.ls) :
    C.penv.localOf (localId C.H C.h l) = some l := by
  unfold PEnv.localOf
  simp only [Ctx.penv]
  cases e : C.ls.find? (fun l' => localId C.H C.h l' == localId C.H C.h l) with
  | none =>
    rw [List.find?_eq_none] at e
    exact absurd (by simp [Ctx.penv]) (e l hl)
  | some l' =>
    have h1 := List.mem_of_find?_eq_some e
    have h2 := List.find?_some e
    simp only [Ctx.penv, beq_iff_eq] at h2
    rw [inj_of_nodup_map C.nodup h1 hl h2]

theorem localOf_none (C : Ctx) {x : Id} (hx : x ∉ C.lsIds) : C.penv.localOf x = none := by
  unfold PEnv.localOf
  rw [List.find?_eq_none]
  intro l hl e
  simp only [Ctx.penv, beq_iff_eq] at e
  exact hx (List.mem_map.2 ⟨l, hl, e⟩)

theorem localOf_some (C : Ctx) {x : Id} {l : Local} (h : C.penv.localOf x = some l) :
    l ∈ C.ls ∧ localId C.H C.h l = x := by
  unfold PEnv.localOf at h
  have := List.find?_some h
  simp only [Ctx.penv, beq_iff_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this⟩

theorem bound_lt {C : Ctx} {bound acc : List Nat} {es : List Ev}
    (hR : es.foldl sstep acc = List.range C.n) (hbd : ∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) :
    ∀ b ∈ bound, b < C.n := fun b hb => mem_acc_lt hR (hbd b hb).1

theorem use_lt {acc : List Nat} {i : Nat} {rest : List Ev} {n : Nat}
    (hR : (Ev.use i :: rest).foldl sstep acc = List.range n) : i < n := by
  have := (prefix_fold (sstep acc (.use i)) rest).subset
  simp only [List.foldl_cons] at hR
  rw [hR] at this
  have h2 : i ∈ sstep acc (.use i) := by
    simp only [sstep]; split
    · rename_i h; simpa using h
    · simp
  simpa using this h2

theorem sim_var (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) {acc : List Nat} {rest : List Ev} {i : Nat}
    (hR : (Ev.use i :: rest).foldl sstep acc = List.range C.n)
    (hbd : ∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) (hE : (C.pc bound).var i = none) :
    Sim C acc (sstep acc (.use i)) [] (normTerm (C.env bound sc ps) (.var (C.vn i))) (.var i) := by
  have hi := use_lt hR
  have hblt := bound_lt hR hbd
  rw [normTerm.eq_2 _ _ (C.us i hi)]
  simp only [Ctx.env]
  rw [lookup_binders C hi bound hblt]
  by_cases hib : i ∈ bound
  · simp only [hib, ite_true]
    have : sstep acc (.use i) = acc := by simp [sstep, (hbd i hib).1]
    rw [this]
    exact Sim.pure _
  · simp only [hib, ite_false]
    have hbs : i ∉ C.bs := by
      intro h
      simp [PCheck.var, Ctx.pc, h, hib] at hE
    by_cases hia : i ∈ acc
    · have : sstep acc (.use i) = acc := by simp [sstep, hia]
      rw [this]
      exact Sim.weaken (by simp) (Sim.bind (sim_namedVar_old hi hbs hia) (Sim.pure _))
    · have e : sstep acc (.use i) = acc ++ [i] := by simp [sstep, hia]
      rw [e]
      simp only [List.foldl_cons, e] at hR
      have := (new_site hR).1
      exact Sim.weaken (by simp) (Sim.bind (sim_namedVar_new hi hbs hia this) (Sim.pure _))

/-- The names a written piece holds are none of the variable names. -/
def Fresh (C : Ctx) (names : List String) : Prop := ∀ x ∈ names, ∀ j, j < C.n → C.vn j ≠ x

theorem sim_const (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) {acc : List Nat} {x : Id}
    (hblt : ∀ b ∈ bound, b < C.n) (hx : x.raw < 2 ^ 128) (hfr : Fresh C (termNames (C.penv.constTerm x))) :
    Sim C acc acc [] (normTerm (C.env bound sc ps) (C.penv.constTerm x)) (.const x) := by
  apply Sim.of_run
  intro s
  unfold PEnv.constTerm at hfr ⊢
  split
  · rename_i n d hn
    rw [hn] at hfr
    have hb : List.lookup n (bound.map fun b => (C.vn b, b)) = none :=
      lookup_binders_fresh C (hfr n (by simp [termNames])) bound hblt
    obtain ⟨hr, ht⟩ := nameOf_resolve (C.env bound sc ps) (x := x) (d := d) (n := n) hn
    rw [normTerm.eq_3]
    simp only [Ctx.env] at hr ⊢
    simp [hb, ht, hr, StateT.run]
    rfl
  · rename_i hn
    rw [hn] at hfr
    have hb : List.lookup "metastrudel.ref" (bound.map fun b => (C.vn b, b)) = none :=
      lookup_binders_fresh C (hfr _ (by simp [refTerm, termNames, termNamesL])) bound hblt
    simp [refTerm, normTerm, Ctx.env, hb, parseRefText_idHex x hx, StateT.run]
    rfl

theorem sim_val (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) {acc : List Nat} {v : Value}
    (hblt : ∀ b ∈ bound, b < C.n) (hin : v.inBounds = true) (hfr : Fresh C (termNames (valueTerm v))) :
    Sim C acc acc [] (normTerm (C.env bound sc ps) (valueTerm v)) (.val v) :=
  Sim.of_run fun s => normTerm_valueTerm _ v s hin fun y hy => lookup_binders_fresh C (hfr y hy) bound hblt

def slotOk (o : Bool) : Option Slot → Bool
  | some x => x.ok o
  | none => true

theorem constTerm_ne (C : Ctx) (x : Id) : C.penv.constTerm x ≠ .var "_" := by
  unfold PEnv.constTerm; split <;> simp [refTerm]

theorem valueTerm_ne (v : Value) : valueTerm v ≠ .var "_" := by
  cases v <;> simp [valueTerm] <;> split <;> simp

theorem sim_slot (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (o : Bool) {acc : List Nat}
    {rest : List Ev} (sl : Option Slot)
    (hR : (optEvs sl ++ rest).foldl sstep acc = List.range C.n)
    (hbd : ∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) (hE : (C.pc bound).slot sl = none)
    (hok : slotOk o sl = true) (hx : ∀ x, sl = some (.const x) → x.raw < 2 ^ 128)
    (hfr : Fresh C (termNames (slotAst C.penv sl))) :
    Sim C acc ((optEvs sl).foldl sstep acc) [] (normSlot (C.env bound sc ps) o (slotAst C.penv sl)) sl := by
  have hblt := bound_lt hR hbd
  match sl with
  | none =>
    simp only [slotAst, optEvs, List.foldl_nil]
    rw [normSlot.eq_1]
    exact Sim.pure _
  | some (.var i) =>
    simp only [slotAst, optEvs, Slot.evs, List.foldl_cons, List.foldl_nil]
    simp only [optEvs, Slot.evs, List.singleton_append] at hR
    have hi := use_lt hR
    change Sim C acc _ [] (normSlot (C.env bound sc ps) o (.var (C.vn i))) _
    rw [normSlot.eq_2 _ _ _ (fun h => C.us i hi (Elpi.Host.Ast.Term.var.inj h))]
    exact Sim.weaken (by simp) (Sim.bind (sim_var C bound sc ps hR hbd hE) (Sim.pure _))
  | some (.const x) =>
    simp only [slotAst, optEvs, Slot.evs, List.foldl_nil]
    rw [normSlot.eq_2 _ _ _ (constTerm_ne C x)]
    exact Sim.weaken (by simp) (Sim.bind (sim_const C bound sc ps hblt (hx x rfl) hfr) (Sim.pure _))
  | some (.val v) =>
    simp only [slotAst, optEvs, Slot.evs, List.foldl_nil]
    simp only [slotOk, Slot.ok, Bool.and_eq_true] at hok
    rw [normSlot.eq_2 _ _ _ (valueTerm_ne v)]
    refine Sim.weaken (by simp) (Sim.bind (R2 := []) (sim_val C bound sc ps hblt hok.2 hfr) ?_)
    simp only [hok.1, ite_true]
    exact Sim.pure _

/-! ## Terms -/

theorem orElse_none {α} {a b : Option α} : (a <|> b) = none ↔ a = none ∧ b = none := by
  cases a <;> simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse]

theorem ref_tagged : isTagged "metastrudel.ref" = true := by simp [isTagged]

theorem ne_ref_of_not_tagged {n : String} (h : isTagged n = false) : n ≠ "metastrudel.ref" := by
  intro e; subst e; rw [ref_tagged] at h; cases h

theorem sym_of_symIds {C : Ctx} {f : Id} (h : f ∈ (C.pc []).symIds) :
    ∃ n, Local.sym n ∈ C.ls ∧ localId C.H C.h (.sym n) = f := by
  simp only [Ctx.pc, List.mem_filterMap] at h
  obtain ⟨l, hl, e⟩ := h
  cases l with
  | sym n => simp at e; exact ⟨n, hl, e⟩
  | pred _ _ => simp at e

theorem fresh_append {C : Ctx} {a b : List String} (h : Fresh C (a ++ b)) : Fresh C a ∧ Fresh C b :=
  ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩

theorem hbd_mono {C : Ctx} {bound acc acc' : List Nat} (hp : acc <+: acc') (h : ∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) :
    ∀ b ∈ bound, b ∈ acc' ∧ b ∈ C.bs := fun b hb => ⟨hp.subset (h b hb).1, (h b hb).2⟩

mutual
theorem sim_term (C : Ctx) (sc : Term) (ps : Elpi.Pos) : ∀ (t : Term) (bound acc : List Nat) (rest : List Ev) (d : Nat),
    (t.evs ++ rest).foldl sstep acc = List.range C.n →
    (∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) →
    (∀ b, Ev.bind b ∈ t.evs → b ∈ C.bs) →
    termError (C.pc bound) t = none →
    Term.ok d t = true →
    (∀ x ∈ t.refs, x.raw < 2 ^ 128) →
    Fresh C (termNames (termAst C.penv t)) →
    Sim C acc (t.evs.foldl sstep acc) t.refs (normTerm (C.env bound sc ps) (termAst C.penv t)) t
  | .var i, bound, acc, rest, d, hR, hbd, _, hE, _, _, _ => by
    simp only [Term.evs, List.singleton_append] at hR
    simp only [termAst, Term.evs, List.foldl_cons, List.foldl_nil, Term.refs]
    exact sim_var C bound sc ps hR hbd hE
  | .const x, bound, acc, rest, d, hR, hbd, _, hE, _, hx, hfr => by
    simp only [termAst, Term.evs, List.foldl_nil, Term.refs]
    have hnl : x ∉ C.lsIds := by
      intro h; simp [termError, PCheck.const, Ctx.pc, h] at hE
    exact Sim.weaken (by simp [hnl]) (sim_const C bound sc ps (bound_lt hR hbd) (hx x (by simp [Term.refs])) hfr)
  | .val v, bound, acc, rest, d, hR, hbd, _, _, hok, _, hfr => by
    simp only [termAst, Term.evs, List.foldl_nil, Term.refs]
    have hin : v.inBounds = true := by
      cases d with
      | zero => simp [Term.ok] at hok
      | succ d => simpa [Term.ok] using hok
    exact sim_val C bound sc ps (bound_lt hR hbd) hin hfr
  | .app f args, bound, acc, rest, d, hR, hbd, hbind, hE, hok, hx, hfr => by
    have hblt := bound_lt hR hbd
    simp only [termError, orElse_none] at hE
    obtain ⟨hc, hE⟩ := hE
    have hargs : ∀ d', Term.ok d' (.app f args) = true → args.all (Term.ok (d' - 1)) = true := by
      intro d' h; cases d' with
      | zero => simp [Term.ok] at h
      | succ d' => simp only [Term.ok, Bool.and_eq_true] at h; simpa using h.2
    have hIH := sim_terms C sc ps args bound acc rest (d - 1) (by simpa [Term.evs] using hR) hbd
      (fun b hb => hbind b (by simpa [Term.evs] using hb)) hE (hargs d hok)
      (fun x h => hx x (by simp [Term.refs, h]))
    simp only [Term.evs, Term.refs]
    by_cases hf : (C.pc bound).lsIds.contains f = true
    · simp only [hf, ite_true] at hc
      have hs : f ∈ (C.pc bound).symIds := by
        cases e : (C.pc bound).symIds.contains f <;> simp_all
      obtain ⟨n, hn, rfl⟩ := sym_of_symIds hs
      obtain ⟨h1, h2, h3, -⟩ := C.shadow _ hn
      simp only [Local.name] at h1 h2 h3
      simp only [termAst, localOf_of_mem C hn] at hfr ⊢
      have hfn : ∀ j, j < C.n → C.vn j ≠ n := hfr n (by simp [termNames])
      have hb := lookup_binders_fresh C hfn bound hblt
      rw [normTerm_app_plain _ n _ hb (ne_ref_of_not_tagged h3) h3]
      rw [resolveName_none _ h1 h2, pure_bind]
      exact Sim.weaken (fun z hz _ => by simpa using hz)
        (Sim.bind (sim_addLocal (C.env bound sc ps) hn rfl rfl)
          (Sim.bind (hIH (fun y hy => hfr y (by simp [termNames, hy]))) (Sim.pure _)))
    · simp only [hf, Bool.false_eq_true, ite_false] at hc
      cases hno : nameOf (C.pc bound).N f with
      | none => simp [hno] at hc
      | some p =>
        obtain ⟨n, dd⟩ := p
        have hnl : f ∉ C.lsIds := by simpa [Ctx.pc] using hf
        obtain ⟨hr, ht⟩ := nameOf_resolve (C.env bound sc ps) (x := f) (d := dd) (n := n) hno
        simp only [termAst, localOf_none C hnl] at hfr ⊢
        have hno' : nameOf C.penv.N f = some (n, dd) := hno
        simp only [hno'] at hfr ⊢
        simp only [termNames] at hfr
        have hfn : ∀ j, j < C.n → C.vn j ≠ n := hfr n (by simp [termNames])
        have hb := lookup_binders_fresh C hfn bound hblt
        rw [normTerm_app_plain _ n _ hb (ne_ref_of_not_tagged ht) ht]
        rw [hr, pure_bind]
        refine Sim.weaken ?_
          (Sim.bind (Sim.pure f)
            (Sim.bind (hIH (fun y hy => hfr y (by simp [termNames, hy]))) (Sim.pure _)))
        intro z hz hl
        simp at hz
        rcases hz with rfl | hz
        · exact absurd hl hnl
        · simpa using hz

  | .lam b t, bound, acc, rest, d, hR, hbd, hbind, hE, hok, hx, hfr => by
    have hR' : (t.evs ++ rest).foldl sstep (acc ++ [b]) = List.range C.n := by
      simpa [Term.evs, sstep] using hR
    have hb1 := (new_site hR').1
    have hbb : b ∈ C.bs := hbind b (by simp [Term.evs])
    have hok' : Term.ok (d - 1) t = true := by
      cases d with
      | zero => simp [Term.ok] at hok
      | succ d => simp only [Term.ok, Bool.and_eq_true] at hok; simpa using hok.2
    have hbd' : ∀ b' ∈ b :: bound, b' ∈ acc ++ [b] ∧ b' ∈ C.bs := by
      intro b' hb'
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨by simp, hbb⟩
      · exact ⟨by simp [(hbd b' hb').1], (hbd b' hb').2⟩
    have IH := sim_term C sc ps t (b :: bound) (acc ++ [b]) rest (d - 1) hR' hbd'
      (fun b' hb' => hbind b' (by simp [Term.evs, hb'])) hE hok' (fun x h => hx x (by simpa [Term.refs] using h))
      (by simpa [termAst, termNames] using hfr)
    simp only [termAst, Term.evs, Term.refs, List.foldl_cons]
    rw [normTerm.eq_def]
    simp only
    exact Sim.weaken (fun z hz _ => by simpa using hz)
      (Sim.bind (sim_freshVar_binder (C.vn b) hb1 hbb) (Sim.bind IH (Sim.pure _)))
theorem sim_terms (C : Ctx) (sc : Term) (ps : Elpi.Pos) : ∀ (ts : List Term) (bound acc : List Nat) (rest : List Ev) (d : Nat),
    (Term.evsL ts ++ rest).foldl sstep acc = List.range C.n →
    (∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) →
    (∀ b, Ev.bind b ∈ Term.evsL ts → b ∈ C.bs) →
    termsError (C.pc bound) ts = none →
    ts.all (Term.ok d) = true →
    (∀ x ∈ Term.refsL ts, x.raw < 2 ^ 128) →
    Fresh C (termNamesL (termsAst C.penv ts)) →
    Sim C acc ((Term.evsL ts).foldl sstep acc) (Term.refsL ts) (normTerms (C.env bound sc ps) (termsAst C.penv ts)) ts
  | [], bound, acc, rest, d, _, _, _, _, _, _, _ => by
    simp only [termsAst, Term.evsL, List.foldl_nil, Term.refsL]
    rw [normTerms]
    exact Sim.pure _
  | t :: ts, bound, acc, rest, d, hR, hbd, hbind, hE, hok, hx, hfr => by
    simp only [termsAst, termNamesL] at hfr ⊢
    obtain ⟨hf1, hf2⟩ := fresh_append hfr
    simp only [Term.evsL, List.append_assoc] at hR
    simp only [termsError, orElse_none] at hE
    simp only [List.all_cons, Bool.and_eq_true] at hok
    simp only [Term.refsL, List.mem_append] at hx
    have h1 := sim_term C sc ps t bound acc (Term.evsL ts ++ rest) d hR hbd
      (fun b hb => hbind b (by simp [Term.evsL, hb])) hE.1 hok.1 (fun x h => hx x (Or.inl h)) hf1
    rw [List.foldl_append] at hR
    have h2 := sim_terms C sc ps ts bound _ rest d hR (hbd_mono (prefix_fold _ _) hbd)
      (fun b hb => hbind b (by simp [Term.evsL, hb])) hE.2 hok.2 (fun x h => hx x (Or.inr h)) hf2
    rw [normTerms]
    simp only [Term.evsL, Term.refsL, List.foldl_append]
    exact Sim.weaken (fun z hz _ => by simpa using hz) (Sim.bind h1 (Sim.bind h2 (Sim.pure _)))
end

/-! ## Goals in term form -/


theorem got_call (bs : List String) (n : String) (args : List Elpi.Host.Ast.Term) (F : Nat) (hn : n ∉ specialGoal) :
    goalOfTerm bs (F + 1) (goalTerm (.call n args)) = .call n args := by
  simp only [specialGoal, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hn
  cases args with
  | nil =>
    simp only [goalTerm, goalOfTerm]
    split
    · rfl
    · first | rfl | (split <;> simp_all)
  | cons a as =>
    simp only [goalTerm, goalOfTerm]
    split
    · rfl
    · first | rfl | (split <;> simp_all)


theorem astTermSize_pos (t : Elpi.Host.Ast.Term) : 1 ≤ astTermSize t := by
  cases t <;> simp [astTermSize] <;> omega

theorem special_sub : ∀ n ∈ specialGoal, n ∈ reservedGoal := by decide

theorem not_special_of_plainOk {env : PEnv} {n : String} (h : env.plainOk n = true) : n ∉ specialGoal := by
  intro hm
  simp only [PEnv.plainOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  have := special_sub n hm
  simp [this] at h

theorem callAst_cases (env : PEnv) (p : Id) (args : List ATerm) :
    callAst env p args = .fail ∨ callAst env p args = .cut ∨
      ∃ n as, callAst env p args = .call n as ∧ n ∉ specialGoal := by
  unfold callAst
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl rfl)
  right; right
  split
  · rename_i n k _
    split
    · rename_i h; exact ⟨_, _, rfl, not_special_of_plainOk h⟩
    · exact ⟨_, _, rfl, by decide⟩
  · split
    · split
      · rename_i h; simp only [Bool.and_eq_true] at h; exact ⟨_, _, rfl, not_special_of_plainOk h.1⟩
      · exact ⟨_, _, rfl, by decide⟩
    · exact ⟨_, _, rfl, by decide⟩

theorem matchAst_cases (env : PEnv) (m : MatchPat) :
    ∃ n as, matchAst env m = .call n as ∧ n ∉ specialGoal := by
  unfold matchAst
  dsimp only
  split
  · split
    · split
      · rename_i h; simp only [Bool.and_eq_true] at h; exact ⟨_, _, rfl, not_special_of_plainOk h.2⟩
      · exact ⟨_, _, rfl, by decide⟩
    · exact ⟨_, _, rfl, by decide⟩
  all_goals exact ⟨_, _, rfl, by decide⟩

theorem localId_ne_answer (H : Bytes → Bytes) (h : Id) (l : Local) : localId H h l ≠ answer := by
  intro e
  have : (localId H h l).raw = 32899 := by rw [e]; rfl
  cases l <;> simp [localId, contentId, hashToId, Id.kindBit] at this <;> omega

theorem head_of_headOk {C : Ctx} {p : Id} {k : Nat} (h : headOk C.H C.h C.ls p k = true) :
    ∃ m, Local.pred m k ∈ C.ls ∧ localId C.H C.h (.pred m k) = p := by
  simp only [headOk, List.any_eq_true] at h
  obtain ⟨l, hl, e⟩ := h
  cases l with
  | pred m k' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨e1, rfl⟩ := e
    exact ⟨m, hl, e1⟩
  | sym _ => simp at e

theorem headAst_local {C : Ctx} {m : String} {k : Nat} (hm : Local.pred m k ∈ C.ls) (as : List ATerm) :
    headAst C.penv (localId C.H C.h (.pred m k)) as = (m, if as.isEmpty then .const m else .app (.const m) as) := by
  have hne : (localId C.H C.h (.pred m k) == answer) = false := by
    simpa using localId_ne_answer C.H C.h (.pred m k)
  simp only [headAst, hne, localOf_of_mem C hm, Local.name]
  rfl


def BsOk (bs : List String) : Prop := ∀ x ∈ bs, x ∉ hypSpecial

theorem bs_nm (bs : List String) (hbs : BsOk bs) (x : String) (hx : x ∈ hypSpecial) : x ∉ bs :=
  fun h => hbs x h hx

theorem bs_not (bs : List String) (hbs : BsOk bs) (x : String) (hx : x ∈ hypSpecial) : bs.contains x = false := by
  cases e : bs.contains x
  · rfl
  · exact absurd hx (hbs x (by simpa using e))

theorem head_names {C : Ctx} {m : String} {k : Nat} (hm : Local.pred m k ∈ C.ls) :
    m ≠ "," ∧ m ≠ "::" ∧ m ≠ "[]" ∧ m ≠ ":-" := by
  obtain ⟨h1, -, -, h4⟩ := C.shadow _ hm
  obtain ⟨h5, h6⟩ := h4 m k rfl
  simp only [Local.name] at h1
  refine ⟨h5, ?_, ?_, h6⟩
  · intro e; subst e; have := cons_shipped; rw [h1] at this; cases this
  · intro e; subst e; have := nil_shipped; rw [h1] at this; cases this

theorem goalAst_ne_true (env : PEnv) (g : Goal) : goalAst env g ≠ .true := by
  cases g with
  | match_ m => obtain ⟨n, as, e, -⟩ := matchAst_cases env m; simp [goalAst, e]
  | call p args =>
    rcases callAst_cases env p (termsAst env args) with e | e | ⟨n, as, e, -⟩ <;> simp [goalAst, e]
  | _ => simp [goalAst]

theorem goalsAst_ne_true (env : PEnv) (g : Goal) (gs : List Goal) : goalsAst env (g :: gs) ≠ .true := by
  cases gs with
  | nil => simpa [goalsAst] using goalAst_ne_true env g
  | cons _ _ => simp [goalsAst]

/-- The hypothesis `hypsAst` writes for one clause. -/
def hypOf (env : PEnv) : Clause → Elpi.Host.Ast.Hyp
  | .mk p args body => .mk (headAst env p (termsAst env args)).2 (goalsAst env body)

theorem hypsAst_cons (env : PEnv) (c : Clause) (cs : List Clause) :
    hypsAst env (c :: cs) = hypOf env c :: hypsAst env cs := by
  cases c; simp [hypsAst, hypOf]

mutual
theorem got_goal (C : Ctx) (hvn : ∀ i, C.vn i ∉ hypSpecial) : ∀ (g : Goal) (bs : List String) (D F : Nat),
    BsOk bs → Goal.ok C.H C.h C.ls D g = true → astTermSize (goalTerm (goalAst C.penv g)) ≤ F →
    goalOfTerm bs F (goalTerm (goalAst C.penv g)) = goalAst C.penv g
  | .match_ m, bs, D, F, _, _, hF => by
    obtain ⟨n, as, e, hn⟩ := matchAst_cases C.penv m
    simp only [goalAst, e] at hF ⊢
    cases F with
    | zero => have := astTermSize_pos (goalTerm (.call n as)); omega
    | succ F => exact got_call bs n as F hn
  | .call p args, bs, D, F, _, _, hF => by
    simp only [goalAst] at hF ⊢
    cases F with
    | zero => have := astTermSize_pos (goalTerm (callAst C.penv p (termsAst C.penv args))); omega
    | succ F =>
      rcases callAst_cases C.penv p (termsAst C.penv args) with e | e | ⟨n, as, e, hn⟩ <;> rw [e]
      · simp [goalTerm, goalOfTerm, bs_not bs ‹_› "fail" (by decide), bs_nm bs ‹_› "fail" (by decide)]
      · simp [goalTerm, goalOfTerm, bs_not bs ‹_› "!" (by decide), bs_nm bs ‹_› "!" (by decide)]
      · exact got_call bs n as F hn
  | .or l r, bs, D, F, hbs, hok, hF => by
    cases D with
    | zero => simp [Goal.ok] at hok
    | succ D =>
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [goalAst, goalTerm, astTermSize, astTermSizeL] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp only [goalOfTerm, bs_not bs hbs ";" (by decide), bs_nm bs hbs ";" (by decide), Bool.false_eq_true, ite_false]
    rw [got_goals C hvn l bs D f hbs hok.1.2 (by omega), got_goals C hvn r bs D f hbs hok.2 (by omega)]
  | .not b, bs, D, F, hbs, hok, hF => by
    cases D with
    | zero => simp [Goal.ok] at hok
    | succ D =>
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [goalAst, goalTerm, astTermSize, astTermSizeL] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp only [goalOfTerm, bs_not bs hbs "not" (by decide), bs_nm bs hbs "not" (by decide), Bool.false_eq_true, ite_false]
    rw [got_goals C hvn b bs D f hbs hok.2 (by omega)]
  | .pi x b, bs, D, F, hbs, hok, hF => by
    cases D with
    | zero => simp [Goal.ok] at hok
    | succ D =>
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [goalAst, goalTerm, astTermSize, astTermSizeL] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp only [goalOfTerm, bs_not bs hbs "pi" (by decide), bs_nm bs hbs "pi" (by decide), Bool.false_eq_true, ite_false]
    have hbs' : BsOk (C.penv.vname x :: bs) := by
      intro y hy; rcases List.mem_cons.1 hy with rfl | hy
      · exact hvn x
      · exact hbs y hy
    rw [got_goals C hvn b _ D f hbs' hok.2 (by omega)]
  | .sigma x b, bs, D, F, hbs, hok, hF => by
    cases D with
    | zero => simp [Goal.ok] at hok
    | succ D =>
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [goalAst, goalTerm, astTermSize, astTermSizeL] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp only [goalOfTerm, bs_not bs hbs "sigma" (by decide), bs_nm bs hbs "sigma" (by decide), Bool.false_eq_true, ite_false]
    have hbs' : BsOk (C.penv.vname x :: bs) := by
      intro y hy; rcases List.mem_cons.1 hy with rfl | hy
      · exact hvn x
      · exact hbs y hy
    rw [got_goals C hvn b _ D f hbs' hok.2 (by omega)]
  | .hyp a b, bs, D, F, hbs, hok, hF => by
    cases D with
    | zero => simp [Goal.ok] at hok
    | succ D =>
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [goalAst, goalTerm, astTermSize, astTermSizeL] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp only [goalOfTerm, bs_not bs hbs "=>" (by decide), bs_nm bs hbs "=>" (by decide), Bool.false_eq_true, ite_false]
    rw [got_hyps C hvn a bs D f hbs hok.1.2 (by omega), got_goals C hvn b bs D f hbs hok.2 (by omega)]
  | .within s b, bs, D, F, _, _, hF => by
    simp only [goalAst] at hF ⊢
    cases F with
    | zero => have := astTermSize_pos (goalTerm (.call "|-" [slotAst C.penv (some s), goalTerm (goalsAst C.penv b)])); omega
    | succ F => exact got_call bs _ _ F (by decide)
theorem got_goals (C : Ctx) (hvn : ∀ i, C.vn i ∉ hypSpecial) : ∀ (gs : List Goal) (bs : List String) (D F : Nat),
    BsOk bs → Goal.okL C.H C.h C.ls D gs = true → astTermSize (goalTerm (goalsAst C.penv gs)) ≤ F →
    goalOfTerm bs F (goalTerm (goalsAst C.penv gs)) = goalsAst C.penv gs
  | [], bs, D, F, hbs, _, hF => by
    simp only [goalsAst, goalTerm, astTermSize] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp [goalOfTerm, bs_not bs hbs "true" (by decide), bs_nm bs hbs "true" (by decide)]
  | [g], bs, D, F, hbs, hok, hF => by
    simp only [Goal.okL, Bool.and_eq_true] at hok
    simp only [goalsAst] at hF ⊢
    exact got_goal C hvn g bs D F hbs hok.1 hF
  | g :: g' :: gs, bs, D, F, hbs, hok, hF => by
    simp only [Goal.okL, Bool.and_eq_true] at hok
    simp only [goalsAst, goalListAst, goalTerm, goalTerms, astTermSize, astTermSizeL] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp only [goalOfTerm, bs_not bs hbs "," (by decide), bs_nm bs hbs "," (by decide), Bool.false_eq_true, ite_false]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [goalsOfTerms]
    rw [got_goal C hvn g bs D f' hbs hok.1 (by omega)]
    have := got_list C hvn (g' :: gs) bs D f' hbs (by simp only [Goal.okL, Bool.and_eq_true]; exact hok.2)
      (by simp only [goalListAst, goalTerms, astTermSizeL]; omega)
    simp only [goalListAst, goalTerms] at this
    rw [this]
theorem got_list (C : Ctx) (hvn : ∀ i, C.vn i ∉ hypSpecial) : ∀ (gs : List Goal) (bs : List String) (D F : Nat),
    BsOk bs → Goal.okL C.H C.h C.ls D gs = true → astTermSizeL (goalTerms (goalListAst C.penv gs)) ≤ F →
    goalsOfTerms bs F (goalTerms (goalListAst C.penv gs)) = goalListAst C.penv gs
  | [], bs, D, F, _, _, _ => by
    cases F <;> simp [goalListAst, goalTerms, goalsOfTerms]
  | g :: gs, bs, D, F, hbs, hok, hF => by
    simp only [Goal.okL, Bool.and_eq_true] at hok
    simp only [goalListAst, goalTerms, astTermSizeL] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp only [goalsOfTerms]
    rw [got_goal C hvn g bs D f hbs hok.1 (by omega), got_list C hvn gs bs D f hbs hok.2 (by omega)]
theorem got_hyps (C : Ctx) (hvn : ∀ i, C.vn i ∉ hypSpecial) : ∀ (cs : List Clause) (bs : List String) (D F : Nat),
    BsOk bs → Clause.okL C.H C.h C.ls D cs = true → astTermSize (hypsTerm (hypsAst C.penv cs)) ≤ F →
    hypsOfTerm bs F (hypsTerm (hypsAst C.penv cs)) = hypsAst C.penv cs
  | [], bs, D, F, hbs, _, hF => by
    simp only [hypsAst, hypsTerm, astTermSize] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp [hypsOfTerm, bs_not bs hbs "[]" (by decide), bs_nm bs hbs "[]" (by decide)]
  | [c], bs, D, F, hbs, hok, hF => by
    simp only [Clause.okL, Bool.and_eq_true] at hok
    simp only [hypsAst_cons, hypsAst, hypsTerm] at hF ⊢
    exact got_hyp C hvn c bs D F hbs hok.1 hF
  | c :: c' :: cs, bs, D, F, hbs, hok, hF => by
    simp only [Clause.okL, Bool.and_eq_true] at hok
    have hL := got_hypsL C hvn (c' :: cs) bs
    simp only [hypsAst_cons, hypTerms, astTermSizeL] at hL
    simp only [hypsAst_cons, hypsTerm, hypTerms, astTermSize, astTermSizeL] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp only [hypsOfTerm, bs_not bs hbs "," (by decide), bs_nm bs hbs "," (by decide), Bool.false_eq_true, ite_false]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [hypsOfTerms]
    rw [got_hyp C hvn c bs D f' hbs hok.1 (by omega)]
    rw [hL D f' hbs (by simp [Clause.okL, hok.2.1, hok.2.2]) (by omega)]
    rfl
theorem got_hypsL (C : Ctx) (hvn : ∀ i, C.vn i ∉ hypSpecial) : ∀ (cs : List Clause) (bs : List String) (D F : Nat),
    BsOk bs → Clause.okL C.H C.h C.ls D cs = true → astTermSizeL (hypTerms (hypsAst C.penv cs)) ≤ F →
    hypsOfTerms bs F (hypTerms (hypsAst C.penv cs)) = hypsAst C.penv cs
  | [], bs, D, F, _, _, _ => by
    cases F <;> simp [hypsAst, hypTerms, hypsOfTerms]
  | c :: cs, bs, D, F, hbs, hok, hF => by
    simp only [Clause.okL, Bool.and_eq_true] at hok
    simp only [hypsAst_cons, hypTerms, astTermSizeL] at hF ⊢
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    simp only [hypsOfTerms]
    rw [got_hyp C hvn c bs D f hbs hok.1 (by omega), got_hypsL C hvn cs bs D f hbs hok.2 (by omega)]
    rfl
theorem got_hyp (C : Ctx) (hvn : ∀ i, C.vn i ∉ hypSpecial) : ∀ (c : Clause) (bs : List String) (D F : Nat),
    BsOk bs → Clause.ok C.H C.h C.ls D c = true →
    astTermSize (hypTerm (hypOf C.penv c)) ≤ F → hypsOfTerm bs F (hypTerm (hypOf C.penv c)) = [hypOf C.penv c]
  | .mk p args body, bs, D, F, hbs, hok, hF => by
    simp only [hypOf] at hF ⊢
    cases D with
    | zero => simp [Clause.ok] at hok
    | succ D =>
    simp only [Clause.ok, Bool.and_eq_true] at hok
    obtain ⟨m, hm, rfl⟩ := head_of_headOk hok.1.1.1.1
    obtain ⟨n1, n2, n3, n4⟩ := head_names hm
    rw [headAst_local hm] at hF ⊢
    simp only at hF ⊢
    generalize hhd : (if (termsAst C.penv args).isEmpty = true then Elpi.Host.Ast.Term.const m
      else (Elpi.Host.Ast.Term.const m).app (termsAst C.penv args)) = hd at hF ⊢
    have hhd' : hypsOfTerm bs F hd = [.mk hd .true] := by
      cases F with
      | zero => simp [hypsOfTerm]
      | succ F =>
        split at hhd <;> subst hhd
        · simp [hypsOfTerm, n3]
        · simp only [hypsOfTerm]
          split
          · rfl
          · split <;> simp_all
    cases body with
    | nil => simpa [goalsAst, hypTerm] using hhd'
    | cons g gs =>
      have hne := goalsAst_ne_true C.penv g gs
      have ht : hypTerm (.mk hd (goalsAst C.penv (g :: gs))) =
          .app (.const ":-") [hd, goalTerm (goalsAst C.penv (g :: gs))] := by
        generalize goalsAst C.penv (g :: gs) = G at hne ⊢
        cases G <;> first | exact absurd rfl hne | simp [hypTerm]
      rw [ht] at hF ⊢
      simp only [astTermSize, astTermSizeL] at hF
      obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
      simp only [hypsOfTerm, bs_not bs hbs ":-" (by decide), bs_nm bs hbs ":-" (by decide), Bool.false_eq_true, ite_false]
      rw [got_goals C hvn (g :: gs) bs D f hbs hok.2 (by omega)]
end


/-! ## Fuel -/

mutual
def ng : Goal → Nat
  | .match_ _ | .call _ _ => 1
  | .or l r => max (na l) (na r) + 1
  | .not b | .pi _ b | .sigma _ b => na b + 1
  | .hyp a b => max (nh a) (na b) + 1
  | .within _ b => na b + 2
def na : List Goal → Nat
  | [] => 1
  | [g] => ng g
  | g :: g' :: gs => max (ng g) (ngl (g' :: gs)) + 2
def ngl : List Goal → Nat
  | [] => 1
  | g :: gs => max (ng g) (ngl gs) + 1
def nh : List Clause → Nat
  | [] => 1
  | .mk _ _ body :: cs => max (na body) (nh cs) + 1
end

theorem ngl_cons_eq (g g' : Goal) (gs : List Goal) : na (g :: g' :: gs) = ngl (g :: g' :: gs) + 1 := by
  simp [na, ngl]

theorem fb_hyp (env : PEnv) (hd : ATerm) (body : List Goal)
    (h : na body ≤ astTermSize (goalTerm (goalsAst env body)) + 1) :
    na body ≤ astTermSize (hypTerm (.mk hd (goalsAst env body))) := by
  cases body with
  | nil =>
    have := astTermSize_pos (hypTerm (.mk hd (goalsAst env [])))
    simp only [na]; omega
  | cons g gs =>
    have hne := goalsAst_ne_true env g gs
    have ht : hypTerm (.mk hd (goalsAst env (g :: gs))) =
        .app (.const ":-") [hd, goalTerm (goalsAst env (g :: gs))] := by
      generalize goalsAst env (g :: gs) = G at hne ⊢
      cases G <;> first | exact absurd rfl hne | simp [hypTerm]
    rw [ht]
    simp only [astTermSize, astTermSizeL]
    omega

mutual
theorem fb_goal (env : PEnv) : ∀ g : Goal,
    ng g ≤ astGoalSize (goalAst env g) ∧ ng g ≤ astTermSize (goalTerm (goalAst env g))
  | .match_ m => by
    obtain ⟨n, as, e, -⟩ := matchAst_cases env m
    simp only [ng, goalAst, e]
    have := astTermSize_pos (goalTerm (.call n as))
    constructor
    · simp [astGoalSize]
    · exact this
  | .call p args => by
    simp only [ng, goalAst]
    have := astTermSize_pos (goalTerm (callAst env p (termsAst env args)))
    refine ⟨?_, this⟩
    rcases callAst_cases env p (termsAst env args) with e | e | ⟨n, as, e, -⟩ <;> rw [e] <;> simp [astGoalSize]
  | .or l r => by
    have h1 := fb_goals env l; have h2 := fb_goals env r
    simp only [ng, goalAst, goalTerm, astGoalSize, astTermSize, astTermSizeL]
    omega
  | .not b => by
    have h1 := fb_goals env b
    simp only [ng, goalAst, goalTerm, astGoalSize, astTermSize, astTermSizeL]
    omega
  | .pi x b => by
    have h1 := fb_goals env b
    simp only [ng, goalAst, goalTerm, astGoalSize, astTermSize, astTermSizeL]
    omega
  | .sigma x b => by
    have h1 := fb_goals env b
    simp only [ng, goalAst, goalTerm, astGoalSize, astTermSize, astTermSizeL]
    omega
  | .hyp a b => by
    have h1 := fb_goals env b; have h2 := fb_hyps env a
    simp only [ng, goalAst, goalTerm, astGoalSize, astTermSize, astTermSizeL]
    omega
  | .within s b => by
    have h1 := fb_goals env b
    have h2 := astTermSize_pos (slotAst env (some s))
    simp only [ng, goalAst, goalTerm, astGoalSize, astTermSize, astTermSizeL]
    omega
theorem fb_goals (env : PEnv) : ∀ gs : List Goal,
    na gs ≤ astGoalSize (goalsAst env gs) ∧ na gs ≤ astTermSize (goalTerm (goalsAst env gs)) + 1
  | [] => by simp [na, goalsAst, goalTerm, astGoalSize, astTermSize]
  | [g] => by
    have := fb_goal env g
    simp only [na, goalsAst]; omega
  | g :: g' :: gs => by
    have h1 := fb_goal env g
    have h2 := fb_list env (g' :: gs)
    simp only [na, goalsAst, goalListAst, goalTerm, goalTerms, astGoalSize, astGoalSizeL, astTermSize,
      astTermSizeL] at h2 ⊢
    omega
theorem fb_list (env : PEnv) : ∀ gs : List Goal,
    ngl gs ≤ astGoalSizeL (goalListAst env gs) ∧ ngl gs ≤ astTermSizeL (goalTerms (goalListAst env gs)) + 1
  | [] => by simp [ngl, goalListAst, goalTerms, astGoalSizeL, astTermSizeL]
  | g :: gs => by
    have h1 := fb_goal env g
    have h2 := fb_list env gs
    simp only [ngl, goalListAst, goalTerms, astGoalSizeL, astTermSizeL]
    omega
theorem fb_hyps (env : PEnv) : ∀ cs : List Clause,
    nh cs ≤ astHypSizeL (hypsAst env cs) ∧ nh cs ≤ astTermSize (hypsTerm (hypsAst env cs)) + 1 ∧
      nh cs ≤ astTermSizeL (hypTerms (hypsAst env cs)) + 1
  | [] => by simp [nh, hypsAst, hypsTerm, hypTerms, astHypSizeL, astTermSize, astTermSizeL]
  | .mk p args body :: cs => by
    have h3 := fb_goals env body
    have h1 := fb_hyp env (headAst env p (termsAst env args)).2 body h3.2
    have h2 := fb_hyps env cs
    have h4 := astTermSize_pos (hypTerm (.mk (headAst env p (termsAst env args)).2 (goalsAst env body)))
    cases cs with
    | nil =>
      simp only [nh, hypsAst, hypsTerm, hypTerms, astHypSizeL, astTermSize, astTermSizeL] at h1 h2 ⊢
      omega
    | cons c cs =>
      obtain ⟨p', args', body'⟩ := c
      simp only [nh, hypsAst, hypsTerm, hypTerms, astHypSizeL, astTermSize, astTermSizeL] at h1 h2 ⊢
      omega
end

/-! ## Goal-level simulation -/


theorem normCall_plain (env : NEnv) (F : Nat) (n : String) (args : List ATerm)
    (hb : List.lookup n env.binders = none) (hn : n ∉ reservedGoal) :
    normCall env F false n args = (do
      if isTagged n then env.err .unsupportedConstruct s!"{n} in goal position" else
      match ← resolveName env n with
      | some (x, decl) =>
        match NameKind.of decl, args with
        | .atomType, [a] => do pure [.call 32898 [env.scope, ← normTerm env a, .const x]]
        | .atomType, _ => env.err .badArity n
        | .linkType, [s, o] => do
          let subject ← normSlot env false s
          let object ← normSlot env true o
          pure [.match_ (MatchPat.mk none none (some (.const x)) subject object true none)]
        | .linkType, _ => env.err .badArity n
        | _, _ => do mkCall env n x (← normTerms env args)
      | none => do
        let p ← addLocal env (.pred n args.length)
        pure [.call p (← normTerms env args)]) := by
  rw [normCall.eq_def]
  simp only [hb, Option.isSome_none, Bool.false_eq_true, ite_false, Bool.false_and]
  split <;> first | rfl | simp_all [reservedGoal]

end Metastrudel.Query.PresentProof

namespace Metastrudel.Query.PresentProof

/-- `m` walks the events `E` from any sites before them, meeting no local. -/
def SimR (C : Ctx) (bound : List Nat) (E : List Ev) {α} (m : NM α) (x : α) : Prop :=
  ∀ acc rest, (E ++ rest).foldl sstep acc = List.range C.n → (∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) →
    Sim C acc (E.foldl sstep acc) [] m x

theorem SimR.pure {C : Ctx} {bound : List Nat} {α} (x : α) : SimR C bound [] (Pure.pure x : NM α) x :=
  fun _ _ _ _ => Sim.pure x

theorem SimR.bind {C : Ctx} {bound : List Nat} {E1 E2 : List Ev} {α β} {m : NM α} {f : α → NM β} {x : α} {y : β}
    (h1 : SimR C bound E1 m x) (h2 : SimR C bound E2 (f x) y) : SimR C bound (E1 ++ E2) (m >>= f) y := by
  intro acc rest hR hbd
  rw [List.append_assoc] at hR
  have s1 := h1 acc (E2 ++ rest) hR hbd
  rw [List.foldl_append] at hR
  have s2 := h2 _ rest hR (hbd_mono (prefix_fold _ _) hbd)
  rw [List.foldl_append]
  exact Sim.weaken (by simp) (Sim.bind s1 s2)

theorem SimR.congr {C : Ctx} {bound : List Nat} {E E' : List Ev} {α} {m : NM α} {x : α}
    (e : E = E') (h : SimR C bound E m x) : SimR C bound E' m x := e ▸ h

theorem SimR.slot (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (o : Bool) (sl : Option Slot)
    (hE : (C.pc bound).slot sl = none) (hok : slotOk o sl = true) (hx : ∀ x, sl = some (.const x) → x.raw < 2 ^ 128)
    (hfr : Fresh C (termNames (slotAst C.penv sl))) :
    SimR C bound (optEvs sl) (normSlot (C.env bound sc ps) o (slotAst C.penv sl)) sl :=
  fun _ _ hR hbd => sim_slot C bound sc ps o sl hR hbd hE hok hx hfr

theorem shape_lt (k : Shape) : k.id.raw < 2 ^ 128 := by cases k <;> decide

def shapeAst (env : PEnv) : Option Shape → ATerm
  | none => .var "_"
  | some k => env.constTerm k.id

theorem SimR.shape (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (sh : Option Shape)
    (hfr : Fresh C (termNames (shapeAst C.penv sh))) :
    SimR C bound [] (normShape (C.env bound sc ps) (shapeAst C.penv sh)) sh := by
  intro acc rest hR hbd
  have hblt := bound_lt hR hbd
  cases sh with
  | none => simp only [List.foldl_nil, shapeAst]; rw [normShape.eq_1]; exact Sim.pure _
  | some k =>
    simp only [List.foldl_nil, shapeAst] at hfr ⊢
    rw [normShape.eq_2 _ _ (constTerm_ne C k.id)]
    refine Sim.weaken (by simp) (Sim.bind (R2 := []) (sim_const C bound sc ps hblt (shape_lt k) hfr) ?_)
    cases k <;> simp [Shape.id] <;> exact Sim.pure _

end Metastrudel.Query.PresentProof

namespace Metastrudel.Query.PresentProof

/-- What a Match slot needs for the walk. -/
structure SlotOk (C : Ctx) (bound : List Nat) (o : Bool) (sl : Option Slot) : Prop where
  err : (C.pc bound).slot sl = none
  ok : slotOk o sl = true
  lt : ∀ x, sl = some (.const x) → x.raw < 2 ^ 128

theorem SimR.slot' {C : Ctx} {bound : List Nat} (sc : Term) (ps : Elpi.Pos) {o : Bool} {sl : Option Slot}
    (h : SlotOk C bound o sl) (hfr : Fresh C (termNames (slotAst C.penv sl))) :
    SimR C bound (optEvs sl) (normSlot (C.env bound sc ps) o (slotAst C.penv sl)) sl :=
  SimR.slot C bound sc ps o sl h.err h.ok h.lt hfr

theorem slotOk_none (C : Ctx) (bound : List Nat) (o : Bool) : SlotOk C bound o none :=
  ⟨rfl, rfl, fun _ h => by cases h⟩

theorem lookup_env_fresh (C : Ctx) {bound acc rest} {sc : Term} {ps : Elpi.Pos} {x : String}
    (hR : List.foldl sstep acc rest = List.range C.n) (hbd : ∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs)
    (hx : ∀ j, j < C.n → C.vn j ≠ x) : List.lookup x (C.env bound sc ps).binders = none :=
  lookup_binders_fresh C hx bound (bound_lt hR hbd)

theorem sim_qmatch (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (F : Nat) (m : MatchPat)
    (h1 : SlotOk C bound false m.id) (h2 : SlotOk C bound false m.home) (h3 : SlotOk C bound false m.ty)
    (h4 : SlotOk C bound false m.subject) (h5 : SlotOk C bound true m.object)
    (hsub : m.withSubtypes = true → m.ty.isSome = true)
    (hfr : Fresh C (termNamesL [slotAst C.penv m.id, slotAst C.penv m.home,
       (if m.withSubtypes then .var "_" else slotAst C.penv m.ty),
       (if m.withSubtypes then slotAst C.penv m.ty else .var "_"), slotAst C.penv m.subject, slotAst C.penv m.object,
       shapeAst C.penv m.shape]))
    (hq : ∀ j, j < C.n → C.vn j ≠ "q.match") :
    SimR C bound m.evs (normCall (C.env bound sc ps) F false "q.match"
      [slotAst C.penv m.id, slotAst C.penv m.home,
       (if m.withSubtypes then .var "_" else slotAst C.penv m.ty),
       (if m.withSubtypes then slotAst C.penv m.ty else .var "_"), slotAst C.penv m.subject, slotAst C.penv m.object,
       shapeAst C.penv m.shape]) [.match_ m] := by
  intro acc rest hR hbd
  have hb := lookup_env_fresh C (sc := sc) (ps := ps) hR hbd hq
  rw [normCall.eq_def]
  simp only [hb, Option.isSome_none, Bool.false_eq_true, ite_false]
  simp only [termNamesL] at hfr
  obtain ⟨mid, mhome, mty, msub, mobj, ws, sh⟩ := m
  simp only at h1 h2 h3 h4 h5 hsub hfr ⊢
  refine (?_ : SimR C bound _ _ _) acc rest hR hbd
  refine SimR.congr (E := optEvs mid ++ (optEvs mhome ++ ((if ws then [] else optEvs mty) ++
    ((if ws then optEvs mty else []) ++ (optEvs msub ++ (optEvs mobj ++ ([] ++ []))))))) ?_ ?_
  · cases ws <;> simp [MatchPat.evs]
  refine SimR.bind (SimR.slot' sc ps h1 (fun x hx => hfr x (by simp [hx]))) ?_
  refine SimR.bind (SimR.slot' sc ps h2 (fun x hx => hfr x (by simp [hx]))) ?_
  cases ws with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hfr ⊢
    refine SimR.bind (SimR.slot' sc ps h3 (fun x hx => hfr x (by simp [hx]))) ?_
    refine SimR.bind (SimR.slot' sc ps (slotOk_none C bound false) (fun x hx => by simp [slotAst, termNames] at hx)) ?_
    simp only [Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false]
    refine SimR.bind (SimR.slot' sc ps h4 (fun x hx => hfr x (by simp [hx]))) ?_
    refine SimR.bind (SimR.slot' sc ps h5 (fun x hx => hfr x (by simp [hx]))) ?_
    refine SimR.bind (SimR.shape C bound sc ps sh (fun x hx => hfr x (by simp [hx]))) ?_
    simp only [Option.or_none, Option.isSome_none]
    exact SimR.pure _
  | true =>
    simp only [ite_true] at hfr ⊢
    have hs : mty.isSome = true := hsub rfl
    refine SimR.bind (SimR.slot' sc ps (slotOk_none C bound false) (fun x hx => by simp [slotAst, termNames] at hx)) ?_
    refine SimR.bind (SimR.slot' sc ps h3 (fun x hx => hfr x (by simp [hx]))) ?_
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
    refine SimR.bind (SimR.slot' sc ps h4 (fun x hx => hfr x (by simp [hx]))) ?_
    refine SimR.bind (SimR.slot' sc ps h5 (fun x hx => hfr x (by simp [hx]))) ?_
    refine SimR.bind (SimR.shape C bound sc ps sh (fun x hx => hfr x (by simp [hx]))) ?_
    simp only [Option.none_or, hs]
    exact SimR.pure _

theorem sim_el5 (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (F : Nat) (a b c d f : Option Slot)
    (h1 : SlotOk C bound false a) (h2 : SlotOk C bound false b) (h3 : SlotOk C bound false c)
    (h4 : SlotOk C bound false d) (h5 : SlotOk C bound true f)
    (hfr : Fresh C (termNamesL [slotAst C.penv a, slotAst C.penv b, slotAst C.penv c, slotAst C.penv d, slotAst C.penv f]))
    (hq : ∀ j, j < C.n → C.vn j ≠ "el") :
    SimR C bound (MatchPat.evs ⟨a, b, c, d, f, false, some .link⟩) (normCall (C.env bound sc ps) F false "el"
      [slotAst C.penv a, slotAst C.penv b, slotAst C.penv c, slotAst C.penv d, slotAst C.penv f])
      [.match_ ⟨a, b, c, d, f, false, some .link⟩] := by
  intro acc rest hR hbd
  have hb := lookup_env_fresh C (sc := sc) (ps := ps) hR hbd hq
  rw [normCall.eq_def]
  simp only [hb, Option.isSome_none, Bool.false_eq_true, ite_false]
  simp only [termNamesL] at hfr
  refine (?_ : SimR C bound _ _ _) acc rest hR hbd
  refine SimR.congr (E := optEvs a ++ (optEvs b ++ (optEvs c ++ (optEvs d ++ (optEvs f ++ []))))) (by simp [MatchPat.evs]) ?_
  refine SimR.bind (SimR.slot' sc ps h1 (fun x hx => hfr x (by simp [hx]))) ?_
  refine SimR.bind (SimR.slot' sc ps h2 (fun x hx => hfr x (by simp [hx]))) ?_
  refine SimR.bind (SimR.slot' sc ps h3 (fun x hx => hfr x (by simp [hx]))) ?_
  refine SimR.bind (SimR.slot' sc ps h4 (fun x hx => hfr x (by simp [hx]))) ?_
  refine SimR.bind (SimR.slot' sc ps h5 (fun x hx => hfr x (by simp [hx]))) ?_
  exact SimR.pure _

theorem sim_el3 (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (F : Nat) (a b c : Option Slot)
    (h1 : SlotOk C bound false a) (h2 : SlotOk C bound false b) (h3 : SlotOk C bound false c)
    (hfr : Fresh C (termNamesL [slotAst C.penv a, slotAst C.penv b, slotAst C.penv c]))
    (hq : ∀ j, j < C.n → C.vn j ≠ "el") :
    SimR C bound (MatchPat.evs ⟨a, b, c, none, none, false, none⟩) (normCall (C.env bound sc ps) F false "el"
      [slotAst C.penv a, slotAst C.penv b, slotAst C.penv c])
      [.match_ ⟨a, b, c, none, none, false, none⟩] := by
  intro acc rest hR hbd
  have hb := lookup_env_fresh C (sc := sc) (ps := ps) hR hbd hq
  rw [normCall.eq_def]
  simp only [hb, Option.isSome_none, Bool.false_eq_true, ite_false]
  simp only [termNamesL] at hfr
  refine (?_ : SimR C bound _ _ _) acc rest hR hbd
  refine SimR.congr (E := optEvs a ++ (optEvs b ++ (optEvs c ++ []))) (by simp [MatchPat.evs, optEvs]) ?_
  refine SimR.bind (SimR.slot' sc ps h1 (fun x hx => hfr x (by simp [hx]))) ?_
  refine SimR.bind (SimR.slot' sc ps h2 (fun x hx => hfr x (by simp [hx]))) ?_
  refine SimR.bind (SimR.slot' sc ps h3 (fun x hx => hfr x (by simp [hx]))) ?_
  exact SimR.pure _

theorem sim_qatom (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (F : Nat) (a b c : Option Slot)
    (h1 : SlotOk C bound false a) (h2 : SlotOk C bound false b) (h3 : SlotOk C bound false c)
    (hfr : Fresh C (termNamesL [slotAst C.penv a, slotAst C.penv b, slotAst C.penv c]))
    (hq : ∀ j, j < C.n → C.vn j ≠ "q.atom") :
    SimR C bound (MatchPat.evs ⟨a, b, c, none, none, false, some .atom⟩) (normCall (C.env bound sc ps) F false "q.atom"
      [slotAst C.penv a, slotAst C.penv b, slotAst C.penv c])
      [.match_ ⟨a, b, c, none, none, false, some .atom⟩] := by
  intro acc rest hR hbd
  have hb := lookup_env_fresh C (sc := sc) (ps := ps) hR hbd hq
  rw [normCall.eq_def]
  simp only [hb, Option.isSome_none, Bool.false_eq_true, ite_false]
  simp only [termNamesL] at hfr
  refine (?_ : SimR C bound _ _ _) acc rest hR hbd
  refine SimR.congr (E := optEvs a ++ (optEvs b ++ (optEvs c ++ []))) (by simp [MatchPat.evs, optEvs]) ?_
  refine SimR.bind (SimR.slot' sc ps h1 (fun x hx => hfr x (by simp [hx]))) ?_
  refine SimR.bind (SimR.slot' sc ps h2 (fun x hx => hfr x (by simp [hx]))) ?_
  refine SimR.bind (SimR.slot' sc ps h3 (fun x hx => hfr x (by simp [hx]))) ?_
  exact SimR.pure _

theorem sim_link (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (F : Nat) (x : Id) (n : String) (d : Id)
    (sb ob : Option Slot) (hname : nameOf C.N x = some (n, d)) (hkind : NameKind.of d = .linkType)
    (hn : n ∉ reservedGoal) (h4 : SlotOk C bound false sb) (h5 : SlotOk C bound true ob)
    (hfr : Fresh C (termNamesL [slotAst C.penv sb, slotAst C.penv ob])) (hq : ∀ j, j < C.n → C.vn j ≠ n) :
    SimR C bound (MatchPat.evs ⟨none, none, some (.const x), sb, ob, true, none⟩)
      (normCall (C.env bound sc ps) F false n [slotAst C.penv sb, slotAst C.penv ob])
      [.match_ ⟨none, none, some (.const x), sb, ob, true, none⟩] := by
  intro acc rest hR hbd
  have hb := lookup_env_fresh C (sc := sc) (ps := ps) hR hbd hq
  obtain ⟨hr, ht⟩ := nameOf_resolve (C.env bound sc ps) (x := x) (d := d) (n := n) hname
  rw [normCall_plain _ _ _ _ hb hn]
  simp only [ht, Bool.false_eq_true, ite_false, hr, pure_bind, hkind]
  simp only [termNamesL] at hfr
  refine (?_ : SimR C bound _ _ _) acc rest hR hbd
  refine SimR.congr (E := optEvs sb ++ (optEvs ob ++ [])) (by simp [MatchPat.evs, optEvs, Slot.evs]) ?_
  refine SimR.bind (SimR.slot' sc ps h4 (fun x hx => hfr x (by simp [hx]))) ?_
  refine SimR.bind (SimR.slot' sc ps h5 (fun x hx => hfr x (by simp [hx]))) ?_
  exact SimR.pure _

/-! ## Matches and calls -/


def qmatchAst (env : PEnv) (m : MatchPat) : AGoal :=
  .call "q.match" [slotAst env m.id, slotAst env m.home, (if m.withSubtypes then .var "_" else slotAst env m.ty),
    (if m.withSubtypes then slotAst env m.ty else .var "_"), slotAst env m.subject, slotAst env m.object,
    shapeAst env m.shape]

theorem matchAst_spec (env : PEnv) (m : MatchPat) :
    matchAst env m = qmatchAst env m ∨
    (∃ x n d sb ob, m = ⟨none, none, some (.const x), sb, ob, true, none⟩ ∧ nameOf env.N x = some (n, d) ∧
      NameKind.of d = .linkType ∧ env.plainOk n = true ∧ matchAst env m = .call n [slotAst env sb, slotAst env ob]) ∨
    (∃ a b c d f, m = ⟨a, b, c, d, f, false, some .link⟩ ∧
      matchAst env m = .call "el" [slotAst env a, slotAst env b, slotAst env c, slotAst env d, slotAst env f]) ∨
    (∃ a b c, m = ⟨a, b, c, none, none, false, none⟩ ∧
      matchAst env m = .call "el" [slotAst env a, slotAst env b, slotAst env c]) ∨
    (∃ a b c, m = ⟨a, b, c, none, none, false, some .atom⟩ ∧
      matchAst env m = .call "q.atom" [slotAst env a, slotAst env b, slotAst env c]) := by
  have hsh : ∀ sh : Option Shape, (match sh with | none => (.var "_" : ATerm) | some k => env.constTerm k.id) =
      shapeAst env sh := fun sh => by cases sh <;> rfl
  obtain ⟨a, b, c, d, f, ws, sh⟩ := m
  unfold matchAst
  dsimp only
  split
  · rename_i x sb ob heq
    simp only [MatchPat.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
    split
    · rename_i n dd hn
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact Or.inr (Or.inl ⟨x, n, dd, _, _, rfl, hn, hc.1, hc.2, rfl⟩)
      · exact Or.inl (by first | rfl | simp only [qmatchAst, hsh] | (simp only [qmatchAst]; rfl))
    · exact Or.inl (by first | rfl | simp only [qmatchAst, hsh] | (simp only [qmatchAst]; rfl))
  · rename_i heq
    simp only [MatchPat.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
    exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl⟩))
  · rename_i heq
    simp only [MatchPat.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩)))
  · rename_i heq
    simp only [MatchPat.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩)))
  · exact Or.inl (by first | rfl | simp only [qmatchAst, hsh] | (simp only [qmatchAst]; rfl))

structure MOk (C : Ctx) (bound : List Nat) (m : MatchPat) : Prop where
  h1 : SlotOk C bound false m.id
  h2 : SlotOk C bound false m.home
  h3 : SlotOk C bound false m.ty
  h4 : SlotOk C bound false m.subject
  h5 : SlotOk C bound true m.object

theorem fresh_call {C : Ctx} {n : String} {args : List ATerm} (h : Fresh C (goalNames (.call n args))) :
    (∀ j, j < C.n → C.vn j ≠ n) ∧ Fresh C (termNamesL args) :=
  ⟨fun j hj => h n (by simp [goalNames]) j hj, fun x hx => h x (by simp [goalNames, hx])⟩

theorem normGoal_call (env : NEnv) (F : Nat) (n : String) (args : List ATerm) :
    normGoal env (F + 1) (.call n args) = normCall env F false n args := by
  rw [normGoal]

theorem not_reserved_of_plainOk {env : PEnv} {n : String} (h : env.plainOk n = true) : n ∉ reservedGoal := by
  intro hm
  simp only [PEnv.plainOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [hm] at h

theorem sim_match (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (F : Nat) (m : MatchPat)
    (hm : MOk C bound m) (hsub : m.withSubtypes = true → m.ty.isSome = true)
    (hfr : Fresh C (goalNames (matchAst C.penv m))) :
    SimR C bound m.evs (normGoal (C.env bound sc ps) (F + 1) (matchAst C.penv m)) [.match_ m] := by
  rcases matchAst_spec C.penv m with e | ⟨x, n, d, sb, ob, rfl, hn, hk, hp, e⟩ | ⟨a, b, c, d, f, rfl, e⟩ |
      ⟨a, b, c, rfl, e⟩ | ⟨a, b, c, rfl, e⟩ <;>
    rw [e] at hfr <;> rw [e]
  · simp only [qmatchAst] at hfr ⊢
    obtain ⟨hq, hf⟩ := fresh_call hfr
    rw [normGoal_call]
    exact sim_qmatch C bound sc ps F m hm.h1 hm.h2 hm.h3 hm.h4 hm.h5 hsub hf hq
  · obtain ⟨hq, hf⟩ := fresh_call hfr
    rw [normGoal_call]
    exact sim_link C bound sc ps F x n d sb ob hn hk (not_reserved_of_plainOk hp) hm.h4 hm.h5 hf hq
  · obtain ⟨hq, hf⟩ := fresh_call hfr
    rw [normGoal_call]
    exact sim_el5 C bound sc ps F a b c d f hm.h1 hm.h2 hm.h3 hm.h4 hm.h5 hf hq
  · obtain ⟨hq, hf⟩ := fresh_call hfr
    rw [normGoal_call]
    exact sim_el3 C bound sc ps F a b c hm.h1 hm.h2 hm.h3 hf hq
  · obtain ⟨hq, hf⟩ := fresh_call hfr
    rw [normGoal_call]
    exact sim_qatom C bound sc ps F a b c hm.h1 hm.h2 hm.h3 hf hq

theorem slotOk_of {C : Ctx} {bound : List Nat} {o : Bool} {sl : Option Slot}
    (hE : (C.pc bound).slot sl = none) (hok : slotOk o sl = true)
    (hx : ∀ x, sl = some (.const x) → x.raw < 2 ^ 128) : SlotOk C bound o sl := ⟨hE, hok, hx⟩

theorem mok_of (C : Ctx) (bound : List Nat) (m : MatchPat)
    (hE : goalError (C.pc bound) (.match_ m) = none) (hok : m.ok = true)
    (hx : ∀ x ∈ Goal.refs (.match_ m), x.raw < 2 ^ 128) : MOk C bound m := by
  obtain ⟨a, b, c, d, f, ws, sh⟩ := m
  simp only [goalError, orElse_none] at hE
  simp only [MatchPat.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := hok
  have hx' : ∀ (sl : Option Slot) x, sl ∈ [a, b, c, d, f] → sl = some (.const x) → x.raw < 2 ^ 128 := by
    intro sl x hsl e
    apply hx x
    simp only [Goal.refs, List.mem_flatMap]
    exact ⟨sl, hsl, by subst e; simp [Slot.refs]⟩
  refine ⟨⟨hE.1, by cases a <;> simpa [slotOk] using o1, fun x e => hx' _ x (by simp) e⟩,
    ⟨hE.2.1, by cases b <;> simpa [slotOk] using o2, fun x e => hx' _ x (by simp) e⟩,
    ⟨hE.2.2.1, by cases c <;> simpa [slotOk] using o3, fun x e => hx' _ x (by simp) e⟩,
    ⟨hE.2.2.2.1, by cases d <;> simpa [slotOk] using o4, fun x e => hx' _ x (by simp) e⟩,
    ⟨hE.2.2.2.2, by cases f <;> simpa [slotOk] using o5, fun x e => hx' _ x (by simp) e⟩⟩

theorem match_refs_not_local (C : Ctx) (bound : List Nat) (m : MatchPat)
    (hE : goalError (C.pc bound) (.match_ m) = none) : ∀ z ∈ Goal.refs (.match_ m), z ∉ C.lsIds := by
  obtain ⟨a, b, c, d, f, ws, sh⟩ := m
  simp only [goalError, orElse_none] at hE
  intro z hz hl
  simp only [Goal.refs, List.mem_flatMap] at hz
  obtain ⟨sl, hsl, hz⟩ := hz
  have hc : (C.pc bound).slot sl = none := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
    rcases hsl with rfl | rfl | rfl | rfl | rfl <;> simp_all
  cases sl with
  | none => simp at hz
  | some s =>
    cases s <;> simp [Slot.refs] at hz
    subst hz
    simp [PCheck.slot, PCheck.const, Ctx.pc, hl] at hc

theorem localId_big (H : Bytes → Bytes) (h : Id) (l : Local) : 2 ^ 127 ≤ (localId H h l).raw := by
  cases l <;> simp [localId, contentId, hashToId, Id.kindBit] <;> omega

theorem builtin_find_local (H : Bytes → Bytes) (h : Id) (l : Local) :
    builtinArity.find? (·.1 == localId H h l) = none := by
  have := localId_big H h l
  rw [List.find?_eq_none]
  intro e he
  simp only [builtinArity, List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [beq_iff_eq]
  intro x
  rw [← x] at this
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)

theorem mkCall_eq (env : NEnv) (nm : String) (p : Id) (args : List Term) (hp : p ≠ answer)
    (har : ∀ k, (builtinArity.find? (·.1 == p)).map (·.2) = some k → k = args.length) :
    mkCall env nm p args = pure [.call p args] := by
  unfold mkCall
  simp only [beq_iff_eq, hp, if_false]
  split
  · rename_i q k e
    have := har k (by rw [e]; rfl)
    simp [this]
  · rfl

theorem callPred_const (env : NEnv) (k : Nat) (n : String) (hb : List.lookup n env.binders = none) :
    callPred env k (.const n) = (do
      match ← resolveName env n with
      | some (x, _) => pure x
      | none => addLocal env (.pred n k)) := by
  rw [callPred.eq_def]
  simp [hb]
  rfl

theorem callPred_ref (env : NEnv) (k : Nat) (x : Id) (hb : List.lookup "metastrudel.ref" env.binders = none)
    (hx : x.raw < 2 ^ 128) : callPred env k (refTerm x) = pure x := by
  simp [callPred, refTerm, hb, parseRefText_idHex x hx]

theorem termsAst_length (env : PEnv) : ∀ ts : List Term, (termsAst env ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [termsAst, termsAst_length env ts]

theorem callAst_spec (C : Ctx) (p : Id) (args : List ATerm) :
    (p = 32896 ∧ args = [] ∧ callAst C.penv p args = .fail) ∨
    (p = 32897 ∧ args = [] ∧ callAst C.penv p args = .cut) ∨
    (∃ n k, C.penv.localOf p = some (.pred n k) ∧ C.penv.plainOk n = true ∧ callAst C.penv p args = .call n args) ∨
    (∃ n k, C.penv.localOf p = some (.pred n k) ∧ callAst C.penv p args = .call "q.call" (.const n :: args)) ∨
    (∃ n d, (∀ n k, C.penv.localOf p ≠ some (.pred n k)) ∧ nameOf C.N p = some (n, d) ∧ C.penv.plainOk n = true ∧
      (NameKind.of d = .builtin ∨ NameKind.of d = .other) ∧ callAst C.penv p args = .call n args) ∨
    (∃ n d, (∀ n k, C.penv.localOf p ≠ some (.pred n k)) ∧ nameOf C.N p = some (n, d) ∧
      callAst C.penv p args = .call "q.call" (.const n :: args)) ∨
    ((∀ n k, C.penv.localOf p ≠ some (.pred n k)) ∧ nameOf C.N p = none ∧
      callAst C.penv p args = .call "q.call" (refTerm p :: args)) := by
  unfold callAst
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact Or.inl ⟨h.1, h.2, rfl⟩
  split
  · rename_i _ h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact Or.inr (Or.inl ⟨h.1, h.2, rfl⟩)
  right; right
  split
  · rename_i n k hl
    split
    · rename_i h; exact Or.inl ⟨n, k, hl, h, rfl⟩
    · exact Or.inr (Or.inl ⟨n, k, hl, rfl⟩)
  · rename_i hnp
    right; right
    have hnp' : ∀ n k, C.penv.localOf p ≠ some (.pred n k) := fun n k e => hnp n k e
    have hN : nameOf C.penv.N p = nameOf C.N p := rfl
    split
    · rename_i n d hn
      rw [hN] at hn
      split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        exact Or.inl ⟨n, d, hnp', hn, h.1, h.2, rfl⟩
      · exact Or.inr (Or.inl ⟨n, d, hnp', hn, rfl⟩)
    · rename_i hn
      rw [hN] at hn
      exact Or.inr (Or.inr ⟨hnp', hn, rfl⟩)

theorem not_local_small (C : Ctx) {x : Id} (hx : x.raw < 2 ^ 127) : x ∉ C.lsIds := by
  intro hm
  simp only [Ctx.lsIds, List.mem_map] at hm
  obtain ⟨l, _, rfl⟩ := hm
  have := localId_big C.H C.h l
  omega

def arityG (L : Local → Id) (ls : List Local) (p : Id) : Option Nat :=
  match ls.find? (fun l => match l with | .pred _ _ => L l == p | .sym _ => false) with
  | some (.pred _ k) => some k
  | _ => (builtinArity.find? (·.1 == p)).map (·.2)

theorem arityOf_eq (H : Bytes → Bytes) (h : Id) (ls : List Local) (p : Id) :
    arityOf H h ls p = arityG (localId H h) ls p := rfl

theorem arityG_local (L : Local → Id) (ls : List Local) (nd : (ls.map L).Nodup) {n : String} {k : Nat}
    (hl : Local.pred n k ∈ ls) : arityG L ls (L (.pred n k)) = some k := by
  unfold arityG
  split
  · rename_i n' k' hf
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    cases inj_of_nodup_map nd h1 hl h2
    rfl
  · rename_i hf
    exfalso
    cases e : ls.find? (fun l => match l with | .pred _ _ => L l == L (.pred n k) | .sym _ => false) with
    | none =>
      rw [List.find?_eq_none] at e
      exact e _ hl (by simp)
    | some l' =>
      have h2 := List.find?_some e
      cases l' with
      | sym _ => simp at h2
      | pred a b => exact hf a b e

theorem arityG_nonlocal (L : Local → Id) (ls : List Local) {p : Id} (hp : p ∉ ls.map L) :
    arityG L ls p = (builtinArity.find? (·.1 == p)).map (·.2) := by
  unfold arityG
  split
  · rename_i n' k' hf
    exfalso
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    exact hp (List.mem_map.2 ⟨_, h1, h2⟩)
  · rfl

theorem arityOf_local (C : Ctx) {n : String} {k : Nat} (hl : Local.pred n k ∈ C.ls) :
    arityOf C.H C.h C.ls (localId C.H C.h (.pred n k)) = some k := by
  rw [arityOf_eq]; exact arityG_local _ _ C.nodup hl

theorem arityOf_nonlocal (C : Ctx) {p : Id} (hp : p ∉ C.lsIds) :
    arityOf C.H C.h C.ls p = (builtinArity.find? (·.1 == p)).map (·.2) := by
  rw [arityOf_eq]; exact arityG_nonlocal _ _ hp

theorem nonlocal_of (C : Ctx) {bound : List Nat} {p : Id} (hnl : ∀ n k, C.penv.localOf p ≠ some (.pred n k))
    (hsym : (if (C.pc bound).symIds.contains p then
      some (⟨.nonCanonical, .none, s!"function symbol {idHex p} called"⟩ : CodecError) else none) = none) :
    p ∉ C.lsIds := by
  intro hm
  simp only [Ctx.lsIds, List.mem_map] at hm
  obtain ⟨l, hl, rfl⟩ := hm
  have e := localOf_of_mem C hl
  cases l with
  | pred n k => exact hnl n k e
  | sym n =>
    have : (C.pc bound).symIds.contains (localId C.H C.h (.sym n)) = true := by
      simp only [Ctx.pc, List.contains_iff_mem, List.mem_filterMap]
      generalize localId C.H C.h = L
      exact ⟨_, hl, rfl⟩
    rw [this] at hsym
    cases hsym


theorem sim_call (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (F d : Nat) (p : Id) (args : List Term)
    (acc : List Nat) (rest : List Ev)
    (hR : (Term.evsL args ++ rest).foldl sstep acc = List.range C.n)
    (hbd : ∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs)
    (hbind : ∀ b, Ev.bind b ∈ Term.evsL args → b ∈ C.bs)
    (hE : goalError (C.pc bound) (.call p args) = none)
    (hok : Goal.ok C.H C.h C.ls (d + 1) (.call p args) = true)
    (hx : ∀ x ∈ Goal.refs (.call p args), x.raw < 2 ^ 128)
    (hfr : Fresh C (goalNames (callAst C.penv p (termsAst C.penv args)))) :
    Sim C acc ((Term.evsL args).foldl sstep acc) (Goal.refs (.call p args))
      (normGoal (C.env bound sc ps) (F + 1) (callAst C.penv p (termsAst C.penv args))) [.call p args] := by
  simp only [goalError, orElse_none] at hE
  obtain ⟨hsym, hTE⟩ := hE
  simp only [Goal.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨hcall, -⟩, hTok⟩ := hok
  have hTx : ∀ x ∈ Term.refsL args, x.raw < 2 ^ 128 := fun x hx' => hx x (by simp [Goal.refs, hx'])
  have hpx : p.raw < 2 ^ 128 := hx p (by simp [Goal.refs])
  have hblt := bound_lt hR hbd
  simp only [callOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcall
  obtain ⟨hpa, har⟩ := hcall
  have hT : Fresh C (termNamesL (termsAst C.penv args)) →
      Sim C acc ((Term.evsL args).foldl sstep acc) (Term.refsL args)
        (normTerms (C.env bound sc ps) (termsAst C.penv args)) args :=
    fun hf => sim_terms C sc ps args bound acc rest d hR hbd hbind hTE hTok hTx hf
  have hbf : ∀ x, (∀ j, j < C.n → C.vn j ≠ x) → List.lookup x (C.env bound sc ps).binders = none :=
    fun x hq => lookup_binders_fresh C hq bound hblt
  have hlen := termsAst_length C.penv args
  rcases callAst_spec C p (termsAst C.penv args) with ⟨rfl, ha, e⟩ | ⟨rfl, ha, e⟩ | ⟨n, k, hl, hp, e⟩ |
      ⟨n, k, hl, e⟩ | ⟨n, dd, hnl, hn, hp, hk, e⟩ | ⟨n, dd, hnl, hn, e⟩ | ⟨hnl, hn, e⟩ <;>
    rw [e] at hfr ⊢
  · have : args = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, ha]; rfl)
    subst this
    rw [normGoal]
    exact Sim.weaken (fun z hz hl => absurd hl (by
      simp only [Goal.refs, Term.refsL, List.mem_singleton] at hz; subst hz
      exact not_local_small C (by decide))) (Sim.pure _)
  · have : args = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, ha]; rfl)
    subst this
    rw [normGoal]
    exact Sim.weaken (fun z hz hl => absurd hl (by
      simp only [Goal.refs, Term.refsL, List.mem_singleton] at hz; subst hz
      exact not_local_small C (by decide))) (Sim.pure _)
  · obtain ⟨hm, rfl⟩ := localOf_some C hl
    obtain ⟨h1, h2, h3, -⟩ := C.shadow _ hm
    simp only [Local.name] at h1 h2 h3
    rw [arityOf_local C hm] at har
    simp only [beq_iff_eq] at har
    subst har
    obtain ⟨hq, hf⟩ := fresh_call hfr
    rw [normGoal_call, normCall_plain _ _ _ _ (hbf n hq) (not_reserved_of_plainOk hp)]
    simp only [h3, Bool.false_eq_true, ite_false, resolveName_none (C.env bound sc ps) h1 h2, pure_bind, hlen]
    refine Sim.weaken (R' := [localId C.H C.h (.pred n args.length)] ++ (Term.refsL args ++ [])) ?_
      (Sim.bind (sim_addLocal (C.env bound sc ps) hm rfl rfl) (Sim.bind (hT hf) (Sim.pure _)))
    intro z hz _
    simpa [Goal.refs] using hz
  · obtain ⟨hm, rfl⟩ := localOf_some C hl
    obtain ⟨h1, h2, h3, -⟩ := C.shadow _ hm
    simp only [Local.name] at h1 h2 h3
    rw [arityOf_local C hm] at har
    simp only [beq_iff_eq] at har
    subst har
    obtain ⟨hq, hf⟩ := fresh_call hfr
    simp only [termNamesL, termNames, List.singleton_append] at hf
    have hn : ∀ j, j < C.n → C.vn j ≠ n := fun j hj => hf n (by simp) j hj
    have hf' : Fresh C (termNamesL (termsAst C.penv args)) := fun x hx j hj => hf x (by simp [hx]) j hj
    rw [normGoal_call, normCall.eq_def]
    simp only [hbf _ hq, Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [callPred_const _ _ _ (hbf n hn), resolveName_none (C.env bound sc ps) h1 h2]
    simp only [pure_bind, hlen]
    refine Sim.weaken (R' := [localId C.H C.h (.pred n args.length)] ++ (Term.refsL args ++ [])) ?_
      (Sim.bind (sim_addLocal (C.env bound sc ps) hm rfl rfl) (Sim.bind (R2 := []) (hT hf') ?_))
    · intro z hz _
      simpa [Goal.refs] using hz
    rw [mkCall_eq _ _ _ _ (localId_ne_answer _ _ _) (by simp [builtin_find_local])]
    exact Sim.pure _
  · have hpl := nonlocal_of C hnl hsym
    rw [arityOf_nonlocal C hpl] at har
    obtain ⟨hq, hf⟩ := fresh_call hfr
    obtain ⟨hr, ht⟩ := nameOf_resolve (C.env bound sc ps) (x := p) (d := dd) (n := n) hn
    rw [normGoal_call, normCall_plain _ _ _ _ (hbf n hq) (not_reserved_of_plainOk hp)]
    simp only [ht, Bool.false_eq_true, ite_false, hr, pure_bind]
    have hmk : mkCall (C.env bound sc ps) n p args = pure [.call p args] :=
      mkCall_eq _ _ _ _ hpa (fun k hk' => by rw [hk'] at har; simpa using har)
    rcases hk with hk | hk <;> simp only [hk] <;>
    refine Sim.weaken (R' := Term.refsL args ++ []) ?_ (Sim.bind (hT hf) ?_) <;>
    first
      | (intro z hz hl
         simp only [Goal.refs, List.mem_cons] at hz
         rcases hz with rfl | hz
         · exact absurd hl hpl
         · simpa using hz)
      | (rw [hmk]; exact Sim.pure _)
  · have hpl := nonlocal_of C hnl hsym
    rw [arityOf_nonlocal C hpl] at har
    obtain ⟨hq, hf⟩ := fresh_call hfr
    simp only [termNamesL, termNames, List.singleton_append] at hf
    have hn' : ∀ j, j < C.n → C.vn j ≠ n := fun j hj => hf n (by simp) j hj
    have hf' : Fresh C (termNamesL (termsAst C.penv args)) := fun x hx j hj => hf x (by simp [hx]) j hj
    obtain ⟨hr, -⟩ := nameOf_resolve (C.env bound sc ps) (x := p) (d := dd) (n := n) hn
    rw [normGoal_call, normCall.eq_def]
    simp only [hbf _ hq, Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [callPred_const _ _ _ (hbf n hn'), hr]
    simp only [pure_bind, hlen]
    refine Sim.weaken (R' := Term.refsL args ++ []) ?_ (Sim.bind (hT hf') ?_)
    · intro z hz hl
      simp only [Goal.refs, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact absurd hl hpl
      · simpa using hz
    · rw [mkCall_eq _ _ _ _ hpa (fun k hk' => by rw [hk'] at har; simpa using har)]
      exact Sim.pure _
  · have hpl := nonlocal_of C hnl hsym
    rw [arityOf_nonlocal C hpl] at har
    obtain ⟨hq, hf⟩ := fresh_call hfr
    have href : ∀ j, j < C.n → C.vn j ≠ "metastrudel.ref" :=
      fun j hj => hf _ (by simp [refTerm, termNamesL, termNames]) j hj
    have hf' : Fresh C (termNamesL (termsAst C.penv args)) :=
      fun x hx j hj => hf x (by simp [termNamesL, hx]) j hj
    rw [normGoal_call, normCall.eq_def]
    simp only [hbf _ hq, Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [callPred_ref _ _ _ (hbf _ href) hpx]
    simp only [pure_bind, hlen]
    refine Sim.weaken (R' := Term.refsL args ++ []) ?_ (Sim.bind (hT hf') ?_)
    · intro z hz hl
      simp only [Goal.refs, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact absurd hl hpl
      · simpa using hz
    · rw [mkCall_eq _ _ _ _ hpa (fun k hk' => by rw [hk'] at har; simpa using har)]
      exact Sim.pure _

/-! ## Written names do not depend on variable names -/


mutual
theorem vn_term (E : PEnv) (v : Nat → String) : ∀ t : Term,
    termNames (termAst { E with vname := v } t) = termNames (termAst E t)
  | .var _ => by simp only [termAst, termNames]
  | .const _ => rfl
  | .val _ => rfl
  | .app f args => by
    simp only [termAst, termNames, PEnv.localOf]
    rw [vn_terms E v args]
  | .lam _ t => by simp only [termAst, termNames]; exact vn_term E v t
theorem vn_terms (E : PEnv) (v : Nat → String) : ∀ ts : List Term,
    termNamesL (termsAst { E with vname := v } ts) = termNamesL (termsAst E ts)
  | [] => rfl
  | t :: ts => by simp only [termsAst, termNamesL]; rw [vn_term E v t, vn_terms E v ts]
end

theorem vn_slot (E : PEnv) (v : Nat → String) (sl : Option Slot) :
    termNames (slotAst { E with vname := v } sl) = termNames (slotAst E sl) := by
  rcases sl with _ | ⟨_ | _ | _⟩ <;> rfl

theorem tg_call (n : String) (args : List ATerm) : termNames (goalTerm (.call n args)) = n :: termNamesL args := by
  cases args <;> simp [goalTerm, termNames, termNamesL]

theorem gn_call (n : String) (args : List ATerm) : goalNames (.call n args) = n :: termNamesL args := by
  simp [goalNames]

theorem names_ite (c : Prop) [Decidable c] (X Y X' Y' : AGoal)
    (h1 : goalNames X = goalNames X' ∧ termNames (goalTerm X) = termNames (goalTerm X'))
    (h2 : goalNames Y = goalNames Y' ∧ termNames (goalTerm Y) = termNames (goalTerm Y')) :
    goalNames (if c then X else Y) = goalNames (if c then X' else Y') ∧
    termNames (goalTerm (if c then X else Y)) = termNames (goalTerm (if c then X' else Y')) := by
  by_cases hc : c <;> simp [hc, h1, h2]

theorem vn_callAst (E : PEnv) (v : Nat → String) (p : Id) (A A' : List ATerm) (hl : A.length = A'.length)
    (hn : termNamesL A = termNamesL A') :
    goalNames (callAst { E with vname := v } p A) = goalNames (callAst E p A') ∧
    termNames (goalTerm (callAst { E with vname := v } p A)) = termNames (goalTerm (callAst E p A')) := by
  have he : A.isEmpty = A'.isEmpty := by
    cases A <;> cases A' <;> simp_all
  unfold callAst
  simp only [he, PEnv.localOf, PEnv.plainOk]
  split
  · simp
  split
  · simp
  split <;> (try split) <;> (try split) <;>
    first | (apply names_ite <;> simp_all [gn_call, tg_call, termNamesL, termNames]) | simp_all [gn_call, tg_call, termNamesL, termNames]

theorem vn_matchAst (E : PEnv) (v : Nat → String) (m : MatchPat) :
    goalNames (matchAst { E with vname := v } m) = goalNames (matchAst E m) ∧
    termNames (goalTerm (matchAst { E with vname := v } m)) = termNames (goalTerm (matchAst E m)) := by
  obtain ⟨a, b, c, d, f, ws, sh⟩ := m
  unfold matchAst
  simp only [PEnv.plainOk]
  split <;> (try split) <;> (try split) <;>
    first
    | (apply names_ite <;> simp_all [gn_call, tg_call, termNamesL, termNames, vn_slot])
    | simp_all [gn_call, tg_call, termNamesL, termNames, vn_slot]
    | skip
  all_goals rfl

theorem vn_head (E : PEnv) (v : Nat → String) (p : Id) (args : List Term) :
    termNames (headAst { E with vname := v } p (termsAst { E with vname := v } args)).2 =
      termNames (headAst E p (termsAst E args)).2 := by
  have hl : (termsAst { E with vname := v } args).isEmpty = (termsAst E args).isEmpty := by
    cases args <;> simp [termsAst]
  have hn := vn_terms E v args
  simp only [headAst, PEnv.localOf, hl]
  split <;> simp [termNames, hn]

theorem hypTerm_ne (h : ATerm) (G : AGoal) (hG : G ≠ .true) :
    termNames (hypTerm (.mk h G)) = ":-" :: termNames h ++ termNames (goalTerm G) := by
  cases G <;> simp_all [hypTerm, termNames, termNamesL]

theorem hypsTerm_names (h : Elpi.Host.Ast.Hyp) (hs : List Elpi.Host.Ast.Hyp) :
    termNames (hypsTerm (h :: hs)) = if hs = [] then termNames (hypTerm h) else "," :: termNamesL (hypTerms (h :: hs)) := by
  cases hs <;> simp [hypsTerm, termNames]

theorem hypsAst_nil_iff (E : PEnv) (cs : List Clause) : hypsAst E cs = [] ↔ cs = [] := by
  cases cs with
  | nil => simp [hypsAst]
  | cons c cs => rw [hypsAst_cons]; simp

mutual
theorem vn_goal (E : PEnv) (v : Nat → String) : ∀ g : Goal,
    goalNames (goalAst { E with vname := v } g) = goalNames (goalAst E g) ∧
    termNames (goalTerm (goalAst { E with vname := v } g)) = termNames (goalTerm (goalAst E g))
  | .match_ m => by simp only [goalAst]; exact vn_matchAst E v m
  | .call p args => by
    simp only [goalAst]; exact vn_callAst E v p _ _ (by simp [termsAst_length]) (vn_terms E v args)
  | .or l r => by
    obtain ⟨a1, a2⟩ := vn_goals E v l
    obtain ⟨b1, b2⟩ := vn_goals E v r
    simp only [goalAst, goalNames, goalTerm, termNames, termNamesL, a1, a2, b1, b2]
    all_goals first | exact ⟨rfl, rfl⟩ | rfl | simp
  | .not b => by
    obtain ⟨a1, a2⟩ := vn_goals E v b
    simp only [goalAst, goalNames, goalTerm, termNames, termNamesL, a1, a2]
    all_goals first | exact ⟨rfl, rfl⟩ | rfl | simp
  | .pi x b => by
    obtain ⟨a1, a2⟩ := vn_goals E v b
    simp only [goalAst, goalNames, goalTerm, termNames, termNamesL, a1, a2]
    all_goals first | exact ⟨rfl, rfl⟩ | rfl | simp
  | .sigma x b => by
    obtain ⟨a1, a2⟩ := vn_goals E v b
    simp only [goalAst, goalNames, goalTerm, termNames, termNamesL, a1, a2]
    all_goals first | exact ⟨rfl, rfl⟩ | rfl | simp
  | .hyp a b => by
    obtain ⟨a1, a2⟩ := vn_goals E v b
    obtain ⟨h1, h2, -⟩ := vn_hyps E v a
    simp only [goalAst, goalNames, goalTerm, termNames, termNamesL, a1, a2, h1, h2]
    all_goals first | exact ⟨rfl, rfl⟩ | rfl | simp
  | .within s b => by
    obtain ⟨-, a2⟩ := vn_goals E v b
    simp only [goalAst, gn_call, tg_call, termNamesL, a2, vn_slot]
    all_goals first | exact ⟨rfl, rfl⟩ | rfl | simp
theorem vn_goals (E : PEnv) (v : Nat → String) : ∀ gs : List Goal,
    goalNames (goalsAst { E with vname := v } gs) = goalNames (goalsAst E gs) ∧
    termNames (goalTerm (goalsAst { E with vname := v } gs)) = termNames (goalTerm (goalsAst E gs))
  | [] => by simp [goalsAst, goalListAst]
  | [g] => by simp only [goalsAst]; exact vn_goal E v g
  | g :: g' :: gs => by
    obtain ⟨a1, a2⟩ := vn_goal E v g
    obtain ⟨b1, b2⟩ := vn_list E v (g' :: gs)
    simp only [goalsAst, goalListAst, goalNames, goalNamesL, goalTerm, goalTerms, termNames, termNamesL] at a1 a2 b1 b2 ⊢
    simp only [a1, a2, b1, b2]
    all_goals first | exact ⟨rfl, rfl⟩ | rfl | simp
theorem vn_list (E : PEnv) (v : Nat → String) : ∀ gs : List Goal,
    goalNamesL (goalListAst { E with vname := v } gs) = goalNamesL (goalListAst E gs) ∧
    termNamesL (goalTerms (goalListAst { E with vname := v } gs)) = termNamesL (goalTerms (goalListAst E gs))
  | [] => by simp [goalsAst, goalListAst]
  | g :: gs => by
    obtain ⟨a1, a2⟩ := vn_goal E v g
    obtain ⟨b1, b2⟩ := vn_list E v gs
    simp only [goalListAst, goalNamesL, goalTerms, termNamesL, a1, a2, b1, b2]
    all_goals first | exact ⟨rfl, rfl⟩ | rfl | simp
theorem vn_hyps (E : PEnv) (v : Nat → String) : ∀ cs : List Clause,
    hypNamesL (hypsAst { E with vname := v } cs) = hypNamesL (hypsAst E cs) ∧
    termNames (hypsTerm (hypsAst { E with vname := v } cs)) = termNames (hypsTerm (hypsAst E cs)) ∧
    termNamesL (hypTerms (hypsAst { E with vname := v } cs)) = termNamesL (hypTerms (hypsAst E cs))
  | [] => by simp [hypsAst]
  | .mk p args body :: cs => by
    obtain ⟨a1, a2⟩ := vn_goals E v body
    obtain ⟨b1, b2, b3⟩ := vn_hyps E v cs
    have hh := vn_head E v p args
    have ht : termNames (hypTerm (.mk (headAst { E with vname := v } p (termsAst { E with vname := v } args)).2
        (goalsAst { E with vname := v } body))) =
        termNames (hypTerm (.mk (headAst E p (termsAst E args)).2 (goalsAst E body))) := by
      cases body with
      | nil => simpa [goalsAst, hypTerm] using hh
      | cons g gs =>
        rw [hypTerm_ne _ _ (goalsAst_ne_true _ g gs), hypTerm_ne _ _ (goalsAst_ne_true _ g gs), hh, a2]
    have hc : (hypsAst { E with vname := v } cs = []) ↔ (hypsAst E cs = []) := by
      rw [hypsAst_nil_iff, hypsAst_nil_iff]
    simp only [hypsAst, hypNamesL, hypTerms, termNamesL, hh, a1, b1, b3]
    refine ⟨?_, ?_, ?_⟩
    · first | rfl | simp [ht]
    · rw [hypsTerm_names, hypsTerm_names]
      by_cases e : hypsAst E cs = []
      · have e' := hc.2 e
        simp only [e, e', if_true]
        exact ht
      · have e' : ¬ hypsAst { E with vname := v } cs = [] := fun h => e (hc.1 h)
        simp only [e, e', if_false, hypTerms, termNamesL, termNames, b3]
        rw [ht]
    · exact congrArg (· ++ _) ht
end

/-! ## Goal names are written in the goal term -/


theorem tg_hyp (h : ATerm) (G : AGoal) (x : String) (hx : x ∈ termNames h ++ goalNames G)
    (hG : ∀ x ∈ goalNames G, x ∈ termNames (goalTerm G)) : x ∈ termNames (hypTerm (.mk h G)) := by
  cases G <;> first
    | (simpa [hypTerm, goalNames] using hx)
    | (simp only [hypTerm, termNames, termNamesL, List.mem_cons, List.mem_append, List.append_nil,
          List.singleton_append]
       rcases List.mem_append.1 hx with h1 | h1
       · exact Or.inr (Or.inl h1)
       · exact Or.inr (Or.inr (hG x h1)))

mutual
theorem gn_sub : ∀ G : AGoal, ∀ x ∈ goalNames G, x ∈ termNames (goalTerm G)
  | .true, x, hx | .fail, x, hx | .cut, x, hx => by simp [goalNames] at hx
  | .conj gs, x, hx => by
    simp only [goalNames, goalTerm, termNames] at hx ⊢
    exact List.mem_append_right _ (gn_subL gs x hx)
  | .disj a b, x, hx => by
    simp only [goalNames, List.mem_append] at hx
    simp only [goalTerm, termNames, termNamesL, List.mem_append, List.mem_cons, List.not_mem_nil, List.append_nil]
    rcases hx with hx | hx
    · exact Or.inr (Or.inl (gn_sub a x hx))
    · exact Or.inr (Or.inr (gn_sub b x hx))
  | .not g, x, hx => by
    simp only [goalNames] at hx
    simp only [goalTerm, termNames, termNamesL, List.mem_append, List.append_nil]
    exact Or.inr (gn_sub g x hx)
  | .pi y g, x, hx => by
    simp only [goalNames] at hx
    simp only [goalTerm, termNames, termNamesL, List.mem_append, List.append_nil]
    exact Or.inr (gn_sub g x hx)
  | .sigma y g, x, hx => by
    simp only [goalNames] at hx
    simp only [goalTerm, termNames, termNamesL, List.mem_append, List.append_nil]
    exact Or.inr (gn_sub g x hx)
  | .impl hs b, x, hx => by
    simp only [goalNames, List.mem_append] at hx
    simp only [goalTerm, termNames, termNamesL, List.mem_append, List.append_nil]
    rcases hx with hx | hx
    · exact Or.inr (Or.inl (hn_sub hs x hx))
    · exact Or.inr (Or.inr (gn_sub b x hx))
  | .call p args, x, hx => by
    cases args <;> simp_all [goalNames, goalTerm, termNames, termNamesL]
  | .builtin p args, x, hx => by
    cases args <;> simp_all [goalNames, goalTerm, termNames, termNamesL]
  | .other t, x, hx => by simpa [goalNames, goalTerm] using hx
theorem gn_subL : ∀ gs : List AGoal, ∀ x ∈ goalNamesL gs, x ∈ termNamesL (goalTerms gs)
  | [], x, hx => by simp [goalNamesL] at hx
  | g :: gs, x, hx => by
    simp only [goalNamesL, List.mem_append] at hx
    simp only [goalTerms, termNamesL, List.mem_append]
    rcases hx with hx | hx
    · exact Or.inl (gn_sub g x hx)
    · exact Or.inr (gn_subL gs x hx)
theorem hn_sub : ∀ hs : List Elpi.Host.Ast.Hyp, ∀ x ∈ hypNamesL hs, x ∈ termNames (hypsTerm hs)
  | [], x, hx => by simp [hypNamesL] at hx
  | [.mk h b], x, hx => by
    simp only [hypNamesL, List.append_nil] at hx
    simp only [hypsTerm]
    exact tg_hyp h b x hx (gn_sub b)
  | .mk h b :: h2 :: hs, x, hx => by
    simp only [hypNamesL, List.mem_append] at hx
    have e : hypsTerm (.mk h b :: h2 :: hs) = .app (.const ",") (hypTerms (.mk h b :: h2 :: hs)) := by simp [hypsTerm]
    rw [e]
    simp only [termNames, termNamesL, hypTerms, List.mem_append]
    rcases hx with (hx | hx) | hx
    · exact Or.inr (Or.inl (tg_hyp h b x (List.mem_append_left _ hx) (gn_sub b)))
    · exact Or.inr (Or.inl (tg_hyp h b x (List.mem_append_right _ hx) (gn_sub b)))
    · have := hn_sub (h2 :: hs) x hx
      cases hs with
      | nil =>
        simp only [hypsTerm] at this
        simp [this]
      | cons h3 hs =>
        have e2 : hypsTerm (h2 :: h3 :: hs) = .app (.const ",") (hypTerms (h2 :: h3 :: hs)) := by simp [hypsTerm]
        rw [e2] at this
        simp only [termNames, List.mem_append] at this
        rcases this with h | h
        · simp at h; simp [h]
        · simp only [hypTerms, termNamesL, List.mem_append] at h ⊢
          exact Or.inr (Or.inr h)
end

/-! ## Goals -/


theorem headParts_ite (env : NEnv) (m : String) (A : List ATerm) :
    headParts env (if A.isEmpty then .const m else .app (.const m) A) = pure (m, A) := by
  cases A <;> simp [headParts]

theorem headPred_local (env : NEnv) (m : String) (k : Nat) (hb : List.lookup m env.binders = none)
    (ht : isTagged m = false) (hr : resolveName env m = pure none) :
    headPred env false m k = addLocal env (.pred m k) := by
  simp [headPred, hb, ht, hr]

theorem slot_refs_not_local (C : Ctx) (bound : List Nat) (s : Slot)
    (hE : (C.pc bound).slot (some s) = none) : ∀ z ∈ s.refs, z ∉ C.lsIds := by
  intro z hz hl
  cases s with
  | const x =>
    simp only [Slot.refs, List.mem_singleton] at hz
    subst hz
    simp [PCheck.slot, PCheck.const, Ctx.pc, hl] at hE
  | _ => simp [Slot.refs] at hz

theorem env_bind (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) (x : Nat) :
    (C.env bound sc ps).bind (C.vn x) x = C.env (x :: bound) sc ps := rfl

theorem env_binders (C : Ctx) (bound : List Nat) (sc : Term) (ps : Elpi.Pos) :
    (C.env bound sc ps).binders.map (·.1) = bound.map C.vn := by
  simp [Ctx.env, Function.comp_def]

mutual
theorem sim_goal (C : Ctx) (ps : Elpi.Pos) : ∀ (sc : Term) (g : Goal) (F : Nat) (bound acc : List Nat) (rest : List Ev) (d : Nat),
    ng g ≤ F →
    (g.evs ++ rest).foldl sstep acc = List.range C.n →
    (∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) →
    (∀ b, Ev.bind b ∈ g.evs → b ∈ C.bs) →
    goalError (C.pc bound) g = none →
    Goal.ok C.H C.h C.ls d g = true →
    g.subtypesOk = true →
    (∀ x ∈ g.refs, x.raw < 2 ^ 128) →
    Fresh C (goalNames (goalAst C.penv g)) →
    Sim C acc (g.evs.foldl sstep acc) g.refs (normGoal (C.env bound sc ps) F (goalAst C.penv g)) [g]
  | sc, .match_ m, F, bound, acc, rest, d, hF, hR, hbd, _, hE, hok, hsub, hx, hfr => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp only [ng] at hF; omega⟩
    rcases d with _ | d
    · simp [Goal.ok] at hok
    simp only [Goal.ok] at hok
    simp only [Goal.subtypesOk, Bool.or_eq_true, Bool.not_eq_true'] at hsub
    have hm := mok_of C bound m hE hok hx
    simp only [goalAst] at hfr ⊢
    have s := sim_match C bound sc ps F m hm (by intro h; rcases hsub with h' | h' <;> simp_all) hfr acc rest hR hbd
    exact Sim.weaken (fun z hz hl => absurd hl (match_refs_not_local C bound m hE z hz)) s
  | sc, .call p args, F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, _, hx, hfr => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp only [ng] at hF; omega⟩
    rcases d with _ | d
    · simp [Goal.ok] at hok
    simp only [goalAst] at hfr ⊢
    exact sim_call C bound sc ps F d p args acc rest hR hbd hbind hE hok hx hfr
  | sc, .or l r, F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, hsub, hx, hfr => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp only [ng] at hF; omega⟩
    simp only [ng] at hF
    rcases d with _ | d
    · simp [Goal.ok] at hok
    simp only [Goal.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨_, hl⟩, hr⟩ := hok
    simp only [goalError, orElse_none] at hE
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [Goal.evs, List.append_assoc] at hR hbind ⊢
    simp only [Goal.refs, List.mem_append] at hx
    simp only [goalAst, goalNames] at hfr ⊢
    obtain ⟨f1, f2⟩ := fresh_append hfr
    have s1 := sim_goals C ps sc l F bound acc (Goal.evsL r ++ rest) d (by omega) hR hbd
      (fun b hb => hbind b (by simp [hb])) hE.1 hl hsub.1 (fun x h => hx x (Or.inl h)) f1
    rw [List.foldl_append] at hR
    have s2 := sim_goals C ps sc r F bound _ rest d (by omega) hR (hbd_mono (prefix_fold _ _) hbd)
      (fun b hb => hbind b (by simp [hb])) hE.2 hr hsub.2 (fun x h => hx x (Or.inr h)) f2
    rw [normGoal, List.foldl_append]
    exact Sim.weaken (fun z hz _ => by simpa [Goal.refs] using hz) (Sim.bind s1 (Sim.bind s2 (Sim.pure _)))
  | sc, .not b, F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, hsub, hx, hfr => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp only [ng] at hF; omega⟩
    simp only [ng] at hF
    rcases d with _ | d
    · simp [Goal.ok] at hok
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [goalError] at hE
    simp only [Goal.subtypesOk] at hsub
    simp only [Goal.evs] at hR hbind ⊢
    simp only [Goal.refs] at hx ⊢
    simp only [goalAst, goalNames] at hfr ⊢
    have s1 := sim_goals C ps sc b F bound acc rest d (by omega) hR hbd hbind hE hok.2 hsub hx hfr
    rw [normGoal]
    exact Sim.weaken (fun z hz _ => by simpa using hz) (Sim.bind s1 (Sim.pure _))
  | sc, .pi x b, F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, hsub, hx, hfr => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp only [ng] at hF; omega⟩
    simp only [ng] at hF
    rcases d with _ | d
    · simp [Goal.ok] at hok
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [goalError] at hE
    simp only [Goal.subtypesOk] at hsub
    simp only [Goal.evs, List.cons_append, List.foldl_cons, sstep] at hR hbind ⊢
    simp only [Goal.refs] at hx ⊢
    simp only [goalAst, goalNames] at hfr ⊢
    obtain ⟨hi, -⟩ := new_site hR
    have hxb : x ∈ C.bs := hbind x (by simp)
    have s1 := sim_freshVar_binder (C := C) (C.vn x) hi hxb
    have s2 := sim_goals C ps sc b F (x :: bound) (acc ++ [x]) rest d (by omega) hR
      (fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨by simp, hxb⟩
        · exact ⟨List.mem_append_left _ (hbd b hb).1, (hbd b hb).2⟩)
      (fun b hb => hbind b (by simp [hb])) hE hok.2 hsub hx hfr
    rw [normGoal]
    exact Sim.weaken (fun z hz _ => by simpa using hz) (Sim.bind s1 (Sim.bind s2 (Sim.pure _)))
  | sc, .sigma x b, F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, hsub, hx, hfr => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp only [ng] at hF; omega⟩
    simp only [ng] at hF
    rcases d with _ | d
    · simp [Goal.ok] at hok
    simp only [Goal.ok, Bool.and_eq_true] at hok
    simp only [goalError] at hE
    simp only [Goal.subtypesOk] at hsub
    simp only [Goal.evs, List.cons_append, List.foldl_cons, sstep] at hR hbind ⊢
    simp only [Goal.refs] at hx ⊢
    simp only [goalAst, goalNames] at hfr ⊢
    obtain ⟨hi, -⟩ := new_site hR
    have hxb : x ∈ C.bs := hbind x (by simp)
    have s1 := sim_freshVar_binder (C := C) (C.vn x) hi hxb
    have s2 := sim_goals C ps sc b F (x :: bound) (acc ++ [x]) rest d (by omega) hR
      (fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨by simp, hxb⟩
        · exact ⟨List.mem_append_left _ (hbd b hb).1, (hbd b hb).2⟩)
      (fun b hb => hbind b (by simp [hb])) hE hok.2 hsub hx hfr
    rw [normGoal]
    exact Sim.weaken (fun z hz _ => by simpa using hz) (Sim.bind s1 (Sim.bind s2 (Sim.pure _)))
  | sc, .hyp a b, F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, hsub, hx, hfr => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp only [ng] at hF; omega⟩
    simp only [ng] at hF
    rcases d with _ | d
    · simp [Goal.ok] at hok
    simp only [Goal.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨_, ha⟩, hb⟩ := hok
    simp only [goalError, orElse_none] at hE
    simp only [Goal.subtypesOk, Bool.and_eq_true] at hsub
    simp only [Goal.evs, List.append_assoc] at hR hbind ⊢
    simp only [Goal.refs, List.mem_append] at hx
    simp only [goalAst, goalNames] at hfr ⊢
    obtain ⟨f1, f2⟩ := fresh_append hfr
    have s1 := sim_hyps C ps sc a F bound acc (Goal.evsL b ++ rest) d (by omega) hR hbd
      (fun b hb => hbind b (by simp [hb])) hE.1 ha hsub.1 (fun x h => hx x (Or.inl h)) f1
    rw [List.foldl_append] at hR
    have s2 := sim_goals C ps sc b F bound _ rest d (by omega) hR (hbd_mono (prefix_fold _ _) hbd)
      (fun b hb => hbind b (by simp [hb])) hE.2 hb hsub.2 (fun x h => hx x (Or.inr h)) f2
    rw [normGoal, List.foldl_append]
    exact Sim.weaken (fun z hz _ => by simpa [Goal.refs] using hz) (Sim.bind s1 (Sim.bind s2 (Sim.pure _)))
  | sc, .within s b, F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, hsub, hx, hfr => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by simp only [ng] at hF; omega⟩
    simp only [ng] at hF
    rcases d with _ | d
    · simp [Goal.ok] at hok
    simp only [Goal.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨hso, _⟩, hb⟩ := hok
    simp only [goalError, orElse_none] at hE
    simp only [Goal.subtypesOk] at hsub
    simp only [Goal.evs, List.append_assoc] at hR hbind ⊢
    simp only [Goal.refs, List.mem_append] at hx
    simp only [goalAst, gn_call, termNamesL, List.append_nil] at hfr ⊢
    have hq : ∀ j, j < C.n → C.vn j ≠ "|-" := fun j hj => hfr _ (by simp) j hj
    have fs : Fresh C (termNames (slotAst C.penv (some s))) := fun x h j hj => hfr x (by simp [h]) j hj
    have fb : Fresh C (goalNames (goalsAst C.penv b)) := fun x h j hj => hfr x (by simp [gn_sub _ x h]) j hj
    have hblt := bound_lt hR hbd
    have s1 := sim_slot C bound sc ps false (some s) (rest := Goal.evsL b ++ rest) (by simpa [optEvs] using hR) hbd
      hE.1 (by simpa [slotOk] using hso) (fun x e => hx x (Or.inl (by cases e; simp [Slot.refs]))) fs
    simp only [optEvs] at s1
    rw [List.foldl_append] at hR
    have s2 := fun sc' => sim_goals C ps sc'
      b F bound _ rest d (by omega) hR (hbd_mono (prefix_fold _ _) hbd)
      (fun b hb => hbind b (by simp [hb])) hE.2 hb hsub (fun x h => hx x (Or.inr h)) fb
    have hg := got_goals C C.vnok b (bound.map C.vn) d _ (fun x hx' => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx'; exact C.vnok j) hb (Nat.le_refl _)
    rw [normGoal_call, normCall.eq_def]
    simp only [lookup_binders_fresh C hq bound hblt, Ctx.env, Option.isSome_none, Bool.false_eq_true, ite_false]
    refine Sim.weaken (R' := [] ++ (Goal.refsL b ++ [])) ?_ (Sim.bind s1 ?_)
    · intro z hz hl
      rcases List.mem_append.1 hz with hz | hz
      · exact absurd hl (slot_refs_not_local C bound s hE.1 z hz)
      · simpa using hz
    · dsimp only
      have e : (List.map (fun x => x.1) (List.map (fun b => (C.vn b, b)) bound)) = bound.map C.vn := by
        simp [Function.comp_def]
      rw [e, hg, List.foldl_append]
      exact Sim.bind (s2 _) (Sim.pure _)
theorem sim_goals (C : Ctx) (ps : Elpi.Pos) : ∀ (sc : Term) (gs : List Goal) (F : Nat) (bound acc : List Nat) (rest : List Ev) (d : Nat),
    na gs ≤ F →
    (Goal.evsL gs ++ rest).foldl sstep acc = List.range C.n →
    (∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) →
    (∀ b, Ev.bind b ∈ Goal.evsL gs → b ∈ C.bs) →
    goalsError (C.pc bound) gs = none →
    Goal.okL C.H C.h C.ls d gs = true →
    Goal.subtypesOkL gs = true →
    (∀ x ∈ Goal.refsL gs, x.raw < 2 ^ 128) →
    Fresh C (goalNames (goalsAst C.penv gs)) →
    Sim C acc ((Goal.evsL gs).foldl sstep acc) (Goal.refsL gs) (normGoal (C.env bound sc ps) F (goalsAst C.penv gs)) gs
  | sc, [], F, bound, acc, rest, d, hF, _, _, _, _, _, _, _, _ => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp only [na] at hF; omega⟩
    simp only [goalsAst, Goal.evsL, List.foldl_nil, Goal.refsL]
    rw [normGoal]
    exact Sim.pure _
  | sc, [g], F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, hsub, hx, hfr => by
    simp only [na] at hF
    simp only [goalsAst] at hfr ⊢
    simp only [Goal.evsL, List.append_nil] at hR hbind ⊢
    simp only [goalsError, orElse_none] at hE
    simp only [Goal.okL, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOkL, Bool.and_eq_true] at hsub
    simp only [Goal.refsL, List.append_nil] at hx ⊢
    exact sim_goal C ps sc g F bound acc rest d hF hR hbd hbind hE.1 hok.1 hsub.1 hx hfr
  | sc, g :: g' :: gs, F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, hsub, hx, hfr => by
    rw [ngl_cons_eq] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [goalsAst, goalNames, goalListAst, goalNamesL] at hfr ⊢
    obtain ⟨f1, f2⟩ := fresh_append hfr
    rw [normGoal]
    simp only [ngl] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [normGoals]
    simp only [Goal.evsL, List.append_assoc] at hR hbind ⊢
    simp only [goalsError, orElse_none] at hE
    simp only [Goal.okL, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOkL, Bool.and_eq_true] at hsub
    simp only [Goal.refsL, List.mem_append] at hx
    have s1 := sim_goal C ps sc g F bound acc (Goal.evs g' ++ Goal.evsL gs ++ rest) d (by omega)
      (by simpa only [List.append_assoc] using hR) hbd
      (fun b hb => hbind b (by simp [hb])) hE.1 hok.1 hsub.1 (fun x h => hx x (Or.inl h)) f1
    rw [List.foldl_append] at hR
    have s2 := sim_glist C ps sc (g' :: gs) F bound _ rest d (by simp only [ngl] at hF ⊢; omega)
      (by simpa only [Goal.evsL, List.append_assoc] using hR) (hbd_mono (prefix_fold _ _) hbd)
      (fun b hb => hbind b (by simp only [Goal.evsL, List.mem_append] at hb; simp [hb]))
      (by simpa only [goalsError, orElse_none] using hE.2) (by simpa only [Goal.okL, Bool.and_eq_true] using hok.2)
      (by simpa only [Goal.subtypesOkL, Bool.and_eq_true] using hsub.2)
      (fun x h => hx x (Or.inr (by simpa only [Goal.refsL, List.mem_append] using h)))
      (by simpa only [goalListAst, goalNamesL] using f2)
    simp only [goalListAst, Goal.evsL] at s2
    rw [List.foldl_append]
    refine Sim.weaken (R' := g.refs ++ (Goal.refsL (g' :: gs) ++ [])) ?_ (Sim.bind s1 (Sim.bind s2 (Sim.pure _)))
    intro z hz _
    simpa [Goal.refsL] using hz
theorem sim_glist (C : Ctx) (ps : Elpi.Pos) : ∀ (sc : Term) (gs : List Goal) (F : Nat) (bound acc : List Nat) (rest : List Ev) (d : Nat),
    ngl gs ≤ F →
    (Goal.evsL gs ++ rest).foldl sstep acc = List.range C.n →
    (∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) →
    (∀ b, Ev.bind b ∈ Goal.evsL gs → b ∈ C.bs) →
    goalsError (C.pc bound) gs = none →
    Goal.okL C.H C.h C.ls d gs = true →
    Goal.subtypesOkL gs = true →
    (∀ x ∈ Goal.refsL gs, x.raw < 2 ^ 128) →
    Fresh C (goalNamesL (goalListAst C.penv gs)) →
    Sim C acc ((Goal.evsL gs).foldl sstep acc) (Goal.refsL gs) (normGoals (C.env bound sc ps) F (goalListAst C.penv gs)) gs
  | sc, [], F, bound, acc, rest, d, hF, _, _, _, _, _, _, _, _ => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp only [ngl] at hF; omega⟩
    simp only [goalListAst, Goal.evsL, List.foldl_nil, Goal.refsL]
    rw [normGoals]
    exact Sim.pure _
  | sc, g :: gs, F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, hsub, hx, hfr => by
    simp only [ngl] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [goalListAst, goalNamesL] at hfr ⊢
    obtain ⟨f1, f2⟩ := fresh_append hfr
    rw [normGoals]
    simp only [Goal.evsL, List.append_assoc] at hR hbind ⊢
    simp only [goalsError, orElse_none] at hE
    simp only [Goal.okL, Bool.and_eq_true] at hok
    simp only [Goal.subtypesOkL, Bool.and_eq_true] at hsub
    simp only [Goal.refsL, List.mem_append] at hx
    have s1 := sim_goal C ps sc g F bound acc (Goal.evsL gs ++ rest) d (by omega) hR hbd
      (fun b hb => hbind b (by simp [hb])) hE.1 hok.1 hsub.1 (fun x h => hx x (Or.inl h)) f1
    rw [List.foldl_append] at hR
    have s2 := sim_glist C ps sc gs F bound _ rest d (by omega) hR (hbd_mono (prefix_fold _ _) hbd)
      (fun b hb => hbind b (by simp [hb])) hE.2 hok.2 hsub.2 (fun x h => hx x (Or.inr h)) f2
    rw [List.foldl_append]
    exact Sim.weaken (fun z hz _ => by simpa [Goal.refsL] using hz) (Sim.bind s1 (Sim.bind s2 (Sim.pure _)))
theorem sim_hyps (C : Ctx) (ps : Elpi.Pos) : ∀ (sc : Term) (cs : List Clause) (F : Nat) (bound acc : List Nat) (rest : List Ev) (d : Nat),
    nh cs ≤ F →
    (Clause.evsL cs ++ rest).foldl sstep acc = List.range C.n →
    (∀ b ∈ bound, b ∈ acc ∧ b ∈ C.bs) →
    (∀ b, Ev.bind b ∈ Clause.evsL cs → b ∈ C.bs) →
    clausesError (C.pc bound) cs = none →
    Clause.okL C.H C.h C.ls d cs = true →
    Clause.subtypesOkL cs = true →
    (∀ x ∈ Clause.refsL cs, x.raw < 2 ^ 128) →
    Fresh C (hypNamesL (hypsAst C.penv cs)) →
    Sim C acc ((Clause.evsL cs).foldl sstep acc) (Clause.refsL cs) (normHyps (C.env bound sc ps) F (hypsAst C.penv cs)) cs
  | sc, [], F, bound, acc, rest, d, hF, _, _, _, _, _, _, _, _ => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp only [nh] at hF; omega⟩
    simp only [hypsAst, Clause.evsL, List.foldl_nil, Clause.refsL]
    rw [normHyps]
    exact Sim.pure _
  | sc, .mk p args body :: cs, F, bound, acc, rest, d, hF, hR, hbd, hbind, hE, hok, hsub, hx, hfr => by
    simp only [nh] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [Clause.okL, Bool.and_eq_true] at hok
    obtain ⟨hc, hcs⟩ := hok
    rcases d with _ | d
    · simp [Clause.ok] at hc
    simp only [Clause.ok, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hhd, _⟩, _⟩, hargs⟩, hbody⟩ := hc
    obtain ⟨m, hm, rfl⟩ := head_of_headOk hhd
    obtain ⟨h1, h2, h3, -⟩ := C.shadow _ hm
    simp only [Local.name] at h1 h2 h3
    simp only [clausesError, orElse_none] at hE
    simp only [Clause.subtypesOkL, Clause.subtypesOk, Bool.and_eq_true] at hsub
    simp only [Clause.evsL, Clause.evs, List.append_assoc] at hR hbind ⊢
    simp only [Clause.refsL, Clause.refs, List.mem_append, List.mem_cons, List.cons_append] at hx
    rw [hypsAst_cons] at hfr ⊢
    simp only [hypOf, hypNamesL, headAst_local hm] at hfr ⊢
    obtain ⟨fh, fr⟩ := fresh_append hfr
    obtain ⟨fh, fb⟩ := fresh_append fh
    have hh : m ∈ termNames (if (termsAst C.penv args).isEmpty then .const m else .app (.const m) (termsAst C.penv args)) ∧
        ∀ x ∈ termNamesL (termsAst C.penv args),
          x ∈ termNames (if (termsAst C.penv args).isEmpty then .const m else .app (.const m) (termsAst C.penv args)) := by
      generalize termsAst C.penv args = A
      cases A with
      | nil => simp [termNames, termNamesL]
      | cons a as => simp [termNames, termNamesL]; intro x hx; exact Or.inr hx
    have hmf : ∀ j, j < C.n → C.vn j ≠ m := fun j hj => fh m hh.1 j hj
    have fa : Fresh C (termNamesL (termsAst C.penv args)) := fun x h j hj => fh x (hh.2 x h) j hj
    have hblt := bound_lt hR hbd
    have s1 := sim_terms C sc ps args bound acc (Goal.evsL body ++ (Clause.evsL cs ++ rest)) d hR hbd
      (fun b hb => hbind b (by simp [hb])) hE.1 hargs (fun x h => hx x (Or.inr (Or.inl (Or.inl h)))) fa
    rw [List.foldl_append] at hR
    have s2 := sim_goals C ps sc body F bound _ (Clause.evsL cs ++ rest) d (by omega) hR (hbd_mono (prefix_fold _ _) hbd)
      (fun b hb => hbind b (by simp [hb])) hE.2.1 hbody hsub.1 (fun x h => hx x (Or.inr (Or.inl (Or.inr h)))) fb
    rw [List.foldl_append] at hR
    have s3 := sim_hyps C ps sc cs F bound _ rest (d + 1) (by omega) hR
      (hbd_mono ((prefix_fold _ _).trans (prefix_fold _ _)) hbd)
      (fun b hb => hbind b (by simp [hb])) hE.2.2 hcs hsub.2 (fun x h => hx x (Or.inr (Or.inr h))) fr
    rw [normHyps, headParts_ite]
    simp only [pure_bind]
    rw [headPred_local _ _ _ (lookup_binders_fresh C hmf bound hblt) h3 (resolveName_none (C.env bound sc ps) h1 h2)]
    simp only [termsAst_length]
    rw [List.foldl_append, List.foldl_append]
    refine Sim.weaken (R' := [localId C.H C.h (.pred m args.length)] ++
      (Term.refsL args ++ (Goal.refsL body ++ (Clause.refsL cs ++ [])))) ?_
      (Sim.bind (sim_addLocal (C.env bound sc ps) hm rfl rfl) (Sim.bind s1 (Sim.bind s2 (Sim.bind s3 (Sim.pure _)))))
    intro z hz _
    simpa [Clause.refsL, Clause.refs, or_assoc] using hz
end

/-! ## Renumbering a normal clause changes nothing -/


def evIdx : Ev → Nat
  | .use i => i
  | .bind i => i

theorem slot_rename (r : Nat → Nat) (s : Slot) (h : ∀ e ∈ s.evs, r (evIdx e) = evIdx e) : s.rename r = s := by
  cases s <;> simp_all [Slot.rename, Slot.evs, evIdx]

theorem oslot_rename (r : Nat → Nat) (s : Option Slot) (h : ∀ e ∈ optEvs s, r (evIdx e) = evIdx e) :
    s.map (·.rename r) = s := by
  cases s <;> simp_all [optEvs, slot_rename]

mutual
theorem term_rename (r : Nat → Nat) : ∀ t : Term, (∀ e ∈ t.evs, r (evIdx e) = evIdx e) → t.rename r = t
  | .var i, h => by simpa [Term.rename, Term.evs, evIdx] using h
  | .const _, _ => by simp [Term.rename]
  | .val _, _ => by simp [Term.rename]
  | .app f args, h => by
    simp only [Term.rename, Term.evs] at h ⊢
    rw [terms_rename r args h]
  | .lam b t, h => by
    simp only [Term.rename, Term.evs, List.mem_cons, forall_eq_or_imp, evIdx] at h ⊢
    rw [h.1, term_rename r t h.2]
theorem terms_rename (r : Nat → Nat) : ∀ ts : List Term, (∀ e ∈ Term.evsL ts, r (evIdx e) = evIdx e) → Term.renameL r ts = ts
  | [], _ => by simp [Term.renameL]
  | t :: ts, h => by
    simp only [Term.renameL, Term.evsL, List.mem_append] at h ⊢
    rw [term_rename r t (fun e he => h e (Or.inl he)), terms_rename r ts (fun e he => h e (Or.inr he))]
end

mutual
theorem goal_rename (r : Nat → Nat) : ∀ g : Goal, (∀ e ∈ g.evs, r (evIdx e) = evIdx e) → g.rename r = g
  | .match_ m, h => by
    obtain ⟨a, b, c, d, f, ws, sh⟩ := m
    simp only [Goal.evs, MatchPat.evs, List.mem_append] at h
    simp only [Goal.rename, MatchPat.rename]
    rw [oslot_rename r a (fun e he => h e (by simp [he])), oslot_rename r b (fun e he => h e (by simp [he])),
      oslot_rename r c (fun e he => h e (by simp [he])), oslot_rename r d (fun e he => h e (by simp [he])),
      oslot_rename r f (fun e he => h e (by simp [he]))]
  | .call p args, h => by
    simp only [Goal.rename, Goal.evs] at h ⊢
    rw [terms_rename r args h]
  | .or l rr, h => by
    simp only [Goal.rename, Goal.evs, List.mem_append] at h ⊢
    rw [goals_rename r l (fun e he => h e (Or.inl he)), goals_rename r rr (fun e he => h e (Or.inr he))]
  | .not b, h => by
    simp only [Goal.rename, Goal.evs] at h ⊢
    rw [goals_rename r b h]
  | .pi x b, h => by
    simp only [Goal.rename, Goal.evs, List.mem_cons, forall_eq_or_imp, evIdx] at h ⊢
    rw [h.1, goals_rename r b h.2]
  | .sigma x b, h => by
    simp only [Goal.rename, Goal.evs, List.mem_cons, forall_eq_or_imp, evIdx] at h ⊢
    rw [h.1, goals_rename r b h.2]
  | .hyp a b, h => by
    simp only [Goal.rename, Goal.evs, List.mem_append] at h ⊢
    rw [clauses_rename r a (fun e he => h e (Or.inl he)), goals_rename r b (fun e he => h e (Or.inr he))]
  | .within s b, h => by
    simp only [Goal.rename, Goal.evs, List.mem_append] at h ⊢
    rw [slot_rename r s (fun e he => h e (Or.inl he)), goals_rename r b (fun e he => h e (Or.inr he))]
theorem goals_rename (r : Nat → Nat) : ∀ gs : List Goal, (∀ e ∈ Goal.evsL gs, r (evIdx e) = evIdx e) → Goal.renameL r gs = gs
  | [], _ => by simp [Goal.renameL]
  | g :: gs, h => by
    simp only [Goal.renameL, Goal.evsL, List.mem_append] at h ⊢
    rw [goal_rename r g (fun e he => h e (Or.inl he)), goals_rename r gs (fun e he => h e (Or.inr he))]
theorem clause_rename (r : Nat → Nat) : ∀ c : Clause, (∀ e ∈ c.evs, r (evIdx e) = evIdx e) → c.rename r = c
  | .mk p args body, h => by
    simp only [Clause.rename, Clause.evs, List.mem_append] at h ⊢
    rw [terms_rename r args (fun e he => h e (Or.inl he)), goals_rename r body (fun e he => h e (Or.inr he))]
theorem clauses_rename (r : Nat → Nat) : ∀ cs : List Clause, (∀ e ∈ Clause.evsL cs, r (evIdx e) = evIdx e) → Clause.renameL r cs = cs
  | [], _ => by simp [Clause.renameL]
  | c :: cs, h => by
    simp only [Clause.renameL, Clause.evsL, List.mem_append] at h ⊢
    rw [clause_rename r c (fun e he => h e (Or.inl he)), clauses_rename r cs (fun e he => h e (Or.inr he))]
end

theorem idx_mem_fold : ∀ (es : List Ev) (acc : List Nat), ∀ e ∈ es, evIdx e ∈ es.foldl sstep acc
  | [], _, e, he => by simp at he
  | e' :: es, acc, e, he => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | he
    · apply (prefix_fold _ es).subset
      cases e with
      | bind i => simp [sstep, evIdx]
      | use i =>
        simp only [sstep, evIdx]
        split
        · rename_i h; simpa using h
        · simp
    · exact idx_mem_fold es _ e he

theorem renum_range {n i : Nat} (h : i < n) : renum (List.range n) i = i := by
  unfold renum
  have := List.Nodup.idxOf_getElem (List.nodup_range (n := n)) i (by simpa using h)
  simpa using this

theorem canon_id (c : Clause) (n : Nat) (hn : sites c.evs = List.range n) (display : List (Nat × String)) :
    (canonClause display c).1 = c := by
  simp only [canonClause]
  rw [hn]
  apply clause_rename
  intro e he
  apply renum_range
  have := idx_mem_fold c.evs [] e he
  rw [← sites_eq, hn] at this
  simpa using this

/-! ## Clauses -/


def SimX (C : Ctx) (acc acc' : List Nat) (R : List Id) {α} (m : NM α) (P : α → Prop) : Prop :=
  ∀ s, Inv C acc s → ∃ s' x, m.run s = .ok (x, s') ∧ P x ∧ Inv C acc' s' ∧ (∀ y ∈ keys s, y ∈ keys s') ∧ Cov C R s'

theorem Sim.bindX {C : Ctx} {acc acc1 : List Nat} {R : List Id} {α β} {m : NM α} {f : α → NM β} {x : α}
    (h1 : Sim C acc acc1 R m x) (g : NState → β) (h2 : ∀ s, (f x).run s = .ok (g s, s)) :
    SimX C acc acc1 R (m >>= f) (fun y => ∃ s, y = g s) := by
  intro s hs
  obtain ⟨s1, e1, i1, k1, c1⟩ := h1 s hs
  refine ⟨s1, g s1, ?_, ⟨s1, rfl⟩, i1, k1, c1⟩
  simp only [StateT.run_bind, e1]
  exact h2 s1

theorem Sim.bindSX {C : Ctx} {acc acc1 acc2 : List Nat} {R1 R2 : List Id} {α β} {m : NM α} {f : α → NM β}
    {x : α} {P : β → Prop} (h1 : Sim C acc acc1 R1 m x) (h2 : SimX C acc1 acc2 R2 (f x) P) :
    SimX C acc acc2 (R1 ++ R2) (m >>= f) P := by
  intro s hs
  obtain ⟨s1, e1, i1, k1, c1⟩ := h1 s hs
  obtain ⟨s2, y, e2, hp, i2, k2, c2⟩ := h2 s1 i1
  refine ⟨s2, y, ?_, hp, i2, fun y hy => k2 _ (k1 _ hy), ?_⟩
  · simp only [StateT.run_bind, e1]
    exact e2
  · intro z hz hl
    rcases List.mem_append.1 hz with hz | hz
    · exact k2 _ (c1 z hz hl)
    · exact c2 z hz hl

theorem SimX.weaken {C : Ctx} {acc acc' : List Nat} {R R' : List Id} {α} {m : NM α} {P : α → Prop}
    (hR : ∀ z ∈ R, z ∈ C.lsIds → z ∈ R') (h : SimX C acc acc' R' m P) : SimX C acc acc' R m P := by
  intro s hs
  obtain ⟨s', x, e, hp, i, k, c⟩ := h s hs
  exact ⟨s', x, e, hp, i, k, fun z hz hl => c z (hR z hz hl) hl⟩

theorem headPred_local' (env : NEnv) (a : Bool) (m : String) (k : Nat) (hb : List.lookup m env.binders = none)
    (hq : m ≠ "q.answer") (ht : isTagged m = false) (hr : resolveName env m = pure none) :
    headPred env a m k = addLocal env (.pred m k) := by
  have : (m == "q.answer") = false := by simpa using hq
  simp [headPred, hb, ht, hr, this]

theorem answer_not_local (C : Ctx) : answer ∉ C.lsIds := by
  intro h
  simp only [Ctx.lsIds, List.mem_map] at h
  obtain ⟨l, _, e⟩ := h
  exact localId_ne_answer _ _ _ e

theorem sim_clause (C : Ctx) (p : Id) (args : List Term) (body : List Goal) (adHocOk : Bool) (d : Nat)
    (hn : (Clause.mk p args body).evs.foldl sstep [] = List.range C.n)
    (hbind : ∀ b, Ev.bind b ∈ (Clause.mk p args body).evs → b ∈ C.bs)
    (hE1 : termsError (C.pc []) args = none) (hE2 : goalsError (C.pc []) body = none)
    (hhead : (∃ m, Local.pred m args.length ∈ C.ls ∧ localId C.H C.h (.pred m args.length) = p) ∨
      (p = answer ∧ adHocOk = true))
    (hargs : args.all (Term.ok d) = true) (hbody : Goal.okL C.H C.h C.ls d body = true)
    (hsub : Goal.subtypesOkL body = true)
    (hx : ∀ x ∈ Term.refsL args ++ Goal.refsL body, x.raw < 2 ^ 128)
    (hfr : Fresh C (termNames (headAst C.penv p (termsAst C.penv args)).2 ++ goalNames (goalsAst C.penv body)))
    (s : NState) (hs : ∀ q ∈ s.locals, q.2 ∈ C.ls ∧ localId C.H C.h q.2 = q.1) :
    ∃ s' hint, (normClause C.H C.N C.h adHocOk (clauseAst C.penv (.mk p args body))).run s =
        .ok ((.mk p args body, hint), s') ∧ (∀ q ∈ s'.locals, q.2 ∈ C.ls ∧ localId C.H C.h q.2 = q.1) ∧
        (∀ y ∈ keys s, y ∈ keys s') ∧ Cov C (Clause.refs (.mk p args body)) s' := by
  have hs0 : Inv C [] { locals := s.locals } := ⟨rfl, fun j _ _ => by simp, hs⟩
  simp only [Clause.evs] at hn hbind
  obtain ⟨fh, fb⟩ := fresh_append hfr
  have hR : (Term.evsL args ++ (Goal.evsL body ++ [])).foldl sstep [] = List.range C.n := by simpa using hn
  have s1 := sim_terms C (.const 32900) {} args [] [] (Goal.evsL body ++ []) d hR (by simp)
    (fun b hb => hbind b (by simp [hb])) hE1 hargs (fun x h => hx x (by simp [h]))
  rw [List.foldl_append] at hR
  have hF : na body ≤ 4 * astGoalSize (goalsAst C.penv body) + 16 := by
    have := (fb_goals C.penv body).1; omega
  have s2 := sim_goals C {} (.const 32900) body _ [] _ [] d hF hR (by simp)
    (fun b hb => hbind b (by simp [hb])) hE2 hbody hsub (fun x h => hx x (by simp [h])) fb
  have hgen : ∀ (X : NM Id) (pp : Id) (R0 : List Id), Sim C [] [] R0 X pp →
      (∀ z ∈ Clause.refs (.mk p args body), z ∈ C.lsIds → z ∈ R0 ++ (Term.refsL args ++ Goal.refsL body)) →
      Fresh C (termNamesL (termsAst C.penv args)) → pp = p →
      SimX C [] ((Term.evsL args ++ Goal.evsL body).foldl sstep []) (Clause.refs (.mk p args body))
        (X >>= fun p => normTerms (C.env [] (.const 32900) {}) (termsAst C.penv args) >>= fun args' =>
          normGoal (C.env [] (.const 32900) {}) (4 * astGoalSize (goalsAst C.penv body) + 16) (goalsAst C.penv body) >>=
          fun body => get >>= fun st => pure (canonClause st.display (Clause.mk p args' body)))
        (fun y => y.1 = .mk p args body) := by
    intro X pp R0 hX hcov fa hpp
    subst hpp
    have : SimX C [] (List.foldl sstep (List.foldl sstep [] (Term.evsL args)) (Goal.evsL body))
        (R0 ++ (Term.refsL args ++ Goal.refsL body))
        (X >>= fun p => normTerms (C.env [] (.const 32900) {}) (termsAst C.penv args) >>= fun args' =>
          normGoal (C.env [] (.const 32900) {}) (4 * astGoalSize (goalsAst C.penv body) + 16) (goalsAst C.penv body) >>=
          fun body => get >>= fun st => pure (canonClause st.display (Clause.mk p args' body)))
        (fun y => ∃ st : NState, y = canonClause st.display (.mk pp args body)) :=
      Sim.bindSX hX (Sim.bindSX (s1 fa) (Sim.bindX s2 (fun st => canonClause st.display (.mk pp args body))
        (fun _ => rfl)))
    rw [List.foldl_append]
    refine SimX.weaken (R' := R0 ++ (Term.refsL args ++ Goal.refsL body)) (fun z hz hl => hcov z hz hl) ?_
    intro s hs
    obtain ⟨s', y, e, ⟨st, rfl⟩, i, k, c⟩ := this s hs
    refine ⟨s', _, e, canon_id _ C.n ?_ _, i, k, c⟩
    rw [sites_eq]; simpa [Clause.evs] using hn
  have hmod : ∀ {α} (f : NState → NState) (g : Unit → NM α) (s : NState),
      (modify f >>= g).run s = (g ()).run (f s) := fun _ _ _ => rfl
  have hA : ∀ m : String, m ∈ termNames (if (termsAst C.penv args).isEmpty then .const m
        else .app (.const m) (termsAst C.penv args)) ∧
      ∀ x ∈ termNamesL (termsAst C.penv args), x ∈ termNames (if (termsAst C.penv args).isEmpty then .const m
        else .app (.const m) (termsAst C.penv args)) := by
    intro m
    generalize termsAst C.penv args = A
    cases A with
    | nil => simp [termNames, termNamesL]
    | cons a as => simp [termNames, termNamesL]; intro x hx; exact Or.inr hx
  simp only [normClause, clauseAst, Option.isSome_none, Bool.false_eq_true, ite_false]
  rw [hmod]
  have hE0 : ({ H := C.H, N := C.N, h := C.h } : NEnv) = C.env [] (.const 32900) {} := rfl
  rw [hE0]
  rcases hhead with ⟨m, hm, rfl⟩ | ⟨rfl, rfl⟩
  · rw [headAst_local hm] at fh ⊢
    obtain ⟨h1, h2, h3, -⟩ := C.shadow _ hm
    simp only [Local.name] at h1 h2 h3
    have hq : m ≠ "q.answer" := by
      rintro rfl; have := qanswer_shipped; rw [h1] at this; cases this
    have hmf : ∀ j, j < C.n → C.vn j ≠ m := fun j hj => fh m (hA m).1 j hj
    have fa : Fresh C (termNamesL (termsAst C.penv args)) := fun x h j hj => fh x ((hA m).2 x h) j hj
    simp only [headParts_ite, pure_bind]
    rw [headPred_local' _ _ _ _ rfl hq h3 (resolveName_none (C.env [] (.const 32900) {}) h1 h2),
      termsAst_length]
    have X := hgen (addLocal (C.env [] (.const 32900) {}) (.pred m args.length)) _ _
      (sim_addLocal (C.env [] (.const 32900) {}) hm rfl rfl)
      (fun z hz _ => by simpa [Clause.refs] using hz) fa rfl
    obtain ⟨s', ⟨y1, y2⟩, e, hy, i, k, c⟩ := X _ hs0
    simp only at hy
    subst hy
    exact ⟨s', y2, e, i.locs, k, c⟩
  · have hhd : headAst C.penv answer (termsAst C.penv args) = ("q.answer",
        if (termsAst C.penv args).isEmpty then .const "q.answer" else .app (.const "q.answer") (termsAst C.penv args)) := by
      simp [headAst]
    rw [hhd] at fh ⊢
    have fa : Fresh C (termNamesL (termsAst C.penv args)) := fun x h j hj => fh x ((hA _).2 x h) j hj
    simp only [headParts_ite, pure_bind]
    have hp : headPred (C.env [] (.const 32900) {}) true "q.answer" (termsAst C.penv args).length = pure answer := by
      simp [headPred, Ctx.env]
    rw [hp]
    have X := hgen (pure answer) _ [] (Sim.pure _)
      (fun z hz hl => by
        by_cases hza : z = answer
        · rw [hza] at hl; exact absurd hl (answer_not_local C)
        · simp only [Clause.refs, List.mem_append, List.mem_cons] at hz
          rcases hz with (h | h) | h
          · exact absurd h hza
          · simp [h]
          · simp [h]) fa rfl
    obtain ⟨s', ⟨y1, y2⟩, e, hy, i, k, c⟩ := X _ hs0
    simp only at hy
    subst hy
    exact ⟨s', y2, e, i.locs, k, c⟩

/-! ## Variable names: duplicates and the fallback search -/


theorem eraseDups_len {α} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length ≤ l.length ∧ (l.eraseDups.length = l.length → l.Nodup)
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    have hf := List.length_filter_le (fun b => !b == a) as
    obtain ⟨ih1, ih2⟩ := eraseDups_len n (as.filter fun b => !b == a) (by simp at h; omega)
    refine ⟨by simp; omega, fun e => ?_⟩
    simp only [List.length_cons] at e
    have e2 : (as.filter fun b => !b == a).length = as.length := by omega
    have hall := List.length_filter_eq_length_iff.1 e2
    have hnd := ih2 (by omega)
    rw [List.filter_eq_self.2 hall] at hnd
    refine List.nodup_cons.2 ⟨fun ha => ?_, hnd⟩
    have := hall a ha
    simp at this

theorem eraseDups_nodup {α} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.Nodup → l.eraseDups = l
  | _, [], _, _ => by simp
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, a :: as, h, hn => by
    rw [List.eraseDups_cons]
    obtain ⟨ha, hn⟩ := List.nodup_cons.1 hn
    have : (as.filter fun b => !b == a) = as := by
      rw [List.filter_eq_self]
      intro b hb
      have : b ≠ a := fun e => ha (e ▸ hb)
      simpa using this
    rw [this, eraseDups_nodup n as (by simp at h; omega) hn]

theorem nodup_iff_eraseDups {α} [BEq α] [LawfulBEq α] (l : List α) :
    (l.eraseDups.length == l.length) = true ↔ l.Nodup := by
  simp only [beq_iff_eq]
  exact ⟨(eraseDups_len _ l (Nat.le_refl _)).2, fun h => by rw [eraseDups_nodup _ l (Nat.le_refl _) h]⟩

def fbName (k i : Nat) : String := "X" ++ String.ofList (List.replicate k '_') ++ toString i

theorem fbName_toList (k i : Nat) : (fbName k i).toList = 'X' :: (List.replicate k '_' ++ Nat.toDigits 10 i) := by
  simp [fbName, Nat.toList_repr]

def badK (s : String) : Option Nat :=
  match s.toList with
  | 'X' :: r => some (r.takeWhile (· == '_')).length
  | _ => none

theorem takeWhile_rep (ds : List Char) (h : ∀ c, ds.head? = some c → c ≠ '_') :
    ∀ k, (List.replicate k '_' ++ ds).takeWhile (· == '_') = List.replicate k '_'
  | 0 => by
    cases ds with
    | nil => rfl
    | cons c cs =>
      have := h c rfl
      simp [List.takeWhile, this]
  | k + 1 => by
    simp only [List.replicate_succ, List.cons_append, List.takeWhile, beq_self_eq_true]
    rw [takeWhile_rep ds h k]

theorem digit_ne_us (i : Nat) : ∀ c, (Nat.toDigits 10 i).head? = some c → c ≠ '_' := by
  intro c hc e
  subst e
  have := toDigits_all i
  rw [List.all_eq_true] at this
  have := this '_' (List.mem_of_head? hc)
  exact absurd this (by decide)

theorem badK_fb (k i : Nat) : badK (fbName k i) = some k := by
  unfold badK
  rw [fbName_toList]
  simp only [takeWhile_rep _ (digit_ne_us i) k, List.length_replicate]

theorem fb_inj (k : Nat) {i j : Nat} (h : fbName k i = fbName k j) : i = j := by
  have := congrArg String.toList h
  rw [fbName_toList, fbName_toList] at this
  simp only [List.cons.injEq, List.append_cancel_left_eq, true_and] at this
  rw [← digitsNat_toDigits i, ← digitsNat_toDigits j, this]

theorem varNameOk_fb (b : Bool) (k i : Nat) : varNameOk b (fbName k i) = true := by
  unfold varNameOk
  rw [fbName_toList]
  have hd := toDigits_all i
  rw [List.all_eq_true] at hd
  simp only [List.all_append, List.all_replicate, Bool.and_eq_true, List.all_eq_true]
  refine ⟨by cases b <;> decide, by split <;> decide, ?_⟩
  · intro d hd'
    have := hd d hd'
    rw [isDigit_iff] at this
    simp [Char.isAlphanum, this]

theorem mem_keys_of_lookup {β} {l : List (String × β)} {a : String} {v : β} (h : l.lookup a = some v) :
    a ∈ l.map (·.1) := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    by_cases e : a = x
    · simp [e]
    · rw [lookup_cons_ne e] at h
      simp [ih h]

def badList (N : NameTable) (avoid : List String) : List String :=
  avoid ++ N.map (·.1) ++ shippedNames.map (·.1) ++ reservedGoal

theorem namingOk_iff (N : NameTable) (bs : List Nat) (avoid L : List String) :
    namingOk N bs avoid L = true ↔ L.Nodup ∧ ∀ i (h : i < L.length), varNameOk (bs.contains i) L[i] = true ∧
      L[i] ∉ avoid ∧ (List.lookup L[i] shippedNames).isNone = true ∧ N.any (·.1 == L[i]) = false ∧ L[i] ∉ reservedGoal := by
  unfold namingOk
  rw [Bool.and_eq_true, nodup_iff_eraseDups, List.all_eq_true]
  apply and_congr Iff.rfl
  constructor
  · intro h i hi
    have := h (L[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp))
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, decide_eq_false_iff_not] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
    refine ⟨h1, ?_, h3, h4, ?_⟩
    · simpa using h2
    · simpa using h5
  · rintro h ⟨x, i⟩ hm
    have e := List.mem_zipIdx_iff_getElem?.1 hm
    simp only at e
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    obtain ⟨h1, h2, h3, h4, h5⟩ := h i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨h1, by simpa using h2⟩, h3⟩, h4⟩, by simpa using h5⟩

theorem exists_good_k (N : NameTable) (bs : List Nat) (avoid : List String) (n : Nat) :
    ∃ k, k < avoid.length + N.length + shippedNames.length + reservedGoal.length + 1 ∧
      namingOk N bs avoid ((List.range n).map (fbName k)) = true := by
  have hlen : (badList N avoid).length = avoid.length + N.length + shippedNames.length + reservedGoal.length := by
    simp [badList]; omega
  by_cases hk : ∃ k ∈ List.range (avoid.length + N.length + shippedNames.length + reservedGoal.length + 1),
      k ∉ (badList N avoid).filterMap badK
  · obtain ⟨k, hk1, hk2⟩ := hk
    refine ⟨k, by simpa using hk1, ?_⟩
    rw [namingOk_iff]
    refine ⟨List.Pairwise.map (fbName k) (fun a b h e => h (fb_inj k e)) List.nodup_range, fun i hi => ?_⟩
    simp only [List.getElem_map, List.getElem_range]
    have bad : fbName k i ∈ badList N avoid → False := fun hm =>
      hk2 (List.mem_filterMap.2 ⟨_, hm, badK_fb k i⟩)
    refine ⟨varNameOk_fb _ k i, fun hm => bad (by simp [badList, hm]), ?_, ?_, fun hm => bad (by simp [badList, hm])⟩
    · cases e : List.lookup (fbName k i) shippedNames with
      | none => rfl
      | some v =>
        exfalso; apply bad
        have := mem_keys_of_lookup e
        simp only [badList, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr (List.mem_map.1 this))
    · cases e : N.any (·.1 == fbName k i) with
      | false => rfl
      | true =>
        exfalso; apply bad
        obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 e
        simp only [beq_iff_eq] at hx'
        simp only [badList, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨x, hx, hx'⟩))
  · exfalso
    have hsub : List.range (avoid.length + N.length + shippedNames.length + reservedGoal.length + 1) ⊆
        (badList N avoid).filterMap badK := by
      intro k hk'
      exact Classical.byContradiction fun hc => hk ⟨k, hk', hc⟩
    have := List.nodup_range.length_le_of_subset hsub
    have h2 := List.length_filterMap_le badK (badList N avoid)
    simp only [List.length_range] at this
    omega

theorem find_getD (bnd : Nat) (P : Nat → Bool) (h : ∃ k, k < bnd ∧ P k = true) :
    P (((List.range bnd).find? P).getD 0) = true := by
  obtain ⟨k, hk, hp⟩ := h
  cases e : (List.range bnd).find? P with
  | none =>
    rw [List.find?_eq_none] at e
    exact absurd hp (e k (by simpa using hk))
  | some k' => exact List.find?_some e

def probeAvoid (env : PEnv) (c : Clause) : List String :=
  termNames (clauseAst { env with vname := fun _ => "_" } c).head ++
    goalNames (clauseAst { env with vname := fun _ => "_" } c).body

theorem clauseNames_spec (env : PEnv) (hint : Option String) (c : Clause) :
    ∃ L : List String, L.length = (sites c.evs).length ∧
      namingOk env.N (clauseBinders c) (probeAvoid env c) L = true ∧
      ∀ i, clauseNames env hint c i = L.getD i ("X" ++ toString i) := by
  have hfb := find_getD _ (fun k => namingOk env.N (clauseBinders c) (probeAvoid env c)
      ((List.range (sites c.evs).length).map (fbName k)))
    (exists_good_k env.N (clauseBinders c) (probeAvoid env c) (sites c.evs).length)
  have hfbl : ∀ k, ((List.range (sites c.evs).length).map (fbName k)).length = (sites c.evs).length := by simp
  unfold clauseNames
  dsimp only
  split
  · split
    · rename_i hs _ hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hs, hc.1, hc.2, fun _ => rfl⟩
    · exact ⟨_, hfbl _, hfb, fun _ => rfl⟩
  · exact ⟨_, hfbl _, hfb, fun _ => rfl⟩

/-! ## Programs: locals and the clause loop -/


theorem eraseDups_filter {α} [BEq α] [LawfulBEq α] (p : α → Bool) : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.filter p = (l.filter p).eraseDups
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
    have hl : (as.filter fun b => !b == a).length ≤ n := by
      have := List.length_filter_le (fun b => !b == a) as; simp at h; omega
    rw [List.eraseDups_cons]
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hp, List.eraseDups_cons,
        eraseDups_filter p n _ hl, List.filter_filter, List.filter_filter]
      congr 3
      funext b
      rw [Bool.and_comm]
    · have hp' : p a = false := by simpa using hp
      rw [List.filter_cons_of_neg (by simp [hp']), List.filter_cons_of_neg (by simp [hp']),
        eraseDups_filter p n _ hl, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro b _
      by_cases e : b = a
      · subst e; simp [hp']
      · simp [e]

theorem mem_of_lookup {β} {l : List (Id × β)} {a : Id} {v : β} (h : l.lookup a = some v) : (a, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    by_cases e : a = x
    · subst e; simp [List.lookup] at h; subst h; simp
    · rw [lookup_cons_ne e] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_none_of {β} {l : List (Id × β)} {a : Id} (h : a ∉ l.map (·.1)) : l.lookup a = none := by
  cases e : l.lookup a with
  | none => rfl
  | some v => exact absurd (List.mem_map.2 ⟨_, mem_of_lookup e, rfl⟩) h

theorem lookup_isSome_of_key {β} {l : List (Id × β)} {a : Id} (h : a ∈ l.map (·.1)) : (l.lookup a).isSome := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    by_cases e : a = x
    · subst e; simp [List.lookup]
    · rw [lookup_cons_ne e]
      apply ih
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h e
      · exact h

theorem filterMap_self {α} (f : α → Option α) : ∀ l : List α, (∀ x ∈ l, f x = some x) → l.filterMap f = l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.filterMap_cons, h x (by simp)]
    rw [filterMap_self f l (fun y hy => h y (by simp [hy]))]

theorem locals_eq (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) (locals : List (Id × Local))
    (hlo : LocalsOk H h ls q) (hloc : ∀ e ∈ locals, e.2 ∈ ls ∧ localId H h e.2 = e.1)
    (hcov : ∀ x ∈ q.refs, x ∈ ls.map (localId H h) → x ∈ locals.map (·.1)) :
    q.refs.eraseDups.filterMap (fun x => List.lookup x locals) = ls := by
  unfold LocalsOk isLocalsOk at hlo
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hlo
  obtain ⟨⟨⟨_, hnd⟩, hin⟩, heq⟩ := hlo
  have step1 : ∀ l : List Id, l.filterMap (fun x => List.lookup x locals) =
      (l.filter (fun x => (ls.map (localId H h)).contains x)).filterMap (fun x => List.lookup x locals) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : x ∈ ls.map (localId H h)
      · rw [List.filter_cons_of_pos (by simpa using hx)]
        simp only [List.filterMap_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using hx)]
        have : List.lookup x locals = none := lookup_none_of (fun hm => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
          exact hx (List.mem_map.2 ⟨e.2, (hloc e he).1, (hloc e he).2⟩))
        simp only [List.filterMap_cons, this, ih]
  rw [step1, eraseDups_filter _ _ _ (Nat.le_refl _), heq, List.filterMap_map]
  have key : ∀ l ∈ ls, List.lookup (localId H h l) locals = some l := by
    intro l hl
    have hk := hcov _ (hin _ (List.mem_map.2 ⟨l, hl, rfl⟩)) (List.mem_map.2 ⟨l, hl, rfl⟩)
    obtain ⟨e, he, he1⟩ := List.mem_map.1 hk
    cases e2 : List.lookup (localId H h l) locals with
    | none =>
      have := lookup_isSome_of_key hk
      rw [e2] at this; cases this
    | some l' =>
      have hm := mem_of_lookup e2
      obtain ⟨hl', hid⟩ := hloc _ hm
      simp only at hl' hid
      rw [inj_of_nodup_map hnd hl' hl hid]
  exact filterMap_self _ ls (fun l hl => key l hl)

theorem finish_ok (H : Bytes → Bytes) (h : Id) (ls : List Local) (q : Program) (ps : List (Clause × String))
    (locals : List (Id × Local)) (hg : Good H h ls q) (hps : ps.map (·.1) = q.clauses)
    (hloc : ∀ e ∈ locals, e.2 ∈ ls ∧ localId H h e.2 = e.1)
    (hcov : ∀ x ∈ q.refs, x ∈ ls.map (localId H h) → x ∈ locals.map (·.1)) :
    finish H h locals ps = .ok (q, ls, ps.map (·.2)) := by
  have hq : (⟨ps.map (·.1)⟩ : Program) = q := by rw [hps]
  unfold finish
  simp only [hq]
  rw [locals_eq H h ls q locals hg.2.2 hloc hcov]
  obtain ⟨h1, h2, h3⟩ := hg
  rw [if_pos ⟨(isNormal_iff q).2 h1, h2, h3⟩]

def LocG (H : Bytes → Bytes) (h : Id) (ls : List Local) (s : NState) : Prop :=
  ∀ e ∈ s.locals, e.2 ∈ ls ∧ localId H h e.2 = e.1

theorem run_cons {α} (m : NM α) (k : NM (List α)) (s s1 s2 : NState) (a : α) (as : List α)
    (h1 : m.run s = .ok (a, s1)) (h2 : k.run s1 = .ok (as, s2)) :
    (do let x ← m; let xs ← k; pure (x :: xs)).run s = .ok (a :: as, s2) := by
  rw [StateT.run_bind, h1]
  show (StateT.run (k >>= fun xs => pure (a :: xs)) s1) = _
  rw [StateT.run_bind, h2]
  rfl

theorem mapM_norm (H : Bytes → Bytes) (N : NameTable) (h : Id) (adHocOk : Bool) (ls : List Local)
    (f : Clause × Nat → Elpi.Host.Ast.Clause) :
    ∀ (l : List (Clause × Nat)) (s : NState), LocG H h ls s →
    (∀ e ∈ l, ∀ s, LocG H h ls s → ∃ s' hint, (normClause H N h adHocOk (f e)).run s = .ok ((e.1, hint), s') ∧
      LocG H h ls s' ∧ (∀ y ∈ keys s, y ∈ keys s') ∧
      (∀ x ∈ Clause.refs e.1, x ∈ ls.map (localId H h) → x ∈ keys s')) →
    ∃ ps s', ((l.map f).mapM (normClause H N h adHocOk)).run s = .ok (ps, s') ∧ ps.map (·.1) = l.map (·.1) ∧
      LocG H h ls s' ∧ (∀ y ∈ keys s, y ∈ keys s') ∧
      (∀ x ∈ Clause.refsL (l.map (·.1)), x ∈ ls.map (localId H h) → x ∈ keys s')
  | [], s, hs, _ => ⟨[], s, rfl, rfl, hs, fun _ h => h, fun _ h => by simp [Clause.refsL] at h⟩
  | e :: l, s, hs, hc => by
    obtain ⟨s1, hint, e1, i1, k1, c1⟩ := hc e (by simp) s hs
    obtain ⟨ps, s2, e2, hp, i2, k2, c2⟩ := mapM_norm H N h adHocOk ls f l s1 i1 (fun e he => hc e (by simp [he]))
    refine ⟨(e.1, hint) :: ps, s2, ?_, by simp [hp], i2, fun y hy => k2 _ (k1 _ hy), ?_⟩
    · rw [List.map_cons, List.mapM_cons]
      exact run_cons _ _ _ _ _ _ _ e1 e2
    · intro x hx hl
      simp only [List.map_cons, Clause.refsL, List.mem_append] at hx
      rcases hx with hx | hx
      · exact k2 _ (c1 x hx hl)
      · exact c2 x hx hl

theorem hyp_noX : ∀ r ∈ hypSpecial, r.toList.head? ≠ some 'X' := by decide

theorem X_not_hypSpecial (i : Nat) : "X" ++ toString i ∉ hypSpecial := by
  intro hm
  apply hyp_noX _ hm
  simp

theorem not_hypSpecial (b : Bool) (s : String) (h1 : varNameOk b s = true) (h2 : s ∉ reservedGoal) :
    s ∉ hypSpecial := by
  intro hm
  simp only [hypSpecial, specialGoal, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
    first | (revert h1; cases b <;> decide) | (simp [reservedGoal] at h2)

theorem us_of_varNameOk (b : Bool) (s : String) (h1 : varNameOk b s = true) : s ≠ "_" := by
  rintro rfl; revert h1; cases b <;> decide

/-! ## Programs: the theorem -/

theorem foldl_orElse_none {α β} (f : α → Option β) : ∀ (l : List α) (acc : Option β),
    l.foldl (fun acc cl => acc <|> f cl) acc = none → acc = none ∧ ∀ cl ∈ l, f cl = none
  | [], acc, h => ⟨h, fun _ h => by simp at h⟩
  | x :: l, acc, h => by
    obtain ⟨h1, h2⟩ := foldl_orElse_none f l _ h
    rw [orElse_none] at h1
    refine ⟨h1.1, fun cl hcl => ?_⟩
    rcases List.mem_cons.1 hcl with rfl | hcl
    · exact h1.2
    · exact h2 cl hcl

def pc0 (H : Bytes → Bytes) (N : NameTable) (h : Id) (ls : List Local) (c : Clause) : PCheck :=
  { N := N
    lsIds := ls.map (localId H h)
    binders := clauseBinders c
    symIds := ls.filterMap fun l => match l with
      | .sym _ => some (localId H h l)
      | .pred _ _ => none }

theorem presentError_none (H : Bytes → Bytes) (N : NameTable) (h : Id) (ls : List Local) (q : Program)
    (hpe : presentError H N h ls q = none) :
    q.clauses ≠ [] ∧
    (∀ l ∈ ls, List.lookup l.name shippedNames = none ∧ N.any (·.1 == l.name) = false ∧
      isTagged l.name = false ∧ (∀ m k, l = .pred m k → m ≠ "," ∧ m ≠ ":-")) ∧
    ∀ c ∈ q.clauses, clausesError (pc0 H N h ls c) [c] = none := by
  unfold presentError at hpe
  split at hpe
  · cases hpe
  rename_i hne
  dsimp only at hpe
  split at hpe
  · cases hpe
  rename_i hf
  refine ⟨fun e => by simp [e] at hne, fun l hl => ?_, fun c hc => (foldl_orElse_none _ _ _ hpe).2 c hc⟩
  have := List.find?_eq_none.1 hf l hl
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨by simpa using h1, h2, h3, fun m k e => ?_⟩
  subst e
  simp only [Local.name, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h4 ⊢
  exact h4

theorem mem_refsL {c : Clause} {cs : List Clause} (hc : c ∈ cs) {x : Id} (hx : x ∈ c.refs) : x ∈ Clause.refsL cs := by
  induction cs with
  | nil => simp at hc
  | cons c' cs ih =>
    simp only [Clause.refsL, List.mem_append]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inl hx
    · exact Or.inr (ih hc)

theorem ok_of_okL {H : Bytes → Bytes} {h : Id} {ls : List Local} {d : Nat} {c : Clause} {cs : List Clause}
    (hc : c ∈ cs) (hok : Clause.okL H h ls d cs = true) : Clause.ok H h ls d c = true := by
  induction cs with
  | nil => simp at hc
  | cons c' cs ih =>
    simp only [Clause.okL, Bool.and_eq_true] at hok
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hok.1
    · exact ih hc hok.2

def baseEnv (H : Bytes → Bytes) (N : NameTable) (h : Id) (ls : List Local) (b : String → Bool) : PEnv :=
  { H, N, h, ls, vname := fun i => "X" ++ toString i, isBuiltin := b }


theorem adHoc_shape (q : Program) (hA : adHoc q = true) :
    ∃ p a b, q.clauses = [.mk p a b] ∧ p = answer := by
  rcases q with ⟨cs⟩
  match cs, hA with
  | [], hA => simp [adHoc] at hA
  | [.mk p a b], hA =>
    simp only [adHoc, Bool.and_eq_true, beq_iff_eq] at hA
    exact ⟨p, a, b, rfl, hA.1.1⟩
  | _ :: _ :: _, hA => simp [adHoc] at hA

theorem clause_step (H : Bytes → Bytes) (N : NameTable) (h : Id) (ls : List Local) (b : String → Bool)
    (q : Program) (hg : Good H h ls q) (hpe : presentError H N h ls q = none)
    (adHocOk : Bool) (hadh : adHoc q = true → adHocOk = true)
    (c : Clause) (hc : c ∈ q.clauses) (hint : Option String) (s : NState) (hs : LocG H h ls s) :
    ∃ s' hint', (normClause H N h adHocOk (clauseAst { baseEnv H N h ls b with
        vname := clauseNames (baseEnv H N h ls b) hint c } c)).run s = .ok ((c, hint'), s') ∧
      LocG H h ls s' ∧ (∀ y ∈ keys s, y ∈ keys s') ∧
      (∀ x ∈ Clause.refs c, x ∈ ls.map (localId H h) → x ∈ keys s') := by
  obtain ⟨L, hlen, hnok, hcn⟩ := clauseNames_spec (baseEnv H N h ls b) hint c
  obtain ⟨hnd, hL⟩ := (namingOk_iff _ _ _ _).1 hnok
  obtain ⟨-, hsh, hce⟩ := presentError_none H N h ls q hpe
  have hgL := hg.2.2
  simp only [LocalsOk, isLocalsOk, Bool.and_eq_true, decide_eq_true_eq] at hgL
  have hvn : ∀ i (hi : i < L.length), clauseNames (baseEnv H N h ls b) hint c i = L[i] := by
    intro i hi; rw [hcn]; exact (List.getElem_eq_getD _).symm
  let C : Ctx := {
    H := H
    N := N
    h := h
    ls := ls
    b := b
    vn := clauseNames (baseEnv H N h ls b) hint c
    n := L.length
    bs := clauseBinders c
    inj := fun i j hi hj e => by
      rw [hvn i hi, hvn j hj] at e
      exact (List.Nodup.getElem_inj hnd).mp e
    us := fun i hi => by rw [hvn i hi]; exact us_of_varNameOk _ _ (hL i hi).1
    vnok := fun i => by
      by_cases hi : i < L.length
      · rw [hvn i hi]; exact not_hypSpecial _ _ (hL i hi).1 (hL i hi).2.2.2.2
      · rw [hcn]; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]; exact X_not_hypSpecial i
    nodup := hgL.1.1.2
    shadow := hsh }
  have hnorm := hg.1 c hc
  have hx0 := hg.2.1
  simp only [Encodable, isEncodable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hx0
  obtain ⟨⟨-, hx128⟩, hx0⟩ := hx0
  have hfr0 : ∀ x ∈ probeAvoid (baseEnv H N h ls b) c, ∀ j, j < C.n → C.vn j ≠ x := by
    intro x hx j hj e
    have e' : clauseNames (baseEnv H N h ls b) hint c j = x := e
    exact (hL j hj).2.1 (by rw [← hvn j hj, e']; exact hx)
  have hce' := hce c hc
  have hcm : ∀ x ∈ c.refs, x ∈ q.refs := fun x hx => mem_refsL hc hx
  obtain ⟨p, args, body⟩ := c
  have hn : (Clause.mk p args body).evs.foldl sstep [] = List.range C.n := by
    rw [← sites_eq, hnorm.1]; show List.range (sites _).length = List.range L.length; rw [hlen]
  have hbind : ∀ bb, Ev.bind bb ∈ (Clause.mk p args body).evs → bb ∈ C.bs := by
    intro bb hb
    show bb ∈ clauseBinders _
    simp only [clauseBinders, List.mem_filterMap]
    exact ⟨_, hb, rfl⟩
  simp only [clausesError, orElse_none] at hce'
  have hE1 : termsError (C.pc []) args = none := hce'.1
  have hE2 : goalsError (C.pc []) body = none := hce'.2.1
  have hsub : Goal.subtypesOkL body = true := hnorm.2
  have hx : ∀ x ∈ Term.refsL args ++ Goal.refsL body, x.raw < 2 ^ 128 := by
    intro x hxm
    apply hx128
    apply hcm
    simp only [Clause.refs, List.mem_append, List.mem_cons] at hxm ⊢
    rcases hxm with h | h <;> simp [h]
  have hfr : Fresh C (termNames (headAst C.penv p (termsAst C.penv args)).2 ++ goalNames (goalsAst C.penv body)) := by
    intro x hx'
    apply hfr0
    have h1 := vn_head C.penv (fun _ => "_") p args
    have h2 := (vn_goals C.penv (fun _ => "_") body).1
    simp only [probeAvoid, clauseAst]
    show x ∈ termNames (headAst { C.penv with vname := fun _ => "_" } p (termsAst { C.penv with vname := fun _ => "_" } args)).2 ++ goalNames (goalsAst { C.penv with vname := fun _ => "_" } body)
    rw [h1, h2]; exact hx'
  have key : ∀ d, (args.all (Term.ok d) = true) → Goal.okL C.H C.h C.ls d body = true →
      ((∃ m, Local.pred m args.length ∈ C.ls ∧ localId C.H C.h (.pred m args.length) = p) ∨
        (p = answer ∧ adHocOk = true)) → _ := fun d ha hb hh =>
    sim_clause C p args body adHocOk d hn hbind hE1 hE2 hh ha hb hsub hx hfr s hs
  split at hx0
  · rename_i hA
    obtain ⟨p', a', b', hq, hp'⟩ := adHoc_shape q hA
    rw [hq] at hc hx0
    simp only [List.mem_singleton, Clause.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    have hb := hx0
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
    exact key maxDepth hb.2 hb.1 (Or.inr ⟨hp', hadh hA⟩)
  · have hok := ok_of_okL hc hx0
    simp only [Clause.ok, Bool.and_eq_true] at hok
    exact key maxDepth hok.1.2 hok.2 (Or.inl (head_of_headOk (C := C) hok.1.1.1.1))

theorem normalize_present_proof {H : Bytes → Bytes} {N : NameTable} {h : Id} {ls : List Local}
    {hs : List (Option String)} {q : Program} {b : String → Bool} :
    Good H h ls q → Presentable H N h ls q →
    ∃ hs', normalize H N h (present H N h ls hs q b) = .ok (q, ls, hs') := by
  intro hg hpe
  have hne := (presentError_none H N h ls q hpe).1
  let f : Clause × Nat → Elpi.Host.Ast.Clause := fun (c, i) =>
    clauseAst { baseEnv H N h ls b with vname := clauseNames (baseEnv H N h ls b) (hs.getD i none) c } c
  have hp : present H N h ls hs q b = { clauses := (q.clauses.zipIdx.map f).toArray } := rfl
  have hsz : (q.clauses.zipIdx.map f).toArray.size = q.clauses.length := by simp
  let adHocOk := (q.clauses.zipIdx.map f).toArray.size == 1
  have hadh : adHoc q = true → adHocOk = true := by
    intro hA
    obtain ⟨_, _, _, hq, _⟩ := adHoc_shape q hA
    show (_ == 1) = true
    rw [hsz, hq]; rfl
  obtain ⟨ps, s', hrun, hps, hloc, -, hcov⟩ :=
    mapM_norm H N h adHocOk ls f q.clauses.zipIdx {} (fun _ h => by simp at h) (by
      rintro ⟨c, i⟩ he s hs0
      exact clause_step H N h ls b q hg hpe adHocOk hadh c (List.fst_mem_of_mem_zipIdx he) _ s hs0)
  have hfst : q.clauses.zipIdx.map (·.1) = q.clauses := by simp
  rw [hfst] at hps hcov
  refine ⟨ps.map (·.2), ?_⟩
  rw [hp]
  unfold normalize
  have hcl : ¬ ((q.clauses.zipIdx.map f).toArray.isEmpty = true) := by
    intro e
    have : (q.clauses.zipIdx.map f).toArray.size = 0 := by simpa [Array.isEmpty] using e
    rw [hsz] at this
    exact hne (List.eq_nil_of_length_eq_zero this)
  rw [if_neg (by simp), if_neg hcl]
  simp only [List.toList_toArray]
  rw [hrun]
  exact finish_ok H h ls q ps s'.locals hg hps hloc hcov

end Metastrudel.Query.PresentProof

namespace Metastrudel.Query

-- @tg: verifies:: [[openspec:query-codec#Surface round trip]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Canonical printing]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Value syntax]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Match and typing sugar]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Goal sugar]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Name resolution]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Int and Bool payloads]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Dec payload]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Bytes and Iri payloads]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Time and Duration payloads]] {level: proof}
/-- Presenting a good, presentable program and normalising the AST gives the
program and its locals back, whatever the hints and the builtin classifier.
The proof is a simulation of `normalize` over the presented AST, with the
temporary variable of each printed name mapped back to its index by
`canonClause` (`PresentProof`). -/
theorem normalize_present {H : Bytes → Bytes} {N : NameTable} {h : Id} {ls : List Local}
    {hs : List (Option String)} {q : Program} {b : String → Bool} :
    Good H h ls q → Presentable H N h ls q →
    ∃ hs', normalize H N h (present H N h ls hs q b) = .ok (q, ls, hs') :=
  PresentProof.normalize_present_proof

end Metastrudel.Query
