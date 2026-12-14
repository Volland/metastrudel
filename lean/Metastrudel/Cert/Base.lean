import Metastrudel.Check.Frame
import Metastrudel.Eval

/-!
# Certificates: facts, content and canonical encoding

Design D8 of `add-certified-checking` (task 4.1, [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]]).
Total, no `IO`. A `Certificate` holds the obligation, the transaction time judged at, the frame
digest, the facts the proof uses, the exported declarations (independent of the facts) and the
exported proof term. `encodeCert` is a canonical byte encoding: every field has a fixed or
length-prefixed form, and `decodeCert` accepts exactly the encodings of in-bounds Certificates.

The codec is built from `Cd`, a parser with its round trip and canonicity proved once, and four
combinators (product, list, isomorphism, tagged choice by hand), so each Certificate field costs one line.
-/
namespace Metastrudel
namespace Cert

open Typing

/-! ## Codecs with their laws -/

/-- An encoder and parser with the laws `RoundTrip` and `Canon` for inputs satisfying `ok`. -/
structure Cd (α : Type) where
  enc : α → Bytes
  dec : Parser α
  ok : α → Prop
  rt : RoundTrip enc dec ok
  canon : Canon enc dec ok

namespace Cd

def idC : Cd Id := ⟨encId, decId, idOk, id_roundTrip, id_canon⟩

def termC : Cd Term := ⟨encTerm, decTerm, termOk, term_roundTrip, term_canon⟩

def int64 : Cd Int := ⟨encInt 64 , decInt 64, intOk 64, int_roundTrip 64 (.inl rfl), int_canon 64 (.inl rfl)⟩

def bytesC : Cd Bytes := ⟨encLen, decLen, fun b => b.length < 2 ^ 32, len_roundTrip, len_canon⟩

def prod {α β : Type} (a : Cd α) (b : Cd β) : Cd (α × β) where
  enc := fun p => a.enc p.1 ++ b.enc p.2
  dec := fun bs => match a.dec bs with
    | none => none
    | some (x, r) => match b.dec r with
      | none => none
      | some (y, r') => some ((x, y), r')
  ok := fun p => a.ok p.1 ∧ b.ok p.2
  rt := by
    intro ⟨x, y⟩ r ⟨hx, hy⟩
    simp only [List.append_assoc, a.rt x _ hx, b.rt y r hy]
  canon := by
    intro bs ⟨x, y⟩ r h
    simp only at h
    split at h
    · cases h
    · rename_i x' r1 h1
      split at h
      · cases h
      · rename_i y' r2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        obtain ⟨c1, o1⟩ := a.canon _ _ _ h1
        obtain ⟨c2, o2⟩ := b.canon _ _ _ h2
        exact ⟨by simp only [List.append_assoc, c2, c1], o1, o2⟩

/-- A codec for `β`, read as one for `α` through a bijection. -/
def iso {α β : Type} (c : Cd β) (to : α → β) (of : β → α) (ofTo : ∀ x, of (to x) = x)
    (toOf : ∀ y, to (of y) = y) : Cd α where
  enc := fun x => c.enc (to x)
  dec := fun bs => (c.dec bs).map fun (y, r) => (of y, r)
  ok := fun x => c.ok (to x)
  rt := by
    intro x r hx
    simp only [c.rt (to x) r hx, Option.map_some, ofTo]
  canon := by
    intro bs x r h
    cases hd : c.dec bs with
    | none => simp [hd] at h
    | some p =>
      obtain ⟨y, r'⟩ := p
      simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨c1, o1⟩ := c.canon _ _ _ hd
      show c.enc (to (of y)) ++ r' = bs ∧ c.ok (to (of y))
      rw [toOf]
      exact ⟨c1, o1⟩

/-- A natural number below `2^32`, four bytes big-endian. -/
def nat32 : Cd Nat where
  enc := natBE 4
  dec := readNat 4
  ok := fun n => n < 2 ^ 32
  rt := by
    intro n r h
    exact readNat_natBE 4 n r (by simpa using h)
  canon := by
    intro bs n r h
    obtain ⟨he, hlt⟩ := natBE_readNat 4 bs n r h
    exact ⟨he, by simpa using hlt⟩

/-- The elements parsed `n` times. -/
def decN {α : Type} (d : Parser α) : Nat → Parser (List α)
  | 0, bs => some ([], bs)
  | n + 1, bs => match d bs with
    | none => none
    | some (x, r) => match decN d n r with
      | none => none
      | some (xs, r') => some (x :: xs, r')

theorem decN_rt {α : Type} (a : Cd α) : ∀ (ys : List α), (∀ y ∈ ys, a.ok y) → ∀ r : Bytes,
    decN a.dec ys.length ((ys.map a.enc).flatten ++ r) = some (ys, r)
  | [], _, r => by simp [decN]
  | y :: ys, hy, r => by
    simp only [List.length_cons, decN, List.map_cons, List.flatten_cons, List.append_assoc,
      a.rt y _ (hy y (by simp)), decN_rt a ys (fun z hz => hy z (by simp [hz])) r]

theorem decN_canon {α : Type} (a : Cd α) : ∀ (n : Nat) (bs : Bytes) (xs : List α) (r : Bytes),
    decN a.dec n bs = some (xs, r) →
    xs.length = n ∧ (xs.map a.enc).flatten ++ r = bs ∧ ∀ x ∈ xs, a.ok x
  | 0, bs, xs, r, h => by
    simp only [decN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, bs, xs, r, h => by
    simp only [decN] at h
    split at h
    · cases h
    · rename_i x r1 h1
      split at h
      · cases h
      · rename_i ys r2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hx, hr⟩ := h
        subst hx; subst hr
        obtain ⟨c1, o1⟩ := a.canon _ _ _ h1
        obtain ⟨hn, hb, hok⟩ := decN_canon a n r1 ys _ h2
        refine ⟨by simp [hn], ?_, ?_⟩
        · simp only [List.map_cons, List.flatten_cons, List.append_assoc, hb, c1]
        · intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact o1
          · exact hok z hz

/-- A count (`u32`), then the elements. -/
def list {α : Type} (a : Cd α) : Cd (List α) where
  enc := fun xs => natBE 4 xs.length ++ (xs.map a.enc).flatten
  dec := fun bs => match readNat 4 bs with
    | none => none
    | some (n, r) => decN a.dec n r
  ok := fun xs => xs.length < 2 ^ 32 ∧ ∀ x ∈ xs, a.ok x
  rt := by
    intro xs r ⟨hl, hx⟩
    have h4 : readNat 4 (natBE 4 xs.length ++ ((xs.map a.enc).flatten ++ r)) =
        some (xs.length, (xs.map a.enc).flatten ++ r) := readNat_natBE 4 _ _ (by simpa using hl)
    show (match readNat 4 ((natBE 4 xs.length ++ (xs.map a.enc).flatten) ++ r) with
      | none => none
      | some (n, r) => decN a.dec n r) = some (xs, r)
    rw [List.append_assoc, h4]
    exact decN_rt a xs hx r
  canon := by
    intro bs xs r h
    change (match readNat 4 bs with
      | none => none
      | some (n, r) => decN a.dec n r) = some (xs, r) at h
    split at h
    · cases h
    · rename_i n r0 h0
      obtain ⟨he, hlt⟩ := natBE_readNat 4 bs n r0 h0
      obtain ⟨hn, hb, hok⟩ := decN_canon a n r0 xs r h
      subst hn
      refine ⟨?_, ?_, hok⟩
      · show natBE 4 xs.length ++ (xs.map a.enc).flatten ++ r = bs
        rw [List.append_assoc, hb]; exact he
      · simpa using hlt

end Cd

/-! ## Facts -/

/-- A fact about the judging view. `cmp` compares two Values with one of the host comparisons. -/
inductive Fact
  | el (id home ty : Id)
  | link (id home ty subj : Id) (obj : Term)
  | member (ctx el : Id)
  | cmp (op : Eval.CmpOp) (a b : Value)
  deriving DecidableEq, Repr

def cmpTag : Eval.CmpOp → UInt8
  | .eq => 0 | .ne => 1 | .lt => 2 | .le => 3

def cmpOfTag? : UInt8 → Option Eval.CmpOp
  | 0 => some .eq | 1 => some .ne | 2 => some .lt | 3 => some .le | _ => none

/-- A value is a codec for `Value` from M0's encoding. -/
def valueC : Cd Value := ⟨encValue, decValue, valueOk, value_roundTrip, value_canon⟩

/-- The comparison operator, one byte. -/
def cmpC : Cd Eval.CmpOp where
  enc := fun o => [cmpTag o]
  dec := fun
    | [] => none
    | b :: r => (cmpOfTag? b).map fun o => (o, r)
  ok := fun _ => True
  rt := by intro o r _; cases o <;> rfl
  canon := by
    intro bs o r h
    cases bs with
    | nil => simp at h
    | cons b r0 =>
      change ((cmpOfTag? b).map fun o => (o, r0)) = some (o, r) at h
      unfold cmpOfTag? at h
      split at h <;> simp at h <;> (obtain ⟨rfl, rfl⟩ := h; refine ⟨?_, trivial⟩; rfl)

/-- The fields of each case of a Fact. -/
abbrev elC : Cd (Id × Id × Id) := Cd.idC.prod (Cd.idC.prod Cd.idC)
abbrev linkC : Cd (Id × Id × Id × Id × Term) :=
  Cd.idC.prod (Cd.idC.prod (Cd.idC.prod (Cd.idC.prod Cd.termC)))
abbrev memberC : Cd (Id × Id) := Cd.idC.prod Cd.idC
abbrev cmpFC : Cd (Eval.CmpOp × Value × Value) := cmpC.prod (valueC.prod valueC)

/-- A tagged choice: tag, then the fields of that case. -/
def factC : Cd Fact where
  enc := fun
    | .el a b c => 0 :: elC.enc (a, b, c)
    | .link a b c d o => 1 :: linkC.enc (a, b, c, d, o)
    | .member a b => 2 :: memberC.enc (a, b)
    | .cmp op x y => 3 :: cmpFC.enc (op, x, y)
  dec := fun
    | [] => none
    | 0 :: r => (elC.dec r).map fun (p, r') => (Fact.el p.1 p.2.1 p.2.2, r')
    | 1 :: r => (linkC.dec r).map fun (p, r') =>
        (Fact.link p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2, r')
    | 2 :: r => (memberC.dec r).map fun (p, r') => (Fact.member p.1 p.2, r')
    | 3 :: r => (cmpFC.dec r).map fun (p, r') => (Fact.cmp p.1 p.2.1 p.2.2, r')
    | _ => none
  ok := fun
    | .el a b c => idOk a ∧ idOk b ∧ idOk c
    | .link a b c d o => idOk a ∧ idOk b ∧ idOk c ∧ idOk d ∧ termOk o
    | .member a b => idOk a ∧ idOk b
    | .cmp _ x y => valueOk x ∧ valueOk y
  rt := by
    intro f r h
    cases f with
    | el a b c => simp [elC.rt (a, b, c) r h]
    | link a b c d o => simp [linkC.rt (a, b, c, d, o) r h]
    | member a b => simp [memberC.rt (a, b) r h]
    | cmp op x y => simp [cmpFC.rt (op, x, y) r ⟨trivial, h⟩]
  canon := by
    intro bs f r h
    simp only at h
    split at h
    · cases h
    · rename_i r1
      rcases hd : elC.dec r1 with _ | ⟨p, r'⟩
      · simp [hd] at h
      · simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, o⟩ := elC.canon _ _ _ hd
        exact ⟨by simp [c], o⟩
    · rename_i r1
      rcases hd : linkC.dec r1 with _ | ⟨p, r'⟩
      · simp [hd] at h
      · simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, o⟩ := linkC.canon _ _ _ hd
        exact ⟨by simp [c], o⟩
    · rename_i r1
      rcases hd : memberC.dec r1 with _ | ⟨p, r'⟩
      · simp [hd] at h
      · simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, o⟩ := memberC.canon _ _ _ hd
        exact ⟨by simp [c], o⟩
    · rename_i r1
      rcases hd : cmpFC.dec r1 with _ | ⟨p, r'⟩
      · simp [hd] at h
      · simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, ⟨_, o⟩⟩ := cmpFC.canon _ _ _ hd
        exact ⟨by simp [c], o⟩
    · cases h

/-! ## The Certificate -/

/-- One byte, 0 or 1. -/
def boolC : Cd Bool where
  enc := fun b => [if b then 1 else 0]
  dec := fun
    | 0 :: r => some (false, r)
    | 1 :: r => some (true, r)
    | _ => none
  ok := fun _ => True
  rt := by intro b r _; cases b <;> rfl
  canon := by
    intro bs b r h
    simp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, trivial⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, trivial⟩
    · cases h

/-- `commit N` or `offline N`: a flag byte and the budget. -/
def modeC : Cd ExtMode :=
  (boolC.prod Cd.nat32).iso
    (fun m => match m with | .commit n => (false, n) | .offline n => (true, n))
    (fun p => if p.1 then .offline p.2 else .commit p.2)
    (by intro m; cases m <;> rfl)
    (by intro p; obtain ⟨b, n⟩ := p; cases b <;> rfl)

/-- The Obligation as the tuple (predicate, mode, Context, carrier, subject, refined type). -/
def obC : Cd Obligation :=
  (Cd.idC.prod (modeC.prod (Cd.idC.prod (Cd.idC.prod (Cd.termC.prod Cd.idC))))).iso
    (fun o => (o.pred, o.mode, o.ctx, o.carrier, o.subject, o.refined))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩)
    (by intro o; rfl) (by intro p; rfl)

/-- A Certificate (design D8): `decls` do not depend on the facts. -/
structure Certificate where
  ob : Obligation
  judgedAt : Timestamp
  frameDigest : Bytes
  facts : List Fact
  decls : Bytes
  proof : Bytes
  deriving DecidableEq, Repr

def certC : Cd Certificate :=
  (obC.prod (Cd.int64.prod (Cd.bytesC.prod ((Cd.list factC).prod (Cd.bytesC.prod Cd.bytesC))))).iso
    (fun c => (c.ob, c.judgedAt, c.frameDigest, c.facts, c.decls, c.proof))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩)
    (by intro c; rfl) (by intro p; rfl)

/-- The Certificate is within the bounds of the encodings. -/
def CertOk (c : Certificate) : Prop := certC.ok c

def encodeCert (c : Certificate) : Bytes := certC.enc c

def decodeCert (b : Bytes) : Option Certificate :=
  match certC.dec b with
  | some (c, []) => some c
  | _ => none

-- @tg: verifies:: [[openspec:certified-checking#Certificate content]] {level: proof}
theorem decode_encode_cert {c : Certificate} (h : CertOk c) : decodeCert (encodeCert c) = some c := by
  have := certC.rt c [] h
  simp only [List.append_nil] at this
  simp [decodeCert, encodeCert, this]

-- @tg: verifies:: [[openspec:certified-checking#Certificate content]] {level: proof}
theorem encode_decode_cert {b : Bytes} {c : Certificate} (h : decodeCert b = some c) :
    encodeCert c = b ∧ CertOk c := by
  unfold decodeCert at h
  split at h
  · rename_i c' hd
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hc, ho⟩ := certC.canon _ _ _ hd
    exact ⟨by simpa [encodeCert] using hc, ho⟩
  · cases h

/-! ## Scenarios -/

namespace CertTests

def ob0 : Obligation := ⟨⟨70001⟩, .offline 1000, ⟨70002⟩, ⟨70003⟩, .val (.str "x".toUTF8.toList), ⟨70004⟩⟩

def cert (fs : List Fact) : Certificate :=
  { ob := ob0, judgedAt := 10, frameDigest := List.replicate 32 7, facts := fs,
    decls := [1, 2, 3], proof := [4, 5] }

def allFacts : List Fact :=
  [.el ⟨1⟩ ⟨2⟩ ⟨3⟩, .link ⟨4⟩ ⟨5⟩ ⟨6⟩ ⟨7⟩ (.ref ⟨8⟩), .link ⟨4⟩ ⟨5⟩ ⟨6⟩ ⟨7⟩ (.val (.int (-3))),
   .member ⟨9⟩ ⟨10⟩, .cmp .lt (.int 1) (.int 2), .cmp .eq (.str [97]) (.str [97])]

-- the round trip on no facts and on facts of every kind (and on the commit mode)
#guard decodeCert (encodeCert (cert [])) == some (cert [])
#guard decodeCert (encodeCert (cert allFacts)) == some (cert allFacts)
#guard decodeCert (encodeCert { cert allFacts with ob := { ob0 with mode := .commit 5 } }) ==
  some { cert allFacts with ob := { ob0 with mode := .commit 5 } }
-- trailing bytes, a truncation and an unknown fact tag are refused
#guard decodeCert (encodeCert (cert allFacts) ++ [0]) == none
#guard decodeCert ((encodeCert (cert allFacts)).dropLast) == none
#guard (factC.dec [9]).isNone
-- the encoding is deterministic
#guard encodeCert (cert allFacts) == encodeCert (cert allFacts)

end CertTests

end Cert
end Metastrudel
