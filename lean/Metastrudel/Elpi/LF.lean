import Elpi.Host.LF
import Metastrudel.Cert.Edb

/-!
# LF checking predicates and Certificates

Design D8 of `add-certified-checking` (task 4.3, [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]]).
An LF checking predicate is a signature that starts with the shipped LF prelude (`lfPrelude`):
the fact judgment `edb : fact -> type`, which the caller defines (`#given edb = ...Cert.Edb`), and
the constructors of facts over the bridged Metastrudel types. During a solve the facts are answered
from a Frame (`frameHostFn`); the proof's leaves are exactly the facts it relied on, which become a
Certificate's fact list. Only `Elpi.Host` is used.
-/
namespace Metastrudel
namespace Cert

open Typing Check

/-- The name the exported signature gets: its namespace is `Mscert`. -/
def sigName : String := "mscert"

/-- The shipped LF prelude: bridged types and constructors for the facts of `Cert.Base`, and the
fact judgment `edb`, which the Certificate environment defines as `Metastrudel.Cert.Edb`. A checking
predicate's rules follow it, and may premise `edb (f_el ...)`, `edb (f_link ...)`, `edb (f_member ...)`
and `edb (f_cmp ...)` (the comparisons `<` and `=<` between Values, as M4's host predicates). -/
def lfPrelude : String :=
  "#lf\n" ++
  "#bridge nat = Nat.\n" ++
  "#bridge int = Int.\n" ++
  "#bridge ofnat : nat -> int = Int.ofNat.\n" ++
  "#bridge id = Metastrudel.Id.\n" ++
  "#bridge mkid : nat -> id = Metastrudel.Id.mk.\n" ++
  "#bridge value = Metastrudel.Value.\n" ++
  "#bridge vint : int -> value = Metastrudel.Value.int.\n" ++
  "#bridge term = Metastrudel.Term.\n" ++
  "#bridge tref : id -> term = Metastrudel.Term.ref.\n" ++
  "#bridge tval : value -> term = Metastrudel.Term.val.\n" ++
  "#bridge cmpop = Metastrudel.Eval.CmpOp.\n" ++
  "#bridge op_eq : cmpop = Metastrudel.Eval.CmpOp.eq.\n" ++
  "#bridge op_ne : cmpop = Metastrudel.Eval.CmpOp.ne.\n" ++
  "#bridge op_lt : cmpop = Metastrudel.Eval.CmpOp.lt.\n" ++
  "#bridge op_le : cmpop = Metastrudel.Eval.CmpOp.le.\n" ++
  "#bridge fact = Metastrudel.Cert.Fact.\n" ++
  "#bridge f_el : id -> id -> id -> fact = Metastrudel.Cert.Fact.el.\n" ++
  "#bridge f_link : id -> id -> id -> id -> term -> fact = Metastrudel.Cert.Fact.link.\n" ++
  "#bridge f_member : id -> id -> fact = Metastrudel.Cert.Fact.member.\n" ++
  "#bridge f_cmp : cmpop -> value -> value -> fact = Metastrudel.Cert.Fact.cmp.\n" ++
  "edb : fact -> type.\n" ++
  "#given edb = Metastrudel.Cert.Edb.\n"

/-- The judgment family of the checking predicate `p`, as the LF source of its rules names it. -/
def holdsFam (p : Id) : String := s!"holds_{p.raw}"

/-! ## Facts as host values -/

open Elpi.Host in
def idR (i : Id) : ResultTerm := .app "mkid" #[.int i.raw]

open Elpi.Host in
def valueR : Value → Option ResultTerm
  | .int i => some (.app "vint" #[.app "ofnat" #[.int i.toNat]])
  | _ => none

open Elpi.Host in
def termR : Term → Option ResultTerm
  | .ref i => some (.app "tref" #[idR i])
  | .val v => (valueR v).map fun r => .app "tval" #[r]

open Elpi.Host in
def opR : Eval.CmpOp → ResultTerm
  | .eq => .const "op_eq" | .ne => .const "op_ne" | .lt => .const "op_lt" | .le => .const "op_le"

open Elpi.Host in
/-- The host value of a fact over the types of the prelude; `none` for a Value of another kind. -/
def factR : Fact → Option ResultTerm
  | .el a b c => some (.app "f_el" #[idR a, idR b, idR c])
  | .link a b c d o => (termR o).map fun r => .app "f_link" #[idR a, idR b, idR c, idR d, r]
  | .member a b => some (.app "f_member" #[idR a, idR b])
  | .cmp op x y => do
    let rx ← valueR x
    let ry ← valueR y
    return .app "f_cmp" #[opR op, rx, ry]

open Elpi.Host in
def idOfR : ResultTerm → Option Id
  | .app "mkid" #[.int n] => if 0 ≤ n then some ⟨n.toNat⟩ else none
  | _ => none

open Elpi.Host in
def valueOfR : ResultTerm → Option Value
  | .app "vint" #[.app "ofnat" #[.int n]] => some (.int n)
  | _ => none

open Elpi.Host in
def termOfR : ResultTerm → Option Term
  | .app "tref" #[i] => (idOfR i).map .ref
  | .app "tval" #[v] => (valueOfR v).map .val
  | _ => none

open Elpi.Host in
def opOfR : ResultTerm → Option Eval.CmpOp
  | .const "op_eq" => some .eq | .const "op_ne" => some .ne
  | .const "op_lt" => some .lt | .const "op_le" => some .le
  | _ => none

open Elpi.Host in
/-- The fact a fully bound host value stands for. -/
def factOfR : ResultTerm → Option Fact
  | .app "f_el" #[a, b, c] => do return .el (← idOfR a) (← idOfR b) (← idOfR c)
  | .app "f_link" #[a, b, c, d, o] => do return .link (← idOfR a) (← idOfR b) (← idOfR c) (← idOfR d) (← termOfR o)
  | .app "f_member" #[a, b] => do return .member (← idOfR a) (← idOfR b)
  | .app "f_cmp" #[op, x, y] => do return .cmp (← opOfR op) (← valueOfR x) (← valueOfR y)
  | _ => none

/-! ## Answering `edb` from a Frame -/

/-- The facts of a Frame that can be enumerated: its Elements and the Memberships among them. -/
def frameFacts (f : Frame) : List Fact :=
  let els := f.map FrameEl.toElement
  f.flatMap (fun x =>
    (match x.link with
      | none => Fact.el x.id x.home x.type
      | some (s, o) => Fact.link x.id x.home x.type s o) ::
    [Fact.member x.home x.id]) ++
  (f.filterMap fun x => match x.link with
    | some (s, .ref o) => if memberB els s o then some (Fact.member s o) else none
    | _ => none)

open Elpi.Host in
/-- `pat` (which may hold unbound parts) agrees with the fully bound `row`. -/
partial def agreesR : ResultTerm → ResultTerm → Bool
  | .unbound, _ => true
  | .app h as, .app h' bs => h == h' && as.size == bs.size && (as.zip bs).all fun (a, b) => agreesR a b
  | a, b => a == b

open Elpi.Host in
/-- The host function of the `edb` family over a Frame. A fully bound fact is decided by `holdsB`
(a comparison needs no enumeration); a partly bound one is matched against the facts of the Frame. -/
def frameHostFn (f : Frame) : LFHostFn := fun fam args => do
  if fam != "edb" || args.size != 1 then return .error s!"unknown host judgment {fam}"
  let some pat := args[0]? | return .error s!"unknown host judgment {fam}"
  match factOfR pat with
  | some x => return .ok (if holdsB f x then #[#[pat]] else #[])
  | none =>
    let rows := (frameFacts f).filterMap fun x => (factR x).bind fun r => if agreesR pat r then some #[r] else none
    return .ok rows.toArray

/-! ## The text of a proof term

`LExp.src` prints a proof as `(@Const args…)`, a numeral, or `(leaf atom)`. `parseLExp` reads that
text back, so a Certificate stores the printed proof and the checker rebuilds the term. -/

open Elpi.LF in
/-- Read one expression from the characters `cs`, returning it and the rest. -/
partial def parseLExpAux : List Char → Option (LExp × List Char)
  | ' ' :: r => parseLExpAux r
  | '(' :: '@' :: r =>
    let name := r.takeWhile fun c => c != ' ' && c != ')'
    let r := r.dropWhile fun c => c != ' ' && c != ')'
    argsAux name.asString r #[]
  | '(' :: 'l' :: 'e' :: 'a' :: 'f' :: ' ' :: r => do
    let (a, r) ← parseLExpAux r
    match r with
    | ')' :: r => some (.leaf a, r)
    | _ => none
  | c :: r =>
    if c.isDigit then
      let ds := (c :: r).takeWhile Char.isDigit
      some (.nat (ds.foldl (fun n d => n * 10 + (d.toNat - 48)) 0), (c :: r).drop ds.length)
    else none
  | [] => none
where
  argsAux (name : String) : List Char → Array LExp → Option (LExp × List Char)
    | ')' :: r, acc => some (.app name acc, r)
    | ' ' :: r, acc => argsAux name r acc
    | cs, acc => do
      let (a, r) ← parseLExpAux cs
      argsAux name r (acc.push a)

open Elpi.LF in
def parseLExp (s : String) : Option LExp :=
  match parseLExpAux s.toList with
  | some (e, r) => if r.all (· == ' ') then some e else none
  | none => none

open Lean Elpi.LF in
/-- The Lean expression of a proof term. `leaf` proves the atoms of the given family; `lvls` gives
the universe levels of a constant that has universe parameters (the export's own constants have none). -/
partial def lexpToExpr (leaf : Expr → Option Expr) (lvls : Name → List Level := fun _ => []) : LExp → Option Expr
  | .app c as => do
    let args ← as.mapM (lexpToExpr leaf lvls)
    return mkAppN (mkConst c.toName (lvls c.toName)) args
  | .nat n => some (mkRawNatLit n)
  | .loc _ => none
  | .leaf a => do leaf (← lexpToExpr leaf lvls a)

/-! ## Certificates -/

open Elpi.Host Elpi.LF in
/-- The fact an atom `Metastrudel.Cert.Edb (Fact…)` of a proof's leaves stands for. -/
def factOfLExp : LExp → Option Fact
  | .app "Metastrudel.Cert.Edb" #[a] => factOf a
  | _ => none
where
  idOf : LExp → Option Id
    | .app "Metastrudel.Id.mk" #[.nat n] => some ⟨n⟩
    | _ => none
  valueOf : LExp → Option Value
    | .app "Metastrudel.Value.int" #[.app "Int.ofNat" #[.nat n]] => some (.int n)
    | _ => none
  termOf : LExp → Option Term
    | .app "Metastrudel.Term.ref" #[i] => (idOf i).map .ref
    | .app "Metastrudel.Term.val" #[v] => (valueOf v).map .val
    | _ => none
  opOf : LExp → Option Eval.CmpOp
    | .app "Metastrudel.Eval.CmpOp.eq" #[] => some .eq
    | .app "Metastrudel.Eval.CmpOp.ne" #[] => some .ne
    | .app "Metastrudel.Eval.CmpOp.lt" #[] => some .lt
    | .app "Metastrudel.Eval.CmpOp.le" #[] => some .le
    | _ => none
  factOf : LExp → Option Fact
    | .app "Metastrudel.Cert.Fact.el" #[a, b, c] => do return .el (← idOf a) (← idOf b) (← idOf c)
    | .app "Metastrudel.Cert.Fact.link" #[a, b, c, d, o] =>
      do return .link (← idOf a) (← idOf b) (← idOf c) (← idOf d) (← termOf o)
    | .app "Metastrudel.Cert.Fact.member" #[a, b] => do return .member (← idOf a) (← idOf b)
    | .app "Metastrudel.Cert.Fact.cmp" #[op, x, y] => do return .cmp (← opOf op) (← valueOf x) (← valueOf y)
    | _ => none

/-- Facts sorted by their encoding, without duplicates: the canonical fact list. -/
def canonFacts (fs : List Fact) : List Fact :=
  let key (x : Fact) : Bytes := factC.enc x
  let le (a b : Fact) : Bool := (key a).toArray.toList.map (·.toNat) ≤ (key b).toArray.toList.map (·.toNat)
  (fs.eraseDups).mergeSort le

/-- The result of building a Certificate. -/
inductive Built
  /-- The Certificate and the statement the export gives (`mkStatement c` must be it). -/
  | certificate (c : Certificate) (statement : Elpi.LF.LExp)
  | noAnswer
  | failed (msg : String)

/-- Solve `goal` for the checking predicate whose LF source (prelude included) is `src`, over the
Frame `f`, within `budget` steps, and build the Certificate of the answer: the facts the proof used
(its leaves), the exported declarations and the proof term. -/
def buildCertificate (src : String) (ob : Obligation) (judgedAt : Timestamp) (digest : Bytes)
    (f : Frame) (goal : String) (budget : Nat) : IO Built := do
  match Elpi.Host.lfLoad sigName src ["edb"] with
  | .error e => return .failed s!"the signature does not load: {e}"
  | .ok lp =>
    match ← Elpi.Host.lfSolveIO (frameHostFn f) lp goal budget with
    | .error e => return .failed (toString e)
    | .ok none => return .noAnswer
    | .ok (some r) =>
      match Elpi.Host.lfCertify lp r, Elpi.Host.lfExportSource lp with
      | .error e, _ | _, .error e => return .failed (toString e)
      | .ok cert, .ok decls =>
        let facts := cert.leaves.toList.filterMap factOfLExp
        if facts.length != cert.leaves.size then return .failed "a leaf is not a fact of the prelude"
        return .certificate
          (statement := cert.statement)
          { ob, judgedAt, frameDigest := digest, facts := canonFacts facts,
            decls := decls.toUTF8.toList, proof := cert.proof.src.toUTF8.toList }

/-! ## Scenario: an LF predicate proves a judgment -/

namespace LFTests

open Elpi.LF

/-- The checking predicate 70001: `S` is an Element of type 2 homed in 1. -/
def src : String := lfPrelude ++
  "holds_70001 : id -> term -> type.\n" ++
  "holds_ok : holds_70001 M (tref S) <- edb (f_el S (mkid 1) (mkid 2)).\n"

def frame1 : Frame :=
  [⟨⟨70010⟩, ⟨1⟩, ⟨2⟩, none, ⟨0, none⟩⟩, ⟨⟨70011⟩, ⟨1⟩, ⟨3⟩, none, ⟨0, none⟩⟩]

def ob (s : Nat) : Obligation :=
  ⟨⟨70001⟩, .offline 1000, ⟨70002⟩, ⟨s⟩, .ref ⟨s⟩, ⟨2⟩⟩

def goal (s : Nat) : String := s!"holds_70001 (mkid 70002) (tref (mkid {s}))"

#eval show IO Unit from do
  match ← buildCertificate src (ob 70010) 5 [9] frame1 (goal 70010) 10000 with
  | .certificate c st =>
    -- the fact the proof relied on, the declarations (no inductive for `edb`) and the statement
    unless c.facts == [.el ⟨70010⟩ ⟨1⟩ ⟨2⟩] do throw (.userError s!"facts: {repr c.facts}")
    let decls := (String.fromUTF8? ⟨c.decls.toArray⟩).getD ""
    if (decls.splitOn "inductive Edb").length != 1 then throw (.userError s!"decls define Edb: {decls}")
    if (decls.splitOn "inductive Holds_70001").length != 2 then throw (.userError s!"decls: {decls}")
    -- the stored proof reads back, and its statement is `mkStatement`
    let some pr := parseLExp ((String.fromUTF8? ⟨c.proof.toArray⟩).getD "") | throw (.userError "the proof does not parse")
    unless (pr.leaves #[]).size == 1 do throw (.userError "one leaf")
    -- the statement the export gives is `mkStatement`
    unless lexpToExpr (fun _ => none) (fun _ => []) st == some (mkStatement c) do throw (.userError s!"statement {st.src}")
    -- a fact outside the Frame has no proof
  | .noAnswer => throw (.userError "no answer")
  | .failed m => throw (.userError m)
  match ← buildCertificate src (ob 70099) 5 [9] frame1 (goal 70099) 10000 with
  | .noAnswer => pure ()
  | _ => throw (.userError "an Element outside the Frame must have no proof")
  match ← buildCertificate src (ob 70011) 5 [9] frame1 (goal 70011) 10000 with
  | .noAnswer => pure ()
  | _ => throw (.userError "an Element of another type must have no proof")

-- the printed proof of a term round-trips through `parseLExp`
#eval show IO Unit from do
  let e : LExp := .app "A.b" #[.nat 3, .leaf (.app "Metastrudel.Cert.Edb" #[.app "X" #[]])]
  unless parseLExp e.src == some e do throw (.userError s!"{e.src}")

end LFTests

end Cert
end Metastrudel
