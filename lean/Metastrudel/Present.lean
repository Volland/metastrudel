import Metastrudel.Normalize

/-!
# Presenting a canonical program as a surface AST

Design D4 of the query codec: `present H N h ls hints q` writes a canonical
program back as lean-elpi's clause AST, so that `normalize` reads it back as
`q` with the same locals (`normalize_present`). Printing to text is
`Surface.print`; the laws stop at `Elpi.Host.Ast`.

* One spelling per canonical form ([[openspec:query-codec#Canonical printing]]):
  a Match as the link-type form, `el` or `q.atom` when it fits one, else
  `q.match`; a Call by name only when `normalize` reads that name back as the
  same Call, else `q.call`; never `\+`, `<=`, unary typing sugar or `true`
  conjuncts.
* A constant is written by name only when the name resolves back to it
  (shipped first, then the name table), else as `metastrudel.ref "<hex>"`.
* Values in their canonical forms ([[openspec:query-codec#Value syntax]]).
* Variables are named from the clause's hint when it is usable, else
  `X0`, `X1`, … in index order ([[openspec:query-codec#Variable name hints]]).

Some `Good` programs have no surface spelling: a library predicate whose name
a shipped name or the name table shadows, a function symbol nothing names, a
library node in a position where its name cannot be written, a binder index
used outside its binder. `presentError` reports the first of these, and
`normalize_present` holds for the programs it accepts (`Presentable`).
-/
namespace Metastrudel.Query

abbrev ATerm := Elpi.Host.Ast.Term
abbrev AGoal := Elpi.Host.Ast.Goal

/-! ## Spellings -/

def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- 32 lowercase hex digits (the 128 bits of an id). -/
def idHex (x : Id) : String :=
  String.ofList ((List.range 32).map fun k => hexChar (x.raw / 16 ^ (31 - k) % 16))

def bytesHex (b : List UInt8) : String :=
  String.ofList (b.flatMap fun x => [hexChar (x.toNat / 16), hexChar (x.toNat % 16)])

def refTerm (x : Id) : ATerm := .app (.const "metastrudel.ref") [.str (idHex x)]

/-- A name the parser reads as a constant: a lowercase letter, then letters,
digits, `_` and `.`; never a tagged `metastrudel.` name. -/
def constLike (n : String) : Bool :=
  match n.toList with
  | c :: cs => 'a' ≤ c && c ≤ 'z' && cs.all (fun d => d.isAlphanum || d == '_' || d == '.') && !isTagged n
  | [] => false

/-- Goal-position names that `normalize` (or the goal reading of a term)
treats specially: never the plain spelling of a Call. -/
def reservedGoal : List String :=
  ["el", "q.atom", "q.match", "q.call", "|-", "true", "fail", "!", ",", ";", "not", "\\+",
   "pi", "sigma", "=>", "<=", ":-"]

/-- The shipped spelling of `x`, if reading it back gives `x`. -/
def shippedNameOf (x : Id) : Option String :=
  match shippedNames.find? (·.2 == x) with
  | some (n, _) => if List.lookup n shippedNames == some x then some n else none
  | none => none

/-- A name-table spelling of `x` that resolves back to `x` (not shipped, one
target), with the declared type `resolveName` reports for it. -/
def tableNameOf (N : NameTable) (x : Id) : Option (String × Id) :=
  let ok (n : String) : Bool :=
    constLike n && (List.lookup n shippedNames).isNone && (N.filter (·.1 == n)).all (·.2.1 == x)
  match N.find? (fun e => e.2.1 == x && ok e.1) with
  | some (n, _, _) => (N.find? (·.1 == n)).map fun e => (n, e.2.2)
  | none => none

/-- How `x` is written by name, with the declared type its name resolves with. -/
def nameOf (N : NameTable) (x : Id) : Option (String × Id) :=
  match shippedNameOf x with
  | some n => some (n, shippedType x)
  | none => tableNameOf N x

def Local.name : Local → String
  | .pred n _ => n
  | .sym n => n

def decText (m : Int) (s : Nat) : String :=
  let ds := toString m.natAbs
  let ds := String.ofList (List.replicate (s + 1 - ds.length) '0') ++ ds
  let body := if s == 0 then ds else (ds.take (ds.length - s)).toString ++ "." ++ (ds.drop (ds.length - s)).toString
  (if m < 0 then "-" else "") ++ body

def utf8Text (b : List UInt8) : String := (String.fromUTF8? ⟨b.toArray⟩).getD ""

/-- The canonical printed form of a Value. -/
def valueTerm : Value → ATerm
  | .int i => if 0 ≤ i then .int i else .app (.const "metastrudel.int") [.str (toString i)]
  | .bool b => .app (.const "metastrudel.bool") [.str (if b then "true" else "false")]
  | .dec m s => .app (.const "metastrudel.dec") [.str (decText m s)]
  | .str b => .str (utf8Text b)
  | .bytes b => .app (.const "metastrudel.bytes") [.str (bytesHex b)]
  | .iri b => .app (.const "metastrudel.iri") [.str (utf8Text b)]
  | .time t => .app (.const "metastrudel.time") [if 0 ≤ t then .int t else .str (toString t)]
  | .duration d => .app (.const "metastrudel.duration") [if 0 ≤ d then .int d else .str (toString d)]

/-! ## The walk -/

/-- What the walk reads. `isBuiltin` names the predicates the text parser
classifies as builtins that `normalize` would reject (`Surface` supplies it);
a Call of one is written with `q.call`. -/
structure PEnv where
  H : Bytes → Bytes
  N : NameTable
  h : Id
  ls : List Local
  vname : Nat → String
  isBuiltin : String → Bool := fun _ => false

def PEnv.localOf (env : PEnv) (x : Id) : Option Local := env.ls.find? (localId env.H env.h · == x)

def PEnv.constTerm (env : PEnv) (x : Id) : ATerm :=
  match nameOf env.N x with
  | some (n, _) => .const n
  | none => refTerm x

def PEnv.plainOk (env : PEnv) (n : String) : Bool := !reservedGoal.contains n && !env.isBuiltin n

mutual
def termAst (env : PEnv) : Term → ATerm
  | .var i => .var (env.vname i)
  | .const x => env.constTerm x
  | .val v => valueTerm v
  | .app f args =>
    let hd : ATerm := match env.localOf f with
      | some (.sym n) => .const n
      | _ => match nameOf env.N f with
        | some (n, _) => .const n
        | none => refTerm f
    .app hd (termsAst env args)
  | .lam b t => .lam (env.vname b) (termAst env t)
def termsAst (env : PEnv) : List Term → List ATerm
  | [] => []
  | t :: ts => termAst env t :: termsAst env ts
end

def slotAst (env : PEnv) : Option Slot → ATerm
  | none => .var "_"
  | some (.var i) => .var (env.vname i)
  | some (.const x) => env.constTerm x
  | some (.val v) => valueTerm v

def matchAst (env : PEnv) (m : MatchPat) : AGoal :=
  let s := slotAst env
  let shape : ATerm := match m.shape with
    | none => .var "_"
    | some k => env.constTerm k.id
  let explicit : AGoal := .call "q.match"
    [s m.id, s m.home, (if m.withSubtypes then .var "_" else s m.ty),
     (if m.withSubtypes then s m.ty else .var "_"), s m.subject, s m.object, shape]
  match m with
  | ⟨none, none, some (.const x), sb, ob, true, none⟩ =>
    match nameOf env.N x with
    | some (n, d) => if NameKind.of d == .linkType && env.plainOk n then .call n [s sb, s ob] else explicit
    | none => explicit
  | ⟨a, b, c, d, f, false, some .link⟩ => .call "el" [s a, s b, s c, s d, s f]
  | ⟨a, b, c, none, none, false, none⟩ => .call "el" [s a, s b, s c]
  | ⟨a, b, c, none, none, false, some .atom⟩ => .call "q.atom" [s a, s b, s c]
  | _ => explicit

def callAst (env : PEnv) (p : Id) (args : List ATerm) : AGoal :=
  if p == 32896 && args.isEmpty then .fail
  else if p == 32897 && args.isEmpty then .cut
  else match env.localOf p with
    | some (.pred n _) => if env.plainOk n then .call n args else .call "q.call" (.const n :: args)
    | _ => match nameOf env.N p with
      | some (n, d) =>
        if env.plainOk n && (NameKind.of d == .builtin || NameKind.of d == .other) then .call n args
        else .call "q.call" (.const n :: args)
      | none => .call "q.call" (refTerm p :: args)

/-- The head of a clause: its predicate's name, applied to the arguments. -/
def headAst (env : PEnv) (p : Id) (args : List ATerm) : String × ATerm :=
  let n := if p == answer then "q.answer" else match env.localOf p with
    | some l => l.name
    | none => "metastrudel.ref"
  (n, if args.isEmpty then .const n else .app (.const n) args)

/-! The goal under `M |- G` reaches `normalize` as a term, read back by
`goalOfTerm`; `goalTerm` writes it the way `goalOfTerm` reads it. -/

mutual
def goalTerm : AGoal → ATerm
  | .true => .const "true"
  | .fail => .const "fail"
  | .cut => .const "!"
  | .conj gs => .app (.const ",") (goalTerms gs)
  | .disj a b => .app (.const ";") [goalTerm a, goalTerm b]
  | .not g => .app (.const "not") [goalTerm g]
  | .pi x b => .app (.const "pi") [.lam x (goalTerm b)]
  | .sigma x b => .app (.const "sigma") [.lam x (goalTerm b)]
  | .impl hs b => .app (.const "=>") [hypsTerm hs, goalTerm b]
  | .call p [] | .builtin p [] => .const p
  | .call p args | .builtin p args => .app (.const p) args
  | .other t => t
def goalTerms : List AGoal → List ATerm
  | [] => []
  | g :: gs => goalTerm g :: goalTerms gs
def hypTerm : Elpi.Host.Ast.Hyp → ATerm
  | .mk h .true => h
  | .mk h b => .app (.const ":-") [h, goalTerm b]
def hypTerms : List Elpi.Host.Ast.Hyp → List ATerm
  | [] => []
  | h :: hs => hypTerm h :: hypTerms hs
def hypsTerm : List Elpi.Host.Ast.Hyp → ATerm
  | [] => .const "[]"
  | [h] => hypTerm h
  | hs => .app (.const ",") (hypTerms hs)
end

mutual
def goalAst (env : PEnv) : Goal → AGoal
  | .match_ m => matchAst env m
  | .call p args => callAst env p (termsAst env args)
  | .or l r => .disj (goalsAst env l) (goalsAst env r)
  | .not b => .not (goalsAst env b)
  | .pi x b => .pi (env.vname x) (goalsAst env b)
  | .sigma x b => .sigma (env.vname x) (goalsAst env b)
  | .hyp a b => .impl (hypsAst env a) (goalsAst env b)
  | .within s b => .call "|-" [slotAst env (some s), goalTerm (goalsAst env b)]
def goalListAst (env : PEnv) : List Goal → List AGoal
  | [] => []
  | g :: gs => goalAst env g :: goalListAst env gs
/-- A goal list as one goal: `true`, the goal, or a conjunction. -/
def goalsAst (env : PEnv) : List Goal → AGoal
  | [] => .true
  | [g] => goalAst env g
  | gs => .conj (goalListAst env gs)
def hypsAst (env : PEnv) : List Clause → List Elpi.Host.Ast.Hyp
  | [] => []
  | .mk p args body :: cs => .mk (headAst env p (termsAst env args)).2 (goalsAst env body) :: hypsAst env cs
end

/-! ## Variable names -/

mutual
/-- The names an AST term writes as constants, function symbols or predicates. -/
def termNames : ATerm → List String
  | .const n => [n]
  | .app f args => termNames f ++ termNamesL args
  | .lam _ b => termNames b
  | _ => []
def termNamesL : List ATerm → List String
  | [] => []
  | t :: ts => termNames t ++ termNamesL ts
end

mutual
def goalNames : AGoal → List String
  | .conj gs => goalNamesL gs
  | .disj a b => goalNames a ++ goalNames b
  | .not g | .pi _ g | .sigma _ g => goalNames g
  | .impl hs b => hypNamesL hs ++ goalNames b
  | .call p args | .builtin p args => p :: termNamesL args
  | .other t => termNames t
  | _ => []
def goalNamesL : List AGoal → List String
  | [] => []
  | g :: gs => goalNames g ++ goalNamesL gs
def hypNamesL : List Elpi.Host.Ast.Hyp → List String
  | [] => []
  | .mk h b :: hs => termNames h ++ goalNames b ++ hypNamesL hs
end

/-- A variable name the parser reads back as one: an uppercase letter, then
letters, digits and `_`; a binder may also start lowercase. -/
def varNameOk (binder : Bool) (s : String) : Bool :=
  match s.toList with
  | c :: cs => (('A' ≤ c && c ≤ 'Z') || (binder && 'a' ≤ c && c ≤ 'z')) &&
      cs.all (fun d => d.isAlphanum || d == '_')
  | [] => false

/-- Names for indices `0 … n-1`: distinct, readable as variables, and none of
them a name written elsewhere in the clause or a name that resolves. -/
def namingOk (N : NameTable) (binders : List Nat) (avoid : List String) (names : List String) : Bool :=
  names.eraseDups.length == names.length &&
  (names.zipIdx.all fun (s, i) =>
    varNameOk (binders.contains i) s && !avoid.contains s &&
    (List.lookup s shippedNames).isNone && !N.any (·.1 == s) && !reservedGoal.contains s)

def clauseBinders (c : Clause) : List Nat := c.evs.filterMap fun | .bind i => some i | .use _ => none

def clauseAst (env : PEnv) : Clause → Elpi.Host.Ast.Clause
  | .mk p args body =>
    let (n, head) := headAst env p (termsAst env args)
    { pred := n, head, body := goalsAst env body, pos := {} }

/-- The variable names of a clause: its hint when usable, else `X0, X1, …`
(with `_`s after the `X` if a written name would clash). -/
def clauseNames (env : PEnv) (hint : Option String) (c : Clause) : Nat → String :=
  let n := (sites c.evs).length
  let probe := clauseAst { env with vname := fun _ => "_" } c
  let avoid := termNames probe.head ++ goalNames probe.body
  let bs := clauseBinders c
  let fallback (k : Nat) : List String :=
    (List.range n).map fun i => "X" ++ String.ofList (List.replicate k '_') ++ toString i
  let names : List String :=
    match hint.map (·.splitOn " ") with
    | some hs => if hs.length == n && namingOk env.N bs avoid hs then hs else
        let k := ((List.range (avoid.length + 1)).find? fun k => namingOk env.N bs avoid (fallback k)).getD 0
        fallback k
    | none =>
        let k := ((List.range (avoid.length + 1)).find? fun k => namingOk env.N bs avoid (fallback k)).getD 0
        fallback k
  fun i => names.getD i ("X" ++ toString i)

/-! ## Presenting a program -/

-- @tg: implements:: [[openspec:query-codec#Canonical printing]]
-- @tg: implements:: [[openspec:query-codec#Surface round trip]]
-- @tg: implements:: [[openspec:query-codec#Value syntax]]
-- @tg: implements:: [[decisions#Presenting a canonical program]]
/-- The surface AST of a canonical program in home `h` with name table `N`,
its locals and one optional hint per clause. -/
def present (H : Bytes → Bytes) (N : NameTable) (h : Id) (ls : List Local) (hints : List (Option String))
    (q : Program) (isBuiltin : String → Bool := fun _ => false) : Elpi.Host.Ast.Program :=
  let base : PEnv := { H, N, h, ls, vname := fun i => "X" ++ toString i, isBuiltin }
  { clauses := (q.clauses.zipIdx.map fun (c, i) =>
      clauseAst { base with vname := clauseNames base (hints.getD i none) c } c).toArray }

/-! ## Presentable programs -/

/-- What `presentError` reads: locals' ids, symbols' ids, the binder indices
of the clause and those in scope. -/
structure PCheck where
  N : NameTable
  lsIds : List Id
  symIds : List Id
  binders : List Nat
  bound : List Nat := []

def PCheck.var (c : PCheck) (i : Nat) : Option CodecError :=
  if c.binders.contains i && !c.bound.contains i then
    some ⟨.nonCanonical, .none, "a binder index used outside its binder"⟩
  else none

def PCheck.const (c : PCheck) (x : Id) : Option CodecError :=
  if c.lsIds.contains x then some ⟨.nonCanonical, .none, s!"library node {idHex x} used as a constant"⟩
  else none

def PCheck.slot (c : PCheck) : Option Slot → Option CodecError
  | some (.var i) => c.var i
  | some (.const x) => c.const x
  | _ => none

mutual
def termError (c : PCheck) : Term → Option CodecError
  | .var i => c.var i
  | .const x => c.const x
  | .val _ => none
  | .app f args =>
    (if c.lsIds.contains f then
      (if c.symIds.contains f then none
       else some ⟨.nonCanonical, .none, s!"library predicate {idHex f} as a function symbol"⟩)
     else if (nameOf c.N f).isSome then none
     else some ⟨.unknownName, .none, s!"no name for function symbol {idHex f}"⟩) <|> termsError c args
  | .lam b t => termError { c with bound := b :: c.bound } t
def termsError (c : PCheck) : List Term → Option CodecError
  | [] => none
  | t :: ts => termError c t <|> termsError c ts
end

mutual
def goalError (c : PCheck) : Goal → Option CodecError
  | .match_ m => c.slot m.id <|> c.slot m.home <|> c.slot m.ty <|> c.slot m.subject <|> c.slot m.object
  | .call p args =>
    (if c.symIds.contains p then some ⟨.nonCanonical, .none, s!"function symbol {idHex p} called"⟩ else none)
      <|> termsError c args
  | .or l r => goalsError c l <|> goalsError c r
  | .not b => goalsError c b
  | .pi x b | .sigma x b => goalsError { c with bound := x :: c.bound } b
  | .hyp a b => clausesError c a <|> goalsError c b
  | .within s b => c.slot (some s) <|> goalsError c b
def goalsError (c : PCheck) : List Goal → Option CodecError
  | [] => none
  | g :: gs => goalError c g <|> goalsError c gs
def clausesError (c : PCheck) : List Clause → Option CodecError
  | [] => none
  | .mk _ args body :: cs => termsError c args <|> goalsError c body <|> clausesError c cs
end

/-- The first reason `q` has no surface spelling, if any: a local's name that
a shipped name or `N` shadows (or that is tagged, or `,`/`:-` for a predicate),
then per clause a library node outside the positions its name is written in,
a function symbol nothing names, or a binder index used outside its binder. -/
def presentError (H : Bytes → Bytes) (N : NameTable) (h : Id) (ls : List Local) (q : Program) :
    Option CodecError :=
  let shadowed := ls.find? fun l =>
    let n := l.name
    (List.lookup n shippedNames).isSome || N.any (·.1 == n) || isTagged n ||
      (match l with | .pred _ _ => n == "," || n == ":-" | .sym _ => false)
  match shadowed with
  | some l => some ⟨.ambiguousName, .none, s!"library name {l.name} is shadowed"⟩
  | none =>
    let c0 : PCheck := { N, lsIds := ls.map (localId H h), binders := [],
                         symIds := ls.filterMap fun l => match l with
                           | .sym _ => some (localId H h l) | .pred _ _ => none }
    q.clauses.foldl (fun acc cl => acc <|> clausesError { c0 with binders := clauseBinders cl } [cl]) none

def Presentable (H : Bytes → Bytes) (N : NameTable) (h : Id) (ls : List Local) (q : Program) : Prop :=
  presentError H N h ls q = none

-- @tg: verifies:: [[openspec:query-codec#Surface round trip]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Canonical printing]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Value syntax]] {level: proof}
/-- Presenting a good, presentable program and normalising the AST gives the
program and its locals back, whatever the hints and the builtin classifier.
Left open and counted in the Lean baseline (task 3.5): the proof is a
simulation of `normalize` over the presented AST, with the temporary
variable of each printed name mapped back to its index by `canonClause`. -/
theorem normalize_present {H : Bytes → Bytes} {N : NameTable} {h : Id} {ls : List Local}
    {hs : List (Option String)} {q : Program} {b : String → Bool} :
    Good H h ls q → Presentable H N h ls q →
    ∃ hs', normalize H N h (present H N h ls hs q b) = .ok (q, ls, hs') := sorry

end Metastrudel.Query
