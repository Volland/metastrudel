import Metastrudel.Codec
import Elpi.Host.Ast

/-!
# Normalising the surface AST

Design D4–D7 of the query codec. `normalize H N h a` turns lean-elpi's public
clause AST (`Elpi.Host.Elpi.Host.Ast.Program`, the trust boundary) into the canonical
program of `Query.lean`, its locals and one variable-name hint per clause.

* Names resolve by the first rule that applies ([[openspec:query-codec#Name resolution]]):
  an enclosing binder; a shipped name (`meta.<snake_case>` for the prelude,
  `q.<Name>` for the `q:` vocabulary, the builtin spellings);
  `metastrudel.ref "<32 hex digits>"`; the name table `N`; in predicate
  position the library predicate of that name and arity (created on use); as
  the head of a compound term the library function symbol.
* The reserved goal forms `el`, `q.atom`, `q.match`, `q.call` and `M |- G` are
  recognised before name resolution; typing and link-type sugar applies in
  body positions only (design D5).
* Variables get a temporary id per name (per binder, per `_`) while the source
  is walked; each program clause is then renumbered by its canonical binding
  order (`sites`), so `Normal` holds whatever the order of the surface text.
* A final check (`finish`) returns the program only when it is `Normal`,
  `Encodable` and its locals `LocalsOk`, reporting the first failing
  `Encodable` condition otherwise; `normalize_good` follows from it.

Only `Elpi.Host.Ast` is imported from lean-elpi
([[openspec:query-codec#Parsing through Elpi.Host only]]).
-/
namespace Metastrudel.Query


/-! ## Shipped names -/

/-- `LinkType` → `link_type`. -/
def snakeCase (s : String) : String :=
  String.join <| (s.toList.zipIdx).map fun (c, i) =>
    if c.isUpper then (if i == 0 then "" else "_") ++ c.toLower.toString else c.toString

/-- The declared type of a shipped Element. -/
def shippedType (x : Id) : Id := ((base.find? (·.id == x)).map (·.type)).getD 0

/-- Every shipped spelling with its id: the prelude's named Elements as
`meta.<snake_case>`, the `q:` atom and link types as `q.<Name>`, and the
builtins by their Elpi spelling. -/
def shippedNames : List (String × Id) :=
  ((preludeNames.filter fun (_, n) => !n.contains ' ').map fun (x, n) => ("meta." ++ snakeCase n, x)) ++
  ((qVocabNames.filter fun (_, n) => !n.contains ' ' && n.startsWith "q:").map fun (x, n) =>
    ("q." ++ (n.drop 2).toString, x)) ++
  builtinSpellings.map fun (x, n) => (n, x)

/-- What a name stands for, by the declared type of its target (design D6). -/
inductive NameKind
  | atomType | linkType | builtin | other
  deriving DecidableEq, Repr

def NameKind.of (decl : Id) : NameKind :=
  if decl == P.Type_ then .atomType
  else if [P.LinkType, P.Role, P.Attribute, P.Parameter].contains decl then .linkType
  else if decl == Q.Builtin then .builtin
  else .other

/-! ## Value syntax ([[openspec:query-codec#Value syntax]]) -/

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def digitsNat (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- `0 | [1-9][0-9]*`. -/
def natDigitsOk (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all isDigit && (cs == ['0'] || cs.head? != some '0')

/-- `-? (0 | [1-9][0-9]*)`, as an Int. -/
def parseIntText (s : String) : Option Int :=
  let (neg, cs) := match s.toList with
    | '-' :: rest => (true, rest)
    | cs => (false, cs)
  if natDigitsOk cs then
    let n : Int := digitsNat cs
    some (if neg then -n else n)
  else none

/-- `-? (0 | [1-9][0-9]*) (. [0-9]+)?`, normalised (the kernel's `mkDec`). -/
def parseDecText (s : String) : Option Value :=
  let (neg, cs) := match s.toList with
    | '-' :: rest => (true, rest)
    | cs => (false, cs)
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

def hexVal (c : Char) : Option Nat :=
  if isDigit c then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Lowercase hex, two digits a byte. -/
def parseHexBytes : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest => do
    let x ← hexVal a
    let y ← hexVal b
    let r ← parseHexBytes rest
    pure ((16 * x + y).toUInt8 :: r)
  | [_] => none

/-- `metastrudel.ref "<32 lowercase hex digits>"`. -/
def parseRefText (s : String) : Option Id :=
  let cs := s.toList
  if cs.length == 32 then
    (cs.mapM hexVal).map fun ds => ⟨ds.foldl (fun n d => 16 * n + d) 0⟩
  else none

-- @tg: implements:: [[openspec:query-codec#Int and Bool payloads]]
-- @tg: implements:: [[openspec:query-codec#Dec payload]]
-- @tg: implements:: [[openspec:query-codec#Bytes and Iri payloads]]
-- @tg: implements:: [[openspec:query-codec#Time and Duration payloads]]
/-- The Value of `metastrudel.<tag> payload`, unchecked against the bounds. -/
def taggedValue : String → Elpi.Host.Ast.Term → Option Value
  | "int", .str s => (parseIntText s).map .int
  | "bool", .str "true" => some (.bool true)
  | "bool", .str "false" => some (.bool false)
  | "dec", .str s => parseDecText s
  | "str", .str s => some (strV s)
  | "bytes", .str s => (parseHexBytes s.toList).map .bytes
  | "iri", .str s => some (Value.iriOf s)
  | "time", .int n => if 0 ≤ n then some (.time n) else none
  | "time", .str s => (parseIntText s).map .time
  | "duration", .int n => if 0 ≤ n then some (.duration n) else none
  | "duration", .str s => (parseIntText s).map .duration
  | _, _ => none

/-! ## The normaliser state -/

/-- Per outermost clause: named variables and the display name of every
temporary variable id. Across clauses: the locals met so far. -/
structure NState where
  names : List (String × Nat) := []
  next : Nat := 0
  display : List (Nat × String) := []
  locals : List (Id × Local) := []

abbrev NM := StateT NState (Except CodecError)

-- @tg: implements:: [[openspec:query-codec#The scope constant q.here]]
/-- What the walk reads: hash, name table, home, the enclosing binders (name →
temporary id), the scope `S` of typing sugar, and the clause position. -/
structure NEnv where
  H : Bytes → Bytes
  N : NameTable
  h : Id
  binders : List (String × Nat) := []
  scope : Term := .const 32900
  pos : Elpi.Pos := {}

def NEnv.err {α} (env : NEnv) (c : CodecErrorCode) (d : String) : NM α :=
  throw ⟨c, .pos env.pos.line env.pos.col, d⟩

def NEnv.bind (env : NEnv) (x : String) (t : Nat) : NEnv := { env with binders := (x, t) :: env.binders }

/-- A fresh temporary variable with a display name. -/
def freshVar (name : String) : NM Nat := do
  let s ← get
  set { s with next := s.next + 1, display := (s.next, name) :: s.display }
  pure s.next

/-- The temporary id of a named variable of the clause. -/
def namedVar (name : String) : NM Nat := do
  match List.lookup name (← get).names with
  | some t => pure t
  | none =>
    let t ← freshVar name
    modify fun s => { s with names := (name, t) :: s.names }
    pure t

def addLocal (env : NEnv) (l : Local) : NM Id := do
  let x := localId env.H env.h l
  modify fun s => if s.locals.any (·.1 == x) then s else { s with locals := s.locals ++ [(x, l)] }
  pure x

/-- A shipped or tabled name: its target and the target's declared type. -/
def resolveName (env : NEnv) (n : String) : NM (Option (Id × Id)) := do
  match List.lookup n shippedNames with
  | some x => pure (some (x, shippedType x))
  | none =>
    match (env.N.filter (·.1 == n)).map (·.2) with
    | [] => pure none
    | (x, t) :: rest =>
      if rest.all (·.1 == x) then pure (some (x, t))
      else env.err .ambiguousName s!"{n} has more than one target"

def isTagged (n : String) : Bool := n.startsWith "metastrudel."

/-! ## Terms -/

mutual
/-- A term position. -/
def normTerm (env : NEnv) : Elpi.Host.Ast.Term → NM Term
  | .var "_" => do pure (.var (← freshVar "_"))
  | .var n => do
    match List.lookup n env.binders with
    | some t => pure (.var t)
    | none => pure (.var (← namedVar n))
  | .const n => do
    match List.lookup n env.binders with
    | some t => pure (.var t)
    | none =>
      if isTagged n then env.err .badValue s!"{n} needs one payload" else
      match ← resolveName env n with
      | some (x, _) => pure (.const x)
      | none => env.err .unknownName n
  | .int i =>
    if 0 ≤ i && Value.i64Ok i then pure (.val (.int i)) else env.err .badValue s!"Int {i} out of range"
  | .float _ => env.err .floatNumber "float literal"
  | .str s => let v := strV s; if v.inBounds then pure (.val v) else env.err .badValue "Str too long"
  | .app (.const f) args => do
    if (List.lookup f env.binders).isSome then env.err .unsupportedConstruct "a term headed by a bound variable" else
    if f == "metastrudel.ref" then
      match args with
      | [.str s] => match parseRefText s with
        | some x => pure (.const x)
        | none => env.err .badValue "metastrudel.ref needs 32 lowercase hex digits"
      | _ => env.err .badValue "metastrudel.ref needs one Str"
    else if isTagged f then
      match args with
      | [p] => match taggedValue ((f.drop 12).toString) p with
        | some v => if v.inBounds then pure (.val v) else env.err .badValue s!"{f} payload out of bounds"
        | none => env.err .badValue s!"bad payload of {f}"
      | _ => env.err .badValue s!"{f} needs one payload"
    else
      let fx ← match ← resolveName env f with
        | some (x, _) => pure x
        | none => addLocal env (.sym f)
      pure (.app fx (← normTerms env args))
  | .app _ _ => env.err .unsupportedConstruct "term headed by a variable or compound"
  | .lam x b => do
    let t ← freshVar x
    pure (.lam t (← normTerm (env.bind x t) b))
def normTerms (env : NEnv) : List Elpi.Host.Ast.Term → NM (List Term)
  | [] => pure []
  | t :: ts => do
    let a ← normTerm env t
    pure (a :: (← normTerms env ts))
end

/-- A Match slot or `q:Within` scope: `_` omits a Match slot; a variable or
constant; a Value only in an object slot. -/
def normSlot (env : NEnv) (objectSlot : Bool) : Elpi.Host.Ast.Term → NM (Option Slot)
  | .var "_" => pure none
  | t => do
    match ← normTerm env t with
    | .var i => pure (some (.var i))
    | .const x => pure (some (.const x))
    | .val v => if objectSlot then pure (some (.val v)) else env.err .badSlot "a Value outside an object slot"
    | _ => env.err .badSlot "a compound term in a slot"

/-! ## Goals in term form

`M |- G` reaches the normaliser as a call whose second argument is a term, so
the term is classified as `Elpi.Host.Ast.goalOf` classifies parsed goals.
Builtins are not told apart here: an unshipped builtin under `|-` becomes a
library predicate. The walk takes fuel, the term's size. -/

mutual
def astTermSize : Elpi.Host.Ast.Term → Nat
  | .app f args => astTermSize f + astTermSizeL args + 1
  | .lam _ b => astTermSize b + 1
  | _ => 1
def astTermSizeL : List Elpi.Host.Ast.Term → Nat
  | [] => 0
  | t :: ts => astTermSize t + astTermSizeL ts + 1
end

mutual
def astGoalSize : Elpi.Host.Ast.Goal → Nat
  | .conj gs => astGoalSizeL gs + 1
  | .disj l r => astGoalSize l + astGoalSize r + 1
  | .not g | .pi _ g | .sigma _ g => astGoalSize g + 1
  | .impl hs b => astHypSizeL hs + astGoalSize b + 1
  | .call _ args | .builtin _ args => astTermSizeL args + 1
  | .other t => astTermSize t + 1
  | _ => 1
def astGoalSizeL : List Elpi.Host.Ast.Goal → Nat
  | [] => 1
  | g :: gs => astGoalSize g + astGoalSizeL gs + 1
def astHypSizeL : List Elpi.Host.Ast.Hyp → Nat
  | [] => 1
  | .mk h b :: hs => astTermSize h + astGoalSize b + astHypSizeL hs + 1
end

mutual
/-- `bs`: the names bound around the term; a bound name heads a call, never
goal syntax (so alpha-equivalent terms classify alike). -/
def goalOfTerm (bs : List String) : Nat → Elpi.Host.Ast.Term → Elpi.Host.Ast.Goal
  | 0, t => .other t
  | _ + 1, .const n =>
    if bs.contains n then .call n [] else
    match n with
    | "true" => .true
    | "fail" => .fail
    | "!" => .cut
    | n => .call n []
  | f + 1, .app (.const n) args =>
    if bs.contains n then .call n args else
    match n, args with
    | ",", gs => .conj (goalsOfTerms bs f gs)
    | ";", [a, b] => .disj (goalOfTerm bs f a) (goalOfTerm bs f b)
    | "not", [g] => .not (goalOfTerm bs f g)
    | "\\+", [g] => .not (goalOfTerm bs f g)
    | "pi", [.lam x b] => .pi x (goalOfTerm (x :: bs) f b)
    | "sigma", [.lam x b] => .sigma x (goalOfTerm (x :: bs) f b)
    | "=>", [hs, b] => .impl (hypsOfTerm bs f hs) (goalOfTerm bs f b)
    | "<=", [b, hs] => .impl (hypsOfTerm bs f hs) (goalOfTerm bs f b)
    | n, args => .call n args
  | _ + 1, t => .other t
def goalsOfTerms (bs : List String) : Nat → List Elpi.Host.Ast.Term → List Elpi.Host.Ast.Goal
  | 0, _ => []
  | _, [] => []
  | f + 1, t :: ts => goalOfTerm bs f t :: goalsOfTerms bs f ts
def hypsOfTerm (bs : List String) : Nat → Elpi.Host.Ast.Term → List Elpi.Host.Ast.Hyp
  | 0, h => [.mk h .true]
  | f + 1, .app (.const n) hs =>
    if bs.contains n then [.mk (.app (.const n) hs) .true] else
    match n, hs with
    | ",", hs => hypsOfTerms bs f hs
    | "::", [h, rest] => hypsOfTerm bs f h ++ hypsOfTerm bs f rest
    | ":-", [h, b] => [.mk h (goalOfTerm bs f b)]
    | n, hs => [.mk (.app (.const n) hs) .true]
  | _ + 1, .const n => if !bs.contains n && n == "[]" then [] else [.mk (.const n) .true]
  | _ + 1, h => [.mk h .true]
def hypsOfTerms (bs : List String) : Nat → List Elpi.Host.Ast.Term → List Elpi.Host.Ast.Hyp
  | 0, _ => []
  | _, [] => []
  | f + 1, t :: ts => hypsOfTerm bs f t ++ hypsOfTerms bs f ts
end

/-! ## Goals and clauses -/

def builtinSpelled (n : String) : Bool := builtinSpellings.any (·.2 == n)

/-- `q.atom` / `q.link` in a shape slot. -/
def normShape (env : NEnv) : Elpi.Host.Ast.Term → NM (Option Shape)
  | .var "_" => pure none
  | t => do
    match ← normTerm env t with
    | .const x =>
      if x == Shape.atom.id then pure (some .atom)
      else if x == Shape.link.id then pure (some .link)
      else env.err .badSlot "a shape is q.atom or q.link"
    | _ => env.err .badSlot "a shape is q.atom or q.link"

/-- The head of a clause: its predicate name and arguments. -/
def headParts (env : NEnv) : Elpi.Host.Ast.Term → NM (String × List Elpi.Host.Ast.Term)
  | .const n => pure (n, [])
  | .app (.const n) args => pure (n, args)
  | _ => env.err .unsupportedConstruct "a clause head that is not a predicate"

/-- The predicate of `q.call P …`. -/
def callPred (env : NEnv) (n : Nat) : Elpi.Host.Ast.Term → NM Id
  | .app (.const "metastrudel.ref") [.str s] =>
    if (List.lookup "metastrudel.ref" env.binders).isSome then
      env.err .unsupportedConstruct "q.call of a variable or compound predicate" else
    match parseRefText s with
    | some x => pure x
    | none => env.err .badValue "metastrudel.ref needs 32 lowercase hex digits"
  | .const p => do
    if (List.lookup p env.binders).isSome then env.err .unsupportedConstruct "q.call of a bound variable" else
    match ← resolveName env p with
    | some (x, _) => pure x
    | none => addLocal env (.pred p n)
  | _ => env.err .unsupportedConstruct "q.call of a variable or compound predicate"

/-- A Call of `p`, with the builtin's arity checked. -/
def mkCall (env : NEnv) (name : String) (p : Id) (args : List Term) : NM (List Goal) := do
  if p == answer then env.err .unsupportedConstruct "q.answer is only the head of an ad-hoc goal"
  else match builtinArity.find? (·.1 == p) with
  | some (_, k) => if k == args.length then pure [.call p args] else env.err .badArity name
  | none => pure [.call p args]

/-- The predicate of a clause head: a library predicate of the home, or the
`q.answer` head of an ad-hoc goal (`adHocOk`). -/
-- @tg: implements:: [[openspec:query-codec#Clause heads]]
def headPred (env : NEnv) (adHocOk : Bool) (n : String) (k : Nat) : NM Id := do
  if (List.lookup n env.binders).isSome then env.err .unsupportedConstruct "a clause head that is a bound variable" else
  if n == "q.answer" && adHocOk then pure answer else
  if isTagged n then env.err .headNotPredicate n else
  match ← resolveName env n with
  | some _ => env.err .headNotPredicate n
  | none => addLocal env (.pred n k)

mutual
/-- A body goal, as the conjuncts it flattens to. -/
def normGoal (env : NEnv) : Nat → Elpi.Host.Ast.Goal → NM (List Goal)
  | 0, _ => env.err .tooLarge "goal nesting"
  | _ + 1, .true => pure []
  | _ + 1, .fail => pure [.call 32896 []]
  | _ + 1, .cut => pure [.call 32897 []]
  | f + 1, .conj gs => normGoals env f gs
  | f + 1, .disj l r => do
    let l' ← normGoal env f l
    pure [.or l' (← normGoal env f r)]
  | f + 1, .not g => do pure [.not (← normGoal env f g)]
  | f + 1, .pi x b => do
    let t ← freshVar x
    pure [.pi t (← normGoal (env.bind x t) f b)]
  | f + 1, .sigma x b => do
    let t ← freshVar x
    pure [.sigma t (← normGoal (env.bind x t) f b)]
  | f + 1, .impl hs b => do
    let a ← normHyps env f hs
    pure [.hyp a (← normGoal env f b)]
  | f + 1, .call n args => normCall env f false n args
  | f + 1, .builtin n args => normCall env f true n args
  | _ + 1, .other _ => env.err .unsupportedConstruct "a variable goal or a goal headed by a compound"
def normGoals (env : NEnv) : Nat → List Elpi.Host.Ast.Goal → NM (List Goal)
  | 0, _ => env.err .tooLarge "goal nesting"
  | _ + 1, [] => pure []
  | f + 1, g :: gs => do
    let a ← normGoal env f g
    pure (a ++ (← normGoals env f gs))
def normHyps (env : NEnv) : Nat → List Elpi.Host.Ast.Hyp → NM (List Clause)
  | 0, _ => env.err .tooLarge "goal nesting"
  | _ + 1, [] => pure []
  | f + 1, .mk hd b :: hs => do
    let (n, args) ← headParts env hd
    let p ← headPred env false n args.length
    let args' ← normTerms env args
    let c := Clause.mk p args' (← normGoal env f b)
    pure (c :: (← normHyps env f hs))
/-- A Call goal named `n` (`builtin`: lean-elpi classified it as a builtin). -/
def normCall (env : NEnv) (fuel : Nat) (builtin : Bool) (n : String) (args : List Elpi.Host.Ast.Term) :
    NM (List Goal) := do
  let slot (o : Bool) := normSlot env o
  if (List.lookup n env.binders).isSome then env.err .unsupportedConstruct "a goal headed by a bound variable" else
  match n, args with
  | "el", [e, hm, t, s, o] => do
    let a ← slot false e
    let b ← slot false hm
    let c ← slot false t
    let d ← slot false s
    let f ← slot true o
    pure [.match_ (MatchPat.mk a b c d f false (some .link))]
  | "el", [e, hm, t] => do
    let a ← slot false e
    let b ← slot false hm
    let c ← slot false t
    pure [.match_ (MatchPat.mk a b c none none false (none))]
  | "el", _ => env.err .badArity "el"
  | "q.atom", [e, hm, t] => do
    let a ← slot false e
    let b ← slot false hm
    let c ← slot false t
    pure [.match_ (MatchPat.mk a b c none none false (some .atom))]
  | "q.atom", _ => env.err .badArity "q.atom"
  | "q.match", [e, hm, t, i, s, o, k] => do
    let id ← slot false e
    let home ← slot false hm
    let ty ← slot false t
    let isa ← slot false i
    if ty.isSome && isa.isSome then env.err .badSlot "q.match with both T and I" else
    let subject ← slot false s
    let object ← slot true o
    let shape ← normShape env k
    pure [.match_ (MatchPat.mk id home (ty.or isa) subject object isa.isSome shape)]
  | "q.match", _ => env.err .badArity "q.match"
  | "q.call", p :: as => do
    let px ← callPred env as.length p
    mkCall env "q.call" px (← normTerms env as)
  | "q.call", [] => env.err .badArity "q.call"
  | "|-", [m, g] => do
    let some s ← normSlot env false m | env.err .badSlot "the scope of |- is a variable or constant"
    let sc : Term := match s with | .var i => .var i | .const x => .const x | .val v => .val v
    match fuel with
    | 0 => env.err .tooLarge "goal nesting"
    | f + 1 => pure [.within s (← normGoal { env with scope := sc } f (goalOfTerm (env.binders.map (·.1)) (astTermSize g) g))]
  | "|-", _ => env.err .badArity "|-"
  | _, _ => do
    if builtin && !builtinSpelled n then env.err .unsupportedBuiltin n else
    if isTagged n then env.err .unsupportedConstruct s!"{n} in goal position" else
    match ← resolveName env n with
    | some (x, decl) =>
      match NameKind.of decl, args with
      | .atomType, [a] => do pure [.call 32898 [env.scope, ← normTerm env a, .const x]]
      | .atomType, _ => env.err .badArity n
      | .linkType, [s, o] => do
        let subject ← slot false s
        let object ← slot true o
        pure [.match_ (MatchPat.mk none none (some (.const x)) subject object true none)]
      | .linkType, _ => env.err .badArity n
      | _, _ => do mkCall env n x (← normTerms env args)
    | none => do
      let p ← addLocal env (.pred n args.length)
      pure [.call p (← normTerms env args)]
end

/-! ## Renumbering by binding order -/

def renum (perm : List Nat) (t : Nat) : Nat := perm.idxOf t

def Slot.rename (r : Nat → Nat) : Slot → Slot
  | .var i => .var (r i)
  | s => s

def MatchPat.rename (r : Nat → Nat) (m : MatchPat) : MatchPat :=
  { m with id := m.id.map (·.rename r), home := m.home.map (·.rename r), ty := m.ty.map (·.rename r),
           subject := m.subject.map (·.rename r), object := m.object.map (·.rename r) }

mutual
def Term.rename (r : Nat → Nat) : Term → Term
  | .var i => .var (r i)
  | .app f args => .app f (Term.renameL r args)
  | .lam b t => .lam (r b) (Term.rename r t)
  | t => t
def Term.renameL (r : Nat → Nat) : List Term → List Term
  | [] => []
  | t :: ts => Term.rename r t :: Term.renameL r ts
end

mutual
def Goal.rename (r : Nat → Nat) : Goal → Goal
  | .match_ m => .match_ (m.rename r)
  | .call p args => .call p (Term.renameL r args)
  | .or l rr => .or (Goal.renameL r l) (Goal.renameL r rr)
  | .not b => .not (Goal.renameL r b)
  | .pi x b => .pi (r x) (Goal.renameL r b)
  | .sigma x b => .sigma (r x) (Goal.renameL r b)
  | .hyp a b => .hyp (Clause.renameL r a) (Goal.renameL r b)
  | .within s b => .within (s.rename r) (Goal.renameL r b)
def Goal.renameL (r : Nat → Nat) : List Goal → List Goal
  | [] => []
  | g :: gs => Goal.rename r g :: Goal.renameL r gs
def Clause.rename (r : Nat → Nat) : Clause → Clause
  | .mk p args body => .mk p (Term.renameL r args) (Goal.renameL r body)
def Clause.renameL (r : Nat → Nat) : List Clause → List Clause
  | [] => []
  | c :: cs => Clause.rename r c :: Clause.renameL r cs
end

/-- A clause renumbered by its binding order, and its hint: the display names
of its variables in index order. -/
def canonClause (display : List (Nat × String)) (c : Clause) : Clause × String :=
  let perm := sites c.evs
  (c.rename (renum perm), " ".intercalate (perm.map fun t => (List.lookup t display).getD "_"))

/-! ## Programs -/

/-- One program clause, with fresh per-clause variable state. -/
def normClause (H : Bytes → Bytes) (N : NameTable) (h : Id) (adHocOk : Bool) (c : Elpi.Host.Ast.Clause) :
    NM (Clause × String) := do
  let env : NEnv := { H, N, h, pos := c.pos }
  if c.name?.isSome then env.err .unsupportedConstruct "a clause name" else
  modify fun s => { s with names := [], next := 0, display := [] }
  let (n, args) ← headParts env c.head
  let p ← headPred env adHocOk n args.length
  let args' ← normTerms env args
  let body ← normGoal env (4 * astGoalSize c.body + 16) c.body
  pure (canonClause (← get).display (.mk p args' body))

/-- The program of the clauses with their hints, if it is `Normal`, `Encodable`
and `LocalsOk` with the locals met; else the first failing condition. -/
def finish (H : Bytes → Bytes) (h : Id) (locals : List (Id × Local)) (ps : List (Clause × String)) :
    Except CodecError (Program × List Local × Hints) :=
  let q : Program := ⟨ps.map (·.1)⟩
  let ls := q.refs.eraseDups.filterMap fun x => List.lookup x locals
  if q.isNormal = true ∧ isEncodable H h ls q = true ∧ isLocalsOk H h ls q = true then
    .ok (q, ls, ps.map (·.2))
  else match encodeError H h ls q with
    | some e => .error e
    | none => .error ⟨.nonCanonical, .none, "normalised program fails its own checks"⟩

-- @tg: implements:: [[openspec:query-codec#Name resolution]]
-- @tg: implements:: [[decisions#Name resolution and predicates on use]]
-- @tg: implements:: [[openspec:query-codec#Match and typing sugar]]
-- @tg: implements:: [[openspec:query-codec#Goal sugar]]
-- @tg: implements:: [[openspec:query-codec#Value syntax]]
-- @tg: implements:: [[openspec:query-codec#Alpha-normal form]]
-- @tg: implements:: [[openspec:query-codec#Predicates are created on use]]
-- @tg: implements:: [[openspec:query-codec#Variable name hints]]
-- @tg: implements:: [[openspec:query-codec#Unsupported constructs are rejected]] {confidence: partial}
/-- The canonical program of a parsed program in home `h` with name table `N`,
its locals and one hint per clause. Declarations are `unsupported-construct`
(the parse-only Host reports the rest, task 4.1). A `q.answer` head is
accepted only as the single clause of a program (an ad-hoc goal). -/
def normalize (H : Bytes → Bytes) (N : NameTable) (h : Id) (a : Elpi.Host.Ast.Program) :
    Except CodecError (Program × List Local × Hints) :=
  if !a.kinds.isEmpty || !a.types.isEmpty || !a.preds.isEmpty || !a.accumulates.isEmpty then
    .error ⟨.unsupportedConstruct, .none, "declarations"⟩
  else if a.clauses.isEmpty then
    .error ⟨.notAProgram, .none, "a program has at least one clause"⟩
  else
    let adHocOk := a.clauses.size == 1
    match (a.clauses.toList.mapM (normClause H N h adHocOk)).run {} with
    | .ok (ps, s) => finish H h s.locals ps
    | .error e => .error e

/-! ## Ad-hoc goals ([[openspec:query-codec#Ad-hoc goals]]) -/

mutual
/-- The named variables of a term, in order of first occurrence, outside the binders `bs`. -/
def astTermVars (bs : List String) : Elpi.Host.Ast.Term → List String
  | .var n => if n == "_" || bs.contains n then [] else [n]
  | .app f args => astTermVars bs f ++ astTermVarsL bs args
  | .lam x b => astTermVars (x :: bs) b
  | _ => []
def astTermVarsL (bs : List String) : List Elpi.Host.Ast.Term → List String
  | [] => []
  | t :: ts => astTermVars bs t ++ astTermVarsL bs ts
end

mutual
def astGoalVars (bs : List String) : Elpi.Host.Ast.Goal → List String
  | .conj gs => astGoalVarsL bs gs
  | .disj l r => astGoalVars bs l ++ astGoalVars bs r
  | .not g => astGoalVars bs g
  | .pi x b | .sigma x b => astGoalVars (x :: bs) b
  | .impl hs b => astHypVarsL bs hs ++ astGoalVars bs b
  | .call _ args | .builtin _ args => astTermVarsL bs args
  | .other t => astTermVars bs t
  | _ => []
def astGoalVarsL (bs : List String) : List Elpi.Host.Ast.Goal → List String
  | [] => []
  | g :: gs => astGoalVars bs g ++ astGoalVarsL bs gs
def astHypVarsL (bs : List String) : List Elpi.Host.Ast.Hyp → List String
  | [] => []
  | .mk hd b :: hs => astTermVars bs hd ++ astGoalVars bs b ++ astHypVarsL bs hs
end

/-- The one-clause program of an ad-hoc goal: head `q.answer V1 … Vn`, the
named variables of the goal in order of first occurrence. -/
def adHocProgram (g : Elpi.Host.Ast.Goal) (pos : Elpi.Pos := {}) : Elpi.Host.Ast.Program :=
  let vs := (astGoalVars [] g).eraseDups
  let head : Elpi.Host.Ast.Term := if vs.isEmpty then .const "q.answer" else .app (.const "q.answer") (vs.map .var)
  { clauses := #[{ pred := "q.answer", head, body := g, pos }] }

/-! ## Laws -/

theorem finish_good {H : Bytes → Bytes} {h : Id} {locals : List (Id × Local)}
    {ps : List (Clause × String)} {q : Program} {ls : List Local} {hs : Hints} :
    finish H h locals ps = .ok (q, ls, hs) → Good H h ls q ∧ hs.length = q.clauses.length := by
  unfold finish
  intro hf
  dsimp only at hf
  split at hf
  · rename_i hg
    cases hf
    exact ⟨⟨(isNormal_iff _).1 hg.1, hg.2.1, hg.2.2⟩, by simp⟩
  · split at hf <;> cases hf

theorem normalize_finish {H : Bytes → Bytes} {N : NameTable} {h : Id} {a : Elpi.Host.Ast.Program}
    {r : Program × List Local × Hints} :
    normalize H N h a = .ok r → ∃ locals ps, finish H h locals ps = .ok r := by
  unfold normalize
  intro hn
  dsimp only at hn
  split at hn
  · cases hn
  · split at hn
    · cases hn
    · split at hn
      · exact ⟨_, _, hn⟩
      · cases hn

-- @tg: verifies:: [[openspec:query-codec#Program locals]] {level: proof}
-- @tg: verifies:: [[openspec:query-codec#Encodable programs#Normalised programs are encodable]] {level: proof}
theorem normalize_good {H : Bytes → Bytes} {N : NameTable} {h : Id} {a : Elpi.Host.Ast.Program}
    {q : Program} {ls : List Local} {hs : Hints} :
    normalize H N h a = .ok (q, ls, hs) → Good H h ls q := fun hn =>
  let ⟨_, _, hf⟩ := normalize_finish hn
  (finish_good hf).1

-- @tg: verifies:: [[openspec:query-codec#Alpha-normal form]] {level: proof}
theorem normalize_normal {H : Bytes → Bytes} {N : NameTable} {h : Id} {a : Elpi.Host.Ast.Program}
    {q : Program} {ls : List Local} {hs : Hints} :
    normalize H N h a = .ok (q, ls, hs) → q.Normal := fun hn => (normalize_good hn).1

-- @tg: verifies:: [[openspec:query-codec#Variable name hints]] {level: proof}
theorem hints_length {H : Bytes → Bytes} {N : NameTable} {h : Id} {a : Elpi.Host.Ast.Program}
    {q : Program} {ls : List Local} {hs : Hints} :
    normalize H N h a = .ok (q, ls, hs) → hs.length = q.clauses.length := fun hn =>
  let ⟨_, _, hf⟩ := normalize_finish hn
  (finish_good hf).2

/-! ## Alpha-equivalence of surface programs

`AlphaEq` is defined on the surface AST, without reference to `normalize`, so
`encode_alpha` is not circular. Within a clause, bound names correspond through
the binder stack `σ` (innermost first) and named variables through a
bijection `ρ` shared by the whole clause (hypothetical clauses use their outer
clause's variables). Constants that no binder captures, predicate names,
literals and positions are equal on both sides. -/

/-- `a` and `b` correspond in the binder stack: the innermost binding of `a` on
the left is at the same depth as the innermost binding of `b` on the right. -/
def boundAs : List (String × String) → String → String → Bool
  | [], _, _ => false
  | (x, y) :: σ, a, b => if x == a || y == b then x == a && y == b else boundAs σ a b

def freeIn (σ : List (String × String)) (a b : String) : Bool :=
  !(σ.any (·.1 == a)) && !(σ.any (·.2 == b))

/-- The same name on both sides, captured by corresponding binders or by none. -/
def sameName (σ : List (String × String)) (a b : String) : Prop :=
  boundAs σ a b = true ∨ (a = b ∧ freeIn σ a b = true)

mutual
inductive AlphaTerm (ρ : List (String × String)) :
    List (String × String) → Elpi.Host.Ast.Term → Elpi.Host.Ast.Term → Prop
  | anon {σ} : AlphaTerm ρ σ (.var "_") (.var "_")
  | var {σ a b} : a ≠ "_" → b ≠ "_" →
      (boundAs σ a b = true ∨ (freeIn σ a b = true ∧ (a, b) ∈ ρ)) → AlphaTerm ρ σ (.var a) (.var b)
  | const {σ a b} : sameName σ a b → AlphaTerm ρ σ (.const a) (.const b)
  | int {σ i} : AlphaTerm ρ σ (.int i) (.int i)
  | str {σ s} : AlphaTerm ρ σ (.str s) (.str s)
  | float {σ x y} : x.toBits = y.toBits → AlphaTerm ρ σ (.float x) (.float y)
  | app {σ f g as bs} : AlphaTerm ρ σ f g → AlphaTerms ρ σ as bs → AlphaTerm ρ σ (.app f as) (.app g bs)
  | lam {σ x y b c} : AlphaTerm ρ ((x, y) :: σ) b c → AlphaTerm ρ σ (.lam x b) (.lam y c)
inductive AlphaTerms (ρ : List (String × String)) :
    List (String × String) → List Elpi.Host.Ast.Term → List Elpi.Host.Ast.Term → Prop
  | nil {σ} : AlphaTerms ρ σ [] []
  | cons {σ a b as bs} : AlphaTerm ρ σ a b → AlphaTerms ρ σ as bs → AlphaTerms ρ σ (a :: as) (b :: bs)
end

mutual
inductive AlphaGoal (ρ : List (String × String)) :
    List (String × String) → Elpi.Host.Ast.Goal → Elpi.Host.Ast.Goal → Prop
  | true {σ} : AlphaGoal ρ σ .true .true
  | fail {σ} : AlphaGoal ρ σ .fail .fail
  | cut {σ} : AlphaGoal ρ σ .cut .cut
  | conj {σ gs hs} : AlphaGoals ρ σ gs hs → AlphaGoal ρ σ (.conj gs) (.conj hs)
  | disj {σ a b c d} : AlphaGoal ρ σ a c → AlphaGoal ρ σ b d → AlphaGoal ρ σ (.disj a b) (.disj c d)
  | not {σ a b} : AlphaGoal ρ σ a b → AlphaGoal ρ σ (.not a) (.not b)
  | pi {σ x y a b} : AlphaGoal ρ ((x, y) :: σ) a b → AlphaGoal ρ σ (.pi x a) (.pi y b)
  | sigma {σ x y a b} : AlphaGoal ρ ((x, y) :: σ) a b → AlphaGoal ρ σ (.sigma x a) (.sigma y b)
  | impl {σ hs ks a b} : AlphaHyps ρ σ hs ks → AlphaGoal ρ σ a b → AlphaGoal ρ σ (.impl hs a) (.impl ks b)
  | call {σ p q as bs} : sameName σ p q → AlphaTerms ρ σ as bs → AlphaGoal ρ σ (.call p as) (.call q bs)
  | builtin {σ p q as bs} : sameName σ p q → AlphaTerms ρ σ as bs →
      AlphaGoal ρ σ (.builtin p as) (.builtin q bs)
  | other {σ s t} : AlphaTerm ρ σ s t → AlphaGoal ρ σ (.other s) (.other t)
inductive AlphaGoals (ρ : List (String × String)) :
    List (String × String) → List Elpi.Host.Ast.Goal → List Elpi.Host.Ast.Goal → Prop
  | nil {σ} : AlphaGoals ρ σ [] []
  | cons {σ a b as bs} : AlphaGoal ρ σ a b → AlphaGoals ρ σ as bs → AlphaGoals ρ σ (a :: as) (b :: bs)
inductive AlphaHyps (ρ : List (String × String)) :
    List (String × String) → List Elpi.Host.Ast.Hyp → List Elpi.Host.Ast.Hyp → Prop
  | nil {σ} : AlphaHyps ρ σ [] []
  | cons {σ h k a b hs ks} : AlphaTerm ρ σ h k → AlphaGoal ρ σ a b → AlphaHyps ρ σ hs ks →
      AlphaHyps ρ σ (.mk h a :: hs) (.mk k b :: ks)
end

/-- Two clauses that differ only in the names of their variables and binders;
`ρ` is a bijection between the clauses' named variables. -/
def AlphaClause (c d : Elpi.Host.Ast.Clause) : Prop :=
  c.pred = d.pred ∧ c.name? = d.name? ∧ c.pos = d.pos ∧
  ∃ ρ : List (String × String), (ρ.map (·.1)).Nodup ∧ (ρ.map (·.2)).Nodup ∧
    AlphaTerm ρ [] c.head d.head ∧ AlphaGoal ρ [] c.body d.body

/-- Two programs with the same declarations (as far as `normalize` reads them)
whose clauses are pairwise alpha-equivalent. -/
def AlphaEq (a b : Elpi.Host.Ast.Program) : Prop :=
  a.kinds.isEmpty = b.kinds.isEmpty ∧ a.types.isEmpty = b.types.isEmpty ∧
  a.preds.isEmpty = b.preds.isEmpty ∧ a.accumulates.isEmpty = b.accumulates.isEmpty ∧
  a.clauses.size = b.clauses.size ∧ ∀ p ∈ a.clauses.toList.zip b.clauses.toList, AlphaClause p.1 p.2

/-! ## Proof of `encode_alpha`

A simulation of the two walks. `Sim ρ m₁ m₂`: from states related by `StRel ρ`
(equal counters and locals, named variables related through `ρ`) the two
computations fail with the same error or return the same value in related
states. The binder stacks of the two sides are `bindL β` and `bindR β` (same
temporary ids, names paired as in the `AlphaTerm` stack `sigOf β`). -/

section AlphaProof


def StRel (ρ : List (String × String)) (s t : NState) : Prop :=
  s.next = t.next ∧ s.locals = t.locals ∧ ∀ a b, (a, b) ∈ ρ → List.lookup a s.names = List.lookup b t.names

def ResRel {α} (ρ : List (String × String)) : Except CodecError (α × NState) → Except CodecError (α × NState) → Prop
  | .ok (a, s), .ok (b, t) => a = b ∧ StRel ρ s t
  | .error e, .error e' => e = e'
  | _, _ => False

def Sim {α} (ρ : List (String × String)) (m₁ m₂ : NM α) : Prop :=
  ∀ s t, StRel ρ s t → ResRel ρ (m₁.run s) (m₂.run t)

variable {ρ : List (String × String)}

theorem Sim.pure' {α} (a : α) : Sim ρ (pure a) (pure a) := fun _ _ h => ⟨rfl, h⟩

theorem Sim.throw' {α} (e : CodecError) : Sim ρ (throw e : NM α) (throw e) := fun _ _ _ => rfl

theorem Sim.bind' {α β} {m₁ m₂ : NM α} {k₁ k₂ : α → NM β} (hm : Sim ρ m₁ m₂)
    (hk : ∀ a, Sim ρ (k₁ a) (k₂ a)) : Sim ρ (m₁ >>= k₁) (m₂ >>= k₂) := by
  intro s t h
  have := hm s t h
  simp only [StateT.run_bind]
  revert this
  rcases m₁.run s with e | ⟨a, s'⟩ <;> rcases m₂.run t with e' | ⟨b, t'⟩ <;> intro hr
  · exact hr
  · exact hr.elim
  · exact hr.elim
  · obtain ⟨rfl, hst⟩ := hr
    exact hk a s' t' hst

theorem NEnv.err_binders {α} (E : NEnv) (b) (c d) : NEnv.err (α := α) { E with binders := b } c d = E.err c d := rfl
theorem resolveName_binders (E : NEnv) (b) (n) : resolveName { E with binders := b } n = resolveName E n := rfl
theorem addLocal_binders (E : NEnv) (b) (l) : addLocal { E with binders := b } l = addLocal E l := rfl
theorem mkCall_binders (E : NEnv) (b) (n p args) : mkCall { E with binders := b } n p args = mkCall E n p args := rfl


def bindL (β : List (String × String × Nat)) : List (String × Nat) := β.map fun p => (p.1, p.2.2)
def bindR (β : List (String × String × Nat)) : List (String × Nat) := β.map fun p => (p.2.1, p.2.2)
def sigOf (β : List (String × String × Nat)) : List (String × String) := β.map fun p => (p.1, p.2.1)

theorem lookup_cons' {β} (a k : String) (v : β) (l : List (String × β)) :
    List.lookup a ((k, v) :: l) = if a = k then some v else List.lookup a l := by
  simp only [List.lookup]
  by_cases h : a = k
  · simp [h]
  · have : (a == k) = false := by simpa using h
    simp [h, this]

@[simp] theorem bindL_cons (x y : String) (t : Nat) (β : List (String × String × Nat)) :
    bindL ((x, y, t) :: β) = (x, t) :: bindL β := rfl
@[simp] theorem bindR_cons (x y : String) (t : Nat) (β : List (String × String × Nat)) :
    bindR ((x, y, t) :: β) = (y, t) :: bindR β := rfl
@[simp] theorem sigOf_cons (x y : String) (t : Nat) (β : List (String × String × Nat)) :
    sigOf ((x, y, t) :: β) = (x, y) :: sigOf β := rfl
@[simp] theorem bindL_nil : bindL [] = [] := rfl
@[simp] theorem bindR_nil : bindR [] = [] := rfl
@[simp] theorem sigOf_nil : sigOf [] = [] := rfl

theorem boundAs_lookup : ∀ (β : List (String × String × Nat)) (a b : String), boundAs (sigOf β) a b = true →
    ∃ t, List.lookup a (bindL β) = some t ∧ List.lookup b (bindR β) = some t
  | [], _, _, h => by simp [boundAs] at h
  | (x, y, t) :: β, a, b, h => by
    rw [sigOf_cons, boundAs] at h
    rw [bindL_cons, bindR_cons, lookup_cons', lookup_cons']
    by_cases ha : a = x <;> by_cases hb : b = y
    · simp [ha, hb]
    · subst ha; simp at h; exact absurd h.symm hb
    · subst hb; simp at h; exact absurd h.symm ha
    · have h1 : (x == a) = false := by simpa using Ne.symm ha
      have h2 : (y == b) = false := by simpa using Ne.symm hb
      simp only [h1, h2, Bool.or_false, Bool.false_eq_true, ite_false] at h
      simp only [ha, hb, ite_false]
      exact boundAs_lookup β a b h

theorem freeIn_cons (x y : String) (t : Nat) (β : List (String × String × Nat)) (a b : String) :
    freeIn (sigOf ((x, y, t) :: β)) a b = true ↔ (x ≠ a ∧ y ≠ b ∧ freeIn (sigOf β) a b = true) := by
  simp only [freeIn, sigOf_cons, List.any_cons, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h3, h2, h4⟩
  · rintro ⟨h1, h3, h2, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem freeIn_lookup (β : List (String × String × Nat)) (a b : String) (h : freeIn (sigOf β) a b = true) :
    List.lookup a (bindL β) = none ∧ List.lookup b (bindR β) = none := by
  induction β with
  | nil => simp
  | cons p β ih =>
    obtain ⟨x, y, t⟩ := p
    rw [freeIn_cons] at h
    rw [bindL_cons, bindR_cons, lookup_cons', lookup_cons']
    have := ih h.2.2
    simp [Ne.symm h.1, Ne.symm h.2.1, this]

theorem sameName_lookup {β : List (String × String × Nat)} {a b : String} (h : sameName (sigOf β) a b) :
    List.lookup a (bindL β) = List.lookup b (bindR β) ∧ (List.lookup a (bindL β) = none → a = b) := by
  rcases h with h | ⟨rfl, h⟩
  · obtain ⟨t, h1, h2⟩ := boundAs_lookup β a b h
    simp [h1, h2]
  · have := freeIn_lookup β a a h
    simp [this.1, this.2]

theorem Sim.freshVar' (x y : String) : Sim ρ (freshVar x) (freshVar y) := by
  intro s t h
  exact ⟨h.1, by simp [h.1], h.2.1, h.2.2⟩

def RhoInj (ρ : List (String × String)) : Prop := ∀ a b a' b', (a, b) ∈ ρ → (a', b') ∈ ρ → (a = a' ↔ b = b')

local macro "unfold_nm" : tactic => `(tactic| simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
  StateT.get, pure, StateT.pure, Except.pure, Except.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
  set, StateT.set, MonadStateOf.set])

theorem Sim.namedVar' (hρ : RhoInj ρ) {a b : String} (hab : (a, b) ∈ ρ) : Sim ρ (namedVar a) (namedVar b) := by
  intro s t h
  have hl := h.2.2 a b hab
  obtain ⟨hn, hloc, hnm⟩ := h
  cases hb : List.lookup b t.names with
  | some v =>
    rw [hb] at hl
    simp [namedVar, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hl, hb, pure, StateT.pure, Except.pure, Except.bind, ResRel]
    exact ⟨hn, hloc, hnm⟩
  | none =>
    rw [hb] at hl
    simp [namedVar, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hl, hb, pure, StateT.pure, Except.pure, Except.bind, ResRel, freshVar, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, set, StateT.set, MonadStateOf.set]
    refine ⟨hn, by simp [hn], hloc, fun a' b' h' => ?_⟩
    simp only [lookup_cons']
    have := hρ a b a' b' hab h'
    by_cases ha : a' = a
    · have hb' : b' = b := (this.1 ha.symm).symm
      simp [ha, hb', hn]
    · have hb' : b' ≠ b := fun e => ha (this.2 e.symm).symm
      simp [ha, hb', hnm a' b' h']

theorem Sim.addLocal' (E : NEnv) (l : Local) : Sim ρ (addLocal E l) (addLocal E l) := by
  intro s t h
  obtain ⟨hn, hloc, hnm⟩ := h
  simp only [addLocal]
  unfold_nm
  rw [hloc]
  by_cases hc : (t.locals.any fun x => x.1 == localId E.H E.h l) = true
  · simp only [hc, ite_true]; exact ⟨rfl, hn, hloc, hnm⟩
  · simp only [hc]; exact ⟨rfl, hn, rfl, hnm⟩

theorem NEnv.err_eq {α} (E : NEnv) (c d) : (E.err c d : NM α) = throw ⟨c, .pos E.pos.line E.pos.col, d⟩ := rfl

theorem Sim.err' {α} (E : NEnv) (c d) : Sim ρ (E.err c d : NM α) (E.err c d) := Sim.throw' _

theorem Sim.resolveName' (E : NEnv) (n : String) : Sim ρ (resolveName E n) (resolveName E n) := by
  unfold resolveName
  split
  · exact Sim.pure' _
  · split
    · exact Sim.pure' _
    · split
      · exact Sim.pure' _
      · exact Sim.err' _ _ _

theorem Sim.ite' {α} {c : Prop} [Decidable c] {a b a' b' : NM α} (h1 : c → Sim ρ a b) (h2 : ¬c → Sim ρ a' b') :
    Sim ρ (if c then a else a') (if c then b else b') := by
  by_cases h : c
  · simp only [h, ite_true]; exact h1 h
  · simp only [h, ite_false]; exact h2 h

theorem taggedValue_alpha {σ : List (String × String)} {p p' : Elpi.Host.Ast.Term} (k : String)
    (h : AlphaTerm ρ σ p p') : taggedValue k p = taggedValue k p' := by
  cases h <;> first | rfl | (unfold taggedValue; split <;> simp_all) 

theorem bind_binders (E : NEnv) (β : List (String × String × Nat)) (x y : String) (t : Nat) :
    ({ E with binders := bindR β } : NEnv).bind y t = { E.bind x t with binders := bindR ((x, y, t) :: β) } := rfl

theorem normTerm_appConst (E : NEnv) (f : String) (args : List Elpi.Host.Ast.Term) :
    normTerm E (.app (.const f) args) =
    (if (List.lookup f E.binders).isSome then E.err .unsupportedConstruct "a term headed by a bound variable" else
    if f == "metastrudel.ref" then
      match args with
      | [.str s] => match parseRefText s with
        | some x => pure (.const x)
        | none => E.err .badValue "metastrudel.ref needs 32 lowercase hex digits"
      | _ => E.err .badValue "metastrudel.ref needs one Str"
    else if isTagged f then
      match args with
      | [p] => match taggedValue ((f.drop 12).toString) p with
        | some v => if v.inBounds then pure (.val v) else E.err .badValue s!"{f} payload out of bounds"
        | none => E.err .badValue s!"bad payload of {f}"
      | _ => E.err .badValue s!"{f} needs one payload"
    else do
      let fx ← match ← resolveName E f with
        | some (x, _) => pure x
        | none => addLocal E (.sym f)
      pure (.app fx (← normTerms E args))) := by
  rw [normTerm.eq_def] <;> rfl

mutual
theorem sim_normTerm (hρ : RhoInj ρ) : ∀ {σ t u}, AlphaTerm ρ σ t u → ∀ (β : List (String × String × Nat)) (E : NEnv),
    σ = sigOf β → E.binders = bindL β → Sim ρ (normTerm E t) (normTerm { E with binders := bindR β } u)
  | _, _, _, .anon, β, E, hσ, hE => by
    simp only [normTerm]; exact Sim.bind' (Sim.freshVar' _ _) fun a => Sim.pure' _
  | _, _, _, .var ha hb hab, β, E, hσ, hE => by
    subst hσ
    rw [normTerm.eq_2 _ _ ha, normTerm.eq_2 _ _ hb]
    rcases hab with h | ⟨h, hm⟩
    · obtain ⟨t, h1, h2⟩ := boundAs_lookup β _ _ h
      simp only [hE, h1, h2]
      exact Sim.pure' _
    · obtain ⟨h1, h2⟩ := freeIn_lookup β _ _ h
      simp only [hE, h1, h2]
      exact Sim.bind' (Sim.namedVar' hρ hm) fun a => Sim.pure' _
  | _, _, _, .const hs, β, E, hσ, hE => by
    subst hσ
    obtain ⟨hl, hn⟩ := sameName_lookup hs
    rw [normTerm.eq_3, normTerm.eq_3]
    simp only [hE] at hl hn ⊢
    rw [← hl]
    cases hlk : List.lookup _ (bindL β) with
    | some t => exact Sim.pure' _
    | none =>
      cases hn hlk
      simp only [NEnv.err_binders, resolveName_binders]
      refine Sim.ite' (fun _ => Sim.err' _ _ _) fun _ => Sim.bind' (Sim.resolveName' _ _) fun r => ?_
      rcases r with _ | ⟨x, _⟩
      · exact Sim.err' _ _ _
      · exact Sim.pure' _
  | _, _, _, .int, β, E, hσ, hE => by
    simp only [normTerm, NEnv.err_binders]
    exact Sim.ite' (fun _ => Sim.pure' _) fun _ => Sim.err' _ _ _
  | _, _, _, .str, β, E, hσ, hE => by
    simp only [normTerm, NEnv.err_binders]
    exact Sim.ite' (fun _ => Sim.pure' _) fun _ => Sim.err' _ _ _
  | _, _, _, .float _, β, E, hσ, hE => by
    simp only [normTerm, NEnv.err_binders]
    exact Sim.err' _ _ _
  | _, _, _, .lam hb, β, E, hσ, hE => by
    subst hσ
    simp only [normTerm]
    refine Sim.bind' (Sim.freshVar' _ _) fun t => ?_
    rw [bind_binders E β _ _ t]
    exact Sim.bind' (sim_normTerm hρ hb _ _ (by simp) (by simp [NEnv.bind, hE])) fun _ => Sim.pure' _
  | _, _, _, .app hf hargs, β, E, hσ, hE => by
    subst hσ
    cases hf with
    | const hs =>
      obtain ⟨hl, hn⟩ := sameName_lookup hs
      rw [normTerm_appConst, normTerm_appConst]
      simp only [hE] at hl hn ⊢
      rw [← hl]
      cases hlk : List.lookup _ (bindL β) with
      | some t => simp only [Option.isSome_some, ite_true, NEnv.err_binders]; exact Sim.err' _ _ _
      | none =>
        cases hn hlk
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, NEnv.err_binders, resolveName_binders,
          addLocal_binders]
        refine Sim.ite' (fun _ => ?_) fun _ => Sim.ite' (fun _ => ?_) fun _ => ?_
        · rcases hargs with _ | ⟨h1, hr⟩
          · exact Sim.err' _ _ _
          · cases h1 <;> cases hr <;> dsimp only <;> try exact Sim.err' _ _ _
            cases parseRefText _ <;> dsimp only
            · exact Sim.err' _ _ _
            · exact Sim.pure' _
        · rcases hargs with _ | ⟨h1, hr⟩
          · exact Sim.err' _ _ _
          · cases hr
            · dsimp only; rw [taggedValue_alpha _ h1]
              cases taggedValue _ _ <;> dsimp only
              · exact Sim.err' _ _ _
              · exact Sim.ite' (fun _ => Sim.pure' _) fun _ => Sim.err' _ _ _
            · exact Sim.err' _ _ _
        · refine Sim.bind' (Sim.resolveName' _ _) fun r => ?_
          rcases r with _ | ⟨x, _⟩
          · exact Sim.bind' (Sim.addLocal' _ _) fun _ =>
              Sim.bind' (sim_normTerms hρ hargs β E rfl hE) fun _ => Sim.pure' _
          · exact Sim.bind' (Sim.pure' _) fun _ =>
              Sim.bind' (sim_normTerms hρ hargs β E rfl hE) fun _ => Sim.pure' _
    | _ =>
      rw [normTerm.eq_10 _ _ _ (by intro _ h; cases h), normTerm.eq_10 _ _ _ (by intro _ h; cases h)]
      exact Sim.err' _ _ _
theorem sim_normTerms (hρ : RhoInj ρ) : ∀ {σ ts us}, AlphaTerms ρ σ ts us → ∀ (β : List (String × String × Nat)) (E : NEnv),
    σ = sigOf β → E.binders = bindL β → Sim ρ (normTerms E ts) (normTerms { E with binders := bindR β } us)
  | _, _, _, .nil, β, E, hσ, hE => by simp only [normTerms]; exact Sim.pure' _
  | _, _, _, .cons h hs, β, E, hσ, hE => by
    simp only [normTerms]
    exact Sim.bind' (sim_normTerm hρ h β E hσ hE) fun _ =>
      Sim.bind' (sim_normTerms hρ hs β E hσ hE) fun _ => Sim.pure' _
end

theorem alphaTerm_underscore {σ : List (String × String)} {t u : Elpi.Host.Ast.Term} (h : AlphaTerm ρ σ t u) :
    (t = .var "_" ↔ u = .var "_") := by
  cases h <;> simp_all

theorem sim_normSlot (hρ : RhoInj ρ) {β : List (String × String × Nat)} {E : NEnv} (hE : E.binders = bindL β)
    (o : Bool) {t u : Elpi.Host.Ast.Term} (h : AlphaTerm ρ (sigOf β) t u) :
    Sim ρ (normSlot E o t) (normSlot { E with binders := bindR β } o u) := by
  by_cases ht : t = .var "_"
  · have hu := (alphaTerm_underscore h).1 ht
    subst ht hu
    simp only [normSlot]; exact Sim.pure' _
  · have hu : ¬ u = .var "_" := fun e => ht ((alphaTerm_underscore h).2 e)
    rw [normSlot.eq_2 _ _ _ ht, normSlot.eq_2 _ _ _ hu]
    refine Sim.bind' (sim_normTerm hρ h β E rfl hE) fun r => ?_
    simp only [NEnv.err_binders]
    cases r <;> dsimp only
    all_goals first | exact Sim.pure' _ | exact Sim.err' _ _ _ | exact Sim.ite' (fun _ => Sim.pure' _) fun _ => Sim.err' _ _ _

theorem sim_normShape (hρ : RhoInj ρ) {β : List (String × String × Nat)} {E : NEnv} (hE : E.binders = bindL β)
    {t u : Elpi.Host.Ast.Term} (h : AlphaTerm ρ (sigOf β) t u) :
    Sim ρ (normShape E t) (normShape { E with binders := bindR β } u) := by
  by_cases ht : t = .var "_"
  · have hu := (alphaTerm_underscore h).1 ht
    subst ht hu
    simp only [normShape]; exact Sim.pure' _
  · have hu : ¬ u = .var "_" := fun e => ht ((alphaTerm_underscore h).2 e)
    rw [normShape.eq_2 _ _ ht, normShape.eq_2 _ _ hu]
    refine Sim.bind' (sim_normTerm hρ h β E rfl hE) fun r => ?_
    simp only [NEnv.err_binders]
    cases r <;> dsimp only
    all_goals first | exact Sim.err' _ _ _ |
      exact Sim.ite' (fun _ => Sim.pure' _) fun _ => Sim.ite' (fun _ => Sim.pure' _) fun _ => Sim.err' _ _ _

theorem Sim.mkCall' (E : NEnv) (n p args) : Sim ρ (mkCall E n p args) (mkCall E n p args) := by
  unfold mkCall
  refine Sim.ite' (fun _ => Sim.err' _ _ _) fun _ => ?_
  split
  · exact Sim.ite' (fun _ => Sim.pure' _) fun _ => Sim.err' _ _ _
  · exact Sim.pure' _

theorem sim_headPred {β : List (String × String × Nat)} {E : NEnv} (hE : E.binders = bindL β)
    (ad : Bool) {a b : String} (h : sameName (sigOf β) a b) (k : Nat) :
    Sim ρ (headPred E ad a k) (headPred { E with binders := bindR β } ad b k) := by
  obtain ⟨hl, hn⟩ := sameName_lookup h
  unfold headPred
  simp only [hE, NEnv.err_binders, resolveName_binders, addLocal_binders] at hl hn ⊢
  rw [← hl]
  cases hlk : List.lookup a (bindL β) with
  | some t => exact Sim.err' _ _ _
  | none =>
    cases hn hlk
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    refine Sim.ite' (fun _ => Sim.pure' _) fun _ => Sim.ite' (fun _ => Sim.err' _ _ _) fun _ => ?_
    refine Sim.bind' (Sim.resolveName' _ _) fun r => ?_
    cases r <;> dsimp only
    · exact Sim.addLocal' _ _
    · exact Sim.err' _ _ _

theorem callPred_app (E : NEnv) (k : Nat) (a : String) (as : List Elpi.Host.Ast.Term) :
    callPred E k (.app (.const a) as) =
      if (List.lookup a E.binders).isSome then E.err .unsupportedConstruct "q.call of a variable or compound predicate"
      else if a = "metastrudel.ref" then
        (match as with
         | [.str s] => match parseRefText s with
           | some x => pure x
           | none => E.err .badValue "metastrudel.ref needs 32 lowercase hex digits"
         | _ => E.err .unsupportedConstruct "q.call of a variable or compound predicate")
      else E.err .unsupportedConstruct "q.call of a variable or compound predicate" := by
  by_cases ha : a = "metastrudel.ref"
  · subst ha
    rcases as with _ | ⟨t, _ | ⟨t', rest⟩⟩
    · rw [callPred.eq_3 _ _ _ (by intro _ h; cases h) (by intro _ h; cases h)]; split <;> simp
    · cases t
      all_goals first
        | (rw [callPred.eq_1]; split <;> (try simp_all) <;> (cases parseRefText _ <;> rfl))
        | (rw [callPred.eq_3 _ _ _ (by intro _ h; cases h) (by intro _ h; cases h)]; split <;> simp)
    · rw [callPred.eq_3 _ _ _ (by intro _ h; cases h) (by intro _ h; cases h)]; split <;> simp
  · rw [callPred.eq_3 _ _ _ (by intro _ h; cases h; exact ha rfl) (by intro _ h; cases h)]
    split <;> simp

theorem sim_callPred {β : List (String × String × Nat)} {E : NEnv} (hE : E.binders = bindL β)
    (k : Nat) {t u : Elpi.Host.Ast.Term} (h : AlphaTerm ρ (sigOf β) t u) :
    Sim ρ (callPred E k t) (callPred { E with binders := bindR β } k u) := by
  cases h with
  | const hs =>
    obtain ⟨hl, hn⟩ := sameName_lookup hs
    rw [callPred.eq_2, callPred.eq_2]
    simp only [hE, NEnv.err_binders, resolveName_binders, addLocal_binders] at hl hn ⊢
    rw [← hl]
    cases hlk : List.lookup _ (bindL β) with
    | some t => exact Sim.err' _ _ _
    | none =>
      cases hn hlk
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      refine Sim.bind' (Sim.resolveName' _ _) fun r => ?_
      cases r <;> dsimp only
      · exact Sim.addLocal' _ _
      · exact Sim.pure' _
  | app hf hargs =>
    cases hf with
    | const hs =>
      obtain ⟨hl, hn⟩ := sameName_lookup hs
      rw [callPred_app, callPred_app]
      simp only [hE, NEnv.err_binders] at hl hn ⊢
      rw [← hl]
      cases hlk : List.lookup _ (bindL β) with
      | some t => exact Sim.err' _ _ _
      | none =>
        cases hn hlk
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        refine Sim.ite' (fun _ => ?_) fun _ => Sim.err' _ _ _
        rcases hargs with _ | ⟨h1, hr⟩
        · exact Sim.err' _ _ _
        · cases h1 <;> cases hr <;> dsimp only <;> try exact Sim.err' _ _ _
          cases parseRefText _ <;> dsimp only
          · exact Sim.err' _ _ _
          · exact Sim.pure' _
    | _ =>
      rw [callPred.eq_3 _ _ _ (by intro _ h; cases h) (by intro _ h; cases h),
        callPred.eq_3 _ _ _ (by intro _ h; cases h) (by intro _ h; cases h)]
      exact Sim.err' _ _ _
  | _ =>
    rw [callPred.eq_3 _ _ _ (by intro _ h; cases h) (by intro _ h; cases h),
      callPred.eq_3 _ _ _ (by intro _ h; cases h) (by intro _ h; cases h)]
    exact Sim.err' _ _ _

theorem boundAs_mem : ∀ (σ : List (String × String)) (a b : String), boundAs σ a b = true →
    (σ.map (·.1)).contains a = true ∧ (σ.map (·.2)).contains b = true
  | [], _, _, h => by simp [boundAs] at h
  | (x, y) :: σ, a, b, h => by
    simp only [boundAs] at h
    split at h
    · simp_all
    · have := boundAs_mem σ a b h; simp_all

theorem contains_map_fst (σ : List (String × String)) (a : String) :
    (σ.map (·.1)).contains a = σ.any (·.1 == a) := by
  induction σ with
  | nil => rfl
  | cons p σ ih => simp only [List.map_cons, List.contains_cons, List.any_cons, ih, BEq.comm]

theorem contains_map_snd (σ : List (String × String)) (a : String) :
    (σ.map (·.2)).contains a = σ.any (·.2 == a) := by
  induction σ with
  | nil => rfl
  | cons p σ ih => simp only [List.map_cons, List.contains_cons, List.any_cons, ih, BEq.comm]

theorem freeIn_mem (σ : List (String × String)) (a b : String) (h : freeIn σ a b = true) :
    (σ.map (·.1)).contains a = false ∧ (σ.map (·.2)).contains b = false := by
  simp only [freeIn, Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [contains_map_fst, contains_map_snd]; exact h

theorem sameName_mem {σ : List (String × String)} {a b : String} (h : sameName σ a b) :
    (σ.map (·.1)).contains a = (σ.map (·.2)).contains b ∧ ((σ.map (·.1)).contains a = false → a = b) := by
  rcases h with h | ⟨rfl, h⟩
  · have := boundAs_mem σ a b h; rw [this.1, this.2]; exact ⟨rfl, fun e => nomatch e⟩
  · have := freeIn_mem σ a a h; rw [this.1, this.2]; exact ⟨rfl, fun _ => rfl⟩

theorem AlphaHyps.append' {σ : List (String × String)} : ∀ {a b c d : List Elpi.Host.Ast.Hyp},
    AlphaHyps ρ σ a b → AlphaHyps ρ σ c d → AlphaHyps ρ σ (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons h g t, h2 => .cons h g (AlphaHyps.append' t h2)

mutual
theorem alpha_goalOfTerm : ∀ (f : Nat) {σ : List (String × String)} {t u : Elpi.Host.Ast.Term}, AlphaTerm ρ σ t u →
    AlphaGoal ρ σ (goalOfTerm (σ.map (·.1)) f t) (goalOfTerm (σ.map (·.2)) f u)
  | 0, _, _, _, h => by simp only [goalOfTerm]; exact .other h
  | f + 1, σ, _, _, h => by
    have h0 := h
    cases h with
    | const hs =>
      obtain ⟨hc, hn⟩ := sameName_mem hs
      simp only [goalOfTerm]
      rw [← hc]
      cases hca : (σ.map (·.1)).contains _ with
      | true => exact .call hs .nil
      | false =>
        cases hn hca
        simp only [Bool.false_eq_true, ite_false]
        split
        · exact .true
        · exact .fail
        · exact .cut
        · exact .call hs .nil
    | app hf hargs =>
      cases hf with
      | const hs =>
        obtain ⟨hc, hn⟩ := sameName_mem hs
        simp only [goalOfTerm]
        rw [← hc]
        cases hca : (σ.map (·.1)).contains _ with
        | true => exact .call hs hargs
        | false =>
          cases hn hca
          simp only [Bool.false_eq_true, ite_false]
          split <;> (try split)
          all_goals first
            | exact .conj (alpha_goalsOfTerms f hargs)
            | exact .call hs hargs
            | (rcases hargs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, hr⟩⟩⟩ <;> first
                | (cases h1 with | lam hb => exact .pi (alpha_goalOfTerm f hb))
                | (cases h1 with | lam hb => exact .sigma (alpha_goalOfTerm f hb))
                | exact .not (alpha_goalOfTerm f h1)
                | exact .disj (alpha_goalOfTerm f h1) (alpha_goalOfTerm f h2)
                | exact .impl (alpha_hypsOfTerm f h1) (alpha_goalOfTerm f h2)
                | exact .impl (alpha_hypsOfTerm f h2) (alpha_goalOfTerm f h1)
                | (exfalso; clear h0 hc hn hca hs; (try cases h1) <;> simp_all))
      | _ => simp only [goalOfTerm]; exact .other h0
    | _ => simp only [goalOfTerm]; exact .other h0
theorem alpha_goalsOfTerms : ∀ (f : Nat) {σ : List (String × String)} {ts us : List Elpi.Host.Ast.Term},
    AlphaTerms ρ σ ts us → AlphaGoals ρ σ (goalsOfTerms (σ.map (·.1)) f ts) (goalsOfTerms (σ.map (·.2)) f us)
  | 0, _, _, _, _ => by simp only [goalsOfTerms]; exact .nil
  | f + 1, _, _, _, .nil => by simp only [goalsOfTerms]; exact .nil
  | f + 1, _, _, _, .cons h hs => by
    simp only [goalsOfTerms]; exact .cons (alpha_goalOfTerm f h) (alpha_goalsOfTerms f hs)
theorem alpha_hypsOfTerm : ∀ (f : Nat) {σ : List (String × String)} {t u : Elpi.Host.Ast.Term}, AlphaTerm ρ σ t u →
    AlphaHyps ρ σ (hypsOfTerm (σ.map (·.1)) f t) (hypsOfTerm (σ.map (·.2)) f u)
  | 0, _, _, _, h => by simp only [hypsOfTerm]; exact .cons h .true .nil
  | f + 1, σ, _, _, h => by
    have h0 := h
    cases h with
    | const hs =>
      obtain ⟨hc, hn⟩ := sameName_mem hs
      simp only [hypsOfTerm]
      rw [← hc]
      cases hca : (σ.map (·.1)).contains _ with
      | true => simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]; exact .cons h0 .true .nil
      | false =>
        cases hn hca
        split
        · exact .nil
        · exact .cons h0 .true .nil
    | app hf hargs =>
      cases hf with
      | const hs =>
        obtain ⟨hc, hn⟩ := sameName_mem hs
        simp only [hypsOfTerm]
        rw [← hc]
        cases hca : (σ.map (·.1)).contains _ with
        | true => exact .cons h0 .true .nil
        | false =>
          cases hn hca
          simp only [Bool.false_eq_true, ite_false]
          split <;> (try split)
          all_goals first
            | exact alpha_hypsOfTerms f hargs
            | exact .cons h0 .true .nil
            | (rcases hargs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, hr⟩⟩⟩ <;> first
                | exact .cons h1 (alpha_goalOfTerm f h2) .nil
                | exact (alpha_hypsOfTerm f h1).append' (alpha_hypsOfTerm f h2)
                | (exfalso; clear h0 hc hn hca hs; (try cases h1) <;> simp_all))
      | _ => simp only [hypsOfTerm]; exact .cons h0 .true .nil
    | _ => simp only [hypsOfTerm]; exact .cons h0 .true .nil
theorem alpha_hypsOfTerms : ∀ (f : Nat) {σ : List (String × String)} {ts us : List Elpi.Host.Ast.Term},
    AlphaTerms ρ σ ts us → AlphaHyps ρ σ (hypsOfTerms (σ.map (·.1)) f ts) (hypsOfTerms (σ.map (·.2)) f us)
  | 0, _, _, _, _ => by simp only [hypsOfTerms]; exact .nil
  | f + 1, _, _, _, .nil => by simp only [hypsOfTerms]; exact .nil
  | f + 1, _, _, _, .cons h hs => by
    simp only [hypsOfTerms]; exact (alpha_hypsOfTerm f h).append' (alpha_hypsOfTerms f hs)
end

theorem AlphaTerms.length_eq {σ : List (String × String)} : ∀ {as bs : List Elpi.Host.Ast.Term},
    AlphaTerms ρ σ as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [AlphaTerms.length_eq t]

mutual
theorem alpha_astTermSize {σ : List (String × String)} : ∀ {t u : Elpi.Host.Ast.Term},
    AlphaTerm ρ σ t u → astTermSize t = astTermSize u
  | _, _, .anon | _, _, .var _ _ _ | _, _, .const _ | _, _, .int | _, _, .str | _, _, .float _ => by simp [astTermSize]
  | _, _, .app hf ha => by simp only [astTermSize, alpha_astTermSize hf, alpha_astTermSizeL ha]
  | _, _, .lam hb => by simp only [astTermSize, alpha_astTermSize hb]
theorem alpha_astTermSizeL {σ : List (String × String)} : ∀ {t u : List Elpi.Host.Ast.Term},
    AlphaTerms ρ σ t u → astTermSizeL t = astTermSizeL u
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp only [astTermSizeL, alpha_astTermSize h, alpha_astTermSizeL t]
end

mutual
theorem alpha_astGoalSize {σ : List (String × String)} : ∀ {g g' : Elpi.Host.Ast.Goal},
    AlphaGoal ρ σ g g' → astGoalSize g = astGoalSize g'
  | _, _, .true | _, _, .fail | _, _, .cut => rfl
  | _, _, .conj h => by simp only [astGoalSize, alpha_astGoalSizeL h]
  | _, _, .disj h1 h2 => by simp only [astGoalSize, alpha_astGoalSize h1, alpha_astGoalSize h2]
  | _, _, .not h | _, _, .pi h | _, _, .sigma h => by simp only [astGoalSize, alpha_astGoalSize h]
  | _, _, .impl hh h => by simp only [astGoalSize, alpha_astHypSizeL hh, alpha_astGoalSize h]
  | _, _, .call _ h | _, _, .builtin _ h => by simp only [astGoalSize, alpha_astTermSizeL h]
  | _, _, .other h => by simp only [astGoalSize, alpha_astTermSize h]
theorem alpha_astGoalSizeL {σ : List (String × String)} : ∀ {g g' : List Elpi.Host.Ast.Goal},
    AlphaGoals ρ σ g g' → astGoalSizeL g = astGoalSizeL g'
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp only [astGoalSizeL, alpha_astGoalSize h, alpha_astGoalSizeL t]
theorem alpha_astHypSizeL {σ : List (String × String)} : ∀ {g g' : List Elpi.Host.Ast.Hyp},
    AlphaHyps ρ σ g g' → astHypSizeL g = astHypSizeL g'
  | _, _, .nil => rfl
  | _, _, .cons h g t => by simp only [astHypSizeL, alpha_astTermSize h, alpha_astGoalSize g, alpha_astHypSizeL t]
end

theorem map_bindL (β : List (String × String × Nat)) : (bindL β).map (·.1) = (sigOf β).map (·.1) := by
  simp [bindL, sigOf]
theorem map_bindR (β : List (String × String × Nat)) : (bindR β).map (·.1) = (sigOf β).map (·.2) := by
  simp [bindR, sigOf]

theorem sim_callPred' {β : List (String × String × Nat)} {E : NEnv} (hE : E.binders = bindL β)
    {k k' : Nat} (hk : k = k') {t u : Elpi.Host.Ast.Term} (h : AlphaTerm ρ (sigOf β) t u) :
    Sim ρ (callPred E k t) (callPred { E with binders := bindR β } k' u) := hk ▸ sim_callPred hE k h

theorem Sim.addLocalLen' (E : NEnv) {n : String} {k k' : Nat} (hk : k = k') :
    Sim ρ (addLocal E (.pred n k)) (addLocal E (.pred n k')) := hk ▸ Sim.addLocal' E _

local macro "sim_step" : tactic => `(tactic| first
  | with_reducible exact Sim.pure' _
  | with_reducible exact Sim.err' _ _ _
  | with_reducible exact Sim.throw' _
  | with_reducible exact Sim.resolveName' _ _
  | with_reducible exact Sim.addLocal' _ _
  | with_reducible exact Sim.mkCall' _ _ _ _
  | with_reducible exact sim_normSlot ‹RhoInj _› ‹_ = bindL _› _ (by assumption)
  | with_reducible exact sim_normShape ‹RhoInj _› ‹_ = bindL _› (by assumption)
  | with_reducible exact sim_normTerm ‹RhoInj _› (by assumption) _ _ rfl ‹_ = bindL _›
  | with_reducible exact sim_normTerms ‹RhoInj _› (by assumption) _ _ rfl ‹_ = bindL _›
  | with_reducible exact sim_callPred ‹_ = bindL _› _ (by assumption)
  | with_reducible exact sim_callPred' ‹_ = bindL _› (AlphaTerms.length_eq (by assumption)) (by assumption)
  | with_reducible exact Sim.addLocalLen' _ (AlphaTerms.length_eq (by assumption))
  | with_reducible (refine Sim.ite' (fun _ => ?_) (fun _ => ?_))
  | with_reducible (refine Sim.bind' ?_ (fun _ => ?_)))

/-- The last alternative of `normCall`: a goal that is no reserved form. -/
def normCallOther (env : NEnv) (builtin : Bool) (n : String) (args : List Elpi.Host.Ast.Term) : NM (List Goal) := do
  let slot (o : Bool) := normSlot env o
  if builtin && !builtinSpelled n then env.err .unsupportedBuiltin n else
  if isTagged n then env.err .unsupportedConstruct s!"{n} in goal position" else
  match ← resolveName env n with
  | some (x, decl) =>
    match NameKind.of decl, args with
    | .atomType, [a] => do pure [.call 32898 [env.scope, ← normTerm env a, .const x]]
    | .atomType, _ => env.err .badArity n
    | .linkType, [s, o] => do
      let subject ← slot false s
      let object ← slot true o
      pure [.match_ (MatchPat.mk none none (some (.const x)) subject object true none)]
    | .linkType, _ => env.err .badArity n
    | _, _ => do mkCall env n x (← normTerms env args)
  | none => do
    let p ← addLocal env (.pred n args.length)
    pure [.call p (← normTerms env args)]

def Reserved (n : String) : Prop := n = "el" ∨ n = "q.atom" ∨ n = "q.match" ∨ n = "q.call" ∨ n = "|-"

theorem normCall_other (E : NEnv) (fuel : Nat) (b : Bool) {n : String} (hn : ¬ Reserved n)
    (args : List Elpi.Host.Ast.Term) :
    normCall E fuel b n args =
      if (List.lookup n E.binders).isSome then E.err .unsupportedConstruct "a goal headed by a bound variable"
      else normCallOther E b n args := by
  simp only [Reserved, not_or] at hn
  rw [normCall.eq_def]
  split
  · rfl
  · split <;> first | (exfalso; simp_all; done) | rfl

local macro "alpha_kill" : tactic => `(tactic|
  (exfalso
   rcases ‹AlphaTerms _ _ _ _› with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | ⟨h8, hr⟩⟩⟩⟩⟩⟩⟩⟩ <;>
     first | contradiction | solve_by_elim))

set_option maxHeartbeats 4000000 in
theorem sim_normCallOther (hρ : RhoInj ρ) {β : List (String × String × Nat)} {E : NEnv} (hE : E.binders = bindL β)
    (b : Bool) (n : String) {as bs : List Elpi.Host.Ast.Term} (hargs : AlphaTerms ρ (sigOf β) as bs) :
    Sim ρ (normCallOther E b n as) (normCallOther { E with binders := bindR β } b n bs) := by
  have hlen := hargs.length_eq
  unfold normCallOther
  simp only [NEnv.err_binders, resolveName_binders, addLocal_binders, mkCall_binders]
  refine Sim.ite' (fun _ => Sim.err' _ _ _) fun _ => Sim.ite' (fun _ => Sim.err' _ _ _) fun _ => ?_
  refine Sim.bind' (Sim.resolveName' _ _) fun r => ?_
  rcases r with _ | ⟨x, decl⟩
  · exact Sim.bind' (Sim.addLocalLen' _ hlen) fun _ => Sim.bind' (sim_normTerms hρ hargs β E rfl hE) fun _ => Sim.pure' _
  · dsimp only
    cases NameKind.of decl <;> split <;> (try split)
    all_goals first
      | (clear hlen; alpha_kill; done)
      | skip
    all_goals (repeat (cases ‹AlphaTerms _ _ (_ :: _) _›)) <;> (repeat sim_step)

set_option maxHeartbeats 4000000 in
theorem sim_normCall (hρ : RhoInj ρ) {fuel : Nat}
    (ih : ∀ f', fuel = f' + 1 → ∀ (β : List (String × String × Nat)) (E : NEnv) (g g' : Elpi.Host.Ast.Goal),
      E.binders = bindL β → AlphaGoal ρ (sigOf β) g g' →
      Sim ρ (normGoal E f' g) (normGoal { E with binders := bindR β } f' g'))
    {β : List (String × String × Nat)} {E : NEnv} (hE : E.binders = bindL β) (b : Bool) {n n' : String}
    (hs : sameName (sigOf β) n n') {as bs : List Elpi.Host.Ast.Term} (hargs : AlphaTerms ρ (sigOf β) as bs) :
    Sim ρ (normCall E fuel b n as) (normCall { E with binders := bindR β } fuel b n' bs) := by
  obtain ⟨hl, hn⟩ := sameName_lookup hs
  have hlen := hargs.length_eq
  cases hlk : List.lookup n (bindL β) with
  | some t =>
    rw [normCall.eq_def, normCall.eq_def]
    simp only [hE, ← hl, hlk, NEnv.err_binders, Option.isSome_some, ite_true]
    exact Sim.err' _ _ _
  | none =>
  cases hn hlk
  clear hn hs
  by_cases hres : Reserved n
  case neg =>
    rw [normCall_other _ _ _ hres, normCall_other _ _ _ hres]
    simp only [hE, ← hl, hlk, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact sim_normCallOther hρ hE b n hargs
  case pos =>
  have hl' : List.lookup n (bindR β) = none := hl ▸ hlk
  clear hl
  rcases hres with rfl | rfl | rfl | rfl | rfl
  rotate_left 3
  · rcases hargs with _ | ⟨h1, hr⟩ <;>
    simp only [normCall, hE, hlk, hl', Option.isSome_none, Bool.false_eq_true, ite_false, NEnv.err_binders,
      mkCall_binders]
    · exact Sim.err' _ _ _
    · exact Sim.bind' (sim_callPred' hE hr.length_eq h1) fun _ =>
        Sim.bind' (sim_normTerms hρ hr β E rfl hE) fun _ => Sim.mkCall' _ _ _ _
  all_goals
    rcases hargs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | ⟨h8, hr⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [normCall, hE, hlk, hl', Option.isSome_none, Bool.false_eq_true, ite_false, NEnv.err_binders] <;>
    (repeat sim_step)
  -- `M |- G`
  rename_i x
  rcases x with _ | s
  · exact Sim.err' _ _ _
  · cases fuel with
    | zero => exact Sim.err' _ _ _
    | succ f =>
      dsimp only
      rw [map_bindL, map_bindR, alpha_astTermSize h2]
      refine Sim.bind' ?_ fun _ => Sim.pure' _
      exact ih f rfl β { E with binders := bindL β, scope := match s with
        | Slot.var i => Term.var i
        | Slot.const x => Term.const x
        | Slot.val v => Term.val v } _ _ rfl (alpha_goalOfTerm _ h2)

theorem sim_headPred' {β : List (String × String × Nat)} {E : NEnv} (hE : E.binders = bindL β)
    (ad : Bool) {a b : String} (h : sameName (sigOf β) a b) {k k' : Nat} (hk : k = k') :
    Sim ρ (headPred E ad a k) (headPred { E with binders := bindR β } ad b k') := hk ▸ sim_headPred hE ad h k

theorem Sim.err_bind' {α β} (E : NEnv) (c d) (k₁ k₂ : α → NM β) : Sim ρ (E.err c d >>= k₁) (E.err c d >>= k₂) :=
  fun _ _ _ => rfl

def GoalSim (ρ : List (String × String)) (f : Nat) : Prop :=
  (∀ (β : List (String × String × Nat)) (E : NEnv) (g g' : Elpi.Host.Ast.Goal), E.binders = bindL β →
    AlphaGoal ρ (sigOf β) g g' → Sim ρ (normGoal E f g) (normGoal { E with binders := bindR β } f g')) ∧
  (∀ (β : List (String × String × Nat)) (E : NEnv) (g g' : List Elpi.Host.Ast.Goal), E.binders = bindL β →
    AlphaGoals ρ (sigOf β) g g' → Sim ρ (normGoals E f g) (normGoals { E with binders := bindR β } f g')) ∧
  (∀ (β : List (String × String × Nat)) (E : NEnv) (g g' : List Elpi.Host.Ast.Hyp), E.binders = bindL β →
    AlphaHyps ρ (sigOf β) g g' → Sim ρ (normHyps E f g) (normHyps { E with binders := bindR β } f g'))

theorem goalSim (hρ : RhoInj ρ) : ∀ f, GoalSim ρ f
  | 0 => ⟨fun _ _ _ _ _ _ => by simp only [normGoal, NEnv.err_binders]; exact Sim.err' _ _ _,
          fun _ _ _ _ _ _ => by simp only [normGoals, NEnv.err_binders]; exact Sim.err' _ _ _,
          fun _ _ _ _ _ _ => by simp only [normHyps, NEnv.err_binders]; exact Sim.err' _ _ _⟩
  | f + 1 => by
    have ih := goalSim hρ f
    have ihc : ∀ f', f = f' + 1 → ∀ (β : List (String × String × Nat)) (E : NEnv) (g g' : Elpi.Host.Ast.Goal),
        E.binders = bindL β → AlphaGoal ρ (sigOf β) g g' →
        Sim ρ (normGoal E f' g) (normGoal { E with binders := bindR β } f' g') := by
      intro f' hf
      have : f' < f + 1 := by omega
      exact (goalSim hρ f').1
    refine ⟨fun β E g g' hE h => ?_, fun β E g g' hE h => ?_, fun β E g g' hE h => ?_⟩
    · cases h with
      | true | fail | cut => simp only [normGoal]; exact Sim.pure' _
      | conj hs => simp only [normGoal]; exact ih.2.1 β E _ _ hE hs
      | disj h1 h2 =>
        simp only [normGoal]
        exact Sim.bind' (ih.1 β E _ _ hE h1) fun _ => Sim.bind' (ih.1 β E _ _ hE h2) fun _ => Sim.pure' _
      | not h1 =>
        simp only [normGoal]
        exact Sim.bind' (ih.1 β E _ _ hE h1) fun _ => Sim.pure' _
      | pi hb =>
        simp only [normGoal]
        refine Sim.bind' (Sim.freshVar' _ _) fun t => ?_
        rw [bind_binders E β _ _ t]
        exact Sim.bind' (ih.1 _ _ _ _ (by simp [NEnv.bind, hE]) hb) fun _ => Sim.pure' _
      | sigma hb =>
        simp only [normGoal]
        refine Sim.bind' (Sim.freshVar' _ _) fun t => ?_
        rw [bind_binders E β _ _ t]
        exact Sim.bind' (ih.1 _ _ _ _ (by simp [NEnv.bind, hE]) hb) fun _ => Sim.pure' _
      | impl hh hb =>
        simp only [normGoal]
        exact Sim.bind' (ih.2.2 β E _ _ hE hh) fun _ => Sim.bind' (ih.1 β E _ _ hE hb) fun _ => Sim.pure' _
      | call hs hargs =>
        simp only [normGoal]
        exact sim_normCall hρ ihc hE false hs hargs
      | builtin hs hargs =>
        simp only [normGoal]
        exact sim_normCall hρ ihc hE true hs hargs
      | other _ =>
        simp only [normGoal, NEnv.err_binders]; exact Sim.err' _ _ _
    · cases h with
      | nil => simp only [normGoals]; exact Sim.pure' _
      | cons h1 hs =>
        simp only [normGoals]
        exact Sim.bind' (ih.1 β E _ _ hE h1) fun _ => Sim.bind' (ih.2.1 β E _ _ hE hs) fun _ => Sim.pure' _
    · cases h with
      | nil => simp only [normHyps]; exact Sim.pure' _
      | cons hk hb hs =>
        rename_i k _ _ _ _
        have hk0 := hk
        cases hk with
        | const hn =>
          simp only [normHyps, headParts, pure_bind]
          exact Sim.bind' (sim_headPred' hE false hn rfl) fun _ =>
            Sim.bind' (sim_normTerms hρ .nil β E rfl hE) fun _ =>
            Sim.bind' (ih.1 β E _ _ hE hb) fun _ => Sim.bind' (ih.2.2 β E _ _ hE hs) fun _ => Sim.pure' _
        | app hf hargs =>
          cases hf with
          | const hn =>
            simp only [normHyps, headParts, pure_bind]
            exact Sim.bind' (sim_headPred' hE false hn hargs.length_eq) fun _ =>
              Sim.bind' (sim_normTerms hρ hargs β E rfl hE) fun _ =>
              Sim.bind' (ih.1 β E _ _ hE hb) fun _ => Sim.bind' (ih.2.2 β E _ _ hE hs) fun _ => Sim.pure' _
          | _ =>
            simp only [normHyps]
            rw [headParts.eq_3 _ _ (by intro _ h; cases h) (by intro _ _ h; cases h),
              headParts.eq_3 _ _ (by intro _ h; cases h) (by intro _ _ h; cases h)]
            simp only [NEnv.err_binders]
            exact Sim.err_bind' _ _ _ _ _
        | _ =>
          simp only [normHyps]
          rw [headParts.eq_3 _ _ (by intro _ h; cases h) (by intro _ _ h; cases h),
            headParts.eq_3 _ _ (by intro _ h; cases h) (by intro _ _ h; cases h)]
          simp only [NEnv.err_binders]
          exact Sim.err_bind' _ _ _ _ _
termination_by f => f

theorem nodup_fst_inj : ∀ {ρ : List (String × String)}, (ρ.map (·.1)).Nodup →
    ∀ {a b b'}, (a, b) ∈ ρ → (a, b') ∈ ρ → b = b'
  | [], _, _, _, _, h, _ => nomatch h
  | (x, y) :: ρ, hn, a, b, b', h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | h1 <;> rcases h2 with ⟨h2a, rfl⟩ | h2
    · rfl
    · exact absurd (List.mem_map.2 ⟨_, h2, rfl⟩) hn.1
    · subst h2a; exact absurd (List.mem_map.2 ⟨_, h1, rfl⟩) hn.1
    · exact nodup_fst_inj hn.2 h1 h2

theorem nodup_snd_inj : ∀ {ρ : List (String × String)}, (ρ.map (·.2)).Nodup →
    ∀ {a a' b}, (a, b) ∈ ρ → (a', b) ∈ ρ → a = a'
  | [], _, _, _, _, h, _ => nomatch h
  | (x, y) :: ρ, hn, a, a', b, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | h1 <;> rcases h2 with ⟨rfl, h2b⟩ | h2
    · rfl
    · exact absurd (List.mem_map.2 ⟨_, h2, rfl⟩) hn.1
    · subst h2b; exact absurd (List.mem_map.2 ⟨_, h1, rfl⟩) hn.1
    · exact nodup_snd_inj hn.2 h1 h2

theorem rhoInj_of_nodup {ρ : List (String × String)} (h1 : (ρ.map (·.1)).Nodup) (h2 : (ρ.map (·.2)).Nodup) :
    RhoInj ρ := by
  intro a b a' b' ha hb
  constructor
  · rintro rfl; exact nodup_fst_inj h1 ha hb
  · rintro rfl; exact nodup_snd_inj h2 ha hb

/-! ### Clauses and programs: results agree up to the hints -/

def ResRelR {α} (ρ : List (String × String)) (r : α → α → Prop) :
    Except CodecError (α × NState) → Except CodecError (α × NState) → Prop
  | .ok (a, s), .ok (b, t) => r a b ∧ StRel ρ s t
  | .error e, .error e' => e = e'
  | _, _ => False

def SimR {α} (ρ : List (String × String)) (r : α → α → Prop) (m₁ m₂ : NM α) : Prop :=
  ∀ s t, StRel ρ s t → ResRelR ρ r (m₁.run s) (m₂.run t)

theorem SimR.bind' {α β} {r : β → β → Prop} {m₁ m₂ : NM α} {k₁ k₂ : α → NM β} (hm : Sim ρ m₁ m₂)
    (hk : ∀ a, SimR ρ r (k₁ a) (k₂ a)) : SimR ρ r (m₁ >>= k₁) (m₂ >>= k₂) := by
  intro s t h
  have := hm s t h
  simp only [StateT.run_bind]
  revert this
  rcases m₁.run s with e | ⟨a, s'⟩ <;> rcases m₂.run t with e' | ⟨b, t'⟩ <;> intro hr
  · exact hr
  · exact hr.elim
  · exact hr.elim
  · obtain ⟨rfl, hst⟩ := hr
    exact hk a s' t' hst

theorem SimR.err_bind' {α β} {r : β → β → Prop} (E : NEnv) (c d) (k₁ k₂ : α → NM β) :
    SimR ρ r (E.err c d >>= k₁) (E.err c d >>= k₂) := fun _ _ _ => rfl

theorem SimR.canon (C : Clause) :
    SimR ρ (fun x y => x.1 = y.1) (do let st ← get; pure (canonClause st.display C))
      (do let st ← get; pure (canonClause st.display C)) := by
  intro s t h
  exact ⟨rfl, h⟩

def ResL {α} (r : α → α → Prop) : Except CodecError (α × NState) → Except CodecError (α × NState) → Prop
  | .ok (a, s), .ok (b, t) => r a b ∧ s.locals = t.locals
  | .error e, .error e' => e = e'
  | _, _ => False

def SimL {α} (r : α → α → Prop) (m₁ m₂ : NM α) : Prop :=
  ∀ s t, s.locals = t.locals → ResL r (m₁.run s) (m₂.run t)

theorem SimL.reset {α} {r : α → α → Prop} {k₁ k₂ : NM α}
    (hk : SimR ρ r k₁ k₂) :
    SimL r (modify (fun s : NState => { s with names := [], next := 0, display := [] }) >>= fun _ => k₁)
      (modify (fun s : NState => { s with names := [], next := 0, display := [] }) >>= fun _ => k₂) := by
  intro s t hloc
  have := hk { s with names := [], next := 0, display := [] } { t with names := [], next := 0, display := [] }
    ⟨rfl, hloc, fun _ _ _ => rfl⟩
  have e1 : (modify (fun s : NState => { s with names := [], next := 0, display := [] }) >>= fun _ => k₁).run s =
    k₁.run { s with names := [], next := 0, display := [] } := rfl
  have e2 : (modify (fun s : NState => { s with names := [], next := 0, display := [] }) >>= fun _ => k₂).run t =
    k₂.run { t with names := [], next := 0, display := [] } := rfl
  rw [e1, e2]
  revert this
  generalize k₁.run _ = x; generalize k₂.run _ = y
  rcases x with e | ⟨a, s'⟩ <;> rcases y with e' | ⟨b, t'⟩ <;> intro hr
  · exact hr
  · exact hr.elim
  · exact hr.elim
  · exact ⟨hr.1, hr.2.2.1⟩

theorem SimL.err' {α} {r : α → α → Prop} (E : NEnv) (c d) : SimL r (E.err c d : NM α) (E.err c d) :=
  fun _ _ _ => rfl

theorem sim_normClause {H : Bytes → Bytes} {N : NameTable} {h : Id} (ad : Bool) {c d : Elpi.Host.Ast.Clause}
    (hcd : AlphaClause c d) :
    SimL (fun x y => x.1 = y.1) (normClause H N h ad c) (normClause H N h ad d) := by
  obtain ⟨_, hname, hpos, ρ, hn1, hn2, hhead, hbody⟩ := hcd
  have hρ := rhoInj_of_nodup hn1 hn2
  unfold normClause
  rw [hname, hpos]
  by_cases hc : d.name?.isSome = true
  · simp only [hc, ite_true]; exact SimL.err' _ _ _
  · simp only [hc, Bool.false_eq_true, ite_false]
    refine SimL.reset (ρ := ρ) ?_
    have hfuel := alpha_astGoalSize hbody
    rw [hfuel]
    have hg := (goalSim hρ (4 * astGoalSize d.body + 16)).1 [] { H := H, N := N, h := h, pos := d.pos } _ _ rfl hbody
    revert hhead hg
    generalize c.head = ch; generalize d.head = dh
    intro hhead hg
    cases hhead with
    | const hs =>
      simp only [headParts, pure_bind]
      exact SimR.bind' (sim_headPred' (β := []) rfl ad hs rfl) fun _ =>
        SimR.bind' (sim_normTerms hρ .nil [] _ rfl rfl) fun _ => SimR.bind' hg fun _ => SimR.canon _
    | app hf hargs =>
      cases hf with
      | const hs =>
        simp only [headParts, pure_bind]
        exact SimR.bind' (sim_headPred' (β := []) rfl ad hs hargs.length_eq) fun _ =>
          SimR.bind' (sim_normTerms hρ hargs [] _ rfl rfl) fun _ => SimR.bind' hg fun _ => SimR.canon _
      | _ => first | exact SimR.err_bind' _ _ _ _ _ | (simp only [headParts]; exact SimR.err_bind' _ _ _ _ _)
    | _ => first | exact SimR.err_bind' _ _ _ _ _ | (simp only [headParts]; exact SimR.err_bind' _ _ _ _ _)

theorem SimL.bind' {α β} {r₁ : α → α → Prop} {r₂ : β → β → Prop} {m₁ m₂ : NM α} {k₁ k₂ : α → NM β}
    (hm : SimL r₁ m₁ m₂) (hk : ∀ a b, r₁ a b → SimL r₂ (k₁ a) (k₂ b)) : SimL r₂ (m₁ >>= k₁) (m₂ >>= k₂) := by
  intro s t h
  have := hm s t h
  simp only [StateT.run_bind]
  revert this
  rcases m₁.run s with e | ⟨a, s'⟩ <;> rcases m₂.run t with e' | ⟨b, t'⟩ <;> intro hr
  · exact hr
  · exact hr.elim
  · exact hr.elim
  · exact hk a b hr.1 s' t' hr.2

theorem SimL.pure' {α} {r : α → α → Prop} {a b : α} (hab : r a b) : SimL r (pure a) (pure b) :=
  fun _ _ h => ⟨hab, h⟩

theorem sim_normClauses {H : Bytes → Bytes} {N : NameTable} {h : Id} (ad : Bool) :
    ∀ (cs ds : List Elpi.Host.Ast.Clause), cs.length = ds.length → (∀ p ∈ cs.zip ds, AlphaClause p.1 p.2) →
    SimL (fun xs ys => xs.map (·.1) = ys.map (·.1)) (cs.mapM (normClause H N h ad)) (ds.mapM (normClause H N h ad))
  | [], [], _, _ => SimL.pure' rfl
  | [], _ :: _, hl, _ => nomatch hl
  | _ :: _, [], hl, _ => nomatch hl
  | c :: cs, d :: ds, hl, hz => by
    rw [List.mapM_cons, List.mapM_cons]
    refine SimL.bind' (sim_normClause ad (hz (c, d) (by simp))) fun a b hab => ?_
    refine SimL.bind' (sim_normClauses ad cs ds (by simpa using hl) (fun p hp => hz p (by simp [hp])))
      fun xs ys hxy => SimL.pure' ?_
    simp [hab, hxy]

theorem finish_map {H : Bytes → Bytes} {h : Id} (locals : List (Id × Local)) {ps₁ ps₂ : List (Clause × String)}
    (hp : ps₁.map (·.1) = ps₂.map (·.1)) :
    (finish H h locals ps₁).map (fun (q, ls, _) => encode H h q ls) =
      (finish H h locals ps₂).map (fun (q, ls, _) => encode H h q ls) := by
  unfold finish
  simp only [hp]
  split <;> rfl

end AlphaProof

-- @tg: verifies:: [[openspec:query-codec#Alpha-normal form]] {level: proof}
/-- Alpha-equivalent programs normalise to the same encoding, or fail alike.
The proof is a simulation of the two walks, with the states related by `ρ`
(named variables), equal counters and equal locals (`sim_normClauses`). -/
theorem encode_alpha {H : Bytes → Bytes} {N : NameTable} {h : Id} {a₁ a₂ : Elpi.Host.Ast.Program} :
    AlphaEq a₁ a₂ →
    (normalize H N h a₁).map (fun (q, ls, _) => encode H h q ls) =
      (normalize H N h a₂).map (fun (q, ls, _) => encode H h q ls) := by
  rintro ⟨hk, ht, hp, hacc, hsz, hz⟩
  have hce : a₁.clauses.isEmpty = a₂.clauses.isEmpty := by simp [Array.isEmpty, hsz]
  have hm := sim_normClauses (H := H) (N := N) (h := h) (a₁.clauses.size == 1) a₁.clauses.toList a₂.clauses.toList
    (by simp [hsz]) hz {} {} rfl
  unfold normalize
  rw [hk, ht, hp, hacc, hce]
  rw [hsz] at hm ⊢
  split
  · rfl
  · split
    · rfl
    · dsimp only
      revert hm
      generalize StateT.run (a₁.clauses.toList.mapM (normClause H N h (a₂.clauses.size == 1))) {} = x
      generalize StateT.run (a₂.clauses.toList.mapM (normClause H N h (a₂.clauses.size == 1))) {} = y
      intro hm
      rcases x with e | ⟨ps, s⟩ <;> rcases y with e' | ⟨ps', t⟩
      · cases hm; rfl
      · exact hm.elim
      · exact hm.elim
      · obtain ⟨hps, hloc⟩ := hm
        dsimp only
        rw [hloc]
        exact finish_map _ hps

end Metastrudel.Query
