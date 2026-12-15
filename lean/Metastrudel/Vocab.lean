import Metastrudel.Prelude

/-!
# The shipped `q:` vocabulary

The 141 Elements of [[kernel-invariants#^q-vocab-table]] (design D1 of the
query codec): 21 atom types, 25 link types, 21 `q:Builtin` atoms, 14 `sub_of`
Links, 41 key marks and 19 `card` Links, with fixed ids in `[2^15, 2^16)`.
Every one has home Root and the prelude's intervals. The ids are append-only
([[openspec:query-codec#Shipped ids are append-only]]): an id is never reused
or reassigned, and a new Element takes an id from the free part of the range.
`metastrudel-ref` writes `testvectors/v1/q-vocab.json` from this file, and the
Rust table is generated from that file.
-/
namespace Metastrudel
namespace Q

def Library : Id := 32768
def Program : Id := 32769
def Clause : Id := 32770
def Match : Id := 32771
def Call : Id := 32772
def Var : Id := 32773
def Const : Id := 32774
def App : Id := 32775
def Lam : Id := 32776
def And : Id := 32777
def Or : Id := 32778
def Not : Id := 32779
def Pi : Id := 32780
def Sigma : Id := 32781
def Hyp : Id := 32782
def Within : Id := 32783
def Pred : Id := 32784
def Sym : Id := 32785
def Builtin : Id := 32786
def Name : Id := 32787
def HypClause : Id := 32788

def clause : Id := 32800
def head : Id := 32801
def body : Id := 32802
def assume : Id := 32803
def id_ : Id := 32804
def home_ : Id := 32805
def type_ : Id := 32806
def isa : Id := 32807
def subject : Id := 32808
def object : Id := 32809
def shape : Id := 32810
def pred : Id := 32811
def arg : Id := 32812
def fun_ : Id := 32813
def target : Id := 32814
def binder : Id := 32815
def term : Id := 32816
def left : Id := 32817
def right : Id := 32818
def scope : Id := 32819
def pos : Id := 32820
def index : Id := 32821
def symbol : Id := 32822
def arity : Id := 32823
def hints : Id := 32824

end Q

/-- A shipped atom: home Root, the prelude's intervals. -/
def shippedAtom (id type : Id) : Element := ⟨id, P.Root, type, none, Interval.always, preludeTx⟩
/-- A shipped Link from `s` to the element `o`. -/
def shippedLink (id type s o : Id) : Element := ⟨id, P.Root, type, some (s, .ref o), Interval.always, preludeTx⟩
/-- A shipped `card` Link on the mark `m`, with a `min..max` Str of ASCII bytes. -/
def shippedCard (id m : Id) (bytes : List UInt8) : Element :=
  ⟨id, P.Root, P.card, some (m, .val (.str bytes)), Interval.always, preludeTx⟩

-- @tg: implements:: [[openspec:query-codec#Shipped q: vocabulary]]
-- @tg: implements:: [[openspec:query-codec#Stored-query validity]]
/-- The shipped `q:` vocabulary, in id order within each group. -/
def qVocab : List Element :=
  ([Q.Library, Q.Program, Q.Clause, Q.Match, Q.Call, Q.Var, Q.Const, Q.App, Q.Lam, Q.And, Q.Or, Q.Not, Q.Pi, Q.Sigma, Q.Hyp, Q.Within, Q.Pred, Q.Sym, Q.Builtin, Q.Name, Q.HypClause].map fun i => shippedAtom i P.Type_) ++
  ([Q.clause, Q.head, Q.body, Q.assume, Q.id_, Q.home_, Q.type_, Q.isa, Q.subject, Q.object, Q.shape, Q.pred, Q.arg, Q.fun_, Q.target, Q.binder, Q.term, Q.left, Q.right, Q.scope, Q.pos, Q.index, Q.symbol, Q.arity, Q.hints].map fun i =>
      shippedAtom i (if [Q.pos, Q.index, Q.symbol, Q.arity, Q.hints].contains i then P.Attribute else P.LinkType)) ++
  ((List.range 21).map fun i => shippedAtom (Id.mk (32896 + i)) Q.Builtin) ++
  [shippedLink 33024 P.sub_of Q.Library P.Context,
   shippedLink 33025 P.sub_of Q.Program P.Context,
   shippedLink 33026 P.sub_of Q.Clause P.Context,
   shippedLink 33027 P.sub_of Q.And P.Context,
   shippedLink 33028 P.sub_of Q.Not P.Context,
   shippedLink 33029 P.sub_of Q.Pi P.Context,
   shippedLink 33030 P.sub_of Q.Sigma P.Context,
   shippedLink 33031 P.sub_of Q.Hyp P.Context,
   shippedLink 33032 P.sub_of Q.Within P.Context,
   shippedLink 33033 P.sub_of Q.clause P.Membership,
   shippedLink 33034 P.sub_of Q.head P.Membership,
   shippedLink 33035 P.sub_of Q.body P.Membership,
   shippedLink 33036 P.sub_of Q.assume P.Membership,
   shippedLink 33037 P.sub_of Q.HypClause P.Context] ++
  [shippedLink 33088 P.key Q.Program Q.clause,
   shippedLink 33089 P.key Q.Clause Q.head,
   shippedLink 33090 P.key Q.Clause Q.body,
   shippedLink 33091 P.key Q.Match Q.id_,
   shippedLink 33092 P.key Q.Match Q.home_,
   shippedLink 33093 P.key Q.Match Q.type_,
   shippedLink 33094 P.key Q.Match Q.isa,
   shippedLink 33095 P.key Q.Match Q.subject,
   shippedLink 33096 P.key Q.Match Q.object,
   shippedLink 33097 P.key Q.Match Q.shape,
   shippedLink 33098 P.key Q.Call Q.pred,
   shippedLink 33099 P.key Q.Call Q.arg,
   shippedLink 33100 P.key Q.App Q.fun_,
   shippedLink 33101 P.key Q.App Q.arg,
   shippedLink 33102 P.key Q.Var Q.index,
   shippedLink 33103 P.key Q.Const Q.target,
   shippedLink 33104 P.key Q.Lam Q.binder,
   shippedLink 33105 P.key Q.Lam Q.term,
   shippedLink 33106 P.key Q.And Q.body,
   shippedLink 33107 P.key Q.Or Q.left,
   shippedLink 33108 P.key Q.Or Q.right,
   shippedLink 33109 P.key Q.Not Q.body,
   shippedLink 33110 P.key Q.Pi Q.binder,
   shippedLink 33111 P.key Q.Pi Q.body,
   shippedLink 33112 P.key Q.Sigma Q.binder,
   shippedLink 33113 P.key Q.Sigma Q.body,
   shippedLink 33114 P.key Q.Hyp Q.assume,
   shippedLink 33115 P.key Q.Hyp Q.body,
   shippedLink 33116 P.key Q.Within Q.scope,
   shippedLink 33117 P.key Q.Within Q.body,
   shippedLink 33118 P.key Q.Pred Q.symbol,
   shippedLink 33119 P.key Q.Pred Q.arity,
   shippedLink 33120 P.key Q.Sym Q.symbol,
   shippedLink 33121 P.key Q.clause Q.pos,
   shippedLink 33122 P.key Q.body Q.pos,
   shippedLink 33123 P.key Q.arg Q.pos,
   shippedLink 33124 P.key Q.assume Q.pos,
   shippedLink 33125 P.key Q.Name Q.symbol,
   shippedLink 33126 P.key Q.Name Q.target,
   shippedLink 33127 P.key Q.HypClause Q.head,
   shippedLink 33128 P.key Q.HypClause Q.body] ++
  [shippedCard 33152 33088 [48, 46, 46, 42],
   shippedCard 33153 33090 [48, 46, 46, 42],
   shippedCard 33154 33091 [48, 46, 46, 49],
   shippedCard 33155 33092 [48, 46, 46, 49],
   shippedCard 33156 33093 [48, 46, 46, 49],
   shippedCard 33157 33094 [48, 46, 46, 49],
   shippedCard 33158 33095 [48, 46, 46, 49],
   shippedCard 33159 33096 [48, 46, 46, 49],
   shippedCard 33160 33097 [48, 46, 46, 49],
   shippedCard 33161 33099 [48, 46, 46, 42],
   shippedCard 33162 33101 [48, 46, 46, 42],
   shippedCard 33163 33106 [48, 46, 46, 42],
   shippedCard 33164 33109 [48, 46, 46, 42],
   shippedCard 33165 33111 [48, 46, 46, 42],
   shippedCard 33166 33113 [48, 46, 46, 42],
   shippedCard 33167 33114 [48, 46, 46, 42],
   shippedCard 33168 33115 [48, 46, 46, 42],
   shippedCard 33169 33117 [48, 46, 46, 42],
   shippedCard 33170 33128 [48, 46, 46, 42]]

/-- Surface spellings of the 21 shipped builtins, by id. -/
def builtinSpellings : List (Id × String) :=
  [(32896, "fail"),
   (32897, "!"),
   (32898, "of"),
   (32899, "q.answer"),
   (32900, "q.here"),
   (32901, "q.atom"),
   (32902, "q.link"),
   (32903, "="),
   (32904, "!="),
   (32905, "<"),
   (32906, "=<"),
   (32907, ">"),
   (32908, ">="),
   (32909, "is"),
   (32910, "+"),
   (32911, "-"),
   (32912, "*"),
   (32913, "div"),
   (32914, "mod"),
   (32915, "[]"),
   (32916, "::")]

/-- Names of the vocabulary Elements, in `qVocab` order (for vectors and docs). -/
def qVocabNames : List (Id × String) :=
  [(32768, "q:Library"),
   (32769, "q:Program"),
   (32770, "q:Clause"),
   (32771, "q:Match"),
   (32772, "q:Call"),
   (32773, "q:Var"),
   (32774, "q:Const"),
   (32775, "q:App"),
   (32776, "q:Lam"),
   (32777, "q:And"),
   (32778, "q:Or"),
   (32779, "q:Not"),
   (32780, "q:Pi"),
   (32781, "q:Sigma"),
   (32782, "q:Hyp"),
   (32783, "q:Within"),
   (32784, "q:Pred"),
   (32785, "q:Sym"),
   (32786, "q:Builtin"),
   (32787, "q:Name"),
   (32788, "q:HypClause"),
   (32800, "q:clause"),
   (32801, "q:head"),
   (32802, "q:body"),
   (32803, "q:assume"),
   (32804, "q:id"),
   (32805, "q:home"),
   (32806, "q:type"),
   (32807, "q:isa"),
   (32808, "q:subject"),
   (32809, "q:object"),
   (32810, "q:shape"),
   (32811, "q:pred"),
   (32812, "q:arg"),
   (32813, "q:fun"),
   (32814, "q:target"),
   (32815, "q:binder"),
   (32816, "q:term"),
   (32817, "q:left"),
   (32818, "q:right"),
   (32819, "q:scope"),
   (32820, "q:pos"),
   (32821, "q:index"),
   (32822, "q:symbol"),
   (32823, "q:arity"),
   (32824, "q:hints"),
   (32896, "fail"),
   (32897, "!"),
   (32898, "of"),
   (32899, "q.answer"),
   (32900, "q.here"),
   (32901, "q.atom"),
   (32902, "q.link"),
   (32903, "="),
   (32904, "!="),
   (32905, "<"),
   (32906, "=<"),
   (32907, ">"),
   (32908, ">="),
   (32909, "is"),
   (32910, "+"),
   (32911, "-"),
   (32912, "*"),
   (32913, "div"),
   (32914, "mod"),
   (32915, "[]"),
   (32916, "::"),
   (33024, "q:Library sub_of Context"),
   (33025, "q:Program sub_of Context"),
   (33026, "q:Clause sub_of Context"),
   (33027, "q:And sub_of Context"),
   (33028, "q:Not sub_of Context"),
   (33029, "q:Pi sub_of Context"),
   (33030, "q:Sigma sub_of Context"),
   (33031, "q:Hyp sub_of Context"),
   (33032, "q:Within sub_of Context"),
   (33033, "q:clause sub_of Membership"),
   (33034, "q:head sub_of Membership"),
   (33035, "q:body sub_of Membership"),
   (33036, "q:assume sub_of Membership"),
   (33037, "q:HypClause sub_of Context"),
   (33088, "q:Program key q:clause"),
   (33089, "q:Clause key q:head"),
   (33090, "q:Clause key q:body"),
   (33091, "q:Match key q:id"),
   (33092, "q:Match key q:home"),
   (33093, "q:Match key q:type"),
   (33094, "q:Match key q:isa"),
   (33095, "q:Match key q:subject"),
   (33096, "q:Match key q:object"),
   (33097, "q:Match key q:shape"),
   (33098, "q:Call key q:pred"),
   (33099, "q:Call key q:arg"),
   (33100, "q:App key q:fun"),
   (33101, "q:App key q:arg"),
   (33102, "q:Var key q:index"),
   (33103, "q:Const key q:target"),
   (33104, "q:Lam key q:binder"),
   (33105, "q:Lam key q:term"),
   (33106, "q:And key q:body"),
   (33107, "q:Or key q:left"),
   (33108, "q:Or key q:right"),
   (33109, "q:Not key q:body"),
   (33110, "q:Pi key q:binder"),
   (33111, "q:Pi key q:body"),
   (33112, "q:Sigma key q:binder"),
   (33113, "q:Sigma key q:body"),
   (33114, "q:Hyp key q:assume"),
   (33115, "q:Hyp key q:body"),
   (33116, "q:Within key q:scope"),
   (33117, "q:Within key q:body"),
   (33118, "q:Pred key q:symbol"),
   (33119, "q:Pred key q:arity"),
   (33120, "q:Sym key q:symbol"),
   (33121, "q:clause key q:pos"),
   (33122, "q:body key q:pos"),
   (33123, "q:arg key q:pos"),
   (33124, "q:assume key q:pos"),
   (33125, "q:Name key q:symbol"),
   (33126, "q:Name key q:target"),
   (33127, "q:HypClause key q:head"),
   (33128, "q:HypClause key q:body"),
   (33152, "card 0..* on q:Program key q:clause"),
   (33153, "card 0..* on q:Clause key q:body"),
   (33154, "card 0..1 on q:Match key q:id"),
   (33155, "card 0..1 on q:Match key q:home"),
   (33156, "card 0..1 on q:Match key q:type"),
   (33157, "card 0..1 on q:Match key q:isa"),
   (33158, "card 0..1 on q:Match key q:subject"),
   (33159, "card 0..1 on q:Match key q:object"),
   (33160, "card 0..1 on q:Match key q:shape"),
   (33161, "card 0..* on q:Call key q:arg"),
   (33162, "card 0..* on q:App key q:arg"),
   (33163, "card 0..* on q:And key q:body"),
   (33164, "card 0..* on q:Not key q:body"),
   (33165, "card 0..* on q:Pi key q:body"),
   (33166, "card 0..* on q:Sigma key q:body"),
   (33167, "card 0..* on q:Hyp key q:assume"),
   (33168, "card 0..* on q:Hyp key q:body"),
   (33169, "card 0..* on q:Within key q:body"),
   (33170, "card 0..* on q:HypClause key q:body")]

def qVocabIds : List Id := qVocab.map (·.id)

/-! ## The shipped `chk:` vocabulary (add-certified-checking design D1, D6)

The 17 Elements of `chk:` in `[40960, 41024)`: the shipped Context `chk:Ledger` (declared type
Context) that homes every Verdict, the type `chk:Verdict`, and 15 link types: the Verdict's
own Links, `chk:mode` (the mode Link of an `external` Link), `chk:frameDigest` (id 40975, added
with ADR 0070) and `chk:lfSource` (id 40976, the LF source of a checking predicate, a Str Link
from the predicate's Atom). Every one has home Root and the prelude's intervals. The ids
are append-only like `q:`'s. No `chk:` link type is a Membership type: the Verdict Links are
plain link types, so a Ledger commit never joins a client Context. The table is `Check/Ledger.lean`'s
vocabulary; it lives here because `base` is defined before the Check modules. -/
namespace Chk

def Ledger : Id := 40960
def Verdict : Id := 40961
def carrier : Id := 40962
def subject : Id := 40963
def context : Id := 40964
def refined : Id := 40965
def predicate : Id := 40966
def judgedAt : Id := 40967
def outcome : Id := 40968
def steps : Id := 40969
def stepLimit : Id := 40970
def engine : Id := 40971
def certificate : Id := 40972
def note : Id := 40973
def mode : Id := 40974
def frameDigest : Id := 40975
def lfSource : Id := 40976

end Chk

/-- The Verdict's link types, `chk:mode` and `chk:frameDigest`, in id order. -/
def chkLinkTypes : List Id :=
  [Chk.carrier, Chk.subject, Chk.context, Chk.refined, Chk.predicate, Chk.judgedAt, Chk.outcome,
   Chk.steps, Chk.stepLimit, Chk.engine, Chk.certificate, Chk.note, Chk.mode, Chk.frameDigest,
   Chk.lfSource]

-- @tg: implements:: [[openspec:certified-checking#Verdict records]]
/-- The shipped `chk:` vocabulary, in id order. -/
def chkVocab : List Element :=
  [shippedAtom Chk.Ledger P.Context, shippedAtom Chk.Verdict P.Type_] ++
  chkLinkTypes.map fun i => shippedAtom i P.LinkType

def chkVocabNames : List (Id × String) :=
  [(40960, "chk:Ledger"), (40961, "chk:Verdict"), (40962, "chk:carrier"), (40963, "chk:subject"),
   (40964, "chk:context"), (40965, "chk:refined"), (40966, "chk:predicate"), (40967, "chk:judgedAt"),
   (40968, "chk:outcome"), (40969, "chk:steps"), (40970, "chk:stepLimit"), (40971, "chk:engine"),
   (40972, "chk:certificate"), (40973, "chk:note"), (40974, "chk:mode"), (40975, "chk:frameDigest"),
   (40976, "chk:lfSource")]

def chkVocabIds : List Id := chkVocab.map (·.id)

/-- Every shipped Element: `q:` (M2), then `chk:` (M6). The kernel's `prelude` rule accepts a
reserved id only for these. -/
def shipped : List Element := qVocab ++ chkVocab

/-- An id of a shipped vocabulary. -/
def isShippedId (i : Id) : Bool := qVocabIds.contains i || chkVocabIds.contains i

/-- The initial graph of every store: the prelude, then the shipped vocabularies. -/
def base : List Element := prelude ++ shipped

#guard qVocab.length == 141
#guard qVocabIds.eraseDups.length == 141
#guard qVocabIds.all fun i => 2 ^ 15 ≤ i.raw && i.raw < 2 ^ 16
-- the shipped link types are exactly the ids `isShippedLinkTypeId` names
#guard (qVocab ++ chkVocab).filter (fun e => e.type == P.LinkType || e.type == P.Attribute) |>.map (·.id) |>
  fun l => l.all isShippedLinkTypeId && ((List.range 25).all fun k => l.contains ⟨32800 + k⟩) &&
    ((List.range 15).all fun k => l.contains ⟨40962 + k⟩)
#guard (qVocab ++ chkVocab).all fun e => isShippedLinkTypeId e.id == (e.type == P.LinkType || e.type == P.Attribute)
#guard qVocabIds.all fun i => !isPreludeId i
#guard (qVocabNames.map (·.1)) == qVocabIds
#guard qVocab.all fun e => e.home == P.Root && e.valid == Interval.always && e.tx == preludeTx
#guard (builtinSpellings.map (·.1)) == (qVocab.filter (·.type == Q.Builtin)).map (·.id)
-- the table of design D1, group by group
#guard (qVocab.filter fun e => e.link.isNone && e.type == P.Type_).map (·.id) == (List.range 21).map (fun i => Id.mk (32768 + i))
#guard (qVocab.filter fun e => e.link.isNone && (e.type == P.LinkType || e.type == P.Attribute)).map (·.id) == (List.range 25).map (fun i => Id.mk (32800 + i))
#guard (qVocab.filter (·.type == P.Attribute)).map (·.id) == [Q.pos, Q.index, Q.symbol, Q.arity, Q.hints]
#guard (qVocab.filter (·.type == P.sub_of)).map (·.id) == ((List.range 14).map fun i => Id.mk (33024 + i))
#guard (qVocab.filter (·.type == P.key)).map (·.id) == ((List.range 41).map fun i => Id.mk (33088 + i))
#guard (qVocab.filter (·.type == P.card)).map (·.id) == ((List.range 19).map fun i => Id.mk (33152 + i))
-- every mark with `0..*` or `0..1` has exactly one `card` Link, and only those marks
#guard (qVocab.filter (·.type == P.card)).map (·.subject?) == [some 33088, some 33090, some 33091, some 33092, some 33093, some 33094, some 33095, some 33096, some 33097, some 33099, some 33101, some 33106, some 33109, some 33111, some 33113, some 33114, some 33115, some 33117, some 33128].map (·.map Id.mk)
#guard (qVocab.filter (·.type == P.card)).all fun c => qVocab.any fun k => k.type == P.key && c.subject? == some k.id
-- ADR 0078: q:HypClause is 32788, its sub_of Link 33037, marks 33127–33128, card 33170
#guard qVocab.contains (shippedLink 33037 P.sub_of Q.HypClause P.Context)
#guard qVocab.contains (shippedLink 33127 P.key Q.HypClause Q.head) && qVocab.contains (shippedLink 33128 P.key Q.HypClause Q.body)
#guard qVocab.contains (shippedCard 33170 33128 [48, 46, 46, 42])

-- the `chk:` table
#guard chkVocab.length == 17
#guard chkVocabIds.eraseDups.length == 17
#guard chkVocabIds.all fun i => 40960 ≤ i.raw && i.raw < 41024
#guard chkVocabIds.all fun i => !isPreludeId i && !qVocabIds.contains i
#guard chkVocabIds == (List.range 17).map fun i => Id.mk (40960 + i)
#guard (chkVocabNames.map (·.1)) == chkVocabIds
#guard Chk.frameDigest == 40975
#guard chkVocab.all fun e => e.home == P.Root && e.valid == Interval.always && e.tx == preludeTx
#guard (chkVocab.find? (·.id == Chk.Ledger)).map (fun e => (e.isAtom, e.type)) == some (true, P.Context)
-- no `chk:` link type descends from Membership: none of them is `sub_of` anything
#guard chkVocab.all fun e => e.type != P.sub_of && e.type != P.Membership
#guard ((shipped ++ prelude).map (·.id)).eraseDups.length == 37 + 1 + 141 + 17

end Metastrudel
