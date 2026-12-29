module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.HandedArguments
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.HandedArguments
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes

/-!
# Shared inference bodies and implicit fields

Each shortened use has a corresponding full core declaration below.
The examples with no implicit reading are rejected before elaborating
any variables.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Handed.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Judgments.Decode.Controls
open LbnfDecode (Decode node list token)

def names (xs : List String) : Atom := listOf (xs.map ident)

def variableAt (x t : String) : Atom := nodeOf "CDeclared" [ident x, base t]

def readRows (heads : List Atom) : Decode (List Inference) :=
  Judgments.Decode.inferencesBlock (nodeOf "BInferences" [listOf
    [nodeOf "INamed" [listOf heads,judgment "value" [var "s"]]]])

#guard decodes (readRows [nodeOf "CName" [ident "One"],
    nodeOf "CDeclares" [ident "Other",listOf [variableAt "s" "Term"]]])
  [⟨"One",[],[],⟨"value",[.fvar "s"]⟩⟩,
   ⟨"Other",[("s",.base "Term")],[],⟨"value",[.fvar "s"]⟩⟩]
#guard (readRows []).toOption.isNone

def called (name : String) (xs : List Atom) := nodeOf "JPCall" [judgment name xs]
def absent (name : String) (xs : List Atom) := nodeOf "JPAbsent" [ident "not",judgment name xs]

def spoken : Atom := nodeOf "IBareIf" [listOf [called "value" [var "s"],called "value" [var "t"]],
  judgment "value" [nodeOf "PApp" [ident "App",listOf
    [nodeOf "AArg" [var "s"],nodeOf "AArg" [var "t"]]]]]

def labels (rows : List Atom) : Decode (List String) := do
  let rules ← Judgments.Decode.inferencesBlock (nodeOf "BInferences" [listOf rows])
  return rules.map Inference.name

#guard decodes (labels [nodeOf "IBare" [judgment "value" [var "ok"]],spoken])
  ["value(ok)", "if value(s), value(t) then value(\"App\"(s, t))"]

def dependent : Decode (List String) := do
  let x := nodeOf "OPSimple" [nodeOf "IBinder" [ident "n",nodeOf "ITName" [ident "Nat"]]]
  let head := nodeOf "CTelescope" [ident "Here",listOf [x]]
  let [rule] ← Notation.inferenceRows (nodeOf "INamedIf"
    [listOf [head],listOf [called "uses" [var "n"]],judgment "ready" [var "n"]])
    | throw "wrong number of clauses"
  return (← JudgmentTelescopes.rule rule).arguments.map (·.name)

#guard decodes dependent ["n"]

def handed (name : String) := nodeOf "JHanded" [ident name,base "World"]
def prog := nodeOf "JSort" [base "Prog"]

def visitRow (outputs : List Atom) := nodeOf "JPlain" [nodeOf "JPathPoly"
  [ident "visit", names ["S","T"], listOf [nodeOf "JSort" [base "S"]], listOf outputs]]

def dest := nodeOf "JSort" [base "T"]

#guard (entry (visitRow [dest])).toOption.isSome
#guard decodes ((JudgmentTelescopes.header (visitRow [dest])).map fun h =>
  (h.inputs.map (·.name),h.outputs.length,h.observation)) (["S","T",""],1,Observation.path)
#guard (JudgmentTelescopes.header (visitRow [])).toOption.isNone
#guard (JudgmentTelescopes.header (visitRow [dest,dest])).toOption.isNone

def word (name : String) := nodeOf "JWord" [nodeOf "JLiteral" [tokenOf "String" name]]
def w := nodeOf "JOptional" [listOf [nodeOf "JNamed" [ident "W"], word "⊢"]]
def place := nodeOf "JPlace" []
def evalRow := nodeOf "JWritten" [nodeOf "JOutputs" [ident "eval",listOf [handed "W",prog],listOf [prog]],
  listOf [w,place,word "→",place]]
def stepRow := nodeOf "JPlain" [nodeOf "JOutputs" [ident "step",listOf [handed "W",prog],
  listOf [handed "V",prog]]]
def simple (name : String) (args : List Atom) := nodeOf "JPlain" [nodeOf "JInputs" [ident name,listOf args]]
def frames := read [evalRow,stepRow,simple "stuck" [handed "W",prog],simple "safe" [prog]]

def core (ps : List Atom) (goal : Atom) : Atom :=
  nodeOf "IConditional" [ident "R",context [],listOf ps,goal]

def complete (ps : List Atom) (goal : Atom) : Decode Inference := do
  Judgments.Decode.inference (← Handed.inference (← frames) (core ps goal))

def agrees (ps : List Atom) (goal : Atom) (full : List Atom) (endCall : Atom) : Bool :=
  match Judgments.Decode.inference (core full endCall) with
  | .ok row => decodes (complete ps goal) row
  | .error _ => false

def p := var "p"
def q := var "q"
def r := var "r"
def before := var "W"
def after := var "V"

-- A read, a change, and no visit at all.
#guard agrees [called "eval" [p,q]] (judgment "step" [p,q])
  [called "eval" [before,p,q]] (judgment "step" [before,p,before,q])
#guard agrees [called "step" [p,q]] (judgment "step" [p,q])
  [called "step" [before,p,after,q]] (judgment "step" [before,p,after,q])
#guard agrees [] (judgment "step" [p,q]) [] (judgment "step" [before,p,before,q])
#guard agrees [] (judgment "step" [before,p,after,q]) [] (judgment "step" [before,p,after,q])
#guard agrees [called "safe" [p]] (judgment "eval" [p,p])
  [called "safe" [p]] (judgment "eval" [before,p,p])

-- Denial uses only inputs, including the world of the negative question.
#guard agrees [absent "eval" [p]] (judgment "step" [p,q])
  [absent "eval" [before,p]] (judgment "step" [before,p,before,q])
#guard agrees [absent "step" [p]] (judgment "stuck" [p])
  [absent "step" [before,p]] (judgment "stuck" [before,p])

def below (ps : List Atom) := nodeOf "JPFresh" [ident "fresh",ident "x",base "Prog",listOf ps]

#guard agrees [below [called "eval" [p,var "x"]]] (judgment "eval" [p,p])
  [below [called "eval" [before,p,var "x"]]] (judgment "eval" [before,p,p])
#guard agrees [called "eval" [p,q],called "step" [q,r]] (judgment "step" [p,r])
  [called "eval" [before,p,q],called "step" [before,q,after,r]] (judgment "step" [before,p,after,r])

def spelled := nodeOf "JBinary" [p,nodeOf "JLiteral" [tokenOf "String" "→"],q]
#guard agrees [nodeOf "JPCall" [nodeOf "JSigned" [spelled]]] (judgment "step" [p,q])
  [called "eval" [before,p,q]] (judgment "step" [before,p,before,q])

-- An explicit field mixed with omissions, two changes, an implicit read
-- after a change, a lost change and an input missing at the conclusion.
#guard (complete [called "eval" [p,q]] (judgment "step" [before,p,before,q])).toOption.isNone
#guard (complete [called "step" [p,q],called "step" [q,r]] (judgment "step" [p,r])).toOption.isNone
#guard (complete [called "step" [p,q],called "eval" [q,r]] (judgment "step" [p,r])).toOption.isNone
#guard (complete [called "step" [p,q]] (judgment "eval" [p,q])).toOption.isNone
#guard (complete [called "eval" [p,q]] (judgment "safe" [p])).toOption.isNone

def movement (condition : Atom) : Decode Atom := do
  Handed.movement (← frames) (nodeOf "RwNamedCoreIf" [ident "R",context [],listOf [condition],p,q])

#guard (movement (nodeOf "PrNamedQuery" [ident "eval",arguments [p,q]])).toOption.isNone
#guard (movement (nodeOf "PrSigned" [spelled])).toOption.isNone

def signedRow (head : String) : Atom := nodeOf "JWritten"
  [nodeOf "JInputs" [ident head,listOf [prog,prog]],listOf [place,word "≡",place]]

def condition (negative : Bool) (decls : List Atom) : Decode (String × String) := do
  let known ← read decls
  let sign := nodeOf "JBinary" [p,nodeOf "JEquivalent" [],q]
  let test := if negative then nodeOf "PrAbsentSigned" [ident "not",sign] else nodeOf "PrSigned" [sign]
  let raw := nodeOf "EqNamedCoreIf" [ident "R",context [],listOf [test],p,q]
  let (_, [_,_,tests,_,_]) ← node (← Handed.movement known raw) | throw "wrong equation"
  let [one] ← list tests | throw "wrong number of premises"
  let (tag, fields) ← node one
  let some head := fields[if negative then 1 else 0]? | throw "missing judgment"
  return (tag,← token head)

#guard decodes (condition false [signedRow "equal"]) ("PrNamedQuery","equal")
#guard decodes (condition true [signedRow "equal"]) ("PrAbsent","equal")
#guard (condition false []).toOption.isNone
#guard (condition false [signedRow "equal",signedRow "same"]).toOption.isNone

end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Handed.Controls
