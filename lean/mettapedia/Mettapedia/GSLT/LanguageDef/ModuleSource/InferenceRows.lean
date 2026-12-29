module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseSyntax

/-!
# Inference rows with shared bodies

Each head contributes a declaration in written order, sharing the
premises and conclusion. Sort parameters remain separate from term
parameters. A dependent telescope retains its own field syntax.
For a row without an explicit name the label is the text of the claim,
including its conditions, before an infix spelling is expanded.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Notation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token packItems subterms elements)

namespace Short

def named (site : Atom) (premises : Option Atom) (goal head : Atom) : Decode Atom := do
  let (tag,fields) ← node head
  let plain := makeList "[Binding]" site []
  let (kind,inputs) ← match tag,fields with
    | "CName",[name] | "CQuoted",[name] => pure ("",[name,plain])
    | "CDeclares",[name,ctx] | "CQuotedDeclares",[name,ctx] => pure ("",[name,← context ctx])
    | "CSorts",[name,vars] => pure ("Poly",[name,vars,plain])
    | "CBoth",[name,vars,ctx] => pure ("Poly",[name,vars,← context ctx])
    | "CTelescope",[name,ctx] => pure ("Telescope",[name,ctx])
    | _,_ => throw "expected a clause head"
  let mode := if premises.isSome then "Conditional" else "Conclusion"
  let row := if kind == "Telescope" then "ITelescope" ++ mode else "I" ++ mode ++ kind
  return makeNode "InferenceRow" row site (inputs ++ premises.toList ++ [goal])

def term (bound : List (Option String)) (raw : Atom) : Decode String := do
  return Printer.renderPattern true [] bound (← LbnfDecode.pattern raw)

def call (bound : List (Option String)) (raw : Atom) : Decode String := do
  let fields ← node raw
  let fields ← match fields with
    | ("JSigned",[inner]) => node inner
    | _ => pure fields
  match fields with
  | ("JApply",[name,args]) =>
    let texts := (← LbnfDecode.pattern.callArguments args).map (Printer.renderPattern true [] bound)
    return (← token name) ++ "(" ++ Printer.commas texts ++ ")"
  | ("JBinary",[x,op,y]) =>
    return (← term bound x) ++ " " ++ (← sign op) ++ " " ++ (← term bound y)
  | ("JAscribed",[x,op,y,t]) =>
    return (← term bound x) ++ " " ++ (← sign op) ++ " " ++ (← term bound y) ++ " : " ++ (← term bound t)
  | _ => throw "expected a judgment in an unnamed inference"

def enclosed (head : String) (body : List String) : String :=
  head ++ " in { " ++ Printer.commas body ++ " }"

def comparison (bound : List (Option String)) (tag : String) (ty x y : Atom) : Decode String := do
  let op := if tag == "JPEquation" then "==" else if tag == "JPApart" then "/="
    else if tag == "JPStep" || tag == "JPStepBetween" then "~>" else "~>*"
  return "[" ++ Printer.type (← LbnfDecode.typeExpr ty) ++ "] " ++
    (← term bound x) ++ " " ++ op ++ " " ++ (← term bound y)

def premise (bound : List (Option String)) (raw : Atom) : Decode String := do
  match ← subterms raw with
  | ("JPCall",[q]) => call bound q
  | ("JPAbsent",[_,q]) => return "not " ++ (← call bound q)
  | ("JPFresh",[_,x,ty,body]) =>
    let name ← token x
    let fields ← (← elements body).mapM fun p => premise (some name :: bound) p.val
    return enclosed ("fresh " ++ name ++ ":" ++ Printer.type (← LbnfDecode.typeExpr ty)) fields
  | ("JPFreshWith",[_,x,ty,_,q,body]) =>
    let name ← token x
    let scope := some name :: bound
    let fields ← (← elements body).mapM fun p => premise scope p.val
    return enclosed ("fresh " ++ name ++ ":" ++ Printer.type (← LbnfDecode.typeExpr ty))
      [enclosed ("with " ++ (← call scope q)) fields]
  | ("JPWith",[_,q,body]) =>
    let fields ← (← elements body).mapM fun p => premise bound p.val
    return enclosed ("with " ++ (← call bound q)) fields
  | (tag,[ty,x,y]) => comparison bound tag ty x y
  | (tag,[ty,_,x,y]) => comparison bound tag ty x y
  | _ => throw "expected a premise in an unnamed inference"
termination_by sizeOf raw
decreasing_by all_goals exact lt_trans p.property body.property

def unnamed (site : Atom) (premises : Option Atom) (goal : Atom) : Decode Atom := do
  let result ← call [] goal
  let name ← match premises with
    | none => pure result
    | some ps => do
      let tests ← (← list ps).mapM (premise [])
      pure ("if " ++ Printer.commas tests ++ " then " ++ result)
  named site premises goal (makeNode "ClauseHead" "CName" site [label site name])

def expand (site names : Atom) (premises : Option Atom) (goal : Atom) : Decode (List Atom) := do
  let heads ← list names
  if heads.isEmpty then throw "expected at least one inference name"
  heads.mapM (named site premises goal)

end Short

/-- Preserve the declaration order, including all names of a shared body. -/
def inferenceRows (row : Atom) : Decode (List Atom) := do
  match ← node row with
  | ("INamed",[heads,goal]) => Short.expand (Short.span row) heads none goal
  | ("INamedIf",[heads,ps,goal]) => Short.expand (Short.span row) heads (some ps) goal
  | ("IBare",[goal]) => return [← Short.unnamed (Short.span row) none goal]
  | ("IBareIf",[ps,goal]) => return [← Short.unnamed (Short.span row) (some ps) goal]
  | _ => return [row]

end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Notation
