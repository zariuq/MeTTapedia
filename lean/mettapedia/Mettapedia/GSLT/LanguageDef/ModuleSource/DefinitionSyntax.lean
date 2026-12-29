module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.WrittenConstructors

/-!
# Shared syntax of core and abbreviated module declarations

A theory without a parameter list has an empty telescope. One shared
clause contributes one declaration per name, in the order written.
This pass works only on the selected source tree. Name resolution,
formation and installation still use the ordinary readers.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.DefinitionSyntax

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token subterms elements)
open Judgments.Notation (makeNode makeList)
open Judgments.Notation.Short (span label context)

/-- Occurrences of a parameter in a short clause. The order of nested
binders is retained, and a binder with the parameter's name hides it. -/
def atBinders (x : String) (scope : List (Option String)) (tree : Atom) :
    List (List (Option String)) :=
  match subterms tree with
  | .ok ("PVar",[v]) => if (token v).toOption == some x then [scope] else []
  | .ok ("PBinder",[name,t]) =>
    let b := (token name).toOption
    if b == some x then [] else atBinders x (b :: scope) t
  | .ok ("PMulti",[names,t]) =>
    let bs := ((list names).toOption.getD []).reverse.map fun b => (token b).toOption
    if bs.contains (some x) then [] else atBinders x (bs ++ scope) t
  | .ok ("PBinderAnon",[t]) => atBinders x (none :: scope) t
  | .ok (_,children) => children.flatMap fun child => atBinders x scope child.val
  | .error _ => ((elements tree).toOption.getD []).flatMap fun child => atBinders x scope child.val
termination_by sizeOf tree
decreasing_by all_goals first | exact t.property | exact child.property

/-- In the short spelling a declared, non-functional parameter is a
constant under the surrounding binders. Make the exclusions explicit. -/
def exclusions (site fields lhs rhs : Atom) : Decode (List Atom) := do
  let declared ← (← list fields).mapM fun row => do
    let ("CBinding",[x,t]) ← node row | throw "expected a clause parameter"
    return (← token x,(← node t).1)
  let mut result := #[]
  for (x,ty) in declared do
    if ty == "TyArrow" || ty == "TyMultiArrow" || ty == "TyPi" then continue
    let places := atBinders x [] lhs ++ atBinders x [] rhs
    let some best := places.foldr (fun p best => match best with
      | none => some p
      | some q => if p.length ≤ q.length then some p else some q) none | continue
    for binder in best.eraseDups do
      let some y := binder | throw s!"name the binder around the declared parameter {x}"
      if declared.any (·.1 == y) then throw s!"the name {y} is declared and bound"
      let variableNode := makeNode "Pattern" "PVar" site [label site x]
      result := result.push (makeNode "Premise" "PrFresh" site [label site y,variableNode])
  return result.toList

def clause (site : Atom) (eqn : Bool) (premises : Option Atom) (lhs rhs head : Atom) :
    Decode Atom := do
  let empty := makeList "[Binding]" site []
  let (fields,poly) ← match ← node head with
    | ("CName",[n]) | ("CQuoted",[n]) => pure ([n,empty],false)
    | ("CDeclares",[n,c]) | ("CQuotedDeclares",[n,c]) => pure ([n,← context c],false)
    | ("CSorts",[n,vars]) => pure ([n,vars,empty],true)
    | ("CBoth",[n,vars,c]) => pure ([n,vars,← context c],true)
    | ("CTelescope",_) => throw "dependent clause parameters belong to an inference"
    | (other,_) => throw s!"unexpected clause head {other}"
  let extra ← match fields.getLast? with
    | none => pure []
    | some ctx => exclusions site ctx lhs rhs
  let premises ← if extra.isEmpty then pure premises else do
    let ps ← match premises with | some ps => list ps | none => pure []
    pure (some (makeList "[Premise]" site (ps ++ extra)))
  let kind := if eqn then "EquationRow" else "RewriteRow"
  let tag := (if eqn then "EqNamedCore" else "RwNamedCore") ++
    (if premises.isSome then "If" else "") ++ (if poly then "Poly" else "")
  return makeNode kind tag site (fields ++ premises.toList ++ [lhs,rhs])

def clauses (raw : Atom) : Decode (List Atom) := do
  let (tag,args) ← node raw
  let site := span raw
  let expand := fun heads ps l r => do
    let ns ← list heads
    if ns.isEmpty then throw "expected a clause head"
    ns.mapM (clause site (tag.startsWith "Eq") ps l r)
  match tag,args with
  | "EqNamed",[ns,l,r] | "RwPlain",[ns,l,r] =>
    if (list ns).toOption.isSome then expand ns none l r else pure [raw]
  | "EqNamedIf",[ns,ps,l,r] | "RwIf",[ns,ps,l,r] =>
    if (list ns).toOption.isSome then expand ns (some ps) l r else pure [raw]
  | "RwLet",[ns,a,b,l,r] =>
    if (list ns).toOption.isNone then return [raw]
    let step := makeNode "Premise" "PrStep" site [a,b]
    expand ns (some (makeList "[Premise]" site [step])) l r
  | _,_ => return [raw]

def block (raw : Atom) : Decode (List Atom) := do
  let site := span raw
  let groupRows := fun kind sort xs => makeNode "Block" kind site [makeList sort site xs]
  match ← node raw with
  | ("BTerms",[terms]) =>
    let declarations ← (← list terms).mapM ConstructorLines.expand
    let data := groupRows "BTerms" "[TermDecl]" (declarations.flatMap (·.terms))
    let steps := declarations.flatMap (·.steps)
    if steps.isEmpty then return [data]
    return [data,groupRows "BRewrites" "[RewriteRow]" steps]
  | ("BRewrites",[rows]) =>
    return [groupRows "BRewrites" "[RewriteRow]" ((← (← list rows).mapM clauses).flatten)]
  | ("BEquations",[rows]) =>
    return [groupRows "BEquations" "[EquationRow]" ((← (← list rows).mapM clauses).flatten)]
  | ("BReplacements",[rows]) =>
    let items ← (← list rows).mapM fun row => do
      let (kind,header,definition) ← match ← node row with
        | ("RRow",[old,d]) => pure ("RRow",[old],d)
        | ("RPermute",[order,old,sort,d]) => pure ("RPermute",[order,old,sort],d)
        | _ => throw "expected a replacement"
      let ⟨[term],[]⟩ ← ConstructorLines.expand definition | throw "expected one replacement constructor"
      return makeNode "Replacement" kind (span row) (header ++ [term])
    return [groupRows "BReplacements" "[Replacement]" items]
  | _ => return [raw]

def blocks (site first rest : Atom) : Decode (List Atom) := do
  let head :: tail ← (·.flatten) <$> (first :: (← list rest)).mapM block
    | throw "missing declaration block"
  return [head,makeList "[Block]" site tail]

def expr (bound : List String) (expand : Bool) (raw : Atom) : Decode Atom := do
  let site := span raw
  let make := fun k args => makeNode "Expr" k site args
  match ← subterms raw with
  | ("MRef",[name]) =>
    match node name with
    | .ok ("MPathOne",[x]) =>
      let word ← token x
      if word == "Empty" || bound.contains word then return make "MRef" [x]
      return make "MApply" [name,makeList "[Expr]" site []]
    | .ok ("MPathMore",_) => return make "MApply" [name,makeList "[Expr]" site []]
    | _ => return raw
  | ("MApply",[path,args]) =>
    let children ← (← elements args).mapM fun e => expr bound expand e.val
    return make "MApply" [path,makeList "[Expr]" (span args) children]
  | ("MJoin",[l,r]) => return make "MJoin" [← expr bound expand l,← expr bound expand r]
  | ("MLet",[x,v,b]) =>
    return make "MLet" [x,← expr bound expand v,← expr ((← token x) :: bound) expand b]
  | ("MExtend",[parent,first,rest]) =>
    let fields ← if expand then blocks site first rest else pure [first.val,rest.val]
    return make "MExtend" ((← expr bound expand parent) :: fields)
  | ("MBlocks",[first,rest]) =>
    if !expand then return raw
    return make "MBlocks" (← blocks site first rest)
  | (tag,_) => throw s!"unknown theory expression {tag}"
termination_by sizeOf raw
decreasing_by
  all_goals first | exact lt_trans e.property args.property | exact l.property | exact r.property | exact v.property | exact b.property | exact parent.property

def theory (raw : Atom) (expand := true) : Decode Atom := do
  let site := span raw
  let make := makeNode "TheoryDecl" "MTheory" site
  match ← node raw with
  | ("MClosed",[name,body]) => return make [name,makeList "[Param]" site [],← expr [] expand body]
  | ("MTheory",[name,params,body]) =>
    let bound ← (← list params).mapM fun p => do
      let ("MParam",[x,_]) ← node p | throw "expected a theory parameter"
      token x
    return make [name,params,← expr bound expand body]
  | _ => throw "malformed theory"

def theories (ts : Atom) : Decode Atom := do
  return makeList "[TheoryDecl]" (span ts) (← (← list ts).mapM (fun t => theory t))

def entry (raw : Atom) : Decode Atom := do
  let site := span raw
  let make := fun tag args => makeNode "Entry" tag site args
  match ← subterms raw with
  | ("MChosen",[path]) => return make "MEntry" [path,makeList "[Expr]" site []]
  | ("MEntry",[path,args]) =>
    let children ← (← list args).mapM (expr [] true)
    return make "MEntry" [path,makeList "[Expr]" (span args) children]
  | ("MFamilyEntry",[w,n,items,rest]) =>
    return make "MFamilyEntry" [w,n,items,← entry rest]
  | _ => return raw
termination_by sizeOf raw

end Mettapedia.GSLT.LanguageDef.ModuleSource.DefinitionSyntax
