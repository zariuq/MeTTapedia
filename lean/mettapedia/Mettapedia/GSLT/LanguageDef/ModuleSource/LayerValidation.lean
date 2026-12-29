module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.LayerDeclarations

/-!
# Conditions on an authored layer

The toll is asked before the conditions of its rewrite. What it takes
can use variables of the matched left side. What it leaves can also
use the results of those conditions. A step condition receives and
returns a purse. A path or a test of every member of a collection
does not determine such an order of transfers.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Layers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token subterms elements)

def carrier? (tag : String) : Option String :=
  if tag ∈ ["PBag","PBagRest","PRestOnly","PEmpty"] then some "HashBag"
  else if tag ∈ ["PSet","PSetRest","PSetRestOnly","PSetEmpty"] then some "HashSet"
  else if tag ∈ ["PVec","PVecRest","PVecRestOnly","PVecEmpty"] then some "Vec"
  else none

def variableName (v : Vocabulary) (term : Atom) : Option String := do
  let (tag,args) ← (node term).toOption
  let x ← match tag,args with
    | "PVar",[x] | "PQuotedVar",[x] => (token x).toOption
    | "PApp",[x,xs] | "PAppQuoted",[x,xs] => do
      guard (← (list xs).toOption).isEmpty
      (token x).toOption
    | _,_ => none
  guard (!v.constructors.any (fun op => op.name == x && op.arguments.isEmpty))
  return x

def resultType (sort : Atom) : Nat → Option String
  | 0 => (typeHead sort).toOption
  | n+1 => do
    let ("TyArrow",[_,body]) ← (node sort).toOption | none
    resultType body n

def roots (v : Vocabulary) (ctx : List (String × Atom)) (p : Atom) : List String := Id.run do
  if let some x := variableName v p then return ((ctx.lookup x).bind (resultType · 0)).toList
  let .ok (tag,args) := node p | return []
  if let some k := carrier? tag then
    return (v.constructors.filter (·.collection == some k)).map Operation.result |>.eraseDups
  if let ("PApplyFormal",[f,xs]) := (tag,args) then
    let .ok fields := list xs | return []
    let .ok x := token f | return []
    return ((ctx.lookup x).bind (resultType · fields.length)).toList
  let some op := (application p).map Prod.fst <|>
    (if tag == "PVar" then args.head?.bind (fun x => (token x).toOption) else none) | return []
  return (v.constructors.filter (·.name == op)).map Operation.result |>.eraseDups

/-- A computed observation may use the subject literally, or use a
sort parameter that can be instantiated by the subject. The judgment
name and unused parameters are not operand sorts. -/
def observesSubject (subject : String) (polymorphic : Bool) (args : List Atom) : Bool :=
  let names := if polymorphic then
      (((args[1]?.bind fun xs => (list xs).toOption).getD []).filterMap fun x => (token x).toOption)
    else []
  (args.drop (if polymorphic then 2 else 1)).any fun fields =>
    ((list fields).toOption.getD []).any fun field =>
      let sort := match node field with
        | .ok ("JSort",[ty]) | .ok ("JHanded",[_,ty]) => ty
        | _ => field
      (typeHead sort).toOption.any fun head => head == subject || names.contains head

def hasStep (subject : String) : Atom → Bool
  | .expression (.symbol "LbnfAstNodeV1" :: _ :: .grounded (.string tag) :: _ :: children :: []) =>
    let args := (LbnfDecode.items children).toOption.getD []
    if tag ∈ ["PrStep","PrPath"] then true
    else if tag ∈ ["JStep","JPath","JStepPoly","JPathPoly"] then
      observesSubject subject (tag.endsWith "Poly") args
    else if tag ∈ ["JPStep","JPPath","JPStepBetween","JPPathBetween","PrScopedStep",
                    "PrScopedPath","PrScopedPathBetween"] then
      args.any (fun x => (typeHead x).toOption == some subject) ||
        args.any fun x => ((list x).toOption.getD []).any fun y =>
          match node y with
          | .ok ("JSort",[ty]) | .ok ("JHanded",[_,ty]) => (typeHead ty).toOption == some subject
          | _ => (typeHead y).toOption == some subject
    else hasStep subject children
  | .expression xs => xs.any (hasStep subject)
  | _ => false

def checkRewrite (layer : Layer) (v : Vocabulary) (r : Row) : Decode Unit := do
  let ctx ← bindings r.context
  let all := ctx.map Prod.fst ++ free v r.left ++ free v r.right ++ r.conditions.flatMap (free v)
  for name in all do
    if (List.range (name.length + 1)).any (fun i => layer.name i == name) then
      throw s!"a rewrite below a layer uses the name {name} of the purse"
  let left := roots v ctx r.left
  if left.isEmpty then throw s!"nothing tells at which sort {r.name} steps"
  unless left.all (· == layer.subject) do throw s!"the rewrite {r.name} steps at another sort"
  for p in r.conditions do
    match ← node p with
    | ("PrStep",[x,y]) =>
      unless (roots v ctx x ++ roots v ctx y).all (· == layer.subject) do
        throw s!"a condition of {r.name} steps at another sort"
    | ("PrScopedStep",[_,t,_,_]) =>
      unless (← typeHead t) = layer.subject do throw s!"a condition of {r.name} steps at another sort"
    | ("PrPath",_) | ("PrScopedPath",_) | ("PrScopedPathBetween",_) =>
      throw "a path condition does not pass on one purse"
    | ("PrForAll",_) =>
      if hasStep layer.subject p then throw "a step at each member does not pass on one purse"
    | _ => pure ()

def checkStanding (layer : Layer) (v : Vocabulary) (before : List Atom) : Decode Unit := do
  let pair ← token layer.pair
  let result ← token layer.result
  for sort in layer.subject :: (← namesOfSort layer.resource) do
    unless v.sorts.contains sort do throw s!"a layer uses an undeclared sort {sort}"
  for op in v.constructors do
    if op.name = pair then throw s!"a constructor named {pair} is already declared"
    if op.result = result || op.parameters.contains op.result then
      throw s!"an earlier constructor can make a term of the pair sort {result}"
  for entry in before do
    let (tag,_) ← node entry
    if tag ∈ ["BInferences","BEquations","BJudgments"] && hasStep layer.subject entry then
      throw "a declaration outside a rewrite asks for a step below a layer"
    for eqn in atBlock "BEquations" entry do
      let (kind,args) ← node eqn
      let right :: left :: prefixArgs := args.reverse | throw "expected an equation"
      let (vars,ctx) ← match kind.endsWith "Poly",prefixArgs.reverse with
        | true,_ :: vars :: fields :: _ => do pure (← (← list vars).mapM token,← bindings (← list fields))
        | false,_ :: fields :: _ => do pure ([],← bindings (← list fields))
        | _,_ => pure ([],[])
      let sorts := roots v ctx left ++ roots v ctx right
      if sorts.isEmpty then throw "unknown sort of an equation below a layer"
      if sorts.contains result || sorts.any vars.contains then throw "an equation below a layer is about pairs"

/-- Only applications of constructors and variables can surround the
rest of a purse. Binders of the subject itself remain unrestricted. -/
def purseNames (v : Vocabulary) (context : List (String × Atom)) (expected : Option Atom)
    (term : Atom) : Decode (List String) := do
  if let some x := variableName v term then
    if let (some actual,some wanted) := (context.lookup x,expected) then
      unless (← sortShape actual) == (← sortShape wanted) do throw s!"wrong sort of {x} in a purse"
    return [x]
  let (name,args) ← match applicationFields term with
    | some app => pure app
    | none => do
      let ("PVar",[x]) ← node term | throw "a purse is built from constructors and variables"
      pure (← token x,[])
  let candidates := v.constructors.filter (·.name == name)
  if candidates.isEmpty then throw s!"unknown purse constructor {name}"
  let choices := match expected.bind (fun x => (typeHead x).toOption) with
    | none => candidates
    | some out => candidates.filter fun op => op.result == out || op.parameters.contains op.result
  if choices.isEmpty then throw s!"wrong result sort of {name} in a purse"
  if args.isEmpty && !choices.any (·.arguments.isEmpty) then throw s!"missing fields of {name}"
  let matching := choices.filter (·.arguments.length == args.length)
  if matching.isEmpty then throw s!"incorrect number of fields of {name}"
  -- Sort arguments of polymorphic constructors and overloads are
  -- resolved by the enclosing language's type checker.
  let required := match matching with
    | [op] => if op.parameters.isEmpty then op.arguments else []
    | _ => []
  return (← args.zipIdx.mapM fun (x,i) => purseNames v context required[i]? x.val).flatten
termination_by sizeOf term
decreasing_by exact x.property

def checkToll (layer : Layer) (v : Vocabulary) (base toll : Row) : Decode Unit := do
  if let some vars := toll.params then
    let some original := base.params | throw "a toll introduces its own sort parameters"
    unless (← (← list vars).mapM token) = (← (← list original).mapM token) do
      throw "a toll changes the sort parameters of its rewrite"
  let declared ← bindings base.context
  let left := free v base.left
  let scope := layer.held :: left
  let all := scope ++ declared.map Prod.fst ++ free v base.right ++ base.conditions.flatMap (free v)
  let extra ← bindings toll.context
  for (name,ty) in extra do
    unless all.contains name do throw s!"unknown name {name} in the context of a toll"
    if let some known := ((layer.held,layer.resource)::declared).lookup name then
      unless (← sortShape known) == (← sortShape ty) do
        throw s!"a toll changes the sort of {name}"
  for (side,allowed) in [(toll.left,scope),(toll.right,all)] do
    let used ← purseNames v ((layer.held,layer.resource)::(declared ++ extra)) (some layer.resource) side
    unless used.count layer.held = 1 do throw "the rest of the purse stands once on each side"
    unless used.all allowed.contains do throw "a toll uses a variable before it is available"
  for p in toll.conditions do
    let (kind,_) ← node p
    unless kind ∈ ["PrNamedQuery","PrQuery","PrFresh","PrAbsent","PrSigned","PrAbsentSigned"] do
      throw "a toll can ask a judgment or require freshness"
    unless (free v p).all scope.contains do throw "a toll asks for a variable before it is available"

end Mettapedia.GSLT.LanguageDef.ModuleSource.Layers
