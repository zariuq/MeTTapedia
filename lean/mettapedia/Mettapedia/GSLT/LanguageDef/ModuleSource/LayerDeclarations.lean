module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.DefinitionSyntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortVocabulary

/-!
# Reading a resource layer over a selected presentation

The head of the layer is an ordinary constructor with two arguments.
Its second parameter names the part of the purse carried between steps.
Each row in the body names exactly one rewrite of the presentation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Layers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token packItems)
open Judgments.Notation (makeNode makeList)
open Judgments.Notation.Short (span label)

def block (site : Atom) (kind rows : String) (values : List Atom) : Atom :=
  makeNode "Block" kind site [makeList rows site values]

def atBlock (name : String) (row : Atom) : List Atom := Id.run do
  let .ok (tag,[xs]) := node row | return []
  if tag != name then return []
  return (list xs).toOption.getD []

def typeHead (ty : Atom) : Decode String := do
  if let .ok key := token ty then return key
  match ← node ty with
  | ("TyBase",[name]) | ("TyColl",[name,_]) | ("TyApp",[name,_,_]) => token name
  | _ => throw "expected a named sort"

def ty (x : Atom) := makeNode "TypeExpr" "TyBase" (span x) [x]

/-- The type tree with its syntax, but without source locations. -/
def sortShape (a : Atom) : Decode Atom := do
  if let .ok name := token a then return .symbol name
  match LbnfDecode.subterms a with
  | .ok (tag,children) => return .expression (.symbol tag :: (← children.mapM fun x => sortShape x.val))
  | .error _ => return .expression (← (← LbnfDecode.elements a).mapM fun x => sortShape x.val)
termination_by sizeOf a
decreasing_by all_goals exact x.property

def namesOfSort (a : Atom) : Decode (List String) := do
  match ← LbnfDecode.subterms a with
  | ("TyBase",[x]) => return [← token x]
  | ("TyColl",[c,x]) =>
    let name ← token c
    let more ← namesOfSort x
    if name ∈ ["HashBag","HashSet","Vec"] then return more
    return name :: more
  | ("TyApp",[c,a,more]) =>
    let xs ← (← LbnfDecode.elements more).mapM fun p => namesOfSort p.val
    return (← token c) :: ((← namesOfSort a) ++ xs.flatten)
  | ("TyArg",[x]) => namesOfSort x
  | ("TyArrow",[a,b]) => return (← namesOfSort a) ++ (← namesOfSort b)
  | ("TyMultiArrow",[x,b]) => return (← token x) :: (← namesOfSort b)
  | _ => throw "expected a sort of a resource"
termination_by sizeOf a
decreasing_by all_goals first | exact a.property | exact x.property | exact b.property | exact lt_trans p.property more.property

structure Layer where
  site : Atom
  pair : Atom
  constructor : Atom
  subject : String
  resource : Atom
  held : String
  result : Atom

def Layer.name (layer : Layer) (index : Nat) : String :=
  layer.held ++ String.ofList (List.replicate index '\'')

def Layer.slot (layer : Layer) (index : Nat) : Atom := label layer.site (layer.name index)

def variableAt (site x : Atom) : Atom := makeNode "Pattern" "PVar" site [x]

def Layer.variable (layer : Layer) (index : Nat) := variableAt layer.site (layer.slot index)

def Layer.beside (layer : Layer) (subject resource : Atom) : Atom :=
  let args := [subject,resource].map fun x => makeNode "CallArg" "CArg" (span x) [x]
  makeNode "Pattern" "PCall" (span subject) [layer.pair,makeList "[CallArg]" (span subject) args]

def headToken (raw : Atom) : Decode Atom := do
  match ← node raw with
  | ("PName",[word]) =>
    let (_, [name]) ← node word | throw "expected a pair name"
    return name
  | ("PCore",[name]) => return name
  | _ => throw "expected a pair name"

def readHead (raw : Atom) : Decode (Layer × List Atom) := do
  let ("BLayer",[word,name,body,tolls]) ← node raw | throw "expected a layer declaration"
  unless (← token word) = "Layer" do throw "expected a Layer block"
  let pair ← headToken name
  let ⟨[decl],[]⟩ ← ConstructorLines.lower pair none [] body | throw "a layer declares one pair"
  let ("TDecl",[_,fields,_,result]) ← node decl | throw "expected a pair with a simple result sort"
  let [first,second] ← list fields | throw "the head of a layer declares two fields"
  let ("TPSimple",[_,term]) ← node first | throw "the subject of a layer is an ordinary term"
  let ("TyBase",[sort]) ← node term | throw "a layer needs the sort at which terms step"
  let ("TPSimple",[held,resource]) ← node second | throw "the purse is an ordinary field"
  let x ← token held
  if x.startsWith "argument:" then throw "the head of a layer names what remains in the purse"
  return (⟨span raw,pair,decl,← token sort,resource,x,result⟩,
    (← (← list tolls).mapM DefinitionSyntax.clauses).flatten)

structure Operation where
  name : String
  result : String
  introduces : Bool
  arguments : List Atom
  collection : Option String
  flatten : Bool
  unitName : Option String
  parameters : List String

def argumentType (arg : Atom) : Decode Atom := do
  let (_,fields) ← node arg
  let some ty := fields.getLast? | throw "expected a constructor parameter"
  return ty

def operation (row : Atom) : Decode (Option Operation) := do
  let (tag,args) ← node row
  let (head,params,fields,result,extra) ← match tag,args with
    | "TPoly",[h,ps,fs,_,out] | "TPolyCore",[h,ps,fs,_,out] =>
      pure (h,← (← list ps).mapM token,fs,out,[])
    | _,h :: fs :: _ :: out :: more =>
      if tag.startsWith "TDecl" || tag.startsWith "TApplied" then pure (h,[],fs,out,more)
      else return none
    | _,_ => return none
  let values ← (← list fields).mapM argumentType
  let collection ← match values with
    | [a] => do
      if tag.endsWith "Wrapped" then pure none else
        match ← node a with
        | ("TyColl",[k,_]) => pure (some (← token k))
        | _ => pure none
    | _ => pure none
  let modifiers ← match extra with
    | xs :: _ => if tag.contains "Mod" then list xs else pure []
    | _ => pure []
  let flatten := modifiers.any fun m => match node m with
    | .ok ("MWord",[w]) => (token w).toOption == some "flatten"
    | _ => false
  let unit ← match extra with
    | [_,v] => pure (some (← token v))
    | _ => pure none
  let out ← typeHead result
  let introduces := (tag.startsWith "TDecl" || (node result).toOption.map Prod.fst == some "TyBase")
    && !params.contains out
  return some ⟨← token head,out,introduces,values,collection,flatten,unit,params⟩

structure Vocabulary where
  sorts : List String
  constructors : List Operation

def vocabulary (before : List Atom) : Decode Vocabulary := do
  let explicit ← (before.flatMap (atBlock "BTypes")).mapM fun row => do
    let (_,head :: _) ← node row | throw "expected a sort declaration"
    token head
  let terms := (← (before.flatMap (atBlock "BTerms")).mapM operation).filterMap id
  let results := (terms.filter (·.introduces)).map Operation.result
  let uses ← terms.mapM fun t => do
    return (← t.arguments.mapM namesOfSort).flatten.filter (!t.parameters.contains ·)
  let added := SortVocabulary.introduced explicit results [] uses.flatten
  return ⟨explicit ++ added,terms⟩

structure Row where
  site : Atom
  head : Atom
  name : String
  params : Option Atom
  context : List Atom
  conditions : List Atom
  left : Atom
  right : Atom

def row (raw : Atom) : Decode Row := do
  let (tag,args) ← node raw
  let head :: fields := args | throw "a layer requires a named rewrite"
  let (params,fields) ← if tag.endsWith "Poly" then do
      let ps :: rest := fields | throw "missing sort parameters"
      pure (some ps,rest)
    else pure (none,fields)
  let (ctx,conditions,l,r) ← match fields with
    | [ctx,l,r] => pure (ctx,[],l,r)
    | [ctx,conditions,l,r] => pure (ctx,← list conditions,l,r)
    | _ => throw "malformed rewrite"
  return ⟨span raw,head,← token head,params,← list ctx,conditions,l,r⟩

def Row.write (r : Row) : Atom :=
  let ps := if r.conditions.isEmpty then [] else [makeList "[Premise]" r.site r.conditions]
  let tag := "RwNamedCore" ++ (if ps.isEmpty then "" else "If") ++ (if r.params.isSome then "Poly" else "")
  makeNode "RewriteRow" tag r.site
    ([r.head] ++ r.params.toList ++ [makeList "[Binding]" r.site r.context] ++ ps ++ [r.left,r.right])

def bindings (xs : List Atom) : Decode (List (String × Atom)) := xs.mapM fun x => do
  let ("CBinding",[name,sort]) ← node x | throw "expected a declaration in a rewrite"
  return (← token name,sort)

/-- Retain structural descent for the checker of purse fields. The
operands of an infix rewrite are direct children, while a prefix
constructor wraps each argument in a list entry. -/
def applicationFields (raw : Atom) : Option (String × List (LbnfDecode.Child raw)) := do
  let (tag,args) ← (LbnfDecode.subterms raw).toOption
  if let ("PRewrite",[left,right]) := (tag,args) then return ("~>",[left,right])
  let head :: fields := args | none
  let name ← (token head.val).toOption
  match tag,fields with
  | "PConst",[] => some (name,[])
  | "PCall",[xs] | "PApp",[xs] | "PAppQuoted",[xs] | "PInstance",[_,xs] =>
    let entries ← (LbnfDecode.elements xs.val).toOption
    let terms ← entries.mapM fun t => do
      let (_, [v]) ← (LbnfDecode.subterms t.val).toOption | none
      return (⟨v.val, lt_trans v.property (lt_trans t.property xs.property)⟩ : LbnfDecode.Child raw)
    return (name,terms)
  | _,_ => none

/-- Parenthesized nullary constructors and free names have the same
surface shape until the declaration table is consulted. -/
def application (raw : Atom) : Option (String × List Atom) := do
  let (head,args) ← applicationFields raw
  return (head,args.map Subtype.val)

def free (v : Vocabulary) (term : Atom) : List String := Id.run do
  let leaf := fun x => match (token x).toOption with
    | none => []
    | some n => if v.constructors.any (fun op => op.name == n && op.arguments.isEmpty) then [] else [n]
  match LbnfDecode.subterms term with
  | .ok (tag,args) =>
    let nested := args.flatMap fun p => free v p.val
    match tag,args with
    | "PVar",[x] | "PQuotedVar",[x] => return leaf x
    | "PApp",[x,xs] | "PAppQuoted",[x,xs] =>
      if (list xs).toOption == some [] then return leaf x
      return nested
    | "PBinder",[x,_] => return nested.filter fun n => some n != (token x).toOption
    | "PMulti",[xs,_] =>
      let names := ((list xs).toOption.getD []).filterMap fun x => (token x).toOption
      return nested.filter (!names.contains ·)
    | "PrForAll",[xs,x,_] =>
      return leaf xs ++ nested.filter fun n => some n != (token x).toOption
    | "PApplyFormal",[x,_] | "PrFresh",[x,_] => return leaf x ++ nested
    | "PBagRest",[_,x] | "PVecRest",[_,x] | "PSetRest",[_,x]
    | "PRestOnly",[x] | "PVecRestOnly",[x] | "PSetRestOnly",[x] => return leaf x ++ nested
    | _,_ => return nested
  | .error _ =>
    let .ok xs := LbnfDecode.elements term | return []
    return xs.flatMap fun p => free v p.val
termination_by sizeOf term
decreasing_by all_goals exact p.property

end Mettapedia.GSLT.LanguageDef.ModuleSource.Layers
