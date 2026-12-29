module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ConstructorLines

/-!
# Constructor declarations and the contexts they generate

Expand a line of grammar into an ordinary constructor and the rewrite
positions it declares. The declaration retains its original source span.
A context below a binder is a step in its body. A collection position
carries the same remainder on both sides.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ConstructorLines

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token)
open Judgments.Notation (makeNode makeList)
open Judgments.Notation.Short (span label)

structure Options where
  wrapped : Bool := false
  policy : Option Atom := none
  laws : List Atom := []
  unitName : Option Atom := none
  positions : List Nat := []

def options (words : List Atom) (arity : Nat) : Decode Options := do
  let mut result : Options := {}
  for word in words do
    let site := span word
    let modifier := fun value => makeNode "Modifier" "MWord" site [value]
    match ← node word with
    | ("RWrapped",[]) => result := {result with wrapped := true}
    | ("RPolicy",[p]) =>
      if result.policy.isSome then throw "two evaluation policies"
      result := {result with policy := some p}
    | ("RUnit",[name,u]) =>
      unless (← token name) == "unit" && result.unitName.isNone do throw "expected a single unit"
      result := {result with unitName := some u, laws := result.laws ++ [modifier name]}
    | ("RPlaces",[name,i]) =>
      unless (← token name) == "context" do throw "expected context"
      let some k := (← token i).toNat? | throw "expected a context position"
      unless 0 < k ∧ k ≤ arity do throw "a context is a part that the constructor does not have"
      result := {result with positions := result.positions ++ [k]}
    | ("RWord",[name]) =>
      match ← token name with
      | "context" => result := {result with positions := result.positions ++ List.range' 1 arity}
      | "flatten" | "bare" => result := {result with laws := result.laws ++ [modifier name]}
      | other => throw s!"unknown constructor modifier {other}"
    | _ => throw "invalid modifier"
  return result

def fieldAt (site : Atom) (field : Field) (body : Atom) : Atom := Id.run do
  if let .ok ("TyColl",[kind,_]) := node field.ty then
    let tag := match (token kind).toOption with
      | some "HashBag" => some "PBagRest"
      | some "HashSet" => some "PSetRest"
      | some "Vec" => some "PVecRest"
      | _ => none
    if let some k := tag then
      let member := makeNode "Element" "EElem" site [body]
      return makeNode "Pattern" k site [makeList "[Element]" site [member],label site "rest"]
  return field.binders.foldr (fun _ x => makeNode "Pattern" "PBinderAnon" site [x]) body

def around (site op : Atom) (fields : List Field) (i : Nat) (body : Atom) : Atom := Id.run do
  let args := fields.zipIdx.map fun (p,k) =>
    if i == k+1 then fieldAt site p body
    else makeNode "Pattern" "PVar" site [label site s!"x{k+1}"]
  if let [a] := args then
    if let .ok (tag,_) := node a then
      if ["PBagRest","PSetRest","PVecRest"].contains tag then return a
  let ports := args.map fun x => makeNode "CallArg" "CArg" site [x]
  return makeNode "Pattern" "PCall" site [op,makeList "[CallArg]" site ports]

def congruence (site op : Atom) (fields : List Field) (i : Nat) : Decode Atom := do
  let v := fun x => makeNode "Pattern" "PVar" site [label site x]
  let name := label site s!"{← token op}:{i}"
  let premise := makeNode "Premise" "PrStep" site [v "s",v "t"]
  let atField := around site op fields i
  return makeNode "RewriteRow" "RwIf" site
    [name,makeList "[Premise]" site [premise],atField (v "s"),atField (v "t")]

structure Declarations where
  terms : List Atom
  steps : List Atom := []

def lower (name : Atom) (vars : Option Atom) (order : List Atom) (body : Atom) :
    Decode Declarations := do
  let (result,items,words) ← match ← node body with
    | ("RBody",[ty,rhs]) => pure (ty,rhs,[])
    | ("RBodyWords",[ty,rhs,ws]) => pure (ty,rhs,← list ws)
    | _ => throw "expected a constructor body"
  let site := span body
  let read ← readParts (← list items)
  let fields ← reorder order read.fields
  let opts ← options words fields.length
  let params := makeList "[TermParam]" site (fields.map Field.parameter)
  let text := makeList "[SyntaxItem]" site read.places
  let mk := fun k args => makeNode "TermDecl" k site args
  let steps ← opts.positions.mapM (congruence site name fields)
  let ordinary := fun category => [name,params,text,category]
  let decl ← match vars,← node result with
    | none,("TyBase",[category]) => do
      let args := ordinary category
      if !opts.laws.isEmpty then
        if opts.wrapped || opts.policy.isSome then throw "incompatible collection modifiers"
        let suffix := if opts.unitName.isSome then "Unit" else ""
        pure (mk ("TDeclMod" ++ suffix) (args ++ [makeList "[Modifier]" site opts.laws] ++ opts.unitName.toList))
      else
        let pol := if opts.policy.isSome then "Policy" else ""
        let repr := if opts.wrapped then "Wrapped" else ""
        pure (mk ("TDecl" ++ pol ++ repr) (args ++ opts.policy.toList))
    | _,_ => do
      unless opts.laws.isEmpty do throw "a collection with sort parameters has no laws of its own"
      if !opts.laws.isEmpty || opts.unitName.isSome then throw "a collection with sort parameters has no laws of its own"
      if opts.wrapped || opts.policy.isSome then throw "unsupported policy on a constructor scheme"
      pure (mk "TPoly" [name,vars.getD (makeList "[Ident]" site []),params,text,result])
  return ⟨[decl],steps⟩

def expand (raw : Atom) : Decode Declarations := do
  match ← node raw with
  | ("TRule",[name,body]) | ("TRuleCore",[name,body]) | ("TRuleQuoted",[name,body]) =>
    lower name none [] body
  | ("TRulePoly",[name,vars,body]) | ("TRulePolyCore",[name,vars,body]) =>
    lower name (some vars) [] body
  | ("TRuleParts",[name,order,body]) | ("TRulePartsCore",[name,order,body])
  | ("TRulePartsQuoted",[name,order,body]) => lower name none (← list order) body
  | ("TRulePolyParts",[name,vars,order,body]) => lower name (some vars) (← list order) body
  | ("TConstants",[category,words]) =>
    let terms ← (← list words).mapM fun word => do
      let ("CWord",[w]) ← node word | throw "expected a literal constant"
      let s := span word
      return makeNode "TermDecl" "TDeclCore" s [w,makeList "[TermParam]" s [],
        makeList "[SyntaxItem]" s [makeNode "SyntaxItem" "SITerminal" s [w]],category]
    return {terms}
  | _ => return {terms := [raw]}

end Mettapedia.GSLT.LanguageDef.ModuleSource.ConstructorLines
