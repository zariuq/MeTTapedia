module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseSyntax

/-!
# From a constructor's notation to its explicit fields

The places in a notation and the parameters in its telescope have
independent orders. A written binder introduces a place in the notation
but no additional parameter. Its body owns the abstraction. Keep the
original tokens wherever they were supplied.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ConstructorLines

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token subterms)
open Judgments.Notation (makeNode makeList)
open Judgments.Notation.Short (span label)

structure Field where
  name : Atom
  ty : Atom
  binders : List (Option Atom) := []
  waiting : Bool := false

def Field.parameter (p : Field) : Atom :=
  let make := fun tag args => makeNode "TermParam" tag (span p.ty) args
  match p.binders with
  | [] => make (if p.waiting then "TPMultiEmpty" else "TPSimple") [p.name,p.ty]
  | some x :: _ => make "TPBinder" [x,p.name,p.ty]
  | none :: _ => make "TPAnon" [p.name,p.ty]

/-- Collect the written names of all binders in a body, including
those introduced after an anonymous domain. -/
def references (raw : Atom) : Decode (List String) := do
  match ← subterms raw with
  | ("SWritten",[x,rest]) => return (← token x) :: (← references rest)
  | ("SBound",[_,_,rest]) | ("SMany",[_,_,rest])
  | ("SNameless",[_,rest]) | ("SDeeper",[rest]) => references rest
  | ("SWaiting",[_]) | ("SBody",[_]) => return []
  | (tag,_) => throw s!"unexpected binder {tag}"
termination_by sizeOf raw

abbrev Names := List (String × Atom)

def written (items : List Atom) : Decode Names := do
  let mut referred := []
  let mut named := []
  for item in items do
    match ← node item with
    | ("RIBody",[body]) | ("RINamed",[_,body]) =>
      referred := (← references body) ++ referred
    | ("RIName",[x,ty]) => named := (← token x,ty) :: named
    | _ => pure ()
  let domains := named.filter fun p => referred.contains p.1
  unless (domains.map Prod.fst).Nodup do throw "a written binder has two declarations"
  return domains

def scope (names : Names) (name raw : Atom) : Decode Field := do
  let under := fun (x : Option Atom) (domain : Atom) (body : Field) (many : Bool) => do
    if body.waiting then throw "a waiting term stands below no binder"
    let ty := makeNode "TypeExpr" (if many then "TyMultiArrow" else "TyArrow")
      (span raw) [domain,body.ty]
    return ({body with ty, binders := x :: body.binders} : Field)
  match ← subterms raw with
  | ("SWritten",[x,rest]) =>
    let some ty := names.lookup (← token x) | throw s!"no sort was written for {← token x}"
    under x.val ty (← scope names name rest) false
  | ("SNameless",[ty,rest]) => under none ty (← scope names name rest) false
  | ("SBound",[x,ty,rest]) => under x.val ty (← scope names name rest) false
  | ("SMany",[x,ty,rest]) => under x.val ty (← scope names name rest) true
  | ("SWaiting",[ty]) => return {name,ty := ty,waiting := true}
  | ("SDeeper",[rest]) => scope names name rest
  | ("SBody",[ty]) => return {name,ty := ty}
  | (tag,_) => throw s!"unknown scope {tag}"
termination_by sizeOf raw

structure Reading where
  fields : List Field := []
  places : List Atom := []

def readParts (items : List Atom) : Decode Reading := do
  let binders ← written items
  let mut fields := #[]
  let mut places := #[]
  for item in items do
    let atItem := span item
    let unnamed := label atItem s!"argument:{fields.size}"
    let place := fun tag args => makeNode "SyntaxItem" tag atItem args
    let some p ← (do
      match ← node item with
      | ("RICategory",[ty]) => return some ({name := unnamed,ty} : Field)
      | ("RIFunction",[name,ty]) | ("RIName",[name,ty]) =>
        if (binders.lookup (← token name)).isSome then return none
        return some {name,ty}
      | ("RINamed",[name,body]) => return some (← scope binders name body)
      | ("RIBody",[body]) => return some (← scope binders unnamed body)
      | ("RIList",[name]) =>
        let ty := makeNode "TypeExpr" "TyBase" atItem [name]
        return some {name := unnamed,ty := makeNode "TypeExpr" "TyColl" atItem [label atItem "Vec",ty]}
      | _ => return none : Decode (Option Field)) | do
        match ← node item with
        | ("RIName",[x,_]) => places := places.push (place "SIVariable" [x])
        | ("RITerminal",[s]) => places := places.push (place "SITerminal" [s])
        | ("RISep",[sep]) => places := places.push (place "SISepItem" [sep])
        | ("RIDelim",[word,l,r]) =>
          unless (← token word) == "delim" do throw "expected delim"
          let some last := places.back? | throw "no collection before delimiters"
          let ("SIVariable",[x]) ← node last | throw "expected a collection before delimiters"
          places := places.pop.push (place "SIDelim" [x,l,r])
        | (tag,_) => throw s!"unknown rule item {tag}"
        continue
    fields := fields.push p
    places := places.push (place "SIVariable" [p.name])
  return ⟨fields.toList,places.toList⟩

def reorder (listed : List Atom) (fields : List Field) : Decode (List Field) := do
  let indexed ← fields.mapM fun p => do return (← token p.name,p)
  unless (indexed.map Prod.fst).Nodup do throw "duplicate field"
  if listed.isEmpty then return fields
  let mut result := #[]
  let mut keys := []
  for spec in listed do
    let (tag,name :: args) ← node spec | throw "expected an argument name"
    let key ← token name
    if keys.contains key then throw s!"repeated field {key}"
    keys := key :: keys
    let p ← match tag,args,indexed.lookup key with
      | "RPName",[],some p => pure p
      | "RPName",[],none => throw s!"missing sort for {key}"
      | "RPBody",[body],none => scope [] name body
      | "RPSort",[ty],none | "RPFunction",[ty],none => pure ({name,ty} : Field)
      | _,_,_ => throw s!"two declarations of {key}"
    result := result.push p
  for (key,_) in indexed do
    unless keys.contains key do throw s!"unlisted field {key}"
  return result.toList

end Mettapedia.GSLT.LanguageDef.ModuleSource.ConstructorLines
