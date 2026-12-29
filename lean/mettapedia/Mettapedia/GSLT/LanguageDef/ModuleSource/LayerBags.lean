module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.LayerValidation

/-!
# Rewrites among the members of a flattened bag

A free congruence of a bag can be expressed by keeping the other
members through every rewrite. This presentation is used only when
the other members pass through unchanged, no toll is attached to the
congruence, and no equation at the subject sort identifies a bag or a
unit with another term.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Layers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token)
open Judgments.Notation (makeNode makeList)
open Judgments.Notation.Short (span label)

def bagAt (sort : String) (op : Operation) : Bool := Id.run do
  unless op.flatten && op.result == sort && op.collection == some "HashBag" do return false
  let [ty] := op.arguments | return false
  let .ok ("TyColl",[_,t]) := node ty | return false
  return (typeHead t).toOption == some sort

def members (bag : String) (term : Atom) : Option (List Atom × Option String) := do
  let inside := match application term with
    | some (name,[arg]) => if name == bag then arg else term
    | _ => term
  let (tag,args) ← (node inside).toOption
  let values := fun xs => do
    (← (list xs).toOption).mapM fun item => do
      let ("EElem",[p]) ← (node item).toOption | none
      return p
  match tag,args with
  | "PBag",[xs] => return (← values xs,none)
  | "PBagRest",[xs,name] => return (← values xs,some (← (token name).toOption))
  | "PRestOnly",[name] => return ([],some (← (token name).toOption))
  | "PEmpty",[] => return ([],none)
  | _,_ => none

def congruence (v : Vocabulary) (bag : String) (r : Row) : Bool := Id.run do
  let [condition] := r.conditions | return false
  let .ok ("PrStep",[x,y]) := node condition | return false
  let some ([l],some s) := members bag r.left | return false
  let some ([t],some u) := members bag r.right | return false
  let some a := variableName v x | return false
  let some b := variableName v y | return false
  return s == u && s != a && s != b && variableName v l == some a && variableName v t == some b

def single (v : Vocabulary) (bag : String) (term : Atom) : Bool := Id.run do
  if (variableName v term).isSome || (members bag term).isSome then return false
  if (application term).isSome then return true
  return (node term).toOption.map Prod.fst == some "PVar"

def separate (v : Vocabulary) (bag : Operation) (eqn : Atom) : Bool := Id.run do
  let .ok (_,fields) := node eqn | return false
  let right :: left :: _ := fields.reverse | return false
  let rootsSeen := roots v [] left ++ roots v [] right
  if !rootsSeen.isEmpty && !rootsSeen.contains bag.result then return true
  let other := fun term => single v bag.name term &&
    (match application term with
     | some (head,[]) => some head != bag.unitName
     | _ => true)
  return other left && other right

def withOthers (r : Row) (bag : String) (xs : List Atom) (rest : Atom) : Atom :=
  let members := xs.map fun x => makeNode "Element" "EElem" (span x) [x]
  let body := if members.isEmpty then makeNode "Pattern" "PRestOnly" r.site [rest]
    else makeNode "Pattern" "PBagRest" r.site [makeList "[Element]" r.site members,rest]
  let args := [makeNode "CallArg" "CArg" r.site [body]]
  makeNode "Pattern" "PCall" r.site [label r.site bag, makeList "[CallArg]" r.site args]

def pass (v : Vocabulary) (bag : String) (r : Row) : Option Row := do
  let lhs := members bag r.left
  let rhs := members bag r.right
  let context ← (bindings r.context).toOption
  let conditions := r.conditions.flatMap (free v)
  match lhs,rhs with
  | some (taken,some x),some (made,some y) =>
    guard (x = y)
    guard (!((taken ++ made).flatMap (free v) ++ conditions).contains x)
    return r
  | some (_,some _),_ | _,some (_,some _) => none
  | _,_ =>
    guard (lhs.isSome || single v bag r.left)
    let used := context.map Prod.fst ++ free v r.left ++ free v r.right ++ conditions
    let fresh := ((List.range (used.length+1)).map fun i =>
      "rest" ++ String.ofList (List.replicate i '\''))
    let x ← fresh.find? (!used.contains ·)
    let rest := label r.site x
    return {r with left := withOthers r bag ((lhs.map Prod.fst).getD [r.left]) rest
                   right := withOthers r bag ((rhs.map Prod.fst).getD [r.right]) rest}

/-- If any rewrite needs its own reading of the whole bag, retain all
the original declarations, including the congruence. -/
def amongMembers (layer : Layer) (v : Vocabulary) (before : List Atom) (rows prices : List Row) :
    List Row := Id.run do
  let [bag] := v.constructors.filter (bagAt layer.subject) | return rows
  let [lift] := rows.filter (congruence v bag.name) | return rows
  if prices.any (·.name == lift.name) then return rows
  if !(before.flatMap (atBlock "BEquations")).all (separate v bag) then return rows
  let ordinary := rows.filter (·.name != lift.name)
  if ordinary.length + 1 != rows.length then return rows
  return (ordinary.mapM (pass v bag.name)).getD rows

end Mettapedia.GSLT.LanguageDef.ModuleSource.Layers
