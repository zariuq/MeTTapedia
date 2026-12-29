module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.LayerBags

/-!
# Reading a layer as ordinary declaration blocks

Start from an assembled presentation. A layer replaces its rewrites
while keeping the equations and judgment declarations. Steps in the
premises pass the remaining resource along in their original order.
The new constructor and the resource parameters are in scope before
the resulting clauses are elaborated.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Layers

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token)
open Judgments.Notation (makeNode makeList)
open Judgments.Notation.Short (span)

variable (layer : Layer)

def step : Atom → Bool
  | raw => match node raw with
    | .ok ("PrStep",[_,_]) | .ok ("PrScopedStep",[_,_,_,_]) => true
    | _ => false

def threadOne (i : Nat) (raw : Atom) : Atom :=
  let before := fun x => layer.beside x (layer.variable i)
  let after := fun y => layer.beside y (layer.variable (i+1))
  let make := fun kind fields => makeNode "Premise" kind (span raw) fields
  match node raw with
  | .ok ("PrStep",[x,y]) => make "PrStep" [before x,after y]
  | .ok ("PrScopedStep",[ds,_,x,y]) => make "PrScopedStep" [ds,ty layer.result,before x,after y]
  | _ => raw

def thread (i : Nat) : List Atom → List Atom
  | [] => []
  | p :: ps => threadOne layer i p :: thread (if step p then i+1 else i) ps

theorem thread_length (i : Nat) (ps : List Atom) : (thread layer i ps).length = ps.length := by
  induction ps generalizing i <;> simp [thread, *]

/-- At each position the incoming purse has advanced by precisely
the number of steps before it. Non-step conditions keep their positions. -/
theorem thread_append (i : Nat) (before after : List Atom) :
    thread layer i (before ++ after) =
      thread layer i before ++ thread layer (i + before.countP step) after := by
  induction before generalizing i with
  | nil => simp [thread]
  | cons p ps ih =>
    cases h : step p <;> simp [thread,h,ih,Nat.add_comm,Nat.add_left_comm]

def replaceRest (v : Vocabulary) (i : Nat) (raw : Atom) : Atom :=
  if variableName v raw == some layer.held then layer.variable i
  else match raw with
    | .expression xs => .expression (xs.map (replaceRest v i))
    | _ => raw

def resourceContext (last : Nat) : List Atom :=
  (List.range (last+1)).map fun i =>
    makeNode "Binding" "CBinding" layer.site [layer.slot i,layer.resource]

def price (v : Vocabulary) (r : Row) (toll : Option Row) : Decode Row := do
  let last := r.conditions.countP step
  let left := (toll.map Row.left).getD (layer.variable 0)
  let right := (toll.map Row.right).getD (layer.variable 0)
  let asks := (toll.map Row.conditions).getD []
  let declared := layer.held :: (← bindings r.context).map Prod.fst
  let extra ← ((toll.map Row.context).getD []).filterM fun x => do
    let ("CBinding",[key,_]) ← node x | throw "expected a variable declaration"
    return !declared.contains (← token key)
  return {r with context := r.context ++ extra ++ resourceContext layer last
                 conditions := asks ++ thread layer 0 r.conditions
                 left := layer.beside r.left left
                 right := layer.beside r.right (replaceRest layer v last right)}

def rewriteBlock (raw : Atom) : Bool := match node raw with
  | .ok ("BRewrites",_) => true
  | _ => false

/-- The source of a layer, with its prices associated by rewrite name.
The same clauses feed the declaration and the sorted semantic readers. -/
structure Plan where
  header : Layer
  words : Vocabulary
  standing : List Atom
  actions : List Row
  prices : List Row

def plan (before : List Atom) (raw : Atom) : Decode Plan := do
  let (layer,tolls) ← readHead raw
  let v ← vocabulary before
  checkStanding layer v before
  let rows ← (before.flatMap (atBlock "BRewrites")).mapM row
  let prices ← tolls.mapM row
  for r in rows do checkRewrite layer v r
  unless (prices.map Row.name).Nodup do throw "a layer names a rewrite twice"
  for toll in prices do
    match rows.filter (·.name == toll.name) with
    | [] => throw s!"a layer names an unknown rewrite {toll.name}"
    | [r] => checkToll layer v r toll
    | _ => throw s!"several source rewrites have the name {toll.name}"
  let charged := amongMembers layer v before rows prices
  return ⟨layer,v,before.filter (!rewriteBlock ·),charged,prices⟩

def Plan.write (p : Plan) : Decode (List Atom) := do
  let ⟨layer,v,rest,charged,prices⟩ := p
  let paid ← charged.mapM fun r => price layer v r (prices.find? (·.name == r.name))
  let types := if v.sorts.contains (← token layer.result) then [] else
    [block layer.site "BTypes" "[SortRow]" [makeNode "SortRow" "SRow" layer.site [layer.result]]]
  let terms := block layer.site "BTerms" "[TermDecl]" [layer.constructor]
  let rewritten := if paid.isEmpty then [] else [block layer.site "BRewrites" "[RewriteRow]" (paid.map Row.write)]
  return rest ++ types ++ [terms] ++ rewritten

def apply (before : List Atom) (raw : Atom) : Decode (List Atom) := do
  (← plan before raw).write

/-- Layers in the same presentation act in order. Only the complete
preceding presentation is transformed at each declaration. -/
def blocks (rows : List Atom) : Decode (List Atom) := do
  if !rows.any (fun b => (node b).toOption.map Prod.fst == some "BLayer") then return rows
  let mut prior := []
  for b in rows do
    if (← node b).1 = "BLayer" then prior ← apply prior b
    else prior := prior ++ [b]
  return prior

#print axioms thread_length
#print axioms thread_append

end Mettapedia.GSLT.LanguageDef.ModuleSource.Layers
