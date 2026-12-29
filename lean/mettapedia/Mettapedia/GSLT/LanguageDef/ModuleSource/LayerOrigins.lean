module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Layers
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly

/-!
# Shared rewrites under a local layer

An occurrence of a rewrite is identified by the instance that supplied
it and its name. Charging that instance changes what it does. Two
references to one charged instance can be joined. Joining it back to
the uncharged reference would give one occurrence two meanings.

Ordinary applications use the declaration environment and application
order of the module reader. A let supplies its value once. A local
extension operates on that value before it enters the rest of the join.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Layers.Origins

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token subterms elements)
open ParametricAssembly (Link Build)

abbrev Declaration := Theory × List Atom
abbrev Origin := Nat × String

structure Part where
  id : Nat
  rows : List Atom
  actions : List Origin

def part (id : Nat) (rows : List Atom) : Decode Part := do
  let labels ← (rows.flatMap (atBlock "BRewrites")).mapM fun r => do
    let (_,x::_) ← node r | throw "missing name of a rewrite"
    return (id,← token x)
  return ⟨id,rows,labels⟩

def Part.standing (p : Part) : Part :=
  ⟨p.id,p.rows.filter (!rewriteBlock ·),[]⟩

structure Value where
  parts : List Part := []
  interfaces : List Path := []

def Value.rows (v : Value) := v.parts.flatMap Part.rows

def Value.actions (v : Value) := v.parts.flatMap Part.actions

/-- The version of a rewrite is the part in which it now stands. -/
def conflict (a b : Value) : Option Origin :=
  a.parts.findSome? fun x => b.parts.findSome? fun y =>
    if x.id == y.id then none else x.actions.find? y.actions.contains

def join (a b : Value) : Decode Value := do
  if let some (_,name) := conflict a b then
    throw s!"two meanings of the same rewrite {name} in a join"
  let extra := b.parts.filter fun x => !a.parts.any (·.id == x.id)
  return ⟨a.parts ++ extra,(a.interfaces ++ b.interfaces).eraseDups⟩

theorem compatible {a b c : Value} (joined : join a b = .ok c)
    {x y : Part} (left : x ∈ a.parts) (right : y ∈ b.parts)
    {origin : Origin} (here : origin ∈ x.actions) (there : origin ∈ y.actions) : x.id = y.id := by
  cases h : conflict a b with
  | some pair =>
    rcases pair with ⟨index,name⟩
    rw [join,h] at joined
    contradiction
  | none =>
    simp only [conflict,List.findSome?_eq_none_iff] at h
    have entry := h x left y right
    by_contra diff
    simp only [beq_eq_false_iff_ne.mpr diff, Bool.false_eq_true, ↓reduceIte,
      List.find?_eq_none] at entry
    exact entry origin here (List.contains_iff_mem.mpr there)

theorem shared {a c : Value} (joined : join a a = .ok c) : c.parts = a.parts := by
  have none : a.parts.filter (fun x => !a.parts.any (·.id == x.id)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun x member => ?_
    have h : a.parts.any (·.id == x.id) = true := List.any_eq_true.mpr ⟨x,member,by simp⟩
    simp [h]
  unfold join at joined
  split at joined
  · contradiction
  · cases joined
    simp [none]

def fresh : Build Nat := do
  let id ← get
  set (id+1)
  return id

/-- Each inherited rewrite is removed from its old part, retaining
the identity of the other declarations. Its original identity travels
with the price even across a second layer. -/
def extend (prepare : List Atom → Decode (List Atom)) (v : Value) (raw : Atom) : Build Value := do
  let id ← fresh
  if (← node raw).1 != "BLayer" then
    return {v with parts := v.parts ++ [← part id [raw]]}
  let source ← prepare (v.rows ++ [raw])
  let some decl := source.getLast? | throw "missing layer"
  let p ← plan source.dropLast decl
  let paid ← p.write
  let prior := v.parts.map Part.standing
  let added := paid.drop p.standing.length
  return ⟨prior ++ [⟨id,added,v.actions⟩],[]⟩

/-- Pass each already evaluated argument by one reference. Its
declarations are restored in place wherever the body uses that
reference. Ordinary applications still receive fresh instance numbers. -/
def argument (i : Nat) (v : Value) : ParametricAssembly.Plan :=
  ⟨[⟨i,[],[]⟩],v.interfaces,[i],[]⟩

def invoke (prior : List Declaration) (path : Path) (args : List Value) : Build Value := do
  let values ← args.mapM fun v => do return (← fresh,v)
  let env := ParametricAssembly.environment [] (prior.reverse.map Prod.fst)
  let p ← env path (values.map fun (id,v) => argument id v)
  let links := p.parts.map fun i => Link.mk i.id i.parents
  let mut result := Value.mk [] []
  for id in ParametricAssembly.rootOrder links do
    let some inst := p.parts.find? (·.id == id) | throw "missing declaration instance"
    let source ← match inst.target with
      | [] => do
        let some v := values.lookup id | throw "missing theory argument"
        pure v
      | [name] => do
        let some (_,rows) := prior.find? (·.1.name == name) | throw s!"missing declaration {name}"
        pure (Value.mk [← part id rows] [])
      | _ => throw "a layer needs the declarations of the imported theory"
    result ← join result source
  return {result with interfaces := p.interfaces}

abbrev Variables := List (String × Value)

def expression (prior : List Declaration) (prepare : List Atom → Decode (List Atom))
    (scope : Variables) (raw : Atom) : Build Value := do
  match ← subterms raw with
  | ("MRef",[x]) =>
    let name ← token x
    if name == "Empty" then return {}
    let some value := scope.lookup name | throw s!"unbound theory variable {name}"
    return value
  | ("MApply",[path,args]) =>
    let actual ← (← elements args).mapM fun a => expression prior prepare scope a.val
    invoke prior (← LbnfDecode.path path) actual
  | ("MJoin",[left,right]) =>
    let a ← expression prior prepare scope left
    let b ← expression prior prepare scope right
    join a b
  | ("MLet",[name,value,body]) =>
    let v ← expression prior prepare scope value
    expression prior prepare ((← token name,v) :: scope) body
  | ("MExtend",[parent,first,more]) =>
    let v ← expression prior prepare scope parent
    (first.val :: (← list more)).foldlM (extend prepare) v
  | ("MBlocks",[first,more]) =>
    (first.val :: (← list more)).foldlM (extend prepare) {}
  | _ => throw "malformed expression below a layer"
termination_by sizeOf raw
decreasing_by
  all_goals first | exact lt_trans a.property args.property | exact parent.property | exact left.property |
    exact right.property | exact value.property | exact body.property

/-- Inspect expression positions only. Rule bodies may mention
the word Layer as an ordinary constructor. -/
def contains : Atom → Bool
  | .expression [.symbol "LbnfAstNodeV1",_,.grounded (.string tag),_,fields] =>
    match tag with
    | "BLayer" => true
    | "MTheory" | "MApply" | "MJoin" | "MLet" | "MBlocks" | "MExtend" => contains fields
    | _ => false
  | .expression [.symbol "LbnfAstListV1",_,_,fields] => contains fields
  | .expression [.symbol "LCons",x,rest] => contains x || contains rest
  | _ => false
termination_by structural raw => raw

#print axioms compatible
#print axioms shared

end Mettapedia.GSLT.LanguageDef.ModuleSource.Layers.Origins
