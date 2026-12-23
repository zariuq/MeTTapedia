module

public import Mettapedia.Validation.GSLT.MovementReceipt
public import Mettapedia.GSLT.Compilation.Correctness.ContextualInd

/-!
# Collection addresses in a movement receipt

An address can point to a retained member of a set, a selection in
an unordered carrier or a contiguous interval of a vector. Recover the
ordinary one-hole context which the receipt abbreviates. The checker
then requires both the inner firing and its declared context rule,
and verifies both original endpoints against the resulting display.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.CollectionAddress

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax
open DependentJudgments Motion
open IndCompiler.Contextual
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open MovementReceipt (natural)

structure Split where
  start : Nat
  chosen : List Nat
  outside : List Nat

def split (kind : CollType) (size : Nat) (port : Atom) : Decode Split := do
  let all := List.range size
  match port with
  | .expression [.symbol "keep",index] =>
    let j ← natural index
    unless kind == .hashSet && j < size do throw "only a set can retain a member"
    return ⟨0,[j],all⟩
  | .expression [.symbol "segment",offset,length] =>
    let j ← natural offset
    let n ← natural length
    unless kind == .vec && j+n ≤ size && n != 1 && n < size do throw "invalid vector segment"
    return ⟨j,(all.drop j).take n,all.take j ++ all.drop (j+n)⟩
  | .expression (.symbol "cut" :: fields) =>
    if kind == .vec then throw "a vector requires a segment"
    let mut after := 0
    let mut chosen := []
    let mut taken := []
    for field in fields do
      let (index,keep) ← match field with
        | .expression [.symbol "keep",v] => pure (v,true)
        | v => pure (v,false)
      let j ← natural index
      unless after ≤ j && j < size do throw "unsorted, missing or repeated member"
      if keep && kind != .hashSet then throw "a bag cannot retain a member"
      chosen := j :: chosen
      if !keep then taken := j :: taken
      after := j+1
    let rest := all.filter fun j => !taken.contains j
    if chosen.length == 1 || rest.isEmpty then throw "use the ordinary member or root address"
    return ⟨0,chosen.reverse,rest⟩
  | _ => throw "unknown collection address"

example : (split .hashSet 3 (.expression [.symbol "cut",
    .expression [.symbol "keep",.grounded (.int 0)],.grounded (.int 1)])).map
      (fun r => (r.chosen,r.outside)) = .ok ([0,1],[0,2]) := by rfl

example : (split .hashBag 3 (.expression [.symbol "cut",
    .grounded (.int 1),.grounded (.int 1)])).isOk = false := by decide +kernel

variable (T : Theory) {n : Nat}

abbrev Part (n : Nat) := Term n × Pattern

def wrap (owner : String) (k : CollType) (a : Term n) (xs : List (Part n)) :
    Option (Part n) := do
  let args := ConstructorNames.collLit k a (xs.map Prod.fst)
  let t ← readHead T.entry owner [args]
  return (t,.apply owner [.collection k (xs.map Prod.snd) none])

def grouped (owner : String) (k : CollType) (a : Term n) (xs : List (Part n)) :
    Option (Part n) := do
  if let [v] := xs then return v
  let d ← (Display.declared T).find? fun r => r.label == owner
  let law ← d.algebra?
  guard law.flatten
  if xs.isEmpty then
    let u ← law.unit
    return (← readHead T.entry u [],.apply u [])
  wrap T owner k a xs

def residual (kind : CollType) (start : Nat) (outside ys : List (Part n)) :
    Option (List (Part n)) := do
  if kind == .vec then
    guard (outside.length ≤ ys.length)
    let k := ys.length - outside.length
    guard (((ys.take start ++ ys.drop (start+k)).map Prod.fst) = outside.map Prod.fst)
    return (ys.drop start).take k
  let mut inside := ys
  for (x,_) in outside do
    let j ← inside.findIdx? fun y => decide (y.1 = x)
    inside := inside.eraseIdx j
  return inside

/-- The selected terms keep their original binding depth, even when
the carrier is inside an abstraction. -/
def frames (q : Query T) (x y : Pattern) (port : Atom) :
    Decode (List (Query T × Pattern × Pattern × Nat)) := do
  let (law,a,u,v) ← match q.goal with
    | .step l r => do
      unless l.type = r.type do throw "a collection context must preserve its sort"
      pure (false,l.type,l.value,r.value)
    | .equation ty l r => pure (true,ty,l,r)
    | _ => throw "expected a step or equation at a carrier"
  let some (some owner,k,t,left) := collectionFields T u | throw "no source carrier"
  let .apply head [.collection j xs none] := x | throw "missing collection members"
  unless owner == head && j == k && xs.length == left.length do throw "wrong source shape"
  let selection ← split k xs.length port
  let items := left.zip xs
  let some before := selection.chosen.mapM (fun i => items[i]?) | throw "missing member"
  let some outside := selection.outside.mapM (fun i => items[i]?) | throw "missing remainder"
  let some l := grouped T owner k t before | throw "missing grouping law"
  let target ← match collectionFields T v, y with
    | some (some h,k',b,values),.apply g [.collection _ ys none] => do
      unless h == owner && g == h && k' == k && b = t && values.length == ys.length do
        throw "the carrier changed"
      pure (values.zip ys)
    | _,_ => pure [(v,y)]
  let some changed := residual k selection.start outside target
    | throw "the step changed the remainder"
  let choices := if k == .hashSet && changed.isEmpty then
      [changed] ++ target.map (fun p => [p])
    else [changed]
  let pres ← if k == .vec then do
      let some block := grouped T owner k t (outside.take selection.start) | throw "missing prefix"
      pure [block]
    else pure []
  let post := outside.drop selection.start
  let some (src,s) := wrap T owner k t (pres ++ l :: post) | throw "bad source carrier"
  return choices.filterMap fun focus => do
    let r ← grouped T owner k t focus
    let (dst,d) ← wrap T owner k t (pres ++ r :: post)
    let g := if law then Goal.equation a src dst else .step ⟨a,src⟩ ⟨a,dst⟩
    return ({q with goal := g},s,d,pres.length)

end Mettapedia.Validation.GSLT.CollectionAddress
