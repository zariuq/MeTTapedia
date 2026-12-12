module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeTermTotal
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermSubstControls

/-! Address-sensitive controls for constructive completeness of the two instantiation rules. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.SubstitutionControls
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeInference

/-- Two distinct types map to Bool. The separately preconstructed target
lambda must be reused, including its body, bound-slot metadata, and type. -/
def mergedLambda : Option Bool := do
  let (g,a) ← mkType {} (.var (.global "A"))
  let (g,b) ← mkType g (.var (.global "B"))
  let (g,t) := boolTy g
  let make (g : Graph) (domain codomain : Id) := do
    let (g,fn) ← mkArrow g domain codomain
    let (g,k) ← mkFree g (.global "k") fn
    let (g,scope) ← pushScope g 0 domain
    let (g,v) ← boundUse g scope scope
    let (g,f) ← closedUse g scope k
    let (g,body) ← appUse g f v
    let (g,root) ← absUse g scope body
    let term := (← g.uses[root]?).term
    return (g,term)
  let (g,input) ← make g a b
  let (g,target) ← make g t t
  let (out,roots) ← TypeInstantiation.substituteTypes g [(t,a),(t,b),(b,a)] [input,input]
  guard ((checkTerms g).isSome && (checkTerms out).isSome)
  return roots == [target,target] && (out.types.size,out.terms.size) == (g.types.size,g.terms.size)

theorem merged_types_reuse_preinstalled_bound_term : mergedLambda = some true := by decide +kernel

def domainChecks : Option Bool := do
  let (g,ty) ← mkType {} (.var (.global "A"))
  let (g,t) := boolTy g
  let (g,v) ← mkFree g (.global "p") ty
  let (g,s) ← pushScope g 0 ty
  let (g,bound) ← boundUse g s s
  let openTerm := (← g.uses[bound]?).term
  let absent := g.types.size
  return (TypeInstantiation.substituteTypes g [(t,ty),(absent,ty)] [v]).isNone &&
    (TypeInstantiation.substituteTypes g [(t,ty)] [openTerm]).isNone &&
    (TypeInstantiation.substituteTypes g [] [g.terms.size]).isNone &&
    (TypeInstantiation.substituteTypes g [(t,ty)] []).isSome &&
    (substituteTerms g [(v,v)] [v,v]).isSome && (substituteTerms g [(v,openTerm)] []).isNone

theorem unused_bad_maplets_empty_and_open_roots : domainChecks = some true := by decide +kernel

def repeatDiamond (f : Id) : Nat → Graph → Id → Option (Graph × Id)
  | 0,g,leaf => some (g,leaf)
  | n+1,g,leaf => do
    let (g',sub) ← repeatDiamond f n g leaf
    let (g'',left) ← mkApp g' f sub
    mkApp g'' left sub

/-- The expected polymorphic diamond is assembled independently from the new
source leaves. The interner must return the actual substituted ID at each
of the two observed roots without increasing either bank. -/
def sharedTypeProfile (depth : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let (g,a,root) ← HOLNativeTermGraph.Controls.diamondGraph depth
  let (g,b) ← mkType g (.var (.global "B"))
  let (out,roots) ← TypeInstantiation.substituteTypes g [(b,a)] [root,root]
  let [r,r'] := roots | none
  let (d,arr) ← mkArrow out b b
  let (d,arr2) ← mkArrow d b arr
  let (d,f) ← mkFree d (.global "f") arr2
  let (d,x) ← mkFree d (.global "x") b
  let (again,expected) ← repeatDiamond f depth d x
  guard (r = expected ∧ r' = expected ∧ again.types.size = out.types.size ∧ again.terms.size = out.terms.size)
  let _ ← checkTerms out
  return (g.types.size,out.types.size,g.terms.size,out.terms.size)

theorem typed_diamond : sharedTypeProfile 5 = some (4,6,12,24) := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.SubstitutionControls
