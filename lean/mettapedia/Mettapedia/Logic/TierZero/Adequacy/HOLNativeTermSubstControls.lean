import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermSubstMeaning
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMachine
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphControls

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.TermInstantiation.Controls
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph

private def x := Name.global "x"
private def y := Name.global "y"
private def z := Name.global "z"
private def boundName := Name.global "b"

/-- The first x maplet wins. Its y replacement remains y even though y has
its own maplet. The other argument remains the same bound index under lambda. -/
private def binderCase : Option Bool := do
  let (g,t) := boolTy {}
  let (g,funTy) ← mkArrow g t t
  let (g,funTy2) ← mkArrow g t funTy
  let (g,f) ← mkFree g (.global "f") funTy2
  let (g,vx) ← mkFree g x t
  let (g,vy) ← mkFree g y t
  let (g,vz) ← mkFree g z t
  let (g,vb) ← mkFree g boundName t
  let (g,fx) ← mkApp g f vx
  let (g,before) ← mkApp g fx vb
  let (g,lam) ← «abstract» g boundName t before
  let (out,ids) ← substitute false g [(vy,vx),(vz,vx),(vz,vy)] [lam,lam,vx,vy]
  let [s,twin,afterX,afterY] := ids | none
  let .lam domain body ← keyAt? out s | none
  let .app half b ← keyAt? out body | none
  let .app op arg ← keyAt? out half | none
  return s == twin && afterX == vy && afterY == vz && domain == t && op == f &&
    arg == vy && keyAt? out b == some (TermKey.bound 0 t) && (checkTerms out).isSome

theorem repeated_simultaneous_under_binder : binderCase = some true := by decide +kernel

private def enteringResult : Option (List Id × List Id) := do
  let (g,b) := boolTy {}
  let (g,p) ← mkFree g x b
  let (g,q) ← mkFree g y b
  let granted := #[p,q]
  let (out,pr) ← fireWith graphBinding granted g (.inst [(q,p)]) [⟨[p,q,p],p,[0,1,0]⟩]
  guard (pr.conclusion = q ∧ (checkTerms out).isSome)
  return (pr.hypotheses,pr.grants)

theorem hypothesis_collapse_and_original_grants :
    enteringResult = some ([1,1,1],[0,1,0]) ∧ (∀ i : Id, i ∈ canonicalSet [1,1,1] ↔ i = 1) := by
  refine ⟨by decide +kernel,?_⟩
  simp

private def refusedCases : Option Bool := do
  let (g,t) := boolTy {}
  let (g,t') ← mkType g (.var (.global "A"))
  let (g,vx) ← mkFree g x t
  let (g,vy) ← mkFree g y t
  let (g,bad) ← mkFree g z t'
  let (g,scope) ← pushScope g 0 t
  let (g,openUse) ← boundUse g scope scope
  let openTerm := (← g.uses[openUse]?).term
  return (substitute false g [(vy,vx),(bad,vx)] [vx]).isNone &&
    (substitute false g [(openTerm,vx)] [vx]).isNone &&
    (substitute false g [(vy,openTerm)] [vx]).isNone &&
    (substitute false g [(vy,vx)] [openTerm]).isNone

theorem shadowed_bad_type_open_replacement_key_and_root : refusedCases = some true := by decide +kernel

private def reachableCases :=
  let children := fun i : Nat => if i = 3 then [0,0] else if i = 1 then [1] else []
  (HOLNativeReachable.compute 4 children [3,3],HOLNativeReachable.compute 4 children [3,1],
    HOLNativeReachable.compute 4 children [4])

theorem disjoint_cycle_only_rejects_its_dependency_cone :
    reachableCases = (some #[true,false,false,true],none,none) := by decide +kernel

private def reassemble (f : Id) : Nat → Graph → Id → Option (Graph × Id)
  | 0,g,leaf => some (g,leaf)
  | n+1,g,leaf => do
    let (g',t) ← reassemble f n g leaf
    let (g'',left) ← mkApp g' f t
    mkApp g'' left t

/-- Two shared roots must become the same independently constructed target
diamond, with no additional allocations when that construction is interned. -/
def sharedProfile (depth : Nat) : Option (Nat × Nat) := do
  let (g,ty,root) ← HOLNativeTermGraph.Controls.diamondGraph depth
  let (g,vx) ← mkFree g x ty
  let (g,vy) ← mkFree g y ty
  let (out,roots) ← substitute false g [(vy,vx)] [root,root]
  let [r,q] := roots | none
  let (verified,expected) ← reassemble 0 depth out vy
  guard (r = q ∧ r = expected ∧ verified.terms.size = out.terms.size)
  let _ ← checkTerms out
  return (g.terms.size,out.terms.size)

theorem shared_substitution_exact : sharedProfile 5 = some (13,23) := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.TermInstantiation.Controls
