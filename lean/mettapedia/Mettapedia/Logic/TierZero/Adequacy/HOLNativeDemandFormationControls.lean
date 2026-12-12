module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationSession
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphControls

/-! Address-sensitive controls for the inferred typed requirements of open HOL syntax. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation.Controls
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph

protected def freshBinder : Option Bool := do
  let (g,a) ← mkType {} (.var (.global "A"))
  let (g,f) ← mkArrow g a a
  let (g,arg) := putNode g ⟨.bound 0 a,a,1⟩
  let (g,funOne) := putNode g ⟨.bound 1 f,f,2⟩
  let (g,body) ← appCode g funOne arg
  let c ← checkTerms g
  let (g,inner) ← lambdaCode g a body
  let d ← checkTerms g
  let (g,outer) ← lambdaCode g f inner
  let e ← checkTerms g
  return (← c[body]?).demands == {(0,a),(1,f)} &&
    (← d[inner]?).demands == {(0,f)} && ((← e[outer]?).demands == ∅)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation.Controls (freshBinder)

theorem two_successive_binders_discharge_the_exact_typed_slots : freshBinder = some true := by decide +kernel

/-- Both malformed applications and incorrect binders can have truthful
numeric depth and plausible result types. The typed slot conflict decides. -/
protected def collisions : Option Bool := do
  let (g,a) ← mkType {} (.var (.global "A"))
  let (g,f) ← mkArrow g a a
  let (g,arg) := putNode g ⟨.bound 0 a,a,1⟩
  let (g,funZero) := putNode g ⟨.bound 0 f,f,1⟩
  let valid := (checkTerms g).isSome
  let (mixed,p) ← appCode g funZero arg
  let (wrong,l) ← lambdaCode g f arg
  return valid && (← mixed.terms[p]?).need == 1 && (checkTerms mixed).isNone &&
    closedB wrong l && (checkTerms wrong).isNone
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation.Controls (collisions)

theorem conflicting_equal_depth_and_wrong_lambda_refused : collisions = some true := by decide +kernel

/-- The allocated graph remains linear although the object has repeated
nested subexpressions. Check both the shared transformed body and the final
binder against their complete typed slot sets. -/
def sharedProfile (depth : Nat) : Option (Nat × Nat × Nat) := do
  let (g,a,root) ← HOLNativeTermGraph.Controls.diamondGraph depth
  let closed ← closeBody g (.global "x") a root
  let rows ← checkTerms closed.graph
  guard ((← rows[closed.root]?).demands == {(0,a)})
  let (out,l) ← HOLNativeTermGraph.abstract g (.global "x") a root
  let finalRows ← checkTerms out
  guard ((← finalRows[l]?).demands == ∅)
  return (g.terms.size,closed.visited,out.terms.size)

theorem shared_diamond_preserves_typed_demands : sharedProfile 5 = some (12,12,24) := by decide +kernel

/-- The two instantiation methods are composed inside a binder. Term INST
replaces a free function while retaining the type on an open argument.
INST_TYPE must then change both the binder and that occurrence's demand. -/
protected def changedBinder : Option Bool := do
  let (g,a) ← mkType {} (.var (.global "source"))
  let (g,b) ← mkType g (.var (.global "target"))
  let (g,funTy) ← mkArrow g a a
  let (g,f) ← mkFree g (.global "f") funTy
  let (g,k) ← mkFree g (.global "k") funTy
  let (g,slot) := putNode g ⟨.bound 0 a,a,1⟩
  let (g,app) ← appCode g f slot
  let (g,lam) ← lambdaCode g a app
  let (ordinary,[l,r]) ← HOLNativeInference.substituteTerms g [(k,f)] [lam,lam] | none
  let .lam d body ← keyAt? ordinary l | none
  let .app fn arg ← keyAt? ordinary body | none
  let old ← checkTerms ordinary
  let (typed,[l',r']) ← HOLNativeInference.TypeInstantiation.substituteTypes ordinary [(b,a)] [l,r] | none
  let .lam d' body' ← keyAt? typed l' | none
  let .app fn' arg' ← keyAt? typed body' | none
  let new ← checkTerms typed
  return l == r && l' == r' && l != l' && d == a && fn == k && arg == slot &&
    (← old[body]?).demands == {(0,a)} && d' == b && fn != fn' && arg != arg' &&
    (← new[body']?).demands == {(0,b)} && (← new[arg']?).demands == {(0,b)} &&
    (← new[l']?).demands == ∅
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation.Controls (changedBinder)

theorem simultaneous_rewrites_update_open_slots_and_reuse_both_roots : changedBinder = some true := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation.Controls
