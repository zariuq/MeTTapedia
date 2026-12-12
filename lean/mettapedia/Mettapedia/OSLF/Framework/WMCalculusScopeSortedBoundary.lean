module

public import Mettapedia.OSLF.Framework.WMCalculusOverlapSortedBoundary

/-!
# A checked forgetting vertex

The `Forget` constructor has a scope argument and a state argument. Its
outside-scope observation rule carries a premise; declaring the constructor does not
erase that premise or turn forgetting into unconditional observation equality.
This module checks formation and rule sorting for the scope-only vertex, not
semantic soundness of an arbitrary relation environment.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Mettapedia.OSLF.Framework.WMCalculusScopeSortedBoundary

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.AuthoredRuleSorting
open Mettapedia.OSLF.Framework.RedexPosition
open Mettapedia.OSLF.Framework.WMCalculusLanguageDef

def scopeOnlyVertex : WMExtVertex :=
  {wmExtVertexMinimal with forgetting := .scopeBased}

theorem scopeOnly_types :
    (wmExtVertexLanguageDef scopeOnlyVertex).types =
      ["State", "Query", "BinaryEvidence", "Scope"] := rfl

theorem scopeOnly_terms :
    (wmExtVertexLanguageDef scopeOnlyVertex).terms =
      coreTerms ++ [forgetDecl] := rfl

theorem scopeOnly_validation :
    (wmExtVertexLanguageDef scopeOnlyVertex).validate = [] := by
  decide +kernel

theorem scopeOnly_rewrites_checked :
    (wmExtVertexLanguageDef scopeOnlyVertex).rewrites.all
      (checkRewriteWellSorted
        (wmExtVertexLanguageDef scopeOnlyVertex)) = true := by
  decide +kernel

/-- The guard is part of the authored rule and is not discarded by the typed
signature extension. -/
theorem forgetOutside_has_guard :
    ruleForgetOutside.premises =
      [.relationQuery "outsideScope" [.fvar "S", .fvar "q"]] := rfl

theorem forgetOutside_sorted :
    RewriteWellSorted (wmExtVertexLanguageDef scopeOnlyVertex)
      ruleForgetOutside := by
  apply checkRewriteWellSorted_sound
  exact (List.all_eq_true.mp scopeOnly_rewrites_checked) _
    (by simp [wmExtVertexLanguageDef, scopeOnlyVertex,
      forgettingRules])

/-- The no-forgetting vertex does not silently gain a state mutation. -/
theorem noForgettingVertex_has_no_forget :
    forgetDecl ∉ (wmExtVertexLanguageDef wmExtVertexMinimal).terms := by
  decide +kernel

#print axioms scopeOnly_validation
#print axioms scopeOnly_rewrites_checked
#print axioms forgetOutside_sorted
#print axioms noForgettingVertex_has_no_forget

end Mettapedia.OSLF.Framework.WMCalculusScopeSortedBoundary
