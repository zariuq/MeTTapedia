module

public import Mettapedia.GSLT.Dynamics.RegionObservationRecipes
public import Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipeExamples
public import Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRecipeExamples
public import Mettapedia.Machines.TIsa.Derivation.Conditions.IndexedRecipeExamples

/-!
# The condition-segment catalogue

All these routes enter the same local boundary. A table specific to
the current read view can join the register, indexed and specialized
routes there. The data observers are offered at their own boundary;
their first-answer licence never becomes a whole-machine drain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRegion

open Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes (Recipe)
open Mettapedia.Logic.LP
open FirstOrderTerms (Bindings)

variable {σ : LPSignature} {F V Scope : Type} [DecidableEq σ.vars] [DecidableEq V]
  [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq F]
  {search : Search σ F V Scope} (service : Answers F (Term σ) V (Bindings σ))

def registry (plan : SpecializedAsks search.matcher service) (columns : CandidateAccess search.matcher)
    (tabled : List (Recipe (ordinary (search := search) service) Method)) :
    List (Recipe (ordinary (search := search) service) Method) :=
  [RegisterRecipe.recipe service, SpecializationRecipe.recipe plan, IndexedRecipe.recipe service columns] ++ tabled

end Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRegion
