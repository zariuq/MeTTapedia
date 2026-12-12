module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRegion
public import Mettapedia.GSLT.Dynamics.RegionRecipes

/-!
# The specialized-ask recipe

Use the block made by partial evaluation of the known definition,
with the exact entry bindings. A block resumes the ordinary goal
sequence after its known prefix. It does not delete the untried
alternatives, including alternatives with the same answer value.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.SpecializationRecipe

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand)
open Mettapedia.GSLT.Dynamics.ObservationQualified (Candidate)
open Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes (Recipe boundary summarize candidateOfChecked)
open Mettapedia.Logic.LP
open ConditionRegion (Search Site ordinary Method)
open FirstOrderTerms (Bindings)

variable {σ : LPSignature} {F V Scope : Type} [DecidableEq σ.vars] [DecidableEq V] [DecidableEq F]
  [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  {search : Search σ F V Scope} {service : Answers F (Term σ) V (Bindings σ)}
  (plan : SpecializedAsks search.matcher service)

/-- Enter the block with the same local success/failure boundaries as an
ordinary observation of the entered segment. The enclosing state is retained. -/
def residual (site : Site search)
    (block : { code : StaticAsk V (Bindings σ) //
      code = StaticAsk.compile search.matcher service site.condition site.matchState.base.bindings }) :
    { answers : List (PointedMatch V (Bindings σ)) // answers = site.localPending service } :=
  ⟨(block.val.resume site.allowance site.store site.condition site.rest site.matchState .fire .quiescent).pending
      search.matcher service search.rules, by
    rw [block.property, StaticAsk.pending_solve]
    rfl⟩

def candidate (demand : Demand) :
    Candidate (boundary (ordinary (search := search) service) demand) Method :=
  candidateOfChecked demand .specialize
    (fun site => match plan.resolve? site.condition site.matchState.base.bindings with
      | none => none
      | some block =>
        some ⟨summarize demand ([(residual site block).val], site.cursor.state), by
          rw [(residual site block).property]
          rfl⟩)
    (fun _ => ⟨1, 0⟩) 2

def recipe : Recipe (ordinary (search := search) service) Method where
  licence := .timed
  shape := fun site => (plan.resolve? site.condition site.matchState.base.bindings).isSome
  side := fun _ => true
  grade := none
  candidate := fun demand _ => candidate plan demand

end Mettapedia.Machines.TIsa.Derivation.Conditions.SpecializationRecipe
