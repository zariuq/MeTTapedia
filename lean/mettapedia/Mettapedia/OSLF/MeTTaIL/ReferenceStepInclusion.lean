module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-! # Transporting a reference step along inclusion of rewrite rows

The five-field reference matcher uses the same syntactic matching operation
for every language. A copied rewrite can occupy a new index. Rebuild the
witness at that index and transport every recursive premise with the same
source, endpoints and bindings. External queries retain their environment.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Syntax
open Match (Bindings)
open Engine (RelationEnv)

variable {small large : LanguageDef.Source} {env : RelationEnv}

mutual
theorem liftStepWitness (includeRows : small.rewrites ⊆ large.rewrites) :
    ∀ (witness : Witness) {s t : Pattern},
      StepValid env small s witness t → ∃ w, StepValid env large s w t
  | .rule _ _ ws, _, _, valid => by
    cases valid with
    | rule lookup matched premises reduced =>
      obtain ⟨index,bound,same⟩ := List.getElem_of_mem (includeRows (List.mem_of_getElem? lookup))
      obtain ⟨ws',passed⟩ := liftPremiseList includeRows ws premises
      exact ⟨_, .rule (by rw [List.getElem?_eq_getElem bound,same]) matched passed reduced⟩
  | .base _, _, _, valid => by cases valid
  | .premiseStep .., _, _, valid => by cases valid
  | .forAll _, _, _, valid => by cases valid

theorem liftPremiseWitness (includeRows : small.rewrites ⊆ large.rewrites) :
    ∀ (witness : Witness) {sites : Frame} {initial final : Bindings} {premise : Premise},
      PremiseValid env small sites initial premise witness final →
        ∃ w, PremiseValid env large sites initial premise w final
  | .base _, _, _, _, premise, valid => by
    cases valid with
    | base baseCase member =>
      cases premise with
      | freshness _ | relationQuery _ _ => exact ⟨_, .base baseCase member⟩
      | _ => cases baseCase
  | .premiseStep step _ _ _, _, _, _, _, valid => by
    cases valid with
    | step endpoints moved below matched merged =>
      obtain ⟨w,performs⟩ := liftStepWitness includeRows step below
      exact ⟨_, .step endpoints moved performs matched merged⟩
  | .forAll ws, _, _, _, _, valid => by
    cases valid with
    | forAll lookup checked =>
      obtain ⟨ws',all⟩ := liftQuantifiedList includeRows ws checked
      exact ⟨_, .forAll lookup all⟩
  | .rule .., _, _, _, _, valid => by cases valid

theorem liftPremiseList (includeRows : small.rewrites ⊆ large.rewrites) :
    ∀ (witnesses : List Witness) {sites : Frame} {initial final : Bindings} {premises : List Premise},
      PremisesValid env small sites initial premises witnesses final →
        ∃ ws, PremisesValid env large sites initial premises ws final
  | [], _, _, _, _, valid => by cases valid; exact ⟨[], .nil _⟩
  | w :: ws, _, _, _, _, valid => by
    cases valid with
    | cons first rest =>
      obtain ⟨_,h⟩ := liftPremiseWitness includeRows w first
      obtain ⟨_,t⟩ := liftPremiseList includeRows ws rest
      exact ⟨_, .cons h t⟩

theorem liftQuantifiedList (includeRows : small.rewrites ⊆ large.rewrites) :
    ∀ (witnesses : List Witness) {sites : Frame} {bindings : Bindings} {param : String}
      {body : Premise} {elements : List Pattern},
      ForAllValid env small sites bindings param body elements witnesses →
        ∃ ws, ForAllValid env large sites bindings param body elements ws
  | [], _, _, _, _, _, valid => by cases valid; exact ⟨[], .nil⟩
  | w :: ws, _, _, _, _, _, valid => by
    cases valid with
    | cons first rest =>
      obtain ⟨_,h⟩ := liftPremiseWitness includeRows w first
      obtain ⟨_,t⟩ := liftQuantifiedList includeRows ws rest
      exact ⟨_, .cons h t⟩
end

theorem step_of_rewrite_inclusion (includeRows : small.rewrites ⊆ large.rewrites) {s t : Pattern} (step : Step env small s t) : Step env large s t := by
  obtain ⟨w,proof⟩ := step
  exact liftStepWitness includeRows w proof

theorem reachable_of_rewrite_inclusion (includeRows : small.rewrites ⊆ large.rewrites) {s t : Pattern}
    (path : Relation.ReflTransGen (Step env small) s t) : Relation.ReflTransGen (Step env large) s t :=
  Relation.ReflTransGen.mono (fun _ _ one => step_of_rewrite_inclusion includeRows one) _ _ path

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
