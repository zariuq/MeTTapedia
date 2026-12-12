module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceRefinement
public import Mettapedia.Languages.HOLLight.ProofSystem

/-! Semantic interpretation of a live graph inference. A request on issued,
derivable premises yields a source derivation with the graph's grant support.
The interpretation uses the source soundness theorem; execution never builds
a source certificate. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Logic Mettapedia.Languages.HOLLight Mettapedia.Languages.OpenTheory
open HOLNativeTermGraph

theorem fire_derives {w : Symbols} {g out : Graph} {grants : Array Id} {op : Primitive}
    {ps : List Parts} {logical : List Theorem} {result : Parts} (policy : AxiomPolicy) [DecidablePred policy]
    (stages : CheckedStages w g op ps out)
    (licensed : ∀ i s, GrantAt w g grants i s → policy s)
    (inputs : List.Forall₂ (Input w g grants) ps logical)
    (issued : ∀ th ∈ logical, Derives (Rule policy) th)
    (fire : fireWith graphBinding grants g op ps = some (out,result)) :
    ∃ th, Represents w out grants result th ∧ Derives (Rule policy) th := by
  obtain ⟨_,req,th,_,psEq,checked,rep⟩ := fire_refines policy stages licensed inputs fire
  have semantics := (RuleRequest.check_eq_some_iff policy req th).mp checked
  refine ⟨th,rep,.node logical th ?_ issued⟩
  cases req with
  | inference r => exact Or.inl ⟨r,psEq,semantics⟩
  | «axiom» s => exact Or.inr ⟨s,psEq.symm,semantics⟩

theorem fire_models {w : Symbols} {g out : Graph} {grants : Array Id} {op : Primitive}
    {ps : List Parts} {logical : List Theorem} {result : Parts}
    (stages : CheckedStages w g op ps out)
    (licensed : ∀ i s, GrantAt w g grants i s → emptyAxiomPolicy s)
    (inputs : List.Forall₂ (Input w g grants) ps logical)
    (issued : ∀ th ∈ logical, Derives (Rule emptyAxiomPolicy) th)
    (fire : fireWith graphBinding grants g op ps = some (out,result))
    (model : HOL.HenkinModel AtomicTy Symbol) (extensional : model.FunctionsRespectEqv) :
    ∃ th, Represents w out grants result th ∧ ∃ φ, Translates [] th.sequent.concl.term .prop φ ∧
      ((∀ ψ ∈ translatedHypotheses th.sequent.hyp, model.models ψ) → model.models φ) := by
  obtain ⟨th,rep,derived⟩ := fire_derives emptyAxiomPolicy stages licensed inputs issued fire
  have proof := derives_shared emptyAxiomPolicy derived
  refine ⟨th,rep,derives_models variableFreeSubstitutionClosed_empty proof ?_ model extensional ?_⟩
  · intro tag member
    rw [axioms_eq_empty_of_emptyAxiomPolicy proof] at member
    exact absurd member (Finset.notMem_empty _)
  · exact fun _ member => absurd member (Set.notMem_empty _)

#print axioms fire_derives
#print axioms fire_models
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
