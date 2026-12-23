module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.StandardSoundness

/-!
# HOL Light's page does not derive `F`

The definitions and axioms of HOL Light hold in a model whose functions are all functions and whose individuals
are the natural numbers (`SourceProfileModels`). The model there has nine of the page's definitions; here it gets
the tenth, `\/`. What HOL Light proves is therefore true in the model, and `F` is not.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight
open Mettapedia.Languages.HOLLight.DefinitionAdapters
open Mettapedia.Languages.HOLLight.StandardTheoryInterpretation.Source

/-! ## The definition of `\/` in HOL Light's theory -/

theorem disjunction_admission : (admitConstantInTheory ontoResult.context
    (ExportReplay.instanceCertificates ontoResult.context.signature) (.global "\\/") disjunctionBody).isSome = true := by
  decide +kernel

/-- HOL Light's theory after its definitions and `\/`. -/
@[irreducible] def disjunctionResult : ContextConstantDefinitionResult :=
  (admitConstantInTheory ontoResult.context (ExportReplay.instanceCertificates ontoResult.context.signature)
    (.global "\\/") disjunctionBody).get disjunction_admission

theorem disjunctionAdmitted : admitConstantInTheory ontoResult.context
    (ExportReplay.instanceCertificates ontoResult.context.signature) (.global "\\/") disjunctionBody =
      some disjunctionResult := by
  unfold disjunctionResult
  exact (Option.some_get disjunction_admission).symm

/-! ## The model -/

/-- The model of the definitions and the axioms, with all ten definitions. -/
noncomputable def standardFrame : RegisteredReplayModels.Frame.{0} SourceProfile.primitiveContext
    SourceProfileModels.policy disjunctionResult.context
      (SourceProfileModels.referenceCache ++ [disjunctionResult.output.definitionTheorem].toArray) :=
  SourceProfileModels.referenceFrame.constantAdmitted SourceProfileModels.primitives _ _ _ _ disjunctionAdmitted
    (theoremFormedB_sound _ (ExportReplay.instanceCertificates disjunctionResult.context.signature)
      (by decide +kernel))

/-- What each definition returns belongs to the theory of the model. -/
theorem definition_recorded (c : Defined Unit) {r : ConstantDefinitionResult}
    (accepted : checkConstantDefinition c.name c.source = some r) :
    r.definitionTheorem ∈ SourceProfileModels.referenceCache ++ [disjunctionResult.output.definitionTheorem].toArray := by
  have listed : StandardTheoryInterpretation.referenceHistory.records = [truthResult, conjunctionResult,
      implicationResult, universalResult, existentialResult, falsityResult, negationResult, oneOneResult, ontoResult] := by
    kernel_rfl
  have inside : ∀ {context : TheoryContext} {instances} {result : ContextConstantDefinitionResult},
      admitConstantInTheory context instances c.name c.source = some result →
        result ∈ StandardTheoryInterpretation.referenceHistory.records →
          r.definitionTheorem ∈ SourceProfileModels.referenceCache ++ [disjunctionResult.output.definitionTheorem].toArray :=
    fun {_ _ result} admitted mem => by
      obtain rfl : r = result.output :=
        Option.some.inj (accepted.symm.trans (admitConstantInTheory_result admitted).2.2.2.2.1)
      exact Array.mem_append_left _ (List.mem_toArray.mpr (List.mem_map_of_mem mem))
  rw [listed] at inside
  cases c with
  | truth => exact inside truthAdmitted (by simp)
  | conjunction => exact inside conjunctionAdmitted (by simp)
  | implication => exact inside implicationAdmitted (by simp)
  | universal => exact inside universalAdmitted (by simp)
  | existential => exact inside existentialAdmitted (by simp)
  | falsity => exact inside falsityAdmitted (by simp)
  | negation => exact inside negationAdmitted (by simp)
  | oneOne => exact inside oneOneAdmitted (by simp)
  | onto => exact inside ontoAdmitted (by simp)
  | disjunction =>
      obtain rfl : r = disjunctionResult.output :=
        Option.some.inj (accepted.symm.trans (admitConstantInTheory_result disjunctionAdmitted).2.2.2.2.1)
      exact Array.mem_append_right _ (List.mem_toArray.mpr List.mem_cons_self)

/-- What HOL Light starts from is provable in the theory of the model. -/
theorem standard_translated (s : Sequent) (start : Standard s) :
    TranslatedProvable (UniversalDefinitionHistory.schemaBackground standardFrame.schemas) s := by
  rcases start with ⟨c, r, accepted, rfl⟩ | listed
  · exact standardFrame.cacheProvable _ (definition_recorded c accepted)
  · exact standardFrame.authorized s listed

/-- **HOL Light's definitions and axioms do not prove falsity**, which is written here with `(=)` alone. -/
theorem falsity_not_provable : ¬ KernelProvable Standard ∅ PrimitiveSentences.falsityDB := by
  intro proved
  obtain ⟨out, derivation, same⟩ := (kernelProvable_iff_derives_sequent falsity).mp proved
  obtain ⟨formula, translated, proven⟩ :=
    derives_translatedProvable_of_policy standardFrame.background_closed standard_translated derivation
  rw [same] at translated proven
  cases translated.unique_eq PrimitiveSentences.falsityDB_translates
  refine standardFrame.model_refuses_falsity (fun _ _ => SourceProfileModels.individualDomain)
    (fun _ => SourceProfileModels.individualDomain) (provable_models proven _ ?_ ?_)
  · exact HOL.HenkinModel.functionsRespectEqv_of_fullDomains _ (standardFrame.model_fullDomains _ _)
  · rintro sentence (background | ⟨_, mem, _⟩)
    · exact standardFrame.family.equations _ _ sentence background
    · exact absurd mem (Finset.notMem_empty _)

/-! ## The page -/

section
variable {B : Frame (Constructor.signature (Terms standard) AtomicTy)}

/-- Falsity, written with `(=)` alone: `(λp. p) = (λp. (λp. p) = (λp. p))`. -/
def primitiveFalsity {Γ : List (Srt standard)} : T B Γ bool :=
  Comb (Comb (Equal (fn bool bool)) (Abs (.var .zero)))
    (Abs (Comb (Comb (Equal (fn bool bool)) (Abs (.var .zero))) (Abs (.var .zero))))

/-- **The page is consistent.** It does not derive `F`, over any constants and in any context. -/
theorem falsity_not_derived [DecidableEq AtomicTy] (C : GuardedPremises.Interpretation B) (Γ : List (Srt standard)) :
    ¬ FamilyFormation.Derives (signature standard) B C ⟨Γ, [], «theorem» Page.F⟩ := by
  intro derived
  let nm : B.Names → Const := fun _ => Const.equality
  let θ : Point Γ := ⟨fun s _ => .free ⟨.global "x", kind s⟩, fun s _ => by simp⟩
  have closed := valid_closed (E := standard) nm Standard
  have unfolds := definitions_hold nm
  have holds := valid_of_derives nm Standard inferences_read (further_hold nm C) derived
  have all : Valid nm Standard ⟨Γ, [], «theorem» (Page.Forall (.var .zero))⟩ :=
    closed.eqMp [] _ _ (((unfolds_iff closed).mp unfolds).falsity []) holds
  have h := specialize closed unfolds all primitiveFalsity θ ∅ (fun _ mem => absurd mem (Finset.notMem_empty _))
    fun _ mem => absurd mem List.not_mem_nil
  exact falsity_not_provable (kernel! h)
end

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
