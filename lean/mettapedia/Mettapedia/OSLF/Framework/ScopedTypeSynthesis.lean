module

public import Mettapedia.OSLF.Framework.TypeSynthesis
public import Mettapedia.OSLF.MeTTaIL.ScopedReduction

/-!
# OSLF over scoped conditional reduction

Keep the equation setoid, change the primitive relation to the scoped
fixed-input step, and close it under representatives at both ends.
The resulting theory agrees with the contextual theory whenever the rule
alignment test succeeds. No agreement is assumed outside that class.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ScopedTypeSynthesis

open Mettapedia.OSLF.MeTTaIL Syntax
open Engine (RelationEnv)
open ReferenceStep (ReferenceProfile)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (gsltModuloEquations_equiv_iff_eq_of_no_generators)
open TypeSynthesis GSLTTypeSynthesis

/-- Saturation of the scoped relation at a supplied equation setoid. -/
def modulo (equations : Setoid Pattern) (primitive : Pattern → Pattern → Prop) : Mettapedia.GSLT.GSLT where
  Term := Pattern
  equations := equations
  rewrites source target :=
    ∃ redex contractum, equations.r source redex ∧ primitive redex contractum ∧ equations.r contractum target
  rewrites_resp_left := by
    rintro source other target equivalent ⟨redex,contractum,before,proof,after⟩
    exact ⟨target,⟨redex,contractum,equations.iseqv.trans (equations.iseqv.symm equivalent) before,
      proof,after⟩,equations.iseqv.refl _⟩
  rewrites_resp_right := by
    rintro _ _ _ ⟨redex,contractum,before,proof,after⟩ equivalent
    exact ⟨redex,contractum,before,proof,equations.iseqv.trans after equivalent⟩

def scopedGSLTUsing (relations : RelationEnv) (lang : LanguageDef.Source) : Mettapedia.GSLT.GSLT :=
  modulo (langGSLTUsing relations lang).equations (ReferenceStep.Fixed.Step relations lang)

def scopedSemanticReducesUsing (relations : RelationEnv) (lang : LanguageDef.Source) (source target : Pattern) : Prop :=
  (scopedGSLTUsing relations lang).Step source target

theorem scoped_step {relations : RelationEnv} {lang : LanguageDef.Source} {s t : Pattern}
    (step : ReferenceStep.Fixed.Step relations lang s t) :
    scopedSemanticReducesUsing relations lang s t :=
  ⟨s,t,(langGSLTUsing relations lang).equations.iseqv.refl s,step,
    (langGSLTUsing relations lang).equations.iseqv.refl t⟩

theorem scoped_member {relations : RelationEnv} {lang : LanguageDef.Source} {s t : Pattern} {fuel : ℕ}
    (listed : t ∈ ScopedReduction.reductsUsing relations lang fuel s) :
    scopedSemanticReducesUsing relations lang s t :=
  scoped_step (ScopedReduction.sound lang relations listed)

theorem scopedSemanticReducesUsing_eq_of_aligned (relations : RelationEnv) {lang : LanguageDef.Source}
    (aligned : ReferenceProfile lang) :
    scopedSemanticReducesUsing relations lang = langSemanticReducesUsing relations lang := by
  funext source target
  apply propext
  constructor
  · rintro ⟨a,b,left,step,right⟩
    exact ⟨a,b,left,(ReferenceStep.contextualStep_iff_step relations lang aligned).mpr step,right⟩
  · rintro ⟨a,b,left,step,right⟩
    exact ⟨a,b,left,(ReferenceStep.contextualStep_iff_step relations lang aligned).mp step,right⟩

theorem scopedSemanticReducesUsing_iff_of_equation_free (relations : RelationEnv) {lang : LanguageDef.Source}
    (free : lang.isEquationFree = true) (s t : Pattern) :
    scopedSemanticReducesUsing relations lang s t ↔ ReferenceStep.Fixed.Step relations lang s t := by
  constructor
  · rintro ⟨a,b,left,step,right⟩
    have hs := (gsltModuloEquations_equiv_iff_eq_of_no_generators
      (base := ContextualStep.engineBasePremises relations) free s a).mp left
    have ht := (gsltModuloEquations_equiv_iff_eq_of_no_generators
      (base := ContextualStep.engineBasePremises relations) free b t).mp right
    subst a b
    exact step
  · exact scoped_step

/-- Both predicate modalities and their adjunction are induced by this single scoped step. -/
def scopedOSLFUsing (relations : RelationEnv) (lang : LanguageDef.Source) (procSort : String := "Proc") :=
  sortedGSLTOSLF (scopedGSLTUsing relations lang) String procSort

theorem scopedGaloisUsing (relations : RelationEnv) (lang : LanguageDef.Source) :
    GaloisConnection (semanticDiamond (scopedGSLTUsing relations lang))
      (semanticBox (scopedGSLTUsing relations lang)) :=
  semanticGalois _

end Mettapedia.OSLF.Framework.ScopedTypeSynthesis
