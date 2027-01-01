module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagSteps

/-!
# Congruence witnesses and vacuous restrictions

A closed step can be wrapped in any finite sequence of the authored
restriction congruences. Both wrapped endpoints are equivalent to the
original endpoints. The same label can fail in a language with the bag
unit alone, where there is no such equation on restrictions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open ReferenceStep
open ScopedBags (scope Delegates)

variable {language : LanguageDef.Source} {b : Block} {carrier : GrammarRule}
    {env : RelationEnv} {s t : Pattern} {l : StepLabel}

theorem state (ok : domain language b s = true) : IsState s :=
  ⟨(admitted.mp ok).1.isWellScopedAt,(admitted.mp ok).2⟩

theorem unused [BlockLanguage language b] (ok : domain language b s = true) :
    ObjectEquivalent env language (reading b) (scope b.restrict s) s := by
  obtain ⟨typed,obj⟩ := admitted.mp ok
  have chain := garbage_equivalent (block := b) typed
  rw [Substitution.liftBVars_eq_self_of_isWellScopedAt (state ok).1] at chain
  exact equivalent_of_sorted (by rwa [scope,IsObject,isObject_restriction]) chain

def anyUnder (language : LanguageDef.Source) (b : Block) : StepLabel → Bool
  | .any => true
  | .rule i => delegates language b i
  | .under i l => delegates language b i && anyUnder language b l
  | .context .. => false

theorem own (ok : anyUnder language b l) : l.isContext = false := by
  cases l <;> first | rfl | contradiction

theorem forget (direct : l.isContext = false)
    (step : (referenceStructure env language (reading b)).step s l t) :
    (referenceStructure env language (reading b)).step s .any t := by
  obtain ⟨a,c,p,q,w,e,h,d,k,u,_⟩ := step
  exact ⟨a,c,p,q,w,(placed_iff direct).mp e,h,d,k,u,rfl⟩

namespace Profile

variable (profile : Profile language b carrier)
include profile

theorem through {i : ℕ} (wrapper : delegates language b i)
    (ok : domain language b s = true) (direct : l.isContext = false)
    (step : (referenceStructure env language (reading b)).step s l t) :
    (referenceStructure env language (reading b)).step s (.rule i) t ∧
    (referenceStructure env language (reading b)).step s (.under i l) t := by
  let _ := profile.toBlockLanguage
  simp only [delegates,Option.any_eq_true] at wrapper
  obtain ⟨r,found,under⟩ := wrapper
  obtain ⟨x,y,p,row⟩ := ScopedBags.under_checked under
  obtain ⟨a,c,source,target,w,e,_,valid,_,u,label⟩ := step
  have before := (placed_iff direct).mp e
  have entered := (typedDomain.equivalent_iff before).mp ok
  change StepValid env language source w target at valid
  have exited := (profile.simulated (l := .any) entered valid rfl).1
  have first := unused (env := env) entered
  have last := unused (env := env) exited
  have fromS := ObjectEquivalent.equivalence.trans before (ObjectEquivalent.equivalence.symm first)
  have toT := ObjectEquivalent.equivalence.trans last u
  have formed := state ((typedDomain.equivalent_iff first).mpr entered)
  have formed' := state ((typedDomain.equivalent_iff last).mpr exited)
  have lifted := row.lift found valid
  have selected := StepLabel.admits_of_base direct label
  constructor
  · exact ⟨a,c,_,_,_,fromS,formed,lifted,formed',toT,by simp [StepLabel.base,StepLabel.admits,
      ruleOf,Delegates.above]⟩
  · exact ⟨a,c,_,_,_,fromS,formed,lifted,formed',toT,by simp [StepLabel.base,StepLabel.admits,
      premiseStepsList,premiseSteps,Delegates.above,selected]⟩

theorem any_iff (accept : anyUnder language b l) (ok : domain language b s = true) :
    (referenceStructure env language (reading b)).step s l t ↔
      (referenceStructure env language (reading b)).step s .any t := by
  refine ⟨forget (own accept),?_⟩
  induction l with
  | any => exact id
  | context => contradiction
  | rule i => exact fun step => (profile.through accept ok rfl step).1
  | under i l ih =>
    obtain ⟨here,more⟩ := Bool.and_eq_true_iff.mp accept
    exact fun step => (profile.through here ok (own more) (ih more step)).2

end Profile
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
