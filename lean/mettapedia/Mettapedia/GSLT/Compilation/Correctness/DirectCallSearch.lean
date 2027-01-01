module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedTables
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepPresented

/-!
# Searching the presentation as written

Any enumeration that includes each term itself retains all ordinary
witnesses. The singleton enumeration has exactly those witnesses.
Thus the same search for scoped calls also enumerates the unconverted
step, with the same finite criterion for having found all derivations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedCalls

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep

variable {input : Inputs} {relEnv : Engine.RelationEnv} {language : LanguageDef.Source}
  {present : Present}

section Inclusion
variable (refl : ∀ t, t ∈ present t)
include refl

theorem query_contained {scope : Option Frame} {bs result : Bindings}
    {name : String} {args : List Pattern}
    (m : result ∈ Guard.observe scope relEnv language bs (.relationQuery name args)) :
    result ∈ presentedQueryStep present relEnv language bs name args scope := by
  rw [Guard.read_query,Guard.query] at m
  obtain ⟨xs,seen,via⟩ := List.mem_flatMap.mp m
  refine List.mem_flatMap.mpr ⟨xs,seen,List.mem_flatMap.mpr ⟨xs,List.mem_sections.mpr ?_,via⟩⟩
  clear seen via
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (refl _) ih

end Inclusion

mutual
theorem stepValid_of_presentation (refl : ∀ t, t ∈ present t) :
    ∀ (witness : Witness) {source target : Pattern},
    Inputs.StepValid input relEnv language source witness target →
      Inputs.StepValid input relEnv language source witness target (.presented present)
  | .rule _ _ witnesses, _, _, valid => by
      cases valid with
      | rule found matched premises reduced =>
          exact .presentedRule found matched (premisesValid_of_presentation refl witnesses premises)
            reduced
  | .base _, _, _, valid => by cases valid
  | .premiseStep _ _ _ _, _, _, valid => by cases valid
  | .forAll _, _, _, valid => by cases valid

theorem premiseValid_of_presentation (refl : ∀ t, t ∈ present t) :
    ∀ (witness : Witness) {sites : Frame} {initial final : Bindings} {premise : Premise},
    Inputs.PremiseValid input relEnv language sites initial premise witness final →
      Inputs.PremiseValid input relEnv language sites initial premise witness final (.presented present)
  | .base _, _, _, _, premise, valid => by
      cases valid with
      | base baseCase member =>
          cases premise with
          | freshness condition => exact .presentedFreshness member
          | relationQuery relation arguments =>
              exact .presentedQuery (query_contained refl member)
          | _ => cases baseCase
  | .premiseStep step candidate _ _, _, _, _, _, valid => by
      cases valid with
      | step endpoints moved stepped matched merged =>
          exact .presentedStep endpoints moved (refl _)
            (stepValid_of_presentation refl step stepped) (refl _)
            matched merged
  | .forAll bodies, _, _, _, _, valid => by
      cases valid with
      | forAll selected body =>
          exact .presentedForAll selected (forAllValid_of_presentation refl bodies body)
  | .rule _ _ _, _, _, _, _, valid => by cases valid

theorem premisesValid_of_presentation (refl : ∀ t, t ∈ present t) :
    ∀ (witnesses : List Witness) {sites : Frame} {initial final : Bindings} {premises : List Premise},
    Inputs.PremisesValid input relEnv language sites initial premises witnesses final →
      Inputs.PremisesValid input relEnv language sites initial premises witnesses final (.presented present)
  | [], _, _, _, _, valid => by
      cases valid
      exact .presentedNil _
  | witness :: witnesses, _, _, _, _, valid => by
      cases valid with
      | cons first rest =>
          exact .presentedCons (premiseValid_of_presentation refl witness first)
            (premisesValid_of_presentation refl witnesses rest)

theorem forAllValid_of_presentation (refl : ∀ t, t ∈ present t) :
    ∀ (witnesses : List Witness) {sites : Frame} {bindings : Bindings} {parameter : String}
      {body : Premise} {elements : List Pattern},
    Inputs.ForAllValid input relEnv language sites bindings parameter body elements witnesses →
      Inputs.ForAllValid input relEnv language sites bindings parameter body elements witnesses (.presented present)
  | [], _, _, _, _, _, valid => by
      cases valid
      exact .presentedNil
  | witness :: witnesses, _, _, _, _, _, valid => by
      cases valid with
      | cons first rest =>
          exact .presentedCons (premiseValid_of_presentation refl witness first)
            (forAllValid_of_presentation refl witnesses rest)
end

def unchanged (t : Pattern) := [t]

theorem unchanged_iff {s t : Pattern} {w : Witness} :
    input.StepValid relEnv language s w t (.presented unchanged) ↔
      input.StepValid relEnv language s w t := by
  let eq : Setoid Pattern := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩
  refine ⟨fun h => stepValid_presentation_of_equational (theory := eq) (fun _ _ => Iff.rfl) w
    (stepValid_equational_of_presented ?_ w h),
    stepValid_of_presentation (fun x => List.mem_singleton_self x) w⟩
  exact fun _ _ m => (List.mem_singleton.mp m).symm

theorem exact_at {hints : List Pattern} {s t : Pattern} {w : Witness} {n : Nat}
    (done : enough (code relEnv language) unchanged hints n s) :
    (w,t) ∈ explore (code relEnv language) unchanged hints n s ↔ StepValid relEnv language s w t :=
  ⟨fun m => unchanged_iff.mp (explore_sound unchanged hints relEnv language n _ _ _ m),
    fun h => explore_complete unchanged hints relEnv language done (unchanged_iff.mpr h)⟩

theorem discovered (hints : List Pattern) (s t : Pattern) (w : Witness) :
    (∃ n, (w,t) ∈ explore (code relEnv language) unchanged hints n s) ↔
      StepValid relEnv language s w t :=
  (seen_iff unchanged hints relEnv language).trans unchanged_iff

/-- A natural-valued rank suffices whenever every invocation in a round
has a known argument of lower rank. An unassigned input is a demand of
its own and cannot satisfy this hypothesis. -/
theorem enough_of_descent {size : Nat}
    (image : ScopedPremiseCorrespondence.ToTransform.Image size)
    (present : Present) (hints : List Pattern) (height : Pattern → Nat)
    (positive : ∀ s, 0 < height s)
    (smaller : ∀ s n call, ∀ d ∈ needs image present (replies image present hints n call) s,
      ∃ child, d = some child ∧ height child < height s) :
    ∀ n s, height s ≤ n → enough image present hints n s = true := by
  intro n
  induction n with
  | zero => exact fun s le => ((Nat.not_lt_of_ge le) (positive s)).elim
  | succ n ih =>
    intro s le
    apply List.all_eq_true.mpr
    intro d mem
    obtain ⟨child,rfl,below⟩ := smaller s n (explore image present hints n) d mem
    exact ih child (by omega)

#print axioms enough_of_descent
#print axioms exact_at
#print axioms discovered

end Mettapedia.GSLT.Compilation.Correctness.PresentedCalls
