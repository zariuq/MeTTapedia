module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ForwardEquivalence

/-! A context and an admitted label can present the same reductions on a
closed region. The chosen presentation of a context works at every source in
that region, so a bisimulation can use it on both sides. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.NativeStructure

universe u v w

variable {Carrier : Type u} {Context : Type v}

/-- The two presentations cover each other's admitted steps on the region. -/
structure ContextStepPresentation (S : NativeStructure Carrier) (admitted : StepLabel → Bool)
    (region : Carrier → Prop) (valid : Context → Prop)
    (reduce : Context → Carrier → Carrier → Prop) : Prop where
  encode : ∀ context, valid context → ∃ label, admitted label = true ∧
    ∀ ⦃source target⦄, region source → (S.step source label target ↔ reduce context source target)
  decode : ∀ label, admitted label = true → ∃ context, valid context ∧
    ∀ ⦃source target⦄, region source → (S.step source label target ↔ reduce context source target)

variable {S : NativeStructure Carrier} {admitted : StepLabel → Bool}
    {region : Carrier → Prop} {valid : Context → Prop} {reduce : Context → Carrier → Carrier → Prop}

/-- A label representation can carry an additional witness such as a fresh hole name. -/
theorem ContextStepPresentation.of_labels {Witness : Type w}
    (tag : Witness → Context → StepLabel) (guard : Witness → Context → Prop)
    (witness : ∀ ⦃context⦄, valid context → ∃ key, guard key context)
    (tag_admitted : ∀ ⦃key context⦄, guard key context → valid context → admitted (tag key context) = true)
    (admitted_tag : ∀ ⦃label⦄, admitted label = true →
      ∃ key context, label = tag key context ∧ guard key context ∧ valid context)
    (step_iff : ∀ ⦃key context source target⦄, guard key context → valid context → region source →
      (S.step source (tag key context) target ↔ reduce context source target)) :
    S.ContextStepPresentation admitted region valid reduce where
  encode context contextIn := by
    obtain ⟨key, guarded⟩ := witness contextIn
    exact ⟨tag key context, tag_admitted guarded contextIn, fun _ _ => step_iff guarded contextIn⟩
  decode _ labelIn := by
    obtain ⟨_, context, rfl, guarded, contextIn⟩ := admitted_tag labelIn
    exact ⟨context, contextIn, fun _ _ => step_iff guarded contextIn⟩

def ContextBisimulation (valid : Context → Prop) (reduce : Context → Carrier → Carrier → Prop)
    (relation : Carrier → Carrier → Prop) : Prop :=
  ∀ ⦃left right⦄, relation left right → ∀ context, valid context →
    (∀ next, reduce context left next → ∃ matched, reduce context right matched ∧ relation next matched) ∧
    (∀ next, reduce context right next → ∃ matched, reduce context left matched ∧ relation matched next)

def ContextBisimilar (region : Carrier → Prop) (valid : Context → Prop)
    (reduce : Context → Carrier → Carrier → Prop) (first second : Carrier) : Prop :=
  ∃ relation, ContextBisimulation valid reduce relation ∧
    (∀ ⦃left right⦄, relation left right → region left ∧ region right) ∧ relation first second

/-- An admitted-label bisimulation and contextual saturation agree on the
closed region when both presentations cover the same reductions. -/
theorem forwardBisimilar_iff_contextBisimilar
    (presentation : S.ContextStepPresentation admitted region valid reduce)
    (closed : S.ClosedUnder admitted region) {first second : Carrier}
    (firstIn : region first) (secondIn : region second) :
    S.ForwardBisimilar admitted first second ↔ ContextBisimilar region valid reduce first second := by
  constructor
  · rintro ⟨relation, bisimulation, related⟩
    refine ⟨fun left right => region left ∧ region right ∧ relation left right, ?_,
      fun _ _ both => ⟨both.1, both.2.1⟩, firstIn, secondIn, related⟩
    rintro left right ⟨leftIn, rightIn, same⟩ context contextIn
    obtain ⟨label, labelIn, step_iff⟩ := presentation.encode context contextIn
    refine ⟨?_, ?_⟩
    · intro next reduction
      have step := (step_iff leftIn).mpr reduction
      obtain ⟨matched, matching, relatedNext⟩ := bisimulation.forth same labelIn step
      exact ⟨matched, (step_iff rightIn).mp matching,
        closed leftIn labelIn step, closed rightIn labelIn matching, relatedNext⟩
    · intro next reduction
      have step := (step_iff rightIn).mpr reduction
      obtain ⟨matched, matching, relatedNext⟩ := bisimulation.back same labelIn step
      exact ⟨matched, (step_iff leftIn).mp matching,
        closed leftIn labelIn matching, closed rightIn labelIn step, relatedNext⟩
  · rintro ⟨relation, saturated, inRegion, related⟩
    refine ⟨relation, ⟨?_, ?_⟩, related⟩
    · intro left right label next same labelIn step
      obtain ⟨context, contextIn, step_iff⟩ := presentation.decode label labelIn
      obtain ⟨leftIn, rightIn⟩ := inRegion same
      obtain ⟨matched, matching, relatedNext⟩ := (saturated same context contextIn).1 next ((step_iff leftIn).mp step)
      exact ⟨matched, (step_iff rightIn).mpr matching, relatedNext⟩
    · intro left right label next same labelIn step
      obtain ⟨context, contextIn, step_iff⟩ := presentation.decode label labelIn
      obtain ⟨leftIn, rightIn⟩ := inRegion same
      obtain ⟨matched, matching, relatedNext⟩ := (saturated same context contextIn).2 next ((step_iff rightIn).mp step)
      exact ⟨matched, (step_iff leftIn).mpr matching, relatedNext⟩

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.NativeStructure
