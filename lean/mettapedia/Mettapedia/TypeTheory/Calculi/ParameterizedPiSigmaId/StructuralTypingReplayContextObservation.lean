module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralTypingReplay
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# Context observations of structural variable replay

At a variable rule, replay consults exactly one telescope entry. Agreement
on all proposed result types recovers that entry. A cache indexed by
the proof row and its binder depth can therefore merge different verdicts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.StructuralTypingReplay

open FormationSensitive
open Mettapedia.GSLT.Core.NonFactorization

variable {Head : Type} {ConversionCode : Nat → Type} (R : Rules Head) [DecidableEq Head]
variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative]
variable (conversionCheck : {n : Nat} → ConversionCode n → Tm Head n → Tm Head n → Bool)

/-- Every fixed variable query factors through the value in its selected slot. -/
theorem variable_replay_factors_through_lookup {n : Nat} (index : Fin n) (type : Tm Head n) :
    Factors (fun context : Ctx Head n => context.lookup index)
      (fun context => check R conversionCheck context (.var index) type .var) :=
  ⟨fun boundType => decide (type = boundType), fun _ => rfl⟩

/-- The selected entry is also necessary when the memoized result serves all
queries for this variable. No other context entry can be observed here. -/
theorem variable_replay_agrees_iff_lookup {n : Nat} (index : Fin n) (left right : Ctx Head n) :
    (∀ type, check R conversionCheck left (.var index) type .var =
      check R conversionCheck right (.var index) type .var) ↔
      left.lookup index = right.lookup index := by
  constructor
  · intro agrees
    have same := agrees (left.lookup index)
    change decide (left.lookup index = left.lookup index) =
      decide (left.lookup index = right.lookup index) at same
    exact of_decide_eq_true (same.symm.trans (decide_eq_true rfl))
  · intro same type
    change decide (type = left.lookup index) = decide (type = right.lookup index)
    rw [same]

/-- A fixed row at depth one gives different results in two telescopes. -/
theorem variable_replay_not_factors_through_row :
    ¬ Factors (fun _ : Ctx Head 1 => (.var : Code Head ConversionCode 1))
      (fun context => check R conversionCheck context (.var 0) (.const `A) .var) := by
  apply NonTrivialFiber.not_factors
  refine ⟨.snoc .nil (.const `A), .snoc .nil (.const `B), rfl, ?_⟩
  simp [check, Ctx.lookup_snoc_zero, rename]

example :
    ∀ type, check R conversionCheck (.snoc (.snoc .nil (.const `A)) (.const `C)) (.var 0) type .var =
      check R conversionCheck (.snoc (.snoc .nil (.const `B)) (.const `C)) (.var 0) type .var :=
  (variable_replay_agrees_iff_lookup R conversionCheck 0 _ _).2 rfl

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.StructuralTypingReplay
