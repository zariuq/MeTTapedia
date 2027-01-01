module

public import Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.TestsInPortions

/-!
# Admitting the two dependent Relay profiles

The inferences ask for judgments of the definition itself. In particular
conversion is expressed by such judgments. It needs no external equality
oracle. Local hypotheses and their scope are part of each reading.
-/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open JudgmentsWithProofs

section
variable {H : Sorts} {d : ParametricDecode.Declarations H}

/-- Both the requested conclusion and the hypotheses of each premise
are judgments. Neither sort equalities nor external tests are admitted. -/
def internalPremises (r : FamilyFormation.Reading d) : Bool :=
  r.body.1.all fun
    | .claim q => q.judgment.head.index.isLeft && q.hypotheses.all fun h => h.head.index.isLeft
    | _ => false

/-- Conditions for both reconstruction and checking by direct firings. -/
structure Admitted (d : ParametricDecode.Declarations H) : Prop where
  fits : JudgmentsWithProofs.fits d = true
  untested : JudgmentsWithProofs.untested d = true
  localJudgments : assumesNoEquation d = true

theorem admit (good : everyReading d internalPremises = true) : Admitted d := by
  constructor
  · rw [fits_eq]
    refine everyReading_mono good fun r all => List.all_eq_true.mpr fun p mem => ?_
    have h := List.all_eq_true.mp all p mem
    cases p with
    | claim q => cases key : q.judgment.head.index <;> simp [key] at h ⊢
    | _ => cases h
  · refine everyReading_mono good fun r all => List.all_eq_true.mpr fun p mem => ?_
    have h := List.all_eq_true.mp all p mem
    cases p with
    | claim q => exact ((Bool.and_eq_true _ _).mp h).1
    | _ => cases h
  · refine everyReading_mono good fun r all => List.all_eq_true.mpr fun p mem => ?_
    have h := List.all_eq_true.mp all p mem
    cases p with
    | claim q => exact ((Bool.and_eq_true _ _).mp h).2
    | _ => cases h

end

private theorem portion {n : ℕ} {P : ℕ → Prop} (last : P n) (rest : ∀ i < n, P i) :
    ∀ i < n.succ, P i := by
  intro i h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | lt
  · exact last
  · exact rest i lt

private theorem zero {P : ℕ → Prop} : ∀ i < 0, P i := fun i h => (Nat.not_lt_zero i h).elim

namespace Core

theorem fresh : H "Proof" = none := by kernel_reflexivity
theorem term_sort : H "Term" = some 0 := by kernel_reflexivity

set_option maxHeartbeats 2400000 in
theorem internal : everyReading signature internalPremises = true := by
  apply (everyReading_iff_portions (d := signature) (test := internalPremises) 10 17
    (rule_count.trans_le (by decide))).mpr
  repeat (apply portion; · kernel_reflexivity)
  exact zero

theorem admitted : Admitted signature := admit internal

end Core

namespace ExplicitPaths

theorem fresh : H "Proof" = none := by kernel_reflexivity
theorem term_sort : H "Term" = some 0 := by kernel_reflexivity

set_option maxHeartbeats 2400000 in
theorem internal : everyReading signature internalPremises = true := by
  apply (everyReading_iff_portions (d := signature) (test := internalPremises) 10 23
    (rule_count.trans_le (by decide))).mpr
  repeat (apply portion; · kernel_reflexivity)
  exact zero

theorem admitted : Admitted signature := admit internal

end ExplicitPaths

end Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource
