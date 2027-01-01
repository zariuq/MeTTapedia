module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalProducts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalDiscrimination
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalSeparation
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Refusing a numeral using only one factor

A recursion can expose a multiple without computing its second
factor. We still need an independent reason that the factor has a
numeric value. The existence of such a value suffices. For a known
first factor, divisibility characterizes exactly the surviving
numerals when nothing further is known about the second.

The factorial example uses only the recursor in the natural theory.
The large examples use a symbolic bound on the index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold

open Mettapedia.Languages.Lean.Spec
open NatWeakHead
open NatLitArith (litE natE succE)
open Revision.LiteralFunctions (apply₂ congruence)
open NaturalCases (numbers)
open ReadbackTerms (Entered)
open _root_.Lean (Name)

variable {U : Nat} {Γ : List LocalDecl} {d n m : Nat} {x y : Expr}
local notation "J" => Revision.Derives natTheory U _root_.Lean.DefinitionSafety.safe

theorem factorial_value (n : Nat) :
    J Γ (factorial n) (litE n.factorial) natE := by
  have eq : Nat.rec (motive := fun _ => Nat) 1 (fun i a => (i+1)*a) n = n.factorial := by
    induction n with
    | zero => rfl
    | succ i ih => exact congrArg ((i+1) * ·) ih
  rw [← eq]
  exact evaluate multiplyAt_typed (numbers.numeral 1) multiplyAt_value n

theorem one_step (n : Nat) :
    J Γ (factorial (n+1)) (apply₂ times (litE (n+1)) (factorial n)) natE := by
  have lower := factorial_value (U := U) (Γ := Γ) n
  have input := lower.trans lower.symm
  have eq := beta_at multiplyAt_body n input
  change J _ _ (apply₂ times (succE (litE n)) ((factorial n).liftN 0)) natE at eq
  rw [Expr.liftN_zero] at eq
  exact (following (numbers.numeral 1) multiplyAt_typed n).trans
    (eq.trans (congruence times_typed (numbers.constructor (n+1)).symm input))

def Multiple (U : Nat) (Γ : List LocalDecl) (d : Nat) (x : Expr) :=
  ∃ y, Revision.Derives natTheory U .safe Γ x (apply₂ times (litE d) y) natE ∧
    ∃ k, Revision.Derives natTheory U .safe Γ y (litE k) natE

theorem factor (n : Nat) : Multiple U Γ (n+1) (factorial (n+1)) :=
  ⟨_,one_step n,_,factorial_value n⟩

theorem Multiple.value (factor : Multiple U Γ d x) :
    ∃ k, J Γ x (litE (d*k)) natE := by
  obtain ⟨y,step,k,known⟩ := factor
  exact ⟨k,step.trans ((congruence times_typed (numbers.numeral d) known).trans (times_value d k))⟩

theorem Multiple.of_value (value : J Γ x (litE (d*n)) natE) : Multiple U Γ d x :=
  ⟨litE n,value.trans (times_value d n).symm,n,numbers.numeral _⟩

variable {P : Name → Prop} (ctx : Entered .introduced U P natTheory .safe Γ)
include ctx

theorem entails (factor : Multiple U Γ d x) (known : J Γ y (litE n) natE)
    (same : J Γ x y natE) : d ∣ n := by
  obtain ⟨k,computed⟩ := factor.value
  exact ⟨k,NaturalSeparation.reflection ctx ((same.trans known).symm.trans computed)⟩

theorem possible : Multiple U Γ d (litE n) ↔ d ∣ n := by
  refine ⟨fun h => entails ctx h (numbers.numeral n) (numbers.numeral n),?_⟩
  rintro ⟨k,rfl⟩
  exact Multiple.of_value (numbers.numeral _)

/-- The work here does not depend on the unknown value of the other
factor. In particular zero is a possible result of the product. -/
theorem outside (factor : Multiple U Γ d x) (known : J Γ y (litE n) natE)
    (positive : 0 < n) (smaller : n < d) : ¬ J Γ x y natE :=
  fun same => Nat.not_le.mpr smaller (Nat.le_of_dvd positive (entails ctx factor known same))

theorem exact_result : J Γ (factorial n) (litE m) natE ↔ n.factorial = m := by
  constructor
  · intro equality
    exact NaturalSeparation.reflection ctx ((factorial_value n).symm.trans equality)
  · rintro rfl
    exact factorial_value _

omit ctx in
theorem extended {t : Revision.Theory} (more : Revision.Grows natTheory t)
    (laws : TypeGeneration.ShapeLaws t U .safe P) (entered : Entered .introduced U P t .safe Γ)
    (factor : Multiple U Γ d x) (known : J Γ y (litE n) natE) (positive : 0 < n) (smaller : n < d) :
    ¬ Revision.Derives t U .safe Γ x y natE := by
  intro same
  obtain ⟨k,computed⟩ := factor.value
  have eq : n = d*k := NaturalCases.reflected more laws entered
    ((same.trans (known.weakenTheory more)).symm.trans (computed.weakenTheory more))
  exact Nat.not_le.mpr smaller (Nat.le_of_dvd positive ⟨k,eq⟩)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold
