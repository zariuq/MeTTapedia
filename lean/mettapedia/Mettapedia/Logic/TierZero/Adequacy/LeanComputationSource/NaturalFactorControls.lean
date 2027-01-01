module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFactorBound

/-!
# Changing the index on just one side of a reflexivity check

The conclusion of a proposed diagonal witness must still match both
indices of the question. Changing only the proof can fail for a true
equation. The two large inputs use the same symbolic factor bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold.Controls

open Mettapedia.Languages.Lean.Spec
open NatWeakHead
open NatLitArith (litE natE)
open NaturalCases (numbers)
open ReadbackTerms (Entered)

local notation "J" => Revision.Derives natTheory 0 _root_.Lean.DefinitionSafety.safe []

def matchesAt (x y a : Expr) := J x a natE ∧ J y a natE

theorem six : J (factorial 6) (litE 720) natE :=
  (exact_result (P := fun _ => False) .initial).mpr (by decide)

theorem original : matchesAt (factorial 6) (litE 720) (factorial 6) :=
  ⟨six.trans six.symm,six.symm⟩

theorem huge {n : Nat} (large : 720 < n) :
    ¬ J (factorial n) (litE 720) natE := by
  cases n with
  | zero => omega
  | succ n =>
    exact outside (P := fun _ => False) .initial (factor n) (numbers.numeral 720) (by decide) large

theorem question_only {n : Nat} (large : 720 < n) :
    ¬ matchesAt (factorial n) (litE 720) (factorial 6) :=
  fun h => huge large (h.1.trans six)

theorem witness_only {n : Nat} (large : 720 < n) :
    ¬ matchesAt (factorial 6) (litE 720) (factorial n) :=
  fun h => huge large h.2.symm

theorem changed :
    ¬ matchesAt (factorial (2^64 + 6)) (litE 720) (factorial 6) ∧
    ¬ matchesAt (factorial 6) (litE 720) (factorial (2^64 + 6)) :=
  ⟨question_only (by decide),witness_only (by decide)⟩

/-- Zero must remain possible when only the first factor is known.
A larger numeral may still be excluded by divisibility. -/
theorem boundary (d : Nat) :
    Multiple 0 [] d (litE 0) ∧ Multiple 0 [] d (litE d) ∧
      ¬ Multiple 0 [] 6 (litE 13) := by
  have ctx : Entered .introduced 0 (fun _ => False) natTheory .safe [] := .initial
  exact ⟨(possible ctx).mpr (dvd_zero _), (possible ctx).mpr (dvd_refl _),
    fun h => (by decide : ¬ 6 ∣ 13) ((possible ctx).mp h)⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold.Controls
