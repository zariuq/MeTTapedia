module

public import Mettapedia.Machines.TIsa.EquationCompiler.CollatzTrajectories

/-!
# Separating inputs at the physical Collatz boundary

The tests use the executable visit and its return observation. Initial
flag contents and spare registers are unrestricted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Controls

open Physical (Observed firstTwelve load correct)

variable {F : Type} (spare : Fin 16 → Word) (flags : F → Bool)

theorem no_credit :
    Observed firstTwelve (load 0 (encode (args 1 1 1 8)) spare flags)
      ⟨0,.pause (encode (args 1 1 1 8))⟩ := by
  rw [correct, decode_encode (representable_args.mpr (by decide))]
  rfl

theorem limit_first :
    Observed firstTwelve (load 1 (encode (args largest largest 1 largest)) spare flags)
      ⟨1,.answer (word largest)⟩ :=
  (correct _ _ _ _ _).mpr rfl

theorem first_three_turns :
    Observed firstTwelve (load 3 (encode benchmark) spare flags)
      ⟨3,.pause (encode (args 3 3000000 3 1))⟩ :=
  (correct _ _ _ _ _).mpr rfl

theorem due_exit :
    Observed firstTwelve (load 3 (encode (args 1 3 1 0)) spare flags)
      ⟨3,.pause (encode (args 3 3 3 1))⟩ :=
  (correct _ _ _ _ _).mpr rfl

theorem no_free_exit :
    ¬ Observed firstTwelve (load 3 (encode (args 1 3 1 0)) spare flags) ⟨3,.answer 1⟩ := by
  rw [correct]
  change ¬ (Report.mk 3 (.answer (1 : Word)) : Report (Fin 4) Word) =
    ⟨3,.pause (encode (args 3 3 3 1))⟩
  intro h
  cases h

theorem paid_exit :
    Observed firstTwelve (load 8 (encode (args 1 3 1 0)) spare flags) ⟨4,.answer 1⟩ :=
  (correct _ _ _ _ _).mpr rfl

theorem negative_even :
    Observed firstTwelve (load 1 (encode (args 1 2 (-6) 0)) spare flags)
      ⟨1,.pause (encode (args 1 2 (-3) 1))⟩ :=
  (correct _ _ _ _ _).mpr rfl

theorem last_safe_positive_odd :
    Observed firstTwelve (load 1 (encode (args 1 2 3074457345618258601 0)) spare flags)
      ⟨1,.pause (encode (args 1 2 9223372036854775804 1))⟩ :=
  (correct _ _ _ _ _).mpr rfl

theorem last_safe_negative_odd :
    Observed firstTwelve (load 1 (encode (args 1 2 (-3074457345618258601) 0)) spare flags)
      ⟨1,.pause (encode (args 1 2 (-9223372036854775802) 1))⟩ :=
  (correct _ _ _ _ _).mpr rfl

theorem reset_overflow :
    Observed firstTwelve (load 3 (encode (args largest 0 1 0)) spare flags)
      ⟨1,.returnToSource (encode (args largest 0 1 0))⟩ := by
  rw [correct, decode_encode (representable_args.mpr (by decide))]
  rfl

theorem count_overflow_after_reset :
    Observed firstTwelve (load 3 (encode (args 1 3 1 largest)) spare flags)
      ⟨2,.returnToSource (encode (args 2 3 2 largest))⟩ :=
  (correct _ _ _ _ _).mpr rfl

theorem triple_overflow :
    Observed firstTwelve (load 1 (encode (args 1 2 3074457345618258603 0)) spare flags)
      ⟨1,.returnToSource (encode (args 1 2 3074457345618258603 0))⟩ := by
  rw [correct, decode_encode (representable_args.mpr (by decide))]
  rfl

def edge : Int := -3074457345618258603

theorem affine_result_fits : Within (3*edge+1) ∧ ¬ Within (3*edge) := by decide

theorem intermediate_overflow :
    Observed firstTwelve (load 1 (encode (args 1 2 edge 0)) spare flags)
      ⟨1,.returnToSource (encode (args 1 2 edge 0))⟩ := by
  rw [correct, decode_encode (representable_args.mpr (by decide))]
  rfl

theorem no_fused_update :
    ¬ Observed firstTwelve (load 1 (encode (args 1 2 edge 0)) spare flags)
      ⟨1,.pause (encode (args 1 2 (3*edge+1) 1))⟩ := by
  intro contrary
  have wrong := (correct _ _ _ _ _).mp contrary
  have actual := (correct _ _ _ _ _).mp (intermediate_overflow spare flags)
  cases wrong.trans actual.symm

open Trajectory (First Safe orbit)

theorem from_three : First 3 7 := by
  have prior : ∀ i : Fin 7, orbit i.val 3 ≠ 1 ∧ Safe (orbit i.val 3) := by
    unfold Safe
    decide
  exact ⟨rfl,fun j lt => prior ⟨j,lt⟩⟩

theorem not_six : ¬ First 3 6 := by
  intro hit
  exact (by decide : (7 : Nat) ≠ 6) (Trajectory.unique from_three hit)

theorem through_three : Trajectory.Sum 4 1 1 8 := by
  have two : First 2 1 := Trajectory.first_succ.mpr
    ⟨by decide,.inl rfl,Trajectory.first_zero.mpr rfl⟩
  have tail : Trajectory.Sum 4 3 3 7 := .add (by decide : (3 : Int) < 4) from_three (.stop 4)
  have both : Trajectory.Sum 4 2 2 8 := .add (by decide : (2 : Int) < 4) two tail
  exact (Trajectory.reset (by decide : (1 : Int) ≠ 4)).mpr both

theorem allowance_through_three (budget : Nat) :
    (calls walk budget (args 1 4 1 0)).stop = .answer 8 ↔ 12 ≤ budget := by
  have ok : Representable (args 1 4 1 0) := representable_args.mpr (by decide)
  have result : Trajectory.Answer (args 1 4 1 0) 8 := ⟨by decide,8,rfl,through_three⟩
  rw [Trajectory.answer ok, and_iff_right result]
  change (4 : Int) + 8 + 1 ≤ 1 + 0 + budget ↔ _
  omega

end Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Controls
