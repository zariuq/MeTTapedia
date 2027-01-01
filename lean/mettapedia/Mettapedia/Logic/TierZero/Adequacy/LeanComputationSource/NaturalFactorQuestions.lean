module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFactorControls
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleNaturalDistinct

/-!
# Factor bounds in the selected natural-number questions

Each comparison includes the reading of the terms and the selected
conversion judgment in the mathematical host. An early bound
refuses a proposed comparison even if the remaining factor is too
large to construct during search.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open SelectedSpine (Host)
open NatWeakHead (natTheory)
open NatLitArith (litE natE)
open BranchSchedule
open TypeGeneration (ShapeLaws)
open _root_.Lean (Name)

noncomputable section

variable {N : Type} [DecidableEq N] {D : Index N} {f : Key → N}
    {xs : List Command} {U d i j : Nat} {x y : Expr} {P : Name → Prop}

section Extension

variable (good : ordered [] xs = true) (used : Entry.standard .natural ∈ published xs)
    (laws : ShapeLaws (finalTheory true xs) U .safe P)
    (M : Places N) (assigned : Labels D f xs)
include good used laws assigned

/-- The receiving theory can contain further declarations. The two
computations may be given independently, before the extension. -/
theorem computed (left : Revision.Derives natTheory U .safe [] x (litE i) natE)
    (right : Revision.Derives natTheory U .safe [] y (litE j) natE) (F : Host N) :
    Question M D f true xs U x y natE F ↔ i = j := by
  rw [question M D assigned true good (.of_shape_laws good laws)]
  have l := left.weakenTheory (large_extension good used)
  have r := right.weakenTheory (large_extension good used)
  constructor
  · intro same
    exact literal_result good used laws .initial (l.symm.trans (same.trans r))
  · rintro rfl
    exact l.trans r.symm

theorem factorial_answer (m n : Nat) (F : Host N) :
    Question M D f true xs U (factorial n) (litE m) natE F ↔ n.factorial = m :=
  computed good used laws M assigned (factorial_value n) (NaturalCases.numbers.numeral m) F

theorem factor_answer (factor : Multiple U [] d x)
    (known : Revision.Derives natTheory U .safe [] y (litE i) natE)
    (positive : 0 < i) (small : i < d) (F : Host N) :
    ¬ Question M D f true xs U x y natE F :=
  fun yes => extended (large_extension good used) laws .initial factor known positive small
    ((question M D assigned true good (.of_shape_laws good laws) _ _ _ F).mp yes)

end Extension

/-- These are exactly the two comparisons of a diagonal witness.
The claim and its proposed reflexivity point are separate inputs. -/
def diagonal (M : Places N) (D : Index N) (f : Key → N) (F : Host N) (x y a : Expr) :=
  Question M D f true natural 0 x a natE F ∧ Question M D f true natural 0 y a natE F

theorem diagonal_iff (M : Places N) (assigned : Labels D f natural)
    (F : Host N) (x y a : Expr) :
    diagonal M D f F x y a ↔ Controls.matchesAt x y a := by
  rw [diagonal,natural_question M assigned,natural_question M assigned]
  rfl

theorem both_edits (F : Host (Alphabet natural)) :
    let M := Places.fin ((vocabulary natural).length + 1)
    let agrees := diagonal M (alphabet_index natural) (addressesOf natural) F
    agrees (factorial 6) (litE 720) (factorial 6) ∧
    ¬ agrees (factorial (2^64 + 6)) (litE 720) (factorial 6) ∧
    ¬ agrees (factorial 6) (litE 720) (factorial (2^64 + 6)) := by
  dsimp only
  simp only [diagonal_iff _ (labels natural)]
  exact ⟨Controls.original,Controls.changed⟩

end
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFold
