module

public import Mettapedia.GSLT.Compilation.FiniteInference.FocalPayoffs
public import Mettapedia.GSLT.Compilation.FiniteInference.ExactFirstPassage
public import Mettapedia.ProbabilityTheory.Hypercube.CredalFirstPassage

/-! # Executing an exact imprecise first-passage interval on Transform

Initial uncertainty is supplied as sparse rational focal masses. The
transition table remains fixed. Each completed arithmetic run gives one
sharp endpoint for the probability of ever reaching the designated goal.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteInference.FocalFirstPassage

open Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube
open Mettapedia.ProbabilityTheory.BeliefFunctions
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open QualitativeFirstPassage (limit)
open ExactFirstPassage (Table Stochastic Represents realRows)
open FocalPayoffs (Row Bound Valid)

variable {n : Nat} (a : Table n) (goal : Fin n → Bool) (rows : List (Row n))

def request (b : Bound) : Scalar ℚ := FocalPayoffs.request b (ExactFirstPassage.request a goal) rows
def number (b : Bound) : ℚ := FocalPayoffs.total b (ExactFirstPassage.ratio a goal) rows

theorem evaluated (K : Fin n → Prob (Fin n)) (rep : Represents a K) (b : Bound) :
    (request a goal rows b).value = some (number a goal rows b) :=
  FocalPayoffs.request_value b _ _ (ExactFirstPassage.evaluated a goal K rep) rows

theorem numeric_exact (K : Fin n → Prob (Fin n)) (rep : Represents a K) (valid : Valid rows) (b : Bound) :
    (number a goal rows b : ℝ) = FocalPayoffs.endpoint b (FocalPayoffs.assignment rows valid) (limit K goal) :=
  FocalPayoffs.total_exact b _ _ (ExactFirstPassage.ratio_exact a goal K rep) rows valid

def Runs (code : List (Instruction ℚ)) (q : ℚ) : Prop :=
  Relation.ReflTransGen Transform.Firing {Transform.Fact.running code []} {.answer (.value q)}

theorem run_iff (K : Fin n → Prob (Fin n)) (rep : Represents a K) (valid : Valid rows) (b : Bound) (q : ℚ) :
    Runs (Instruction.compile (request a goal rows b)) q ↔
      (q : ℝ) = FocalPayoffs.endpoint b (FocalPayoffs.assignment rows valid) (limit K goal) := by
  rw [Runs,Transform.compiled_answer_iff,evaluated a goal rows K rep]
  change Transform.Answer.value q = .value (number a goal rows b) ↔ _
  rw [Transform.Answer.value.injEq,← numeric_exact a goal rows K rep valid]
  exact ⟨fun h => congrArg _ h,fun h => Rat.cast_injective (α := ℝ) h⟩

/-- The checked public entry returns two arithmetic programs, ordered
lower then upper. It validates both the transition kernel and the sparse
mass table before emitting either program. -/
def compile? : Option (List (Instruction ℚ) × List (Instruction ℚ)) :=
  if Stochastic a ∧ Valid rows then
    some (Instruction.compile (request a goal rows .lower),Instruction.compile (request a goal rows .upper))
  else none

theorem accepts : (compile? a goal rows).isSome = true ↔ Stochastic a ∧ Valid rows := by
  unfold compile?
  split <;> simp_all

theorem exact_programs (stochastic : Stochastic a) (valid : Valid rows) :
    ∃ lo hi, compile? a goal rows = some (lo,hi) ∧
      (∀ q : ℚ, Runs lo q ↔ (q : ℝ) = FocalExpectations.lower (FocalPayoffs.assignment rows valid)
        (limit (realRows a stochastic) goal)) ∧
      (∀ q : ℚ, Runs hi q ↔ (q : ℝ) = FocalExpectations.upper (FocalPayoffs.assignment rows valid)
        (limit (realRows a stochastic) goal)) := by
  refine ⟨Instruction.compile (request a goal rows .lower),Instruction.compile (request a goal rows .upper),
    by simp [compile?,stochastic,valid],?_,?_⟩
  · exact run_iff a goal rows _ (fun _ _ => rfl) valid .lower
  · exact run_iff a goal rows _ (fun _ _ => rfl) valid .upper

/-- The returned endpoints enclose precisely the real probabilities of
the actual infinite-trajectory event as the compatible initial law varies. -/
theorem trajectory_interval (stochastic : Stochastic a) (valid : Valid rows) :
    let K := realRows a stochastic
    let m := FocalPayoffs.assignment rows valid
    ∃ lo hi l u, compile? a goal rows = some (lo,hi) ∧ Runs lo l ∧ Runs hi u ∧
      (fun p => (markovSequenceMeasure (CredalFirstPassage.fromPrior p K)).real {ω | ∃ t, goal (ω t) = true}) ''
          credalSet m = Set.Icc (l : ℝ) (u : ℝ) := by
  dsimp only
  let K := realRows a stochastic
  have rep : Represents a K := fun _ _ => rfl
  obtain ⟨lo,hi,compiled,low,high⟩ := exact_programs a goal rows stochastic valid
  have l := numeric_exact a goal rows K rep valid .lower
  have u := numeric_exact a goal rows K rep valid .upper
  exact ⟨lo,hi,number a goal rows .lower,number a goal rows .upper,compiled,
    (low _).mpr l,(high _).mpr u,
    (CredalFirstPassage.interval (FocalPayoffs.assignment rows valid) K goal).trans (congrArg₂ Set.Icc l.symm u.symm)⟩

/-- Read an interval directly from any two successful answers to the
checked programs. -/
theorem range_from_runs (stochastic : Stochastic a) (valid : Valid rows)
    {lo hi : List (Instruction ℚ)} {l u : ℚ} (codes : compile? a goal rows = some (lo,hi))
    (lowerRun : Runs lo l) (upperRun : Runs hi u) :
    let K := realRows a stochastic
    (fun p => (markovSequenceMeasure (CredalFirstPassage.fromPrior p K)).real {ω | ∃ t, goal (ω t) = true}) ''
      credalSet (FocalPayoffs.assignment rows valid) = Set.Icc (l : ℝ) (u : ℝ) := by
  obtain ⟨first,second,found,low,high⟩ := exact_programs a goal rows stochastic valid
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (codes.symm.trans found))
  exact (CredalFirstPassage.interval (FocalPayoffs.assignment rows valid) _ goal).trans
    (congrArg₂ Set.Icc ((low _).mp lowerRun).symm ((high _).mp upperRun).symm)

namespace Controls
open ExactFirstPassage.Controls (retry arrived)

/-- The first two rows describe one focal set. Its entire unit mass may
be placed on either the retry state or the trap. -/
def uncertain : List (Row 3) := [⟨[0,2],1/4⟩,⟨[2,0,0],3/4⟩,⟨[],0⟩]
def precise : List (Row 3) := [⟨[0],1/2⟩,⟨[2],1/2⟩]
def invalidEmpty : List (Row 3) := [⟨[],1⟩]
def invalidNegative : List (Row 3) := [⟨[0],-1⟩,⟨[2],2⟩]

theorem valid_examples : Valid uncertain ∧ Valid precise := by decide +kernel

theorem repeated_mass : FocalPayoffs.massAt uncertain {0,2} = 1 := by decide +kernel

theorem two_answers :
    (request retry arrived uncertain .lower).value = some 0 ∧
    (request retry arrived uncertain .upper).value = some (2/3) ∧
    (request retry arrived precise .lower).value = some (1/3) ∧
    (request retry arrived precise .upper).value = some (1/3) := by decide +kernel

theorem actual_interval :
    ∃ lo hi, compile? retry arrived uncertain = some (lo,hi) ∧ Runs lo 0 ∧ Runs hi (2/3) := by
  refine ⟨Instruction.compile (request retry arrived uncertain .lower),Instruction.compile (request retry arrived uncertain .upper),
    by simp [compile?,ExactFirstPassage.Controls.valid,valid_examples.1],?_,?_⟩
  · rw [Runs,Transform.compiled_answer_iff,two_answers.1]; rfl
  · rw [Runs,Transform.compiled_answer_iff,two_answers.2.1]; rfl

/-- The example attains every real probability between zero and two
thirds on the actual infinite-path event. -/
theorem actual_probability_range :
    let K := realRows retry ExactFirstPassage.Controls.valid
    (fun p => (markovSequenceMeasure (CredalFirstPassage.fromPrior p K)).real {ω | ∃ t, arrived (ω t) = true}) ''
      credalSet (FocalPayoffs.assignment uncertain valid_examples.1) = Set.Icc (0 : ℝ) (2/3) := by
  obtain ⟨_,_,codes,lo,hi⟩ := actual_interval
  simpa using range_from_runs retry arrived uncertain ExactFirstPassage.Controls.valid valid_examples.1 codes lo hi

theorem refused : compile? retry arrived invalidEmpty = none ∧ compile? retry arrived invalidNegative = none ∧
    compile? retry arrived ([] : List (Row 3)) = none ∧ compile? (0 : Table 3) arrived precise = none := by
  decide +kernel

end Controls
end Mettapedia.GSLT.Compilation.FiniteInference.FocalFirstPassage
