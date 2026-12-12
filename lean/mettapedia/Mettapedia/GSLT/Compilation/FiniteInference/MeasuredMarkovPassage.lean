module

public import Mettapedia.GSLT.Compilation.FiniteInference.InstrumentStopping
public import Mettapedia.GSLT.Compilation.FiniteInference.ExactFirstPassage

public meta import Mettapedia.GSLT.Compilation.FiniteInference.InstrumentStopping
import all Mettapedia.GSLT.Compilation.FiniteInference.InstrumentStopping
public meta import Mettapedia.GSLT.Compilation.FiniteInference.ExactFirstPassage
import all Mettapedia.GSLT.Compilation.FiniteInference.ExactFirstPassage
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Eventual first passage under repeated basis readout

Measure the input in the chosen basis, then alternate the same channel
and another basis measurement. Every positive posterior is a basis
state. The probability of ever seeing a goal therefore obeys the finite
Markov first-passage equations. Coherence of an unmeasured sequence of
channels belongs to a different experiment.
-/
namespace Mettapedia.GSLT.Compilation.FiniteInference.MeasuredMarkovPassage

open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.QuantumProbability
open Mettapedia.ProbabilityTheory.Hypercube
open Filter
variable {n : Nat} {J : Type} [Fintype J]

/-- Probability that the recorded experiment has detected the goal after
the initial measurement and at most h channel applications. -/
noncomputable def detected (channel : KrausChannel n n J) (goal : Fin n → Bool) (ρ : DensityMatrix n) (h : Nat) :=
  (DetectionPlan.seek DetectionPlan.hitReport
    (InstrumentStopping.monitored goal (List.replicate h channel)) ρ).1 true

theorem finite (channel : KrausChannel n n J) (goal : Fin n → Bool) (ρ : DensityMatrix n) (h : Nat) :
    detected channel goal ρ h = ∑ i, ρ.readout.1 i * QualitativeFirstPassage.byTime channel.basisKernel goal h i := by
  have measured := congrArg (fun p : Prob Bool => p.1 true)
    (InstrumentStopping.seeks_basis goal (List.replicate h channel) ρ)
  simpa only [detected,List.map_replicate,Prob.bind_apply,QualitativeFirstPassage.byTime] using measured

theorem tends (channel : KrausChannel n n J) (goal : Fin n → Bool) (ρ : DensityMatrix n) :
    Tendsto (detected channel goal ρ) atTop
      (nhds (∑ i, ρ.readout.1 i * QualitativeFirstPassage.limit channel.basisKernel goal i)) := by
  simp_rw [show detected channel goal ρ = fun h => ∑ i, ρ.readout.1 i * QualitativeFirstPassage.byTime channel.basisKernel goal h i from
    funext (finite channel goal ρ)]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (QualitativeFirstPassage.tends _ _ i)

noncomputable def eventual (channel : KrausChannel n n J) (goal : Fin n → Bool) (ρ : DensityMatrix n) : ℝ :=
  ⨆ h, detected channel goal ρ h

theorem eventual_law (channel : KrausChannel n n J) (goal : Fin n → Bool) (ρ : DensityMatrix n) :
    eventual channel goal ρ = ∑ i, ρ.readout.1 i * QualitativeFirstPassage.limit channel.basisKernel goal i := by
  have grows : Monotone (detected channel goal ρ) := by
    intro i j le
    simp only [finite]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (QualitativeFirstPassage.byTime_mono _ _ k le) (ρ.readout.2.1 k)
  have bounded : BddAbove (Set.range (detected channel goal ρ)) := by
    refine ⟨1,?_⟩
    rintro x ⟨h,rfl⟩
    rw [finite,← ρ.readout.2.2]
    exact Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (ρ.readout.2.1 k)
      (QualitativeFirstPassage.byTime_range _ _ h k).2
  exact tendsto_nhds_unique (tendsto_atTop_ciSup grows bounded) (tends channel goal ρ)

/-- For a known starting rail and rational measured transition weights,
the ordinary emitted Markov program computes the measured quantum
experiment's exact eventual probability. -/
theorem compiled (a : ExactFirstPassage.Table n) (channel : KrausChannel n n J)
    (rep : ExactFirstPassage.Represents a channel.basisKernel) (goal : Fin n → Bool) (s : Fin n) :
    ∃ program, ExactFirstPassage.compile? a goal s = some program ∧ ∀ v : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running program []} {.answer (.value v)} ↔
        (v : ℝ) = eventual channel goal (basisDensity s) := by
  have valid := ExactFirstPassage.stochastic_of_represents rep
  refine ⟨Instruction.compile (ExactFirstPassage.request a goal s),by simp [ExactFirstPassage.compile?,valid],fun v => ?_⟩
  rw [eventual_law,basisDensity_readout]
  simpa [Prob.dirac_apply] using ExactFirstPassage.transform_answer a goal channel.basisKernel rep s v

namespace Rotation

open scoped Matrix
open FiniteInference.Controls (rotationChannel)

def weights : ExactFirstPassage.Table 2 := !![9/25,16/25;16/25,9/25]
def goal (i : Fin 2) : Bool := decide (i = 1)

theorem rows : ExactFirstPassage.Represents weights rotationChannel.basisKernel := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [DensityMatrix.readout_apply,KrausChannel.basisKernel,KrausChannel.act,KrausChannel.actMatrix,
      rotationChannel,DensityMatrix.ofPosSemidef,basisDensity,basisProjector,Fintype.sum_unique,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.conjTranspose_apply] <;>
    norm_num [weights,Mettapedia.GSLT.Amplitude.rotation,Matrix.single,Complex.star_def,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im]

/-- The arithmetic for repeated full basis measurements returns one for
eventually seeing rail one, starting on rail zero. -/
theorem observed_ever :
    eventual rotationChannel goal (basisDensity 0) = 1 ∧
    Relation.ReflTransGen Transform.Firing
      (singleton (Transform.Fact.running
        (Instruction.compile (ExactFirstPassage.request weights goal 0)) []))
      (singleton (.answer (.value 1))) := by
  have numeric : (ExactFirstPassage.request weights goal 0).value = some 1 := by decide +kernel
  have run := (Transform.compiled_answer_iff (ExactFirstPassage.request weights goal 0) (.value 1)).mpr
    (by rw [numeric]; rfl)
  obtain ⟨p,output,correct⟩ := compiled weights rotationChannel rows goal 0
  have valid := ExactFirstPassage.stochastic_of_represents rows
  obtain rfl := Option.some.inj (by simpa only [ExactFirstPassage.compile?,ite_eq_left valid] using output)
  simpa only [Rat.cast_one] using And.intro ((correct 1).mp run).symm run

end Rotation
end Mettapedia.GSLT.Compilation.FiniteInference.MeasuredMarkovPassage

end
