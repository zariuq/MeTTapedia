module

public import Mettapedia.GSLT.Compilation.FiniteInference.TemporalVerdictProbability
public import Mettapedia.GSLT.Compilation.TemporalOpenWords
public import Mettapedia.ProbabilityTheory.Hypercube.MarkovBottomClasses
public import Mettapedia.ProbabilityTheory.Hypercube.TemporalPathMeasure

/-! # When a true temporal property remains undecided at every finite time

A fair two-state chain reports a one infinitely often with probability
one. Every finite report still permits a supported all-zero continuation.
A second control shows that asking for an initially pending verdict can
succeed before the first report and never succeed afterwards.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference.TemporalVerdictControls

open MeasureTheory Mettapedia.InformationTheory
open Mettapedia.Logic.FutureLTL
open Mettapedia.ProbabilityTheory.Hypercube
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open scoped ENNReal Matrix

def coin : ExactFirstPassage.Table 2 := !![1/2,1/2;1/2,1/2]
theorem valid : ExactFirstPassage.Stochastic coin := by decide +kernel
noncomputable def kernel := ExactFirstPassage.realRows coin valid
def bit (x : Fin 2) : Bool := decide (x = 1)
def read (b : Bool) (_ : Unit) := b
def atom : Formula Unit := .atom ()
def infinitelyOften := Formula.always (.eventually atom)

private theorem support (x y : Fin 2) : y ∈ (Finset.univ : Finset (Fin 2)) ↔ 0 < (kernel x).1 y := by
  change y ∈ Finset.univ ↔ 0 < (coin x y : ℝ)
  rw [Rat.cast_pos]
  fin_cases x <;> fin_cases y <;> decide +kernel

/-- All letters have positive conditional probability, so arbitrary
binary continuations used by the observer are paths of the support. -/
theorem probability_one_without_verdict :
    let μ := markovSequenceMeasure (FirstPassagePathLaw.model kernel 0)
    μ {w | Holds (fun x p => read (bit x) p) w infinitelyOften 0} = 1 ∧
    μ {w | ∃ t, TemporalOpenWords.monitor read ((ObserverPathMeasure.wordAt w (t+1)).map bit) infinitelyOften =
      some .yes} = 0 := by
  intro μ
  let all := fun _ : Fin 2 => (Finset.univ : Finset (Fin 2))
  have bottom (x : Fin 2) : MarkovBottomClasses.bottom all x = true :=
    (MarkovBottomClasses.bottom_iff ..).mpr fun _ _ => Relation.ReflTransGen.single (Finset.mem_univ _)
  have visit := MarkovBottomClasses.visit_class kernel all support (0 : Fin 2)
  constructor
  · apply (mem_ae_iff_prob_eq_one
      (TemporalPathMeasure.measurable_holds (fun x p => read (bit x) p)
        (fun _ => (Set.toFinite _).measurableSet) infinitelyOften 0)).mp
    filter_upwards [visit] with w every
    have recurring := every 0 (bottom _) (1 : Fin 2) (Relation.ReflTransGen.single (Finset.mem_univ _))
    apply (always_iff ..).mpr
    intro N
    obtain ⟨t,later,one⟩ := recurring N
    apply (eventually_iff ..).mpr
    exact ⟨t-N,by simp [atom,Holds,read,bit,Nat.add_sub_of_le later,one]⟩
  · have empty : {w : Nat → Fin 2 | ∃ t, TemporalOpenWords.monitor read
        ((ObserverPathMeasure.wordAt w (t+1)).map bit) infinitelyOften = some .yes} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro w ⟨t,yes⟩
      have pending := TemporalOpenWords.Controls.always_eventually_pending ((ObserverPathMeasure.wordAt w (t+1)).map bit)
      rw [show TemporalOpenWords.monitor read ((ObserverPathMeasure.wordAt w (t+1)).map bit) infinitelyOften = some .pending from pending] at yes
      cases yes
    rw [empty,measure_empty]

def pending : Option PrefixVerdicts.Verdict → Bool
  | some .pending => true
  | _ => false

def viewed := TemporalVerdictMonitor.monitor (fun _ : Bool => Finset.univ) Finset.univ read atom
  (fun (_ : Fin 1) (b : Bool) => b) pending

def score (first : Bool) :=
  let wanted := fun r => pending (TemporalVerdictMonitor.answer (fun _ : Bool => Finset.univ) read atom r)
  let table : ExactFirstPassage.Table 1 := fun _ _ => 1
  (TemporalVerdictProbability.Memory.compile? table 0 viewed.step viewed.start wanted first 4).bind
    (fun code => code.foldl Instruction.execute (some []))

set_option maxRecDepth 8192 in
/-- Inspecting the empty prefix finds pending; after the first true
letter all compatible continuations satisfy the atom. The compiled
arithmetic returns probability one and zero under the two conventions. -/
theorem before_first : score true = some [1] ∧ score false = some [0] := by decide +kernel

end Mettapedia.GSLT.Compilation.FiniteInference.TemporalVerdictControls
