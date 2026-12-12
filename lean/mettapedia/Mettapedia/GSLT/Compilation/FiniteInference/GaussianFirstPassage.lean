module

public import Mettapedia.Algebra.RationalGaussianElimination
public import Mettapedia.GSLT.Compilation.FiniteInference.ExactFirstPassage

/-!
# Solving rational hitting queries by pivoted elimination

The host computes every initial state's exact answer with one linear solve.
A backward saturation seeded at the goals determines all states that can
possibly hit. Both this selection and the linear system agree with the
arithmetic Transform reference.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteInference.GaussianFirstPassage
open Mettapedia.Algebra.RationalGaussianElimination
open Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube
open FirstPassageEquations QualitativeFirstPassage
open ExactFirstPassage (Table support unknown system Stochastic Represents realRows ratio)
open scoped Matrix ENNReal
variable {n : Nat}

private theorem stored {α : Type*} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  rfl

/-- Each predecessor list is computed once. Target states stop the original
graph, so a reverse edge can only lead to a non-target predecessor. -/
def predecessors (a : Table n) (goal : Fin n → Bool) :=
  Vector.ofFn fun (j : Fin n) => Finset.univ.filter (fun i => goal i = false ∧ 0 < a i j)

def successful (a : Table n) (goal : Fin n → Bool) :=
  Mettapedia.Logic.Relation.reachSet (predecessors a goal).get (Finset.univ.filter (fun i => goal i = true))

theorem mem_successful (a : Table n) (goal : Fin n → Bool) (i : Fin n) :
    i ∈ successful a goal ↔ possible (support a) goal i = true := by
  let fwd := fun x y => y ∈ (if goal x then ∅ else support a x)
  have reverse : (fun x y => y ∈ (predecessors a goal).get x) = Function.swap fwd := by
    funext x y
    apply propext
    cases h : goal y <;> simp [predecessors,stored,Function.swap,fwd,h,support]
  rw [successful,Mettapedia.Logic.Relation.mem_reachSet_iff,reverse,possible,decide_eq_true_eq]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.Nonempty,
    region,Mettapedia.Logic.Relation.mem_reachSet_iff,Finset.mem_singleton,exists_eq_left]
  refine exists_congr fun t => ?_
  change (goal t = true ∧ Relation.ReflTransGen (Function.swap fwd) t i) ↔
    Relation.ReflTransGen fwd i t ∧ goal t = true
  exact (and_congr_right (fun _ => Relation.reflTransGen_swap)).trans and_comm

/-- Cache the active bits, then materialize the augmented array from the
same coefficient and boundary definitions as the reference compiler. -/
def prepare (a : Table n) (goal : Fin n → Bool) : Tableau n :=
  let canHit := successful a goal
  let flags := Vector.ofFn fun i => !goal i && decide (i ∈ canHit)
  pack (coefficient a flags.get) (boundary goal)

theorem prepare_eq (a : Table n) (goal : Fin n → Bool) :
    prepare a goal = pack (system a goal) (boundary goal) := by
  have flags : (Vector.ofFn (fun i => !goal i && decide (i ∈ successful a goal))).get = unknown a goal := by
    funext i
    simp only [stored,unknown]
    have eq : decide (i ∈ successful a goal) = possible (support a) goal i := by
      cases h : possible (support a) goal i
      · apply decide_eq_false
        intro yes
        exact Bool.noConfusion (h.symm.trans ((mem_successful a goal i).mp yes))
      · exact decide_eq_true ((mem_successful a goal i).mpr h)
    rw [eq]
  exact congrArg (fun mask => pack (coefficient a mask) (boundary goal)) flags

/-- Checked runtime entry. The vector has one coordinate for every possible
initial state; an invalid stochastic input is refused. -/
def answer? (a : Table n) (goal : Fin n → Bool) : Option (Vector ℚ n) :=
  if Stochastic a then solve n (prepare a goal) else none

theorem computed (a : Table n) (goal : Fin n → Bool) (valid : Stochastic a) :
    ∃ v, answer? a goal = some v ∧ ∀ x, v.get x = ratio a goal x := by
  let K := realRows a valid
  have rep : Represents a K := fun _ _ => rfl
  have det := ExactFirstPassage.denominator_nonzero a goal K rep
  obtain ⟨v,found,_⟩ := nonsingular (system a goal) (boundary goal) det
  exact ⟨v,by simp [answer?,valid,prepare_eq,found],fun x => coordinate _ _ det v found x⟩

theorem accepts_iff (a : Table n) (goal : Fin n → Bool) : (answer? a goal).isSome = true ↔ Stochastic a := by
  constructor
  · intro ok
    by_contra invalid
    simp [answer?,invalid] at ok
  · intro valid
    obtain ⟨v,found,_⟩ := computed a goal valid
    simp [found]

/-- A coordinate of this host solver, the independent hitting-probability
limit, and the existing Cramer program's Transform answer all agree. -/
theorem limit_iff (a : Table n) (goal : Fin n → Bool) (valid : Stochastic a) (K : Fin n → Prob (Fin n))
    (rep : Represents a K) (s : Fin n) (q : ℚ) :
    (answer? a goal).map (fun v => v.get s) = some q ↔ (q : ℝ) = limit K goal s := by
  obtain ⟨v,found,atRow⟩ := computed a goal valid
  rw [found,Option.map_some,Option.some.injEq,atRow, ← ExactFirstPassage.ratio_exact a goal K rep s]
  exact ⟨fun h => congrArg _ h.symm,fun h => (Rat.cast_injective (α := ℝ) h).symm⟩

theorem agrees_transform (a : Table n) (goal : Fin n → Bool) (valid : Stochastic a) (s : Fin n) (q : ℚ) :
    (answer? a goal).map (fun v => v.get s) = some q ↔
      Relation.ReflTransGen Transform.Firing
        {Transform.Fact.running (Instruction.compile (ExactFirstPassage.request a goal s)) []} {.answer (.value q)} :=
  (limit_iff a goal valid (realRows a valid) (fun _ _ => rfl) s q).trans
    (ExactFirstPassage.transform_answer a goal _ (fun _ _ => rfl) s q).symm

theorem trajectory (a : Table n) (goal : Fin n → Bool) (valid : Stochastic a) (K : Fin n → Prob (Fin n))
    (rep : Represents a K) (s : Fin n) (v : Vector ℚ n) (found : answer? a goal = some v) :
    Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel.markovSequenceMeasure
      (FirstPassagePathLaw.model K s) {ω | ∃ t, goal (ω t) = true} = ENNReal.ofReal ((v.get s : ℚ) : ℝ) := by
  rw [FirstPassagePathLaw.event_law]
  rw [(limit_iff a goal valid K rep s (v.get s)).mp (by simp [found])]

namespace Controls
open ExactFirstPassage.Controls (retry arrived)

theorem retry_all_states : answer? retry arrived = some #v[2/3,1,0] := by decide +kernel
theorem invalid : answer? (0 : Table 3) arrived = none := by decide +kernel

/-- The first coefficient is zero, so the algorithm uses the second row. -/
theorem exchanged_pivot :
    solve 2 (pack (!![0,2; 3,4] : Table 2) ![6,15]) = some #v[1,3] := by decide +kernel

theorem singular :
    solve 2 (pack (!![1,2; 2,4] : Table 2) ![3,6]) = none ∧
    solve 2 (pack (!![1,2; 2,4] : Table 2) ![3,5]) = none := by decide +kernel

end Controls
end Mettapedia.GSLT.Compilation.FiniteInference.GaussianFirstPassage
