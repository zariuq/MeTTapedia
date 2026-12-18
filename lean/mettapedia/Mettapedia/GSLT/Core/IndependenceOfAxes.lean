module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin

/-!
# Pairwise and joint independence of the axes of a family of models

A family of models carries several axes, each with its own type of values
(`axisValue i model : Value i`).  A combination of values is **realized** when
some model takes exactly those values (`Realizes`).

* **Joint independence**: every combination of axis values is realized
  (`JointlyIndependent`).
* **Pairwise independence**: every combination of values on every two axes is
  realized (`PairwiseIndependent`).
* Joint independence implies pairwise independence
  (`JointlyIndependent.pairwise`).
* **Counterexample: pairwise independence is not joint independence.**  Three
  Boolean axes whose third value is the exclusive or of the first two vary
  freely in every pair and are jointly dependent (`Xor.pairwise`,
  `Xor.not_joint`), the combinatorial form of Bernstein's example of events
  that are pairwise but not mutually independent.

The family is not assumed to be a free product of its axes: which joint
combinations occur is a property to prove for each family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.IndependenceOfAxes

universe uI uV uM

variable {Axis : Type uI} {Value : Axis → Type uV} {Model : Type uM}

/-- **A combination of axis values is realized** by some model. -/
def Realizes (axisValue : ∀ i, Model → Value i) (combination : ∀ i, Value i) : Prop :=
  ∃ model, ∀ i, axisValue i model = combination i

/-- **Joint independence**: every combination of axis values is realized. -/
def JointlyIndependent (axisValue : ∀ i, Model → Value i) : Prop :=
  ∀ combination, Realizes axisValue combination

/-- **Pairwise independence**: on any two distinct axes, every pair of values
is taken by some model. -/
def PairwiseIndependent (axisValue : ∀ i, Model → Value i) : Prop :=
  ∀ (i j : Axis), i ≠ j → ∀ (u : Value i) (v : Value j),
    ∃ model, axisValue i model = u ∧ axisValue j model = v

/-- **Joint independence implies pairwise independence**, when every axis has
some value to fill the other coordinates. -/
theorem JointlyIndependent.pairwise [DecidableEq Axis] [∀ i, Inhabited (Value i)]
    {axisValue : ∀ i, Model → Value i} (joint : JointlyIndependent axisValue) :
    PairwiseIndependent axisValue := by
  intro i j distinct u v
  let combination : ∀ k, Value k := fun k =>
    if hi : k = i then hi ▸ u else if hj : k = j then hj ▸ v else default
  obtain ⟨model, takes⟩ := joint combination
  refine ⟨model, ?_, ?_⟩
  · rw [takes i]
    simp [combination]
  · rw [takes j]
    simp [combination, Ne.symm distinct]

/-! ### Control: exclusive or -/

namespace Xor

/-- Models are pairs of bits; the three axes read the two bits and their
exclusive or. -/
def axisValue : Fin 3 → Bool × Bool → Bool
  | 0, model => model.1
  | 1, model => model.2
  | 2, model => xor model.1 model.2

/-- **Every two axes vary freely.** -/
theorem pairwise : PairwiseIndependent (Value := fun _ => Bool) axisValue := by
  have bools : ∀ (i j : Fin 3), i ≠ j → ∀ (u v : Bool), ∃ model : Bool × Bool,
      axisValue i model = u ∧ axisValue j model = v := by
    decide
  exact bools

/-- **The axes are jointly dependent**: the combination with all three values
`true` is taken by no model. -/
theorem not_joint : ¬ JointlyIndependent (Value := fun _ => Bool) axisValue := by
  intro joint
  obtain ⟨⟨a, b⟩, takes⟩ := joint fun _ => true
  have first := takes 0
  have second := takes 1
  have third := takes 2
  simp only [axisValue] at first second third
  subst first
  subst second
  simp at third

end Xor

end Mettapedia.GSLT.Core.IndependenceOfAxes
