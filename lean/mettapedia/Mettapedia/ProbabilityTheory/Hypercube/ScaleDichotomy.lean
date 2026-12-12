module

public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Scale Dichotomy: Discrete (ℤ-like) vs Dense (ℚ-like)

This module packages the standard theorem about additive subgroups of archimedean ordered groups:

> In an archimedean linearly ordered additive commutative group with order topology (in particular `ℝ`),
> every additive subgroup is either **dense** or **cyclic**.

For an additive group `G`, “cyclic” means “of the form `ℤ • g`” (`AddSubgroup.zmultiples g`),
i.e. a discrete scale.

This is the formal underpinning for the Hypercube’s “discrete vs dense” axis and its neighbors
(`ℤ`-like vs `ℚ`-like value scales).

Mathlib references:
- `AddSubgroup.dense_or_isCyclic`
- `AddSubgroup.dense_xor_isCyclic`
- `AddSubgroup.dense_iff_not_isCyclic`
 -/


@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube

namespace ScaleDichotomy

open Set

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  [TopologicalSpace G] [OrderTopology G] [Archimedean G]

/-- In an archimedean ordered additive group with order topology, an additive subgroup is either
dense or a discrete `ℤ`-scale. -/
theorem dense_or_zmultiples (S : AddSubgroup G) :
    Dense (S : Set G) ∨ ∃ g : G, S = AddSubgroup.zmultiples g := by
  rcases S.dense_or_isCyclic with hDense | hCyc
  · exact Or.inl hDense
  · rcases S.isAddCyclic_iff_exists_zmultiples_eq.mp hCyc with ⟨g, hg⟩
    exact Or.inr ⟨g, hg.symm⟩

variable [Nontrivial G] [DenselyOrdered G]

/-- A sharper statement (exclusive-or): subgroups are dense iff they are not `ℤ • g`. -/
theorem dense_xor'_zmultiples (S : AddSubgroup G) :
    Xor (Dense (S : Set G)) (∃ g : G, S = AddSubgroup.zmultiples g) := by
  have h := S.dense_xor_isAddCyclic
  simpa [S.isAddCyclic_iff_exists_zmultiples_eq, eq_comm] using h

/-- A convenient corollary: density is equivalent to not being any `ℤ • g`. -/
theorem dense_iff_ne_zmultiples {S : AddSubgroup G} :
    Dense (S : Set G) ↔ ∀ g : G, S ≠ AddSubgroup.zmultiples g := by
  simpa [S.isAddCyclic_iff_exists_zmultiples_eq, eq_comm] using S.dense_iff_not_isAddCyclic

end ScaleDichotomy

end Mettapedia.ProbabilityTheory.Hypercube
