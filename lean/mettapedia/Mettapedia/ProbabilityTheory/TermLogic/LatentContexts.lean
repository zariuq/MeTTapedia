module

public import Mettapedia.Algebra.AsymptoticSpectrum.LatentContexts
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.NNReal.Basic

/-!
# Latent contexts of a world model, and what cancellation buys

A world model is *explained by `r` latent contexts* when its joint table is a sum of `r` terms, each a product of one
factor per variable: within each context the variables are independent (`HasLatentContexts`, in
`Mettapedia.Algebra.AsymptoticSpectrum.LatentContexts`). With probabilities this is a latent class model and the least
`r` its nonnegative rank. `Contexts.lean` reads the same structure as a latent partition with conditional
independence in each cell, and `LatentPartitions.lean` proves the two readings are one notion.

The decisive example is the **triangle of pairwise shared labels**: three variables, any two of which share a label
the third does not see. It is the cycle of pairwise labels on three parties (`cycleTable`), which is the matrix
multiplication tensor. No variable screens the other two off, so it is the extreme case where reasoning through a
middle term fails.

* With weights that cannot cancel (probabilities, counts, truth values) the binary triangle needs eight contexts
  (`triangle_contexts`), and `m` independent copies need `8ᵐ` (`triangle_copies_contexts`): exponent 3, with no
  saving from repetition.
* With signed weights seven contexts explain it (`triangle_signed_seven`), Strassen's decomposition, and
  asymptotically `2^ω` contexts per copy suffice, where `ω` is the exponent of matrix multiplication.

So the gap between `ω` and 3 is what cancellation (negative weight, quasi-probability) gains in explaining pairwise
dependence by global hidden contexts. A label shared by all three variables is the opposite extreme: `r` contexts
explain an `r`-valued shared label and no fewer do (`le_of_sharedLabel_univ_hasLatentContexts`).

References: Strassen, *Gaussian elimination is not optimal* (1969); Bürgisser, Clausen and Shokrollahi, *Algebraic
Complexity Theory* (1997), ch. 14–15; Lazarsfeld and Henry, *Latent Structure Analysis* (1968).
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.TermLogic

open Finset Mettapedia.Algebra.AsymptoticSpectrum

/-- The binary triangle: three variables on a cycle, each pair sharing one bit. Variable `j` sees bits `j` and
`j + 1`. -/
abbrev BinaryTriangle : Fin 3 → Type := fun _ => Fin 2

/-- **Probabilistic contexts for the binary triangle.** Every table positive exactly on its consistent values (the
uniform one, or any other weighting) needs eight latent contexts. -/
theorem triangle_contexts {T : Table NNReal (fun j : Fin 3 => BinaryTriangle j × BinaryTriangle (j + 1))}
    (hT : ∀ v, T v ≠ 0 ↔ ∀ j, (v j).2 = (v (j + 1)).1) {r : ℕ} (h : HasLatentContexts T r) : 8 ≤ r := by
  simpa using card_le_of_cycle_support (by norm_num : 1 < 3) hT h

/-- **No amortization.** `m` independent copies of the binary triangle need `8ᵐ` probabilistic contexts. -/
theorem triangle_copies_contexts {m r : ℕ}
    (h : HasLatentContexts (tablePower (cycleTable (R := NNReal) BinaryTriangle) m) r) : 8 ^ m ≤ r := by
  simpa using card_pow_le_of_cycleTable (by norm_num : 1 < 3) h

/-! ## Signed contexts: Strassen's seven -/

/-- Strassen's seven products, read as signed contexts. Context `c` weighs the first variable's value `(i, j)` by the
coefficient of `A i j` in the `c`-th left factor. -/
def strassenLeft : Fin 7 → Fin 2 × Fin 2 → ℤ :=
  ![fun x => if x = (0, 0) ∨ x = (1, 1) then 1 else 0,
    fun x => if x = (1, 0) ∨ x = (1, 1) then 1 else 0,
    fun x => if x = (0, 0) then 1 else 0,
    fun x => if x = (1, 1) then 1 else 0,
    fun x => if x = (0, 0) ∨ x = (0, 1) then 1 else 0,
    fun x => if x = (1, 0) then 1 else if x = (0, 0) then -1 else 0,
    fun x => if x = (0, 1) then 1 else if x = (1, 1) then -1 else 0]

/-- The coefficient of `B j k` in the `c`-th right factor, for the second variable's value `(j, k)`. -/
def strassenRight : Fin 7 → Fin 2 × Fin 2 → ℤ :=
  ![fun y => if y = (0, 0) ∨ y = (1, 1) then 1 else 0,
    fun y => if y = (0, 0) then 1 else 0,
    fun y => if y = (0, 1) then 1 else if y = (1, 1) then -1 else 0,
    fun y => if y = (1, 0) then 1 else if y = (0, 0) then -1 else 0,
    fun y => if y = (1, 1) then 1 else 0,
    fun y => if y = (0, 0) ∨ y = (0, 1) then 1 else 0,
    fun y => if y = (1, 0) ∨ y = (1, 1) then 1 else 0]

/-- The coefficient of the `c`-th product in the output entry `C i k`, for the third variable's value `(k, i)`. -/
def strassenOut : Fin 7 → Fin 2 × Fin 2 → ℤ :=
  ![fun z => if z = (0, 0) ∨ z = (1, 1) then 1 else 0,
    fun z => if z = (0, 1) then 1 else if z = (1, 1) then -1 else 0,
    fun z => if z = (1, 0) ∨ z = (1, 1) then 1 else 0,
    fun z => if z = (0, 0) ∨ z = (0, 1) then 1 else 0,
    fun z => if z = (1, 0) then 1 else if z = (0, 0) then -1 else 0,
    fun z => if z = (1, 1) then 1 else 0,
    fun z => if z = (0, 0) then 1 else 0]

/-- **Seven signed contexts explain the binary triangle**, where probabilistic contexts need eight. -/
theorem triangle_signed_seven : HasLatentContexts (cycleTable (R := ℤ) BinaryTriangle) 7 := by
  refine ⟨fun c => ![strassenLeft c, strassenRight c, strassenOut c], ?_⟩
  simp only [Fin.sum_univ_seven, Fin.prod_univ_three]
  decide +kernel

end Mettapedia.ProbabilityTheory.TermLogic
