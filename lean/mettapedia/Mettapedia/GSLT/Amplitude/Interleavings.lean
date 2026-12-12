module

public import Mettapedia.GSLT.Amplitude.TransferOperator
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Causal histories, not interleavings

Meredith, *Finding Mind*, Remark 39.5: independent redexes must be counted once; summing over
interleavings instead inflates the squared norm of a layer of `n` independent sites by `n!`,
measured as `2`, `6` and `24` for `n = 2, 3, 4`.

Let `v i` be the column of the `i`-th of `n` independent sites (a component each).

* **Bundled, the sites fire as one matching and their columns tensor** (`causalColumn`). The
  causal column is the column of the tensor product of the sites' operators
  (`causalColumn_eq_col_piKronecker`), and its squared norm is the product of theirs
  (`sqNorm_causalColumn`).
* **An interleaving fires the sites one at a time**, in an order `π`; its history amplitude is
  the causal amplitude, whatever the order (`historyAmplitude_eq`).
* Two readings of a sum over interleavings, and both inflate:
  * kept as distinct histories (the free tree of interleavings), the squared norm is
    `n! · ∏ ‖v i‖²` (`sqNorm_historyVector`): this is the factor `n!` of Remark 39.5;
  * added coherently onto their common end, the column is `n!` times the causal column and its
    squared norm is `(n!)² · ∏ ‖v i‖²` (`sqNorm_interleavingColumn`), the reading of a sum over
    interleaving words (`AnnotatedRunsAmplitude.interleavingAmplitude_eq_sum_count`, where a
    branch is counted once per interleaving).
* With unit sites: causal `1`, history-indexed `n!`, coherent `(n!)²` (`inflation`), and for
  `n = 2, 3, 4` the history-indexed values are `2, 6, 24` and the coherent ones `4, 36, 576`
  (`inflation_measured`), on the unit column `(3/5, 4/5)` (`inflation_on_rotation`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude

open Mettapedia.GSLT.Weighting (sqNorm)

variable {n : ℕ} {κs : Fin n → Type*} [∀ i, Fintype (κs i)]

/-- **The causal column** of `n` independent sites: the tensor product of their columns. -/
noncomputable def causalColumn (v : ∀ i, κs i → ℂ) : (∀ i, κs i) → ℂ := fun o => ∏ i, v i (o i)

omit [∀ i, Fintype (κs i)] in
/-- The causal column of the sites' operators is the column of their tensor product. -/
theorem causalColumn_eq_col_piKronecker {ιs : Fin n → Type*} (M : ∀ i, Matrix (κs i) (ιs i) ℂ)
    (c : ∀ i, ιs i) : causalColumn (fun i => (M i).col (c i)) = (piKronecker M).col c := rfl

/-- **The history amplitude of an interleaving**: the sites fired one at a time in the order
`π`. -/
noncomputable def historyAmplitude (v : ∀ i, κs i → ℂ) (π : Equiv.Perm (Fin n))
    (o : ∀ i, κs i) : ℂ :=
  ∏ k, v (π k) (o (π k))

omit [∀ i, Fintype (κs i)] in
/-- Every interleaving carries the causal amplitude. -/
theorem historyAmplitude_eq (v : ∀ i, κs i → ℂ) (π : Equiv.Perm (Fin n)) (o : ∀ i, κs i) :
    historyAmplitude v π o = causalColumn v o :=
  Equiv.prod_comp π fun i => v i (o i)

/-- **The tree of interleavings**: one history per order and outcome. -/
noncomputable def historyVector (v : ∀ i, κs i → ℂ) : Equiv.Perm (Fin n) × (∀ i, κs i) → ℂ :=
  fun h => historyAmplitude v h.1 h.2

/-- **The coherent sum over interleavings** onto their common end. -/
noncomputable def interleavingColumn (v : ∀ i, κs i → ℂ) : (∀ i, κs i) → ℂ :=
  fun o => ∑ π, historyAmplitude v π o

theorem sqNorm_causalColumn (v : ∀ i, κs i → ℂ) :
    sqNorm (causalColumn v) = ∏ i, sqNorm (v i) := by
  simp only [sqNorm, causalColumn, map_prod]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **Kept as distinct histories, interleavings inflate the squared norm by `n!`.** -/
theorem sqNorm_historyVector (v : ∀ i, κs i → ℂ) :
    sqNorm (historyVector v) = n.factorial * ∏ i, sqNorm (v i) := by
  have : sqNorm (historyVector v) = ∑ _π : Equiv.Perm (Fin n), sqNorm (causalColumn v) := by
    simp only [sqNorm, historyVector, Fintype.sum_prod_type, historyAmplitude_eq]
  rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    sqNorm_causalColumn]

omit [∀ i, Fintype (κs i)] in
/-- Added coherently, the interleavings give `n!` times the causal column. -/
theorem interleavingColumn_eq (v : ∀ i, κs i → ℂ) :
    interleavingColumn v = (n.factorial : ℂ) • causalColumn v := by
  funext o
  simp only [interleavingColumn, historyAmplitude_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]

/-- **Added coherently, interleavings inflate the squared norm by `(n!)²`.** -/
theorem sqNorm_interleavingColumn (v : ∀ i, κs i → ℂ) :
    sqNorm (interleavingColumn v) = (n.factorial : ℝ) ^ 2 * ∏ i, sqNorm (v i) := by
  rw [interleavingColumn_eq, sqNorm_smul, sqNorm_causalColumn, Complex.normSq_natCast, sq]

/-- **Remark 39.5.** For unit sites the causal column is a unit vector; kept as histories the
interleavings read `n!`, added coherently `(n!)²`. -/
theorem inflation (v : ∀ i, κs i → ℂ) (unit : ∀ i, sqNorm (v i) = 1) :
    sqNorm (causalColumn v) = 1 ∧ sqNorm (historyVector v) = n.factorial ∧
      sqNorm (interleavingColumn v) = (n.factorial : ℝ) ^ 2 := by
  simp only [sqNorm_causalColumn, sqNorm_historyVector, sqNorm_interleavingColumn, unit,
    Finset.prod_const_one, mul_one, and_self]

/-- **The measured factors**: `2, 6, 24` kept as histories and `4, 36, 576` added coherently,
for layers of `2, 3, 4` unit sites. -/
theorem inflation_measured :
    ((Nat.factorial 2 : ℝ), (Nat.factorial 3 : ℝ), (Nat.factorial 4 : ℝ)) = (2, 6, 24) ∧
      ((Nat.factorial 2 : ℝ) ^ 2, (Nat.factorial 3 : ℝ) ^ 2, (Nat.factorial 4 : ℝ) ^ 2) =
        (4, 36, 576) := by
  norm_num [Nat.factorial]

/-- **Existence control**: a layer of `n` copies of the unit column `(3/5, 4/5)` of `rotation`
reads `1` causally, `n!` as histories and `(n!)²` coherently. -/
theorem inflation_on_rotation (n : ℕ) :
    sqNorm (causalColumn fun _ : Fin n => rotation.col 0) = 1 ∧
      sqNorm (historyVector fun _ : Fin n => rotation.col 0) = n.factorial ∧
      sqNorm (interleavingColumn fun _ : Fin n => rotation.col 0) = (n.factorial : ℝ) ^ 2 := by
  refine inflation _ fun _ => ?_
  norm_num [sqNorm, rotation, Fin.sum_univ_two, Complex.normSq_apply]

end Mettapedia.GSLT.Amplitude

end
