module

public import Mettapedia.GSLT.Amplitude.DualRail

@[expose] public section

/-!
# Norm along concurrent runs

Meredith, *Finding Mind*, Conjecture 39.1: "Proposition 39.2 holds at a configuration. That the
induced operator preserves norm along arbitrary concurrent execution, with components merging and
splitting as data are produced and consumed, is conjectured and not proved."

## The conjecture is false as stated

* `mergingRun`: a race on `w` between the data `a` and `b` feeds a join on `x` and `v` that
  discards what it receives. The race is one component with two matchings, the join one
  component with one matching each time; components merge (the join consumes both outputs of the
  race). Every configuration of the run satisfies the completion condition of Proposition 39.2
  (`merging_completion`), and the Born norm of the state goes `1, 1, 49/25`
  (`global_norm_counterexample`): the two branches reconverge on one configuration and add.
* What fails is orthogonality: the two configurations after the race have the same column
  (`merging_columns`). The merging layer is not a contraction (`mergingLayer_not_contractive`),
  so it is outside the well-formed fragment, and the join is not linear: it discards its bound
  names.

## The corrected statement

* **Norm is preserved along a run from every state exactly when every prefix of the run is an
  isometry** (`run_preserves_iff`); in particular a run whose layers are isometries preserves
  norm (`DualRail.staged_run_preserves`).
* **Along contractive layers, Proposition 39.2 suffices** (`run_preserves_of_contractive`): if
  every layer is a contraction whose configurations satisfy the completion condition, the norm is
  preserved along the whole run. The staged dual-rail fragment with contractive clauses is such a
  fragment (`DualRail.staged_layer_unitary`), with components merging and splitting from layer to
  layer.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude.NormAlongRuns

open Mettapedia.GSLT.Amplitude
open Matrix
open Mettapedia.GSLT.Weighting (sqNorm)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Ans)
open Mettapedia.Algebra.RationalComplexAmplitude (Amplitude born)

/-! ## A run in which components merge -/

/-- Occurrences of the run: messages on the channels `w = 0`, `x = 1`, `v = 2`, `z = 3` carrying
`a = 0`, `b = 1` or the unit `2`, and the receipts of the race `0` and the join `1`. -/
inductive Atom where
  | msg (ch : Fin 4) (p : Fin 3)
  | rcpt (r : Fin 2)
  deriving DecidableEq

/-- The race: `w!(a) | w!(b) | for(y ← w & y' ← w where ψ){x!(y) | v!(y')} | R₂`. Its two
candidates assign `a, b` or `b, a` to `y, y'`, with clause values `3/5` and `4/5`. -/
def raceSite : Site (Fin 4) Bool Atom where
  atom := ![.msg 0 0, .msg 0 1, .rcpt 0, .rcpt 1]
  uses := fun _ => {0, 1, 2}
  value := fun b => if b then realAmp (4 / 5) else realAmp (3 / 5)
  emits := fun b => if b then {.msg 1 1, .msg 2 0} else {.msg 1 0, .msg 2 1}

/-- The join after the race took `a` to `x`: `x!(a) | v!(b) | for(p ← x & q ← v){z!(0)}`. -/
def joinSiteA : Site (Fin 3) Unit Atom where
  atom := ![.msg 1 0, .msg 2 1, .rcpt 1]
  uses := fun _ => Finset.univ
  value := fun _ => 1
  emits := fun _ => {.msg 3 2}

/-- The join after the race took `b` to `x`. -/
def joinSiteB : Site (Fin 3) Unit Atom where
  atom := ![.msg 1 1, .msg 2 0, .rcpt 1]
  uses := fun _ => Finset.univ
  value := fun _ => 1
  emits := fun _ => {.msg 3 2}

/-- The final configuration `z!(0)`. -/
def done : Multiset Atom := {.msg 3 2}

theorem race_maximalMatchings :
    maximalMatchings (conflict raceSite.uses) = {{false}, {true}} := by
  ext M
  simp only [maximalMatchings, isMaximalMatching_iff, conflict_adj, raceSite]
  revert M
  decide

theorem join_maximalMatchings (P : Site (Fin 3) Unit Atom) (h : P.uses = fun _ => Finset.univ) :
    maximalMatchings (conflict P.uses) = {{()}} := by
  rw [h]
  ext M
  simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and,
    isMaximalMatching_iff, conflict_adj]
  revert M
  decide

theorem race_outcome (b : Bool) :
    raceSite.outcome {b} = if b then joinSiteB.term else joinSiteA.term := by
  cases b <;> decide

theorem joinA_outcome : joinSiteA.outcome {()} = done := by decide

theorem joinB_outcome : joinSiteB.outcome {()} = done := by decide

theorem joinA_ne_joinB : joinSiteA.term ≠ joinSiteB.term := by decide

/-- The race's column: `3/5` on the first branch, `4/5` on the second. -/
theorem race_column :
    raceSite.column = Finsupp.single joinSiteA.term (realAmp (3 / 5)) +
      Finsupp.single joinSiteB.term (realAmp (4 / 5)) := by
  rw [Site.column, columnState, race_maximalMatchings]
  simp only [Finset.insert_val, Finset.singleton_val, Multiset.ndinsert_of_notMem
    (show ({false} : Finset Bool) ∉ ({{true}} : Multiset (Finset Bool)) by decide),
    Multiset.map_cons, Multiset.map_singleton, Mettapedia.Languages.MeTTa.GradedWhere.annotate_cons,
    race_outcome, matchingWeight, Finset.prod_singleton]
  simp [Mettapedia.Languages.MeTTa.GradedWhere.annotate, raceSite]

theorem join_column (P : Site (Fin 3) Unit Atom) (h : P.uses = fun _ => Finset.univ)
    (hv : P.value () = 1) (ho : P.outcome {()} = done) : P.column = Ans.pure done := by
  rw [Site.column, columnState, join_maximalMatchings P h]
  simp [Mettapedia.Languages.MeTTa.GradedWhere.annotate, matchingWeight, hv, ho, Ans.pure]

/-- **Both branches of the race have the same column**: they reconverge on `z!(0)`. -/
theorem merging_columns :
    joinSiteA.column = Ans.pure done ∧ joinSiteB.column = Ans.pure done :=
  ⟨join_column _ rfl rfl joinA_outcome, join_column _ rfl rfl joinB_outcome⟩

/-- **The one-step operator of the run** on its configurations; other configurations, the final
one included, have no candidates and are absorbing. -/
noncomputable def mergingRun (c : Multiset Atom) : Ans Amplitude (Multiset Atom) :=
  if c = raceSite.term then raceSite.column
  else if c = joinSiteA.term then joinSiteA.column
  else if c = joinSiteB.term then joinSiteB.column
  else Ans.pure c

/-- **Every configuration of the run satisfies the completion condition.** -/
theorem merging_completion :
    bornNorm raceSite.column = 1 ∧ bornNorm joinSiteA.column = 1 ∧
      bornNorm joinSiteB.column = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [race_column, bornNorm_single_add_single joinA_ne_joinB, born_realAmp, born_realAmp]
    norm_num
  · rw [merging_columns.1, Ans.pure, bornNorm_single, map_one]
  · rw [merging_columns.2, Ans.pure, bornNorm_single, map_one]

/-- **Conjecture 39.1 is false as stated.** Along the run, with Proposition 39.2 holding at every
configuration, the Born norm goes `1, 1, 49/25`. -/
theorem global_norm_counterexample :
    bornNorm (Ans.pure raceSite.term : Ans Amplitude (Multiset Atom)) = 1 ∧
      bornNorm (advance mergingRun (Ans.pure raceSite.term)) = 1 ∧
      bornNorm (advance mergingRun (advance mergingRun (Ans.pure raceSite.term))) = 49 / 25 := by
  have h0 : advance mergingRun (Ans.pure raceSite.term) = raceSite.column := by
    rw [advance, Ans.pure_bind, mergingRun, ite_eq_left rfl]
  have ra : raceSite.term ≠ joinSiteA.term := by decide
  have rb : raceSite.term ≠ joinSiteB.term := by decide
  have stepA : mergingRun joinSiteA.term = Ans.pure done := by
    rw [mergingRun, ite_eq_right (Ne.symm ra), ite_eq_left rfl, merging_columns.1]
  have stepB : mergingRun joinSiteB.term = Ans.pure done := by
    rw [mergingRun, ite_eq_right (Ne.symm rb), ite_eq_right (Ne.symm joinA_ne_joinB), ite_eq_left rfl,
      merging_columns.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [Ans.pure, bornNorm_single, map_one]
  · rw [h0]
    exact merging_completion.1
  · rw [h0, race_column, advance, Ans.add_bind, Ans.single_bind, Ans.single_bind, stepA, stepB,
      Ans.pure, Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add, bornNorm_single]
    simp only [smul_eq_mul, mul_one]
    rw [show realAmp (3 / 5) + realAmp (4 / 5) = realAmp (7 / 5) by
      ext <;> (simp [realAmp]; try norm_num), born_realAmp]
    norm_num

/-- The merging layer on the two configurations after the race, in the basis `(branch a,
branch b)` to `z!(0)`. -/
noncomputable def mergingLayer : Matrix (Fin 1) Bool ℂ := fun _ _ => 1

/-- **The merging layer has unit columns and is not a contraction.** -/
theorem mergingLayer_not_contractive :
    (∀ c, sqNorm (mergingLayer.col c) = 1) ∧ ¬ ContractiveOn mergingLayer Finset.univ := by
  refine ⟨fun c => by simp [sqNorm, mergingLayer], fun h => ?_⟩
  have := h (fun _ => 1) fun c hc => absurd (Finset.mem_univ c) hc
  simp [sqNorm, mergingLayer, Matrix.mulVec, dotProduct] at this

/-! ## The corrected statement -/

section Corrected

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Norm is preserved along a run from every state exactly when the run is an isometry.** -/
theorem run_preserves_iff (layers : List (Matrix ι ι ℂ)) :
    (∀ ψ : ι → ℂ, sqNorm (layers.prod *ᵥ ψ) = sqNorm ψ) ↔
      IsometryOn layers.prod Finset.univ := by
  rw [isometryOn_iff_sqNorm]
  exact ⟨fun h ψ _ => h ψ, fun h ψ => h ψ fun c hc => absurd (Finset.mem_univ c) hc⟩

/-- **Along contractive layers, Proposition 39.2 suffices.** If every layer is a contraction
with unit columns, the norm of every state is preserved along the whole run. -/
theorem run_preserves_of_contractive (layers : List (Matrix ι ι ℂ))
    (contract : ∀ L ∈ layers, ContractiveOn L Finset.univ)
    (unit : ∀ L ∈ layers, ∀ c, sqNorm (L.col c) = 1) (ψ : ι → ℂ) :
    sqNorm (layers.prod *ᵥ ψ) = sqNorm ψ :=
  DualRail.staged_run_preserves layers
    (fun L hL => isometryOn_of_contractive (contract L hL) fun c _ => unit L hL c) ψ

end Corrected

end Mettapedia.GSLT.Amplitude.NormAlongRuns

end
