module

public import Mettapedia.GSLT.Amplitude.NormAlongRuns

@[expose] public section

/-!
# Which-path records under isometric continuations

Meredith, *Finding Mind*, Section 39.5, separates two views of where unitarity lives by a
prediction: on view one (reductions carry coherent amplitude) "a which-path record written by a
reduction destroys interference only if the record is read". In the semantics of view one as
formalized here, a record is part of the configuration a branch reaches, so branches that carry
different records reach orthogonal basis states.

* **Isometries preserve overlaps** (`overlapVec_mulVec`): an isometric continuation keeps the
  inner product of any two states.
* **Records survive isometric continuations** (`records_survive_isometries`): if two branches are
  orthogonal, as branches with different records are, then after any isometric continuation the
  Born weight of their superposition is the sum of their Born weights. No well-formed (isometric)
  continuation, reading or not, restores the interference; only a continuation that is not an
  isometry can.
* **Control** (`merge_restores_interference`): the merging layer of `NormAlongRuns`, which erases
  the record and is not a contraction, brings the two branches `3/5` and `4/5` back together with
  Born weight `49/25` instead of `1`.

So on view one, writing the record already destroys the interference, whether or not it is read;
the record's being read is not where the two views differ.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude.WhichPath

open Mettapedia.GSLT.Amplitude
open Matrix
open Mettapedia.GSLT.Weighting (sqNorm)
open scoped ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The inner product of two states. -/
noncomputable def overlapVec (u v : κ → ℂ) : ℂ := ∑ o, conj (u o) * v o

theorem overlapVec_eq (u v : κ → ℂ) : overlapVec u v = star u ⬝ᵥ v := rfl

/-- **Isometries preserve overlaps.** -/
theorem overlapVec_mulVec {T : Matrix κ ι ℂ} (iso : IsometryOn T Finset.univ) (ψ φ : ι → ℂ) :
    overlapVec (T *ᵥ ψ) (T *ᵥ φ) = overlapVec ψ φ := by
  rw [overlapVec_eq, overlapVec_eq, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, (isometryOn_univ_iff T).mp iso, Matrix.vecMul_one]

/-- **Records survive isometric continuations.** Orthogonal branches stay incoherent: after any
isometric continuation the Born weight of their superposition is the sum of theirs. -/
theorem records_survive_isometries {T : Matrix κ ι ℂ} (iso : IsometryOn T Finset.univ)
    {ψ φ : ι → ℂ} (orthogonal : overlapVec ψ φ = 0) :
    sqNorm (T *ᵥ (ψ + φ)) = sqNorm ψ + sqNorm φ := by
  rw [Matrix.mulVec_add, sqNorm_add, iso.sqNorm_mulVec (fun c hc => absurd (Finset.mem_univ c) hc),
    iso.sqNorm_mulVec (fun c hc => absurd (Finset.mem_univ c) hc)]
  have := overlapVec_mulVec iso ψ φ
  rw [orthogonal] at this
  rw [show (∑ o, conj ((T *ᵥ ψ) o) * (T *ᵥ φ) o) = overlapVec (T *ᵥ ψ) (T *ᵥ φ) from rfl, this,
    Complex.zero_re, mul_zero, add_zero]

/-- **Control: a merge restores interference, and it is not an isometry.** The branches `3/5` on
the record `a` and `4/5` on the record `b` are orthogonal with Born weights summing to `1`; the
merging layer erases the record and gives `49/25`. -/
theorem merge_restores_interference :
    overlapVec (fun b : Bool => if b then (0 : ℂ) else 3 / 5) (fun b => if b then 4 / 5 else 0) = 0 ∧
      sqNorm (fun b : Bool => if b then (0 : ℂ) else 3 / 5) +
          sqNorm (fun b : Bool => if b then (4 / 5 : ℂ) else 0) = 1 ∧
      sqNorm (NormAlongRuns.mergingLayer *ᵥ fun b : Bool => if b then (4 / 5 : ℂ) else 3 / 5) =
        49 / 25 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [overlapVec]
  · simp [sqNorm, Complex.normSq_apply]
    norm_num
  · simp [sqNorm, NormAlongRuns.mergingLayer, Matrix.mulVec, dotProduct,
      Complex.normSq_apply]
    norm_num

end Mettapedia.GSLT.Amplitude.WhichPath

end
