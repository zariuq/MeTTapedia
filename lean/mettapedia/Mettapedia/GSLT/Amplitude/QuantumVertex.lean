module

public import Mettapedia.GSLT.Amplitude.DualRail
public import Mettapedia.ProbabilityTheory.QuantumProbability.BornRule
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRunsQuantumContextuality

@[expose] public section

/-!
# The run semantics at the hypercube's quantum vertex

The hypercube's quantum vertex is the orthomodular lattice `MO2` (two incompatible binary
questions), realized in the subspace lattice of a qubit (`SubspaceLogic`). This module places the
amplitude semantics of graded programs there.

## A graded program's two-basis measurement realizes MO2

* The stage-one gadget of `DualRail` (a graded where-clause on a dual-rail qubit) has the
  rotation with cosine `3/5` as its transfer matrix (`gadget_transfer_eq_rotation`); it is unitary
  (`rotation_mem_unitaryGroup`, from `equal_support_orthogonal`).
* **The computational lines and their images under the gadget realize MO2**
  (`gadget_realizes_MO2`): the questions "which rail before the gadget" and "which rail after it,
  read back through it" are incompatible, and their propositions form a copy of `MO2` in the
  subspace lattice. This uses `SubspaceLogic.unitary_isOrthoEmbedding_iff`: no entry of the
  transfer matrix is zero.
* Negative control (`diagonal_gate_collapses`): a gate that changes no basis (a diagonal unitary,
  such as the gadget with a diagonal clause) realizes no MO2: its second question collapses onto
  the first.

## Mermin's family at the quantum vertex

The run semantics of amplitude-annotated runs reproduces Mermin's GHZ table by adding two
unrecorded histories coherently (`AnnotatedRunsQuantumContextuality.ghz_reproduces_mermin`), and
the table has no global section (`mermin_no_global_section`; S. Abramsky and A. Brandenburger,
"The sheaf-theoretic structure of non-locality and contextuality", New J. Phys. 13 (2011)
113036; N. D. Mermin, "Simple unified form for the major no-hidden-variables theorems", Phys. Rev.
Lett. 65 (1990) 3373).

* `contextVector_orthogonal`, `contextVector_ne_zero`: each of Mermin's contexts is an orthogonal
  family of eight lines of `ℂ⁸`, the product eigenvectors of the parties' `X` and `Y`.
* `bornMeasure_ghzState`: the run semantics' readout of an outcome is the Born measure of the GHZ
  state `(|000⟩ + |111⟩)/√2` on that outcome's line.
* `mermin_quantum_not_classical`: the Born measure of the GHZ state is a measure on the subspace
  lattice that reads out Mermin's table on every context, while no global section reproduces the
  table: the readout lives at the quantum vertex and not at the classical one.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude.QuantumVertex

open Mettapedia.GSLT.Amplitude
open Mettapedia.ProbabilityTheory.Hypercube.SubspaceLogic
open Mettapedia.ProbabilityTheory.Hypercube.OrthomodularVertex (MO2)
open Mettapedia.ProbabilityTheory.QuantumProbability.BornRule
open Module (finrank)
open scoped InnerProductSpace Matrix

/-! ## A graded program's two-basis measurement -/

/-- The rotation with cosine `3/5` is unitary. -/
theorem rotation_mem_unitaryGroup : rotation ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  mem_unitaryGroup_of_isometry equal_support_orthogonal.2

/-- The stage-one gadget's transfer matrix, on the qubit's basis `false ↦ 0`, `true ↦ 1`. -/
noncomputable def gadgetTransfer : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => DualRail.firstLayer (decide (i = 1)) (decide (j = 1))

/-- **The gadget's transfer matrix is the rotation.** -/
theorem gadget_transfer_eq_rotation : gadgetTransfer = rotation := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gadgetTransfer, DualRail.firstLayer_apply, DualRail.rotationClause,
      DualRail.intoComplex_realAmp, rotation]

/-- **A graded program's two-basis measurement realizes MO2.** The lines of the computational
basis and of its image under the stage-one gadget form an orthomodular copy of `MO2`. -/
theorem gadget_realizes_MO2 :
    IsOrthoEmbedding (lineMap ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (Matrix.toEuclideanLin gadgetTransfer (EuclideanSpace.single 0 1))
      (Matrix.toEuclideanLin gadgetTransfer (EuclideanSpace.single 1 1))) := by
  rw [gadget_transfer_eq_rotation]
  refine (unitary_isOrthoEmbedding_iff ⟨rotation, rotation_mem_unitaryGroup⟩).2 fun i j => ?_
  fin_cases i <;> fin_cases j <;> norm_num [rotation]

/-- **Negative control**: a diagonal unitary gate realizes no MO2. -/
theorem diagonal_gate_collapses (d : Fin 2 → ℂ)
    (hd : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ¬ IsOrthoEmbedding (lineMap ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single 0 1))
      (Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single 1 1))) :=
  (diagonal_collapse d hd).2

/-! ## Mermin's family at the quantum vertex -/

section Mermin

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRuns.AmplitudeRuns
open Contextuality
open Mettapedia.Algebra.RationalComplexAmplitude (intoComplex intoComplex_re intoComplex_im
  born_agrees_complex)

theorem intoComplex_unitI : intoComplex unitI = Complex.I := by
  apply Complex.ext
  · rw [intoComplex_re]
    simp [unitI]
  · rw [intoComplex_im]
    simp [unitI]

/-- A party's measurement vector for a setting and an outcome, `|0⟩ + c |1⟩`, with `c = ±1` for
`X` and `c = ±i` for `Y`: the conjugate of the run semantics' amplitude `⟨o|1⟩`. -/
noncomputable def partyVector (setting outcome : Bool) : Bool → ℂ
  | false => 1
  | true => starRingEnd ℂ (intoComplex (factor setting outcome))

theorem partyVector_true (setting outcome : Bool) :
    partyVector setting outcome true =
      if setting then (if outcome then -Complex.I else Complex.I)
      else (if outcome then -1 else 1) := by
  cases setting <;> cases outcome <;> simp [partyVector, factor, intoComplex_unitI]

/-- The measurement vector of an outcome in a context: the product of the parties' vectors. -/
noncomputable def contextVector (c : Context) (o : Outcome) :
    EuclideanSpace ℂ (Bool × Bool × Bool) :=
  WithLp.toLp 2 fun x => partyVector (settings c).1 o.1 x.1 *
    partyVector (settings c).2.1 o.2.1 x.2.1 * partyVector (settings c).2.2 o.2.2 x.2.2

/-- The GHZ state `(|000⟩ + |111⟩)/√2`. -/
noncomputable def ghzState : EuclideanSpace ℂ (Bool × Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (EuclideanSpace.single (false, false, false) 1 +
    EuclideanSpace.single (true, true, true) 1)

theorem sum_bool_triple (f g h : Bool → ℂ) :
    ∑ x : Bool × Bool × Bool, f x.1 * g x.2.1 * h x.2.2 =
      (∑ y, f y) * (∑ y, g y) * (∑ y, h y) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem partyVector_false (setting outcome : Bool) : partyVector setting outcome false = 1 := rfl

theorem norm_partyVector (setting outcome y : Bool) : ‖partyVector setting outcome y‖ = 1 := by
  cases y
  · simp [partyVector_false]
  · rw [partyVector_true]
    cases setting <;> cases outcome <;> simp

/-- The inner product of two parties' vectors for one setting. -/
noncomputable def partyInner (setting outcome outcome' : Bool) : ℂ :=
  ∑ y, partyVector setting outcome' y * starRingEnd ℂ (partyVector setting outcome y)

theorem partyInner_eq_zero {setting outcome outcome' : Bool} (h : outcome ≠ outcome') :
    partyInner setting outcome outcome' = 0 := by
  cases setting <;> cases outcome <;> cases outcome' <;>
    simp_all [partyInner, partyVector_false, partyVector_true]

theorem inner_contextVector (c : Context) (o o' : Outcome) :
    ⟪contextVector c o, contextVector c o'⟫_ℂ =
      partyInner (settings c).1 o.1 o'.1 * partyInner (settings c).2.1 o.2.1 o'.2.1 *
        partyInner (settings c).2.2 o.2.2 o'.2.2 := by
  rw [PiLp.inner_apply]
  simp only [partyInner]
  rw [← sum_bool_triple]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [contextVector, PiLp.toLp_apply, RCLike.inner_apply, map_mul]
  ring

/-- **Each context is a Boolean block**: its eight measurement vectors are pairwise
orthogonal. -/
theorem contextVector_orthogonal (c : Context) {o o' : Outcome} (h : o ≠ o') :
    ⟪contextVector c o, contextVector c o'⟫_ℂ = 0 := by
  rw [inner_contextVector]
  rcases o with ⟨o₁, o₂, o₃⟩
  rcases o' with ⟨o₁', o₂', o₃'⟩
  by_cases h₁ : o₁ = o₁'
  · by_cases h₂ : o₂ = o₂'
    · have h₃ : o₃ ≠ o₃' := fun h₃ => h (by rw [h₁, h₂, h₃])
      simp [partyInner_eq_zero h₃]
    · simp [partyInner_eq_zero h₂]
  · simp [partyInner_eq_zero h₁]

theorem norm_sq_contextVector (c : Context) (o : Outcome) : ‖contextVector c o‖ ^ 2 = 8 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [contextVector, PiLp.toLp_apply, norm_mul, norm_partyVector, mul_one, one_pow]
  simp

theorem contextVector_ne_zero (c : Context) (o : Outcome) : contextVector c o ≠ 0 := by
  intro h
  have := norm_sq_contextVector c o
  rw [h, norm_zero] at this
  norm_num at this

theorem norm_ghzState : ‖ghzState‖ = 1 := by
  have h : ‖ghzState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [ghzState, Fintype.sum_prod_type]
    norm_num
  have := norm_nonneg ghzState
  nlinarith [sq_nonneg (‖ghzState‖ - 1)]

theorem inner_contextVector_ghzState (c : Context) (o : Outcome) :
    ⟪contextVector c o, ghzState⟫_ℂ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * intoComplex (1 + secondHistory c o) := by
  simp [ghzState, contextVector, inner_smul_right, inner_add_right,
    EuclideanSpace.inner_single_right, partyVector, secondHistory, map_mul, map_add]
  ring

/-- **The run semantics' GHZ readout is the Born measure of the GHZ state**: the coherent weight
of the two histories of an outcome, normalized by the context's total, is the squared length of
the projection of the GHZ state onto the outcome's measurement line. -/
theorem bornMeasure_ghzState (c : Context) (o : Outcome) :
    bornMeasure ℂ ghzState (ℂ ∙ contextVector c o) = (ghzWeight c o : ℝ) / 16 := by
  rw [bornMeasure, norm_sq_starProjection_span, inner_contextVector_ghzState,
    norm_sq_contextVector, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm,
    ← born_agrees_complex, ghzWeight_two_paths]
  ring

/-- **Mermin's family lives at the quantum vertex and not at the classical one.** The Born
measure of the GHZ state is a measure on the subspace lattice of `ℂ⁸`; on each of Mermin's four
contexts, a family of eight pairwise orthogonal lines, it reads out Mermin's table; and Mermin's
table has no global section, so no classical-grade model reproduces it. -/
theorem mermin_quantum_not_classical :
    IsSubspaceMeasure (bornMeasure ℂ ghzState) ∧
      (∀ c o, contextVector c o ≠ 0) ∧
      (∀ c o o', o ≠ o' → ⟪contextVector c o, contextVector c o'⟫_ℂ = 0) ∧
      (∀ c o, bornMeasure ℂ ghzState (ℂ ∙ contextVector c o) = (mermin c o : ℝ)) ∧
      ¬ GlobalSection merminRestrict mermin := by
  refine ⟨bornMeasure_isSubspaceMeasure norm_ghzState, contextVector_ne_zero,
    fun c _ _ h => contextVector_orthogonal c h, fun c o => ?_, mermin_no_global_section⟩
  rw [bornMeasure_ghzState, ← ghz_reproduces_mermin c o, ghz_total]
  push_cast
  ring

end Mermin

end Mettapedia.GSLT.Amplitude.QuantumVertex

end
