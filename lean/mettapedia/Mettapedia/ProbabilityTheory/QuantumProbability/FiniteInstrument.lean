module

public import Mettapedia.ProbabilityTheory.Hypercube.FiniteQuantum
public import Mathlib.Analysis.Matrix.PosDef

/-! # Finite quantum instruments and first recorded detection

A visible outcome groups Kraus indices of an existing channel. Its
unnormalized operation sums the corresponding contributions. The trace
is the outcome probability; division by that probability is performed
only on the positive-probability branches. This is the finite
operator-sum instrument of Preskill, *Measurement and Evolution*, §3.2.4.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.ProbabilityTheory.QuantumProbability

open Matrix Finset Mettapedia.InformationTheory
open scoped BigOperators Matrix ComplexOrder
variable {n m : Nat} {J O : Type*} [Fintype J]

/-- A finite Kraus channel equipped with the part of its outcome recorded
by the apparatus. Several operators can contribute to a single outcome. -/
structure FiniteInstrument (n m : Nat) (J O : Type*) [Fintype J] where
  channel : KrausChannel n m J
  visible : J → O

namespace FiniteInstrument
variable [Fintype O] [DecidableEq O]

noncomputable def operation (I : FiniteInstrument n m J O) (o : O) (ρ : DensityMatrix n) :=
  ∑ j ∈ Finset.univ.filter (fun j => I.visible j = o), I.channel.operator j * ρ.ρ * (I.channel.operator j)ᴴ

omit [Fintype O] in
theorem operation_positive (I : FiniteInstrument n m J O) (o : O) (ρ : DensityMatrix n) :
    (I.operation o ρ).PosSemidef := Matrix.posSemidef_sum _ fun j _ =>
  ρ.posSemidef.mul_mul_conjTranspose_same (I.channel.operator j)

/-- Discarding the visible record recovers the original channel. -/
theorem forget (I : FiniteInstrument n m J O) (ρ : DensityMatrix n) :
    ∑ o, I.operation o ρ = (I.channel.act ρ).ρ :=
  Finset.sum_fiberwise Finset.univ I.visible _

noncomputable def mass (I : FiniteInstrument n m J O) (ρ : DensityMatrix n) (o : O) : ℝ :=
  (I.operation o ρ).trace.re

omit [Fintype O] in
theorem mass_nonneg (I : FiniteInstrument n m J O) (ρ : DensityMatrix n) (o : O) : 0 ≤ I.mass ρ o :=
  (Complex.nonneg_iff.mp (I.operation_positive o ρ).trace_nonneg).1

theorem total_mass (I : FiniteInstrument n m J O) (ρ : DensityMatrix n) : ∑ o, I.mass ρ o = 1 := by
  change (∑ o, (I.operation o ρ).trace.re) = _
  rw [← Complex.re_sum, ← Matrix.trace_sum, I.forget, (I.channel.act ρ).trace_one]
  rfl

noncomputable def outcomes (I : FiniteInstrument n m J O) (ρ : DensityMatrix n) : Prob O :=
  ⟨I.mass ρ, I.mass_nonneg ρ, I.total_mass ρ⟩

noncomputable def posterior (I : FiniteInstrument n m J O) (ρ : DensityMatrix n) (o : O)
    (positive : 0 < I.mass ρ o) : DensityMatrix m :=
  DensityMatrix.ofPosSemidef ((I.mass ρ o)⁻¹ • I.operation o ρ)
    ((I.operation_positive o ρ).smul (inv_nonneg.mpr positive.le)) (by
      have im := (Complex.nonneg_iff.mp (I.operation_positive o ρ).trace_nonneg).2.symm
      rw [Matrix.trace_smul, Complex.real_smul]
      apply Complex.ext
      · change _ = 1
        rw [Complex.mul_re]; simpa [mass] using inv_mul_cancel₀ positive.ne'
      · simp [Complex.mul_im,im])

omit [Fintype O] in
theorem posterior_scaled (I : FiniteInstrument n m J O) (ρ : DensityMatrix n) (o : O)
    (positive : 0 < I.mass ρ o) : I.mass ρ o • (I.posterior ρ o positive).ρ = I.operation o ρ := by
  change I.mass ρ o • ((I.mass ρ o)⁻¹ • I.operation o ρ) = _
  rw [smul_smul,mul_inv_cancel₀ positive.ne',one_smul]

omit [Fintype O] in
theorem impossible_operation (I : FiniteInstrument n m J O) (ρ : DensityMatrix n) (o : O) (h : I.mass ρ o = 0) :
    I.operation o ρ = 0 := by
  apply (I.operation_positive o ρ).trace_eq_zero_iff.mp
  apply Complex.ext h
  exact ((Complex.nonneg_iff.mp (I.operation_positive o ρ).trace_nonneg).2).symm

/-- Normalized conditional states, weighted only on their supports,
reconstruct the channel's output density. -/
theorem ensemble (I : FiniteInstrument n m J O) (ρ : DensityMatrix n) :
    (∑ o, if pos : 0 < I.mass ρ o then I.mass ρ o • (I.posterior ρ o pos).ρ else 0) =
      (I.channel.act ρ).ρ := by
  rw [← I.forget]
  apply Finset.sum_congr rfl
  intro o _
  by_cases pos : 0 < I.mass ρ o
  · rw [dite_eq_left pos,I.posterior_scaled]
  · rw [dite_eq_right pos,I.impossible_operation ρ o (le_antisymm (le_of_not_gt pos) (I.mass_nonneg ρ o))]

/-- Integrate a continuation without constructing a conditional state
for an impossible outcome. The fallback has zero probability there. -/
noncomputable def sample {Y : Type*} [Fintype Y] (I : FiniteInstrument n m J O) (ρ : DensityMatrix n)
    (fallback : Prob Y) (k : O → DensityMatrix m → Prob Y) : Prob Y := by
  classical
  exact Prob.bind (I.outcomes ρ) fun o =>
    if pos : 0 < I.mass ρ o then k o (I.posterior ρ o pos) else fallback

theorem sample_eq_bind {Y : Type*} [Fintype Y] (I : FiniteInstrument n m J O) (ρ : DensityMatrix n)
    (fallback : Prob Y) (k : O → DensityMatrix m → Prob Y) (g : O → Prob Y)
    (same : ∀ o (pos : 0 < I.mass ρ o), k o (I.posterior ρ o pos) = g o) :
    I.sample ρ fallback k = Prob.bind (I.outcomes ρ) g := by
  classical
  apply Subtype.ext
  funext y
  simp only [sample,Prob.bind_apply]
  apply Finset.sum_congr rfl
  intro o _
  by_cases pos : 0 < I.mass ρ o
  · rw [dite_eq_left pos,same o pos]
  · have zero : (I.outcomes ρ).1 o = 0 := le_antisymm (le_of_not_gt pos) (I.mass_nonneg ρ o)
    rw [zero,zero_mul,zero_mul]

/-- A later linear probability observation agrees with forgetting the
first record and applying that observation to the averaged density. -/
theorem sample_linear {Y : Type*} [Fintype Y] (I : FiniteInstrument n m J O) (ρ : DensityMatrix n)
    (fallback : Prob Y) (observe : DensityMatrix m → Prob Y) (y : Y)
    (f : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] ℝ) (read : ∀ σ, (observe σ).1 y = f σ.ρ) :
    (I.sample ρ fallback (fun _ σ => observe σ)).1 y = (observe (I.channel.act ρ)).1 y := by
  classical
  rw [read,← I.ensemble ρ,map_sum]
  simp only [sample,Prob.bind_apply]
  apply Finset.sum_congr rfl
  intro o _
  by_cases pos : 0 < I.mass ρ o
  · simp only [dite_eq_left pos,read,map_smul,smul_eq_mul]
    rfl
  · have zero : (I.outcomes ρ).1 o = 0 := le_antisymm (le_of_not_gt pos) (I.mass_nonneg ρ o)
    simp [dite_eq_right pos,zero]

/-- Relabel a recorded outcome after the instrument has acted. -/
def relabel {Z : Type*} (I : FiniteInstrument n m J O) (view : O → Z) : FiniteInstrument n m J Z :=
  ⟨I.channel,view ∘ I.visible⟩

omit [Fintype O] in
private theorem mass_push (I : FiniteInstrument n m J O) (ρ : DensityMatrix n) :
    I.mass ρ = FiniteRV.pushforward (fun j => (I.channel.operator j * ρ.ρ * (I.channel.operator j)ᴴ).trace.re) I.visible := by
  funext o
  simp [mass,operation,FiniteRV.pushforward,Matrix.trace_sum,Complex.re_sum]

theorem relabel_outcomes {Z : Type*} [Fintype Z] [DecidableEq Z] (I : FiniteInstrument n m J O)
    (view : O → Z) (ρ : DensityMatrix n) : (I.relabel view).outcomes ρ = Prob.coarsen (I.outcomes ρ) view := by
  apply Subtype.ext
  funext z
  change (I.relabel view).mass ρ z = FiniteRV.pushforward (I.mass ρ) view z
  rw [mass_push,mass_push,FiniteRV.pushforward_pushforward]
  rfl

/-- The two Lüders operations for any orthogonal projection. -/
noncomputable def binary (P : Matrix (Fin n) (Fin n) ℂ) (self : P.IsHermitian) (idem : P * P = P) :
    FiniteInstrument n n Bool Bool where
  channel := { operator := fun hit => if hit then P else 1 - P
               complete := by
                 simp only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,Matrix.conjTranspose_sub,
                   Matrix.conjTranspose_one,self.eq,one_sub_mul,mul_sub,mul_one,idem]
                 abel }
  visible := id

private theorem identity_operation {J : Type*} [Fintype J] [DecidableEq J] (K : KrausChannel n m J)
    (j : J) (ρ : DensityMatrix n) :
    (FiniteInstrument.mk K id).operation j ρ = K.operator j * ρ.ρ * (K.operator j)ᴴ := by
  simp [operation,Finset.sum_filter]

theorem binary_yes (P : Matrix (Fin n) (Fin n) ℂ) (self : P.IsHermitian) (idem : P * P = P) (ρ : DensityMatrix n) :
    (binary P self idem).operation true ρ = projectedState ρ P := identity_operation _ _ _

theorem binary_no (P : Matrix (Fin n) (Fin n) ℂ) (self : P.IsHermitian) (idem : P * P = P) (ρ : DensityMatrix n) :
    (binary P self idem).operation false ρ = projectedState ρ (1-P) := identity_operation _ _ _

noncomputable def basis (n : Nat) : FiniteInstrument n n (Fin n) (Fin n) where
  channel := { operator := basisProjector
               complete := by
                 have sq (j : Fin n) : (basisProjector j)ᴴ * basisProjector j = basisProjector j := by
                   rw [(basisProjector_hermitian j).eq]
                   simp [basisProjector]
                 simp_rw [sq]
                 ext a b
                 by_cases h : a = b
                 · subst b; simp [basisProjector,Matrix.sum_apply,Matrix.single]
                 · simp [basisProjector,Matrix.sum_apply,Matrix.single,h] }
  visible := id

theorem basis_operation (ρ : DensityMatrix n) (i : Fin n) :
    (basis n).operation i ρ = projectedState ρ (basisProjector i) := identity_operation _ _ _

end FiniteInstrument

/-- A finite experiment may interleave measured and unmeasured operations.
A mark stores the identity of a requested observation, for example its tick. -/
inductive DetectionPlan (n : Nat) (Mark : Type*) where
  | done
  | evolve {J : Type} [Fintype J] (channel : KrausChannel n n J) (rest : DetectionPlan n Mark)
  | measure {J O : Type} [Fintype J] [Fintype O] [DecidableEq O] (instrument : FiniteInstrument n n J O)
      (mark : O → Option Mark) (rest : DetectionPlan n Mark)

namespace DetectionPlan
variable {Mark Y : Type*} [Fintype Y]

/-- A binary readout of a marked trajectory. The mark itself can carry
an arbitrary measurement outcome. -/
noncomputable def hitReport (seen : Option Mark) : Prob Bool := Prob.dirac seen.isSome

/-- Continue through the complete schedule, retaining the first mark. -/
noncomputable def record (report : Option Mark → Prob Y) : DetectionPlan n Mark → Option Mark → DensityMatrix n → Prob Y
  | .done, seen, _ => report seen
  | @DetectionPlan.evolve _ _ _ _ channel rest, seen, ρ => record report rest seen (channel.act ρ)
  | @DetectionPlan.measure _ _ _ _ _ _ _ instrument mark rest, seen, ρ =>
    instrument.sample ρ (report seen) fun o σ => record report rest (seen.orElse fun _ => mark o) σ

/-- Return immediately on the first recorded mark. -/
noncomputable def seek (report : Option Mark → Prob Y) : DetectionPlan n Mark → DensityMatrix n → Prob Y
  | .done, _ => report none
  | @DetectionPlan.evolve _ _ _ _ channel rest, ρ => seek report rest (channel.act ρ)
  | @DetectionPlan.measure _ _ _ _ _ _ _ instrument mark rest, ρ =>
    instrument.sample ρ (report none) fun o σ => match mark o with
      | some v => report (some v)
      | none => seek report rest σ

theorem recorded (report : Option Mark → Prob Y) (plan : DetectionPlan n Mark) (v : Mark) (ρ : DensityMatrix n) :
    record report plan (some v) ρ = report (some v) := by
  induction plan generalizing ρ with
  | done => rfl
  | evolve ch rest ih => exact ih (ch.act ρ)
  | measure measure mark rest ih =>
    refine (measure.sample_eq_bind ρ _ _ (fun _ => report (some v)) ?_).trans (Prob.bind_const _ _)
    intro o pos
    exact ih _

/-- The two protocols have the same distribution for every finite readout
of the first marked outcome, including its complete finite time stamp. -/
theorem first_detection (report : Option Mark → Prob Y) (plan : DetectionPlan n Mark) (ρ : DensityMatrix n) :
    seek report plan ρ = record report plan none ρ := by
  induction plan generalizing ρ with
  | done => rfl
  | evolve ch rest ih => exact ih (ch.act ρ)
  | measure measure mark rest ih =>
    apply congrArg (measure.sample ρ (report none))
    funext o σ
    cases h : mark o with
    | none => simpa [h] using ih σ
    | some v => simpa [h] using (recorded report rest v σ).symm

/-- Timestamp the supplied measurements in their order, beginning with
the first measurement at index zero. -/
def stamp {J O : Type} [Fintype J] [Fintype O] [DecidableEq O] :
    (xs : List (FiniteInstrument n n J O × (O → Bool))) → (Fin xs.length → Mark) → DetectionPlan n Mark
  | [],_ => .done
  | (I,hit)::rest,labels =>
    .measure I (fun o => if hit o then some (labels 0) else none) (stamp rest (fun i => labels i.succ))

theorem first_time_law {J O : Type} [Fintype J] [Fintype O] [DecidableEq O]
    (xs : List (FiniteInstrument n n J O × (O → Bool))) (ρ : DensityMatrix n) :
    seek Prob.dirac (stamp xs id) ρ = record Prob.dirac (stamp xs id) none ρ :=
  first_detection _ _ _

end DetectionPlan

end Mettapedia.ProbabilityTheory.QuantumProbability
