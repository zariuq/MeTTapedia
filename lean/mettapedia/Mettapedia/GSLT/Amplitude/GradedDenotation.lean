module

public import Mettapedia.Languages.MeTTa.GradedWhere
public import Mettapedia.Algebra.RationalComplexAmplitude

/-!
# The graded denotation: transfer operator, budget and support

Meredith, *Finding Mind*, Sections 14.7.5 and 14.7.6. Fix a resolution algebra `K` (a
commutative semiring). A one-step relation graded by `K` sends each configuration to a finite
superposition of its successors, `step : X → Ans K X`, an element of the free `K`-semimodule
`Ans K X` on configurations.

## The graded modality is the transfer operator

* `advance step` extends a step linearly to superpositions: Equation (14.2), the transfer
  operator `T`.
* `modality step v` is the graded modality `⟨K⟩` applied to a vector of values `v`: at `P`, the
  values of its successors weighted by their amplitudes.
* **They are one object seen twice** (`pairing_advance`): pairing `T ψ` with `v` is pairing `ψ`
  with `⟨K⟩ v`; the modality is the transpose of the transfer operator.

## The budgeted denotation

* `denote step β P = T^β |P⟩` (Definition 14.14). Normal forms with `step P = |P⟩` are absorbing
  (`denote_of_absorbing`).
* **The meaning of a term is the sum of its futures** (`pairing_denote_succ`): the values read at
  budget `β + 1` are the graded modality of the values read at budget `β`.

## Support

* `Reaches step β P R`: `R` is reached from `P` in `β` steps through transitions of non-zero
  value (the Boolean image of the clauses, Remark 14.8).
* **Support adequacy** (Corollary 14.1, `support_denote_subset`): every configuration in the
  support of the denotation is reachable, over every resolution algebra. Grading cannot make a
  program do what it could not do.
* **Conservativity** (Theorem 14.3, `mem_support_denote_iff`): over a resolution algebra in which
  a sum of non-zero values is non-zero and a product of non-zero values is non-zero, the support
  is exactly the reachable configurations. The Boolean algebra `Presence` is one
  (`mem_support_denote_iff_presence`).
* **Negation is the casualty** (`no_deMorgan_negation`): over a ring, a map turning products into
  sums is zero, so no involution is a De Morgan negation for `⊗` and `⊕`; on the unit interval
  with `max` and `min` the complement `v ↦ 1 - v` is one (`unitInterval_deMorgan`).
* **The interference deficit** (`interference_deficit`): over exact complex amplitudes, a
  configuration reached along two paths of opposite amplitude is reachable and carries
  amplitude zero; the converse of support adequacy fails, and the failure is the interference.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Ans Presence)

variable {K : Type*} [CommSemiring K] {X : Type*}

/-! ## The transfer operator and the graded modality -/

/-- **The one-step operator on superpositions**: each configuration contributes its successors,
scaled by its coefficient. -/
noncomputable def advance (step : X → Ans K X) (ψ : Ans K X) : Ans K X := Ans.bind ψ step

/-- The pairing of a superposition with a vector of values. -/
noncomputable def pairing (ψ : Ans K X) (v : X → K) : K := ψ.sum fun x a => a * v x

/-- **The graded modality** `⟨K⟩`: at `P`, the values of its successors weighted by their
amplitudes. -/
noncomputable def modality (step : X → Ans K X) (v : X → K) (P : X) : K := pairing (step P) v

theorem pairing_add (ψ φ : Ans K X) (v : X → K) :
    pairing (ψ + φ) v = pairing ψ v + pairing φ v :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem pairing_smul (c : K) (ψ : Ans K X) (v : X → K) : pairing (c • ψ) v = c * pairing ψ v := by
  unfold pairing
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => mul_assoc _ _ _

theorem pairing_single (x : X) (a : K) (v : X → K) : pairing (Finsupp.single x a) v = a * v x :=
  Finsupp.sum_single_index (zero_mul _)

/-- **The graded modality is the transfer operator acting on values.** -/
theorem pairing_advance (step : X → Ans K X) (ψ : Ans K X) (v : X → K) :
    pairing (advance step ψ) v = pairing ψ (modality step v) := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp [advance, pairing]
  | add ψ φ hψ hφ => rw [advance, Ans.add_bind, pairing_add, ← advance, ← advance, hψ, hφ,
      pairing_add]
  | single x a => rw [advance, Ans.single_bind, pairing_smul, pairing_single, modality]

theorem advance_bind (step : X → Ans K X) (A : Ans K X) (f : X → Ans K X) :
    advance step (Ans.bind A f) = Ans.bind A fun x => advance step (f x) :=
  Ans.bind_assoc A f step

theorem iterate_advance_bind (step : X → Ans K X) (n : ℕ) (A : Ans K X) (f : X → Ans K X) :
    (advance step)^[n] (Ans.bind A f) = Ans.bind A fun x => (advance step)^[n] (f x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, advance_bind, ih]
      rfl

/-! ## The budgeted denotation -/

/-- **The `β`-budgeted denotation** `T^β |P⟩`. -/
noncomputable def denote (step : X → Ans K X) (β : ℕ) (P : X) : Ans K X :=
  (advance step)^[β] (Ans.pure P)

/-- The first step, then the rest of the budget. -/
theorem denote_succ (step : X → Ans K X) (β : ℕ) (P : X) :
    denote step (β + 1) P = Ans.bind (step P) (denote step β) := by
  unfold denote
  rw [Function.iterate_succ_apply, advance, Ans.pure_bind, ← Ans.bind_pure (step P),
    iterate_advance_bind, Ans.bind_pure]

/-- **The meaning of a term is the sum of its futures.** The values read at budget `β + 1` are
the graded modality of the values read at budget `β`. -/
theorem pairing_denote_succ (step : X → Ans K X) (β : ℕ) (P : X) (v : X → K) :
    pairing (denote step (β + 1) P) v = modality step (fun Q => pairing (denote step β Q) v) P := by
  rw [denote_succ, modality]
  induction step P using Finsupp.induction_linear with
  | zero => simp [pairing]
  | add ψ φ hψ hφ => rw [Ans.add_bind, pairing_add, pairing_add, hψ, hφ]
  | single x a => rw [Ans.single_bind, pairing_smul, pairing_single]

/-- **Normal forms are absorbing**: a configuration that steps to itself is its own
denotation at every budget. -/
theorem denote_of_absorbing (step : X → Ans K X) {P : X} (h : step P = Ans.pure P) (β : ℕ) :
    denote step β P = Ans.pure P := by
  induction β with
  | zero => rfl
  | succ β ih => rw [denote_succ, h, Ans.pure_bind, ih]

/-! ## Support -/

/-- **`R` is reached from `P` in `β` steps** through transitions of non-zero value. -/
inductive Reaches (step : X → Ans K X) : ℕ → X → X → Prop
  | refl (P : X) : Reaches step 0 P P
  | tail {β : ℕ} {P Q R : X} : Q ∈ (step P).support → Reaches step β Q R →
      Reaches step (β + 1) P R

theorem mem_support_bind {A : Ans K X} {f : X → Ans K X} {y : X}
    (h : y ∈ (Ans.bind A f).support) : ∃ x ∈ A.support, y ∈ (f x).support := by
  rw [Finsupp.mem_support_iff, Ans.bind_apply, Finsupp.sum] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨x, hx, Finsupp.mem_support_iff.mpr fun h0 => hne ?_⟩
  rw [h0, mul_zero]

/-- **Support adequacy** (Corollary 14.1). Every configuration in the support of the budgeted
denotation is reachable through transitions of non-zero value. -/
theorem support_denote_subset (step : X → Ans K X) (β : ℕ) (P R : X)
    (h : R ∈ (denote step β P).support) : Reaches step β P R := by
  induction β generalizing P with
  | zero =>
      have : R = P := by
        by_contra hne
        simp [denote, Ans.pure, Ne.symm hne] at h
      exact this ▸ Reaches.refl R
  | succ β ih =>
      rw [denote_succ] at h
      obtain ⟨Q, hQ, hR⟩ := mem_support_bind h
      exact Reaches.tail hQ (ih Q hR)

/-- **Conservativity** (Theorem 14.3). Over a non-trivial resolution algebra in which non-zero
values never sum to zero and never multiply to zero, the support of the budgeted denotation is
exactly the reachable configurations. -/
theorem mem_support_denote_iff [Nontrivial K]
    (zeroSumFree : ∀ a b : K, a + b = 0 → a = 0)
    (noZeroDivisors : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0)
    (step : X → Ans K X) (β : ℕ) (P R : X) :
    R ∈ (denote step β P).support ↔ Reaches step β P R := by
  classical
  refine ⟨support_denote_subset step β P R, fun h => ?_⟩
  induction h with
  | refl P => simp [denote, Ans.pure]
  | @tail β P Q R hQ _ ih =>
      rw [denote_succ, Finsupp.mem_support_iff, Ans.bind_apply, Finsupp.sum]
      intro zero
      have each : ∀ x ∈ (step P).support, step P x * denote step β x R = 0 := by
        intro x hx
        have split := Finset.add_sum_erase _ (fun x => step P x * denote step β x R) hx
        rw [zero] at split
        exact zeroSumFree _ _ split
      rcases noZeroDivisors _ _ (each Q hQ) with h0 | h0
      · exact (Finsupp.mem_support_iff.mp hQ) h0
      · exact (Finsupp.mem_support_iff.mp ih) h0

/-- **Conservativity for the Boolean resolution algebra.** -/
theorem mem_support_denote_iff_presence (step : X → Ans Presence X) (β : ℕ) (P R : X) :
    R ∈ (denote step β P).support ↔ Reaches step β P R := by
  have : Nontrivial Presence := ⟨⟨0, 1, by
    intro h
    have := congrArg Presence.present h
    simp at this⟩⟩
  refine mem_support_denote_iff ?_ ?_ step β P R
  · intro a b h
    ext
    have := congrArg Presence.present h
    simp only [Presence.add_present, Presence.zero_present, Bool.or_eq_false_iff] at this
    simp [this.1]
  · intro a b h
    have := congrArg Presence.present h
    simp only [Presence.mul_present, Presence.zero_present, Bool.and_eq_false_iff] at this
    rcases this with h | h
    · exact Or.inl (Presence.ext' (by simpa using h))
    · exact Or.inr (Presence.ext' (by simpa using h))

/-! ## Negation is the casualty -/

/-- **No De Morgan negation over a ring** (Section 14.7.1): a map that turns products into sums,
`n (a * b) = n a + n b`, is identically zero on a ring, so no involution of a non-trivial ring
is a De Morgan negation for its `⊗` and `⊕`. This is why the graded sort has no negation. -/
theorem no_deMorgan_negation {R : Type*} [Ring R] [Nontrivial R] (n : R → R)
    (product_to_sum : ∀ a b, n (a * b) = n a + n b) : ¬ ∀ a, n (n a) = a := by
  have zero : ∀ a, n a = 0 := fun a => by
    have := product_to_sum 0 a
    rw [zero_mul] at this
    exact (add_eq_left.mp this.symm)
  intro involutive
  have := involutive 1
  rw [zero 1, zero 0] at this
  exact zero_ne_one this

/-- **Positive control**: on the unit interval with `max` and `min`, `v ↦ 1 - v` is an
involutive De Morgan negation. -/
theorem unitInterval_deMorgan (a b : ℝ) :
    1 - max a b = min (1 - a) (1 - b) ∧ 1 - min a b = max (1 - a) (1 - b) ∧ 1 - (1 - a) = a := by
  refine ⟨?_, ?_, by ring⟩
  · rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith)]
  · rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]

/-! ## The interference deficit -/

section Deficit

open Mettapedia.Algebra.RationalComplexAmplitude (Amplitude)

/-- Two paths of opposite amplitude: `0` steps to `1` and to `2`; `1` steps to `3` with
amplitude `1`, `2` with amplitude `-1`; `3` is a normal form. -/
noncomputable def twoOppositePaths : Fin 4 → Ans Amplitude (Fin 4)
  | 0 => Finsupp.single 1 1 + Finsupp.single 2 1
  | 1 => Finsupp.single 3 1
  | 2 => Finsupp.single 3 (-1)
  | 3 => Ans.pure 3

/-- **The interference deficit.** The normal form `3` is reachable in two steps and carries
amplitude zero. -/
theorem interference_deficit :
    Reaches twoOppositePaths 2 0 3 ∧ denote twoOppositePaths 2 0 3 = 0 := by
  refine ⟨Reaches.tail (Q := 1) (by simp [twoOppositePaths])
    (Reaches.tail (Q := 3) (by simp [twoOppositePaths]) (Reaches.refl 3)), ?_⟩
  rw [denote_succ]
  simp only [twoOppositePaths, Ans.add_bind, Ans.single_bind, one_smul]
  rw [denote_succ, denote_succ]
  simp only [twoOppositePaths, Ans.single_bind]
  simp [denote, Ans.pure]

end Deficit

end Mettapedia.GSLT.Amplitude
