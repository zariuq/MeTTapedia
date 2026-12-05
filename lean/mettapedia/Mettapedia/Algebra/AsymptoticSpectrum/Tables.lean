module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

/-!
# Tables over parties and local restriction

A **table** over a finite set of parties `J` weighs every joint value of the parties, party `j` holding a value in
`V j`. With nonnegative weights a table is an unnormalized joint distribution, with Boolean weights a relation, over a
field a tensor. Three operations combine tables:

* **restriction** (`restrict`): each party applies a local map to its own value, seeing nothing of the others;
* **tensor product** (`tensor`): independent composition, each party holding a pair;
* **direct sum** (`directSum`): tagged alternatives, all parties holding a value from the same summand.

A **shared label** (`sharedLabel`) is the table in which the parties of a set `S` hold one common value out of `q`.

Up to mutual restriction, tables form a commutative semiring under direct sum and tensor product. Its spectral
points, the valuations that local maps cannot increase, are in `Mettapedia.Algebra.AsymptoticSpectrum.Spectrum`.

References: Strassen, *Relative bilinear complexity and matrix multiplication* (1987) and *The asymptotic spectrum
of tensors* (1988); Wigderson and Zuiddam, *Asymptotic spectra: theory, applications and extensions* (2023).
-/

@[expose] public section

namespace Mettapedia.Algebra.AsymptoticSpectrum

open Finset

/-- A table over the parties `J`: party `j` holds a value in `V j`, and the table weighs each joint value. -/
abbrev Table (R : Type*) {J : Type*} (V : J → Type*) : Type _ := ((j : J) → V j) → R

section Operations

variable {R : Type*} [CommSemiring R] {J : Type*} [Fintype J] [DecidableEq J]

/-- Local maps applied to a table, one map per party: `(restrict M T) w = Σ_v (Π_j M j (w j) (v j)) · T v`. -/
def restrict {V W : J → Type*} [∀ j, Fintype (V j)] (M : ∀ j, W j → V j → R) (T : Table R V) : Table R W :=
  fun w => ∑ v : (j : J) → V j, (∏ j, M j (w j) (v j)) * T v

/-- `T` is a restriction of `T'`: local maps take `T'` to `T`. -/
def Restricts {V W : J → Type*} [∀ j, Fintype (V j)] (T : Table R W) (T' : Table R V) : Prop :=
  ∃ M : ∀ j, W j → V j → R, T = restrict M T'

/-- The tensor product: each party holds a pair of values, one for each table. -/
def tensor {V V' : J → Type*} (T : Table R V) (T' : Table R V') : Table R (fun j => V j × V' j) :=
  fun v => T (fun j => (v j).1) * T' (fun j => (v j).2)

/-- The direct sum: the parties all hold values of the first summand, or all of the second. -/
def directSum {V V' : J → Type*} (T : Table R V) (T' : Table R V') : Table R (fun j => V j ⊕ V' j) :=
  fun v => by
    classical
    exact if h : ∀ j, (v j).isLeft then T fun j => (v j).getLeft (h j)
      else if h' : ∀ j, (v j).isRight then T' fun j => (v j).getRight (h' j) else 0

/-- The unit table: every party holds the one value of `Unit`. -/
def unitTable : Table R (fun _ : J => Unit) := fun _ => 1

/-- The label of `q` values shared by the parties of `S`: they hold one common value, every other party holds `0`. -/
def sharedLabel (S : Finset J) (q : ℕ) [NeZero q] : Table R (fun _ : J => Fin q) :=
  fun v => if (∀ i ∈ S, ∀ j ∈ S, v i = v j) ∧ ∀ j, j ∉ S → v j = 0 then 1 else 0

omit [DecidableEq J] in
/-- A direct sum at a joint value from its first summand is the first table. -/
theorem directSum_inl {V V' : J → Type*} (T : Table R V) (T' : Table R V') (a : (j : J) → V j) :
    directSum T T' (fun j => Sum.inl (a j)) = T a := by
  simp [directSum]

omit [DecidableEq J] in
/-- A direct sum at a joint value from its second summand is the second table, when there is a party. -/
theorem directSum_inr [Nonempty J] {V V' : J → Type*} (T : Table R V) (T' : Table R V') (b : (j : J) → V' j) :
    directSum T T' (fun j => Sum.inr (b j)) = T' b := by
  simp [directSum]

omit [DecidableEq J] in
/-- A direct sum vanishes at a joint value that mixes its summands. -/
theorem directSum_mixed {V V' : J → Type*} (T : Table R V) (T' : Table R V') (v : (j : J) → V j ⊕ V' j)
    {i k : J} (hi : (v i).isLeft) (hk : (v k).isRight) : directSum T T' v = 0 := by
  have h₁ : ¬ ∀ j, (v j).isLeft := fun h => by
    have := h k; rw [Sum.isLeft_iff] at this; rw [Sum.isRight_iff] at hk
    obtain ⟨a, ha⟩ := this; obtain ⟨b, hb⟩ := hk; rw [ha] at hb; cases hb
  have h₂ : ¬ ∀ j, (v j).isRight := fun h => by
    have := h i; rw [Sum.isRight_iff] at this; rw [Sum.isLeft_iff] at hi
    obtain ⟨a, ha⟩ := this; obtain ⟨b, hb⟩ := hi; rw [ha] at hb; cases hb
  simp [directSum, h₁, h₂]

end Operations

end Mettapedia.Algebra.AsymptoticSpectrum
