module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Weighted counting at an equality pattern

Blocks are the equivalence classes of equal positions, not provider names.
Count injections assigning distinct names to blocks. Adding one block
has one collision correction for each old block, even if several old
blocks have the same size.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.DistinctDraws
open Classical Function

variable {B I R : Type} [Fintype B] [Fintype I] [CommSemiring R] (w : I → R)

def weight (m : B → ℕ) (f : B ↪ I) := ∏ b, w (f b) ^ m b
def mass (m : B → ℕ) := ∑ f : B ↪ I, weight w m f

def merge (m : B → ℕ) (r : ℕ) (i j : B) : ℕ :=
  m j + if i = j then r else 0

omit [Fintype I] in
theorem collision (m : B → ℕ) (r : ℕ) (f : B ↪ I) (i : B) :
    weight w (merge m r i) f = w (f i) ^ r * weight w m f := by
  have hi (j : B) : w (f j) ^ (if i = j then r else 0) =
      if i = j then w (f j) ^ r else 1 := by split <;> simp
  unfold weight merge
  simp only [pow_add, hi, Finset.prod_mul_distrib]
  rw [Fintype.prod_ite_eq i (fun j => w (f j) ^ r), mul_comm]

def extend (m : B → ℕ) (r : ℕ) : Option B → ℕ
  | none => r
  | some i => m i

theorem fresh (m : B → ℕ) (r : ℕ) :
    mass w (extend m r) = ∑ f : B ↪ I, ∑ i : ↥(Set.range f)ᶜ, w i ^ r * weight w m f := by
  unfold mass
  rw [← Fintype.sum_sigma (fun p : Σ f : B ↪ I, ↥(Set.range f)ᶜ =>
    w p.2.val ^ r * weight w m p.1)]
  apply Fintype.sum_equiv (Embedding.optionEmbeddingEquiv B I)
  intro f
  unfold weight
  rw [Fintype.prod_option]
  rfl

theorem moments (m : B → ℕ) (r : ℕ) :
    mass w (extend m r) + (∑ i, mass w (merge m r i)) =
      (∑ j, w j ^ r) * mass w m := by
  rw [fresh]
  unfold mass
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i f => weight w (merge m r i) f), ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp only [collision]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, add_comm]
  have reindex := Fintype.sum_equiv (Equiv.ofInjective f f.injective)
    (fun j => w (f j)^r) (fun u => w u.val ^ r) (fun _ => rfl)
  rw [reindex]
  exact congrArg (· * weight w m f) (Fintype.sum_subtype_add_sum_subtype
    (fun i => i ∈ Set.range f) (fun i => w i ^ r))

theorem uniform (m : B → ℕ) :
    mass (fun _ : I => 1 : I → ℕ) m =
      (Fintype.card I).descFactorial (Fintype.card B) := by
  simp [mass, weight, Fintype.card_embedding_eq]

/-- Retain the former contribution to refresh a moment at a single edit. -/
theorem refresh (i : I) (new : R) (r : ℕ) :
    (∑ j, (update w i new j)^r) + w i ^ r = (∑ j, w j ^ r) + new ^ r := by
  have rest :
      (∑ j ∈ Finset.univ.erase i, (update w i new j)^r) =
      ∑ j ∈ Finset.univ.erase i, w j ^ r := by
    apply Finset.sum_congr rfl
    intro j h
    rw [update_of_ne (Finset.mem_erase.mp h).1]
  rw [← Finset.add_sum_erase _ (fun j => (update w i new j)^r) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => w j ^ r) (Finset.mem_univ i),rest,update_self]
  ac_rfl

/-- All moments agree. Editing a named provider still needs its old
weight: a permutation of the population can change that quantity. -/
theorem cannot_forget_old :
    let a : Bool → ℕ := fun i => if i then 3 else 1
    let b : Bool → ℕ := fun i => if i then 1 else 3
    (∀ r : ℕ, (∑ i, a i ^ r) = ∑ i, b i ^ r) ∧
    (∑ i, update a false 2 i) ≠ ∑ i, update b false 2 i := by
  intro a b
  constructor
  · intro r; simp [a,b,add_comm]
  · simp [a,b]

end Mettapedia.Combinatorics.DistinctDraws
