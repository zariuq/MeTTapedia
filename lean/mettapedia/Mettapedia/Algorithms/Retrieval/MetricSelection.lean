module

public import Mettapedia.Algorithms.Retrieval.RetrievalContract
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Metric choice over one eligible record set

A query supplies the score and the eligibility predicate. The ordering results concern
mathematical scores; floating-point evaluation and any indexing shortcut have separate obligations.
-/

@[expose] public section

namespace Mettapedia.Algorithms.Retrieval.MetricSelection

open RetrievalContract
open scoped BigOperators

variable {ι : Type*}

/-- Records outside the eligibility predicate cannot occupy a top-k slot. -/
theorem selected_eligible {β : Type*} [LinearOrder β] {score : ι → β}
    {source selection : Finset ι} {eligible : ι → Prop} [DecidablePred eligible] {k : ℕ}
    (h : IsTopK score k (source.filter eligible) selection) {i : ι} (hi : i ∈ selection) :
    i ∈ source ∧ eligible i := Finset.mem_filter.mp (h.1 hi)

/-- Replacing a score with one that induces the same comparisons on eligible
records preserves every valid selection, including its permissible ties. -/
theorem change_score {α β : Type*} [LinearOrder α] [LinearOrder β]
    {a : ι → α} {b : ι → β} {s t : Finset ι} {k : ℕ}
    (same : ∀ i ∈ s, ∀ j ∈ s, a i ≤ a j ↔ b i ≤ b j) :
    IsTopK a k s t ↔ IsTopK b k s t := by
  constructor <;> intro h
  · exact ⟨h.1, h.2.1, fun i hi j hj hj' =>
      (same j hj i (h.1 hi)).mp (h.2.2 i hi j hj hj')⟩
  · exact ⟨h.1, h.2.1, fun i hi j hj hj' =>
      (same j hj i (h.1 hi)).mpr (h.2.2 i hi j hj hj')⟩

/-- The order key can include both distance and a stable identity to settle ties. -/
def ranked {β : Type*} [LinearOrder β] (key : ι → β) (eligible : ι → Bool)
    (rows : List ι) : List ι :=
  (rows.filter eligible).mergeSort (fun a b => decide (key a ≤ key b))

theorem ranked_count {β : Type*} [LinearOrder β] (key : ι → β) (eligible : ι → Bool)
    (rows : List ι) (k : ℕ) :
    ((ranked key eligible rows).take k).length = min k (rows.filter eligible).length := by
  simp [ranked]

theorem ranked_member {β : Type*} [LinearOrder β] (key : ι → β) (eligible : ι → Bool)
    (rows : List ι) {x : ι} {k : ℕ} (h : x ∈ (ranked key eligible rows).take k) :
    x ∈ rows ∧ eligible x := by
  simpa [ranked] using List.mem_of_mem_take h

/-- An eligible row that was dropped cannot outrank any returned row. -/
theorem ranked_exact {β : Type*} [LinearOrder β] (key : ι → β) (eligible : ι → Bool)
    (rows : List ι) {k : ℕ} {a b : ι} (ha : a ∈ (ranked key eligible rows).take k)
    (hb : b ∈ (ranked key eligible rows).drop k) : key a ≤ key b := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
    (by simpa using fun a b c => @le_trans β _ (key a) (key b) (key c))
    (by simpa using fun a b => le_total (key a) (key b)) (rows.filter eligible)
  simpa using h.rel_of_mem_take_of_mem_drop ha hb

def dot {n : ℕ} (x y : Fin n → ℚ) : ℚ := ∑ i, x i * y i

def squaredDistance {n : ℕ} (x y : Fin n → ℚ) : ℚ := ∑ i, (x i - y i)^2

theorem squaredDistance_expand {n : ℕ} (x y : Fin n → ℚ) :
    squaredDistance x y = dot x x + dot y y - 2 * dot x y := by
  unfold squaredDistance dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Equal squared norms make increasing dot product and decreasing squared
distance interchangeable for a fixed query. No such restriction applies to storage. -/
theorem equal_energy_topK {n k : ℕ} {s t : Finset ι} (q : Fin n → ℚ)
    (v : ι → Fin n → ℚ) (energy : ℚ) (norms : ∀ i ∈ s, dot (v i) (v i) = energy) :
    IsTopK (fun i => dot q (v i)) k s t ↔
      IsTopK (fun i => -squaredDistance q (v i)) k s t := by
  apply change_score
  intro i hi j hj
  rw [squaredDistance_expand, squaredDistance_expand, norms i hi, norms j hj]
  constructor <;> intro h <;> linarith

/-- Euclidean length over the reals. The cosine query admits positive lengths. -/
noncomputable def length {n : ℕ} (x : Fin n → ℚ) : ℝ := Real.sqrt (dot x x : ℝ)

noncomputable def cosineDistance {n : ℕ} (q x : Fin n → ℚ) : ℝ :=
  1 - (dot q x : ℝ) / (length q * length x)

/-- A positive common candidate length makes cosine and squared distance
induce the same ordering. On other inputs callers may obtain different orders. -/
theorem cosine_l2_same_energy {n : ℕ} (q x y : Fin n → ℚ)
    (hq : 0 < length q) (hx : 0 < length x) (h : dot x x = dot y y) :
    cosineDistance q x ≤ cosineDistance q y ↔ squaredDistance q x ≤ squaredDistance q y := by
  have he : length y = length x := by simp [length, h]
  have pos := mul_pos hq hx
  unfold cosineDistance
  rw [he, sub_le_sub_iff_left, div_le_div_iff_of_pos_right pos,
      squaredDistance_expand, squaredDistance_expand, h]
  norm_cast
  constructor <;> intro hyp <;> linarith

/-- If each computed distance is within ε of the reference, a separation
strictly greater than 2ε preserves the order. Smaller gaps can require a
more accurate scorer when mathematical ranking is the caller's requirement. -/
theorem separated_order {a b computedA computedB ε : ℝ}
    (upper : computedA ≤ a + ε) (lower : b - ε ≤ computedB)
    (separated : a + 2 * ε < b) : computedA < computedB := by linarith

end Mettapedia.Algorithms.Retrieval.MetricSelection
