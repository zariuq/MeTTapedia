module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Ring

/-!
# An inductive carrier need not be the orbit

An affine map of the indices k ↦ 1 + m*k acts on an arithmetic
progression. When m is positive, it witnesses an infinite model of
injectivity with a missed point. Carrier membership and reachability
from the missed point have separate decision procedures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.DiscreteRay

def next (m k : ℕ) := 1 + m*k

def index (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => next m (index m t)

def point (a d k : ℕ) : ℕ := a + d*k

variable {a d m k : ℕ}

theorem increases (hm : 0 < m) (k : ℕ) : k < next m k := by
  have h := Nat.mul_le_mul_right k hm
  unfold next
  omega

theorem next_injective (hm : 0 < m) : Function.Injective (next m) := by
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)

theorem missed (m k : ℕ) : next m k ≠ 0 := by simp [next, Nat.add_comm]

theorem point_injective (a : ℕ) (hd : 0 < d) : Function.Injective (point a d) := by
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)

def tailSet (a d m : ℕ) := Set.range (fun t => point a d (index m t))

theorem index_strict (hm : 0 < m) : StrictMono (index m) :=
  strictMono_nat_of_lt_succ fun i => increases hm (index m i)

theorem tail_infinite (a : ℕ) (hd : 0 < d) (hm : 0 < m) :
    (tailSet a d m).Infinite :=
  Set.infinite_range_of_injective ((point_injective a hd).comp (index_strict hm).injective)

theorem no_finite_model {D : Type*} [Finite D] (s : D → D) (z : D)
    (inj : Function.Injective s) (omitRoot : ∀ i, s i ≠ z) : False := by
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj z
  exact omitRoot i hi

theorem point_iff (x : ℕ) :
    x ∈ Set.range (point a d) ↔ a ≤ x ∧ d ∣ x-a := by
  constructor
  · rintro ⟨i,rfl⟩
    simp [point]
  · rintro ⟨h,i,e⟩
    exact ⟨i, by unfold point; omega⟩

theorem index_one (k : ℕ) : index 1 k = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [index, ih, next, Nat.add_comm]

theorem full_iff (hd : 0 < d) :
    tailSet a d m = Set.range (point a d) ↔ m = 1 := by
  constructor
  · intro eq
    have mem : point a d 2 ∈ tailSet a d m := eq.symm ▸ Set.mem_range_self 2
    obtain ⟨t,hit⟩ := mem
    have h := point_injective a hd hit
    cases t with
    | zero => contradiction
    | succ t =>
      simp only [index, next] at h
      exact Nat.eq_one_of_dvd_one ⟨index m t, by omega⟩
  · rintro rfl
    simp [tailSet, index_one]

theorem step_iff (hm : 0 < m) (k : ℕ) :
    k+1 ∈ Set.range (index m) ↔ m ∣ k ∧ k/m ∈ Set.range (index m) := by
  constructor
  · rintro ⟨t,hit⟩
    cases t with
    | zero => contradiction
    | succ t =>
      simp only [index,next] at hit
      have hk : k = m * index m t := by omega
      exact ⟨⟨_,hk⟩, t, by rw [hk,Nat.mul_div_cancel_left _ hm]⟩
  · rintro ⟨hk,t,ht⟩
    refine ⟨t+1, ?_⟩
    simp [index,next,ht,Nat.mul_div_cancel' hk,Nat.add_comm]

/-- Every descent removes one source transition. Exhaustion is not a negative answer. -/
def visit (m : ℕ) : ℕ → ℕ → Option Bool
  | _, 0 => some true
  | 0, _+1 => if m = 1 then some true else none
  | fuel+1, k+1 =>
      if m = 1 then some true
      else if m ∣ k then visit m fuel (k/m) else some false

theorem visit_sound (hm : 0 < m) {fuel : ℕ} {b : Bool} (got : visit m fuel k = some b) :
    b = true ↔ k ∈ Set.range (index m) := by
  induction fuel generalizing k with
  | zero =>
    cases k with
    | zero => cases got; exact iff_of_true rfl ⟨0,rfl⟩
    | succ k =>
      simp [visit] at got
      obtain ⟨rfl,rfl⟩ := got
      exact iff_of_true rfl ⟨k+1,index_one _⟩
  | succ fuel ih =>
    cases k with
    | zero => cases got; exact iff_of_true rfl ⟨0,rfl⟩
    | succ k =>
      rw [visit] at got
      split at got
      · rename_i h; subst m; cases got
        exact iff_of_true rfl ⟨k+1,index_one _⟩
      · rw [step_iff hm]
        split at got
        · rename_i h
          simpa [h] using ih got
        · rename_i h; cases got; simp [h]

theorem visit_total (m k : ℕ) {fuel : ℕ} (ample : k ≤ fuel) :
    ∃ b, visit m fuel k = some b := by
  induction fuel generalizing k with
  | zero => have : k = 0 := by omega
            exact ⟨true, by simp [this,visit]⟩
  | succ fuel ih =>
    cases k with
    | zero => exact ⟨true,rfl⟩
    | succ k =>
      rw [visit]
      split
      · exact ⟨true,rfl⟩
      · split
        · exact ih _ ((Nat.div_le_self _ _).trans (by omega))
        · exact ⟨false,rfl⟩

def contains (a d m fuel x : ℕ) :=
  if a ≤ x ∧ d ∣ x-a then visit m fuel ((x-a)/d) else some false

theorem contains_sound (hd : 0 < d) (hm : 0 < m) {fuel x : ℕ} {b : Bool}
    (got : contains a d m fuel x = some b) :
    b = true ↔ x ∈ tailSet a d m := by
  unfold contains at got
  split at got
  · rename_i h
    obtain ⟨i,rfl⟩ := (point_iff _).mpr h
    have div : (point a d i-a)/d = i := by
      simp [point, Nat.mul_div_cancel_left _ hd]
    rw [div] at got
    rw [visit_sound hm got]
    exact ⟨fun ⟨t,ht⟩ => ⟨t,congrArg (point a d) ht⟩,
           fun ⟨t,ht⟩ => ⟨t,point_injective a hd ht⟩⟩
  · rename_i h
    cases got
    have neg : x ∉ tailSet a d m := fun ⟨t,ht⟩ => h ((point_iff _).mp ⟨_,ht⟩)
    simp [neg]

theorem contains_total (a d m x : ℕ) : ∃ b, contains a d m x x = some b := by
  unfold contains
  split
  · exact visit_total m _ ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  · exact ⟨false,rfl⟩

end Mettapedia.Computability.DiscreteRay
