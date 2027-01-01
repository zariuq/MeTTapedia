module

public import Mettapedia.Machines.TIsa.Places.Settlement

/-!
# Which region bases deserve a register?

First exclude fixed arguments, live values, the receipt, scratch
registers and any implicitly written registers. Among the remaining
places, each base occupies one and saves an independent number of
loads. Take a most profitable remaining base until no positive
saving remains or all registers are occupied.

This is exact for additive benefits with equal space requirements.
Static occurrence counts are one particular estimate of benefits.
They can rank two candidates in the opposite order from their actual
frequencies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


namespace Bases

variable {A R : Type} [DecidableEq A] {gain : A → ℕ} {k : ℕ} {xs ys : Finset A}

/-- Ties can be broken by any target-specific priority. -/
inductive Pick (gain : A → ℕ) : ℕ → Finset A → Finset A → Prop
  | full {entries} : Pick gain 0 entries ∅
  | stop {entries n} (none : ∀ i ∈ entries, gain i = 0) : Pick gain n entries ∅
  | take {x entries winners n} (present : x ∈ entries) (worth : 0 < gain x)
      (highest : ∀ i ∈ entries, gain i ≤ gain x)
      (later : Pick gain n (entries.erase x) winners) :
      Pick gain (n+1) entries (insert x winners)

theorem exists_pick (gain : A → ℕ) (k : ℕ) (xs : Finset A) :
    ∃ ys, Pick gain k xs ys := by
  induction k generalizing xs with
  | zero => exact ⟨_, .full⟩
  | succ k ih =>
    rcases xs.eq_empty_or_nonempty with h | h
    · exact ⟨_, .stop (by simp [h])⟩
    obtain ⟨x,hx,maximal⟩ := xs.exists_max_image gain h
    by_cases worth : 0 < gain x
    · obtain ⟨_,rec⟩ := ih (xs.erase x)
      exact ⟨_,.take hx worth maximal rec⟩
    · exact ⟨_, .stop (fun i hi => by have := maximal i hi; omega)⟩

theorem Pick.feasible (h : Pick gain k xs ys) :
    ys ⊆ xs ∧ ys.card ≤ k ∧ ∀ i ∈ ys, 0 < gain i := by
  induction h with
  | full | stop => simp
  | @take x entries winners n present worth _ _ ih =>
    have fresh := fun (inSet : x ∈ winners) => Finset.notMem_erase x entries (ih.1 inSet)
    rw [Finset.card_insert_of_notMem fresh]
    exact ⟨Finset.insert_subset_iff.mpr ⟨present, ih.1.trans (Finset.erase_subset _ _)⟩,
      Nat.succ_le_succ ih.2.1, fun i e =>
        (Finset.mem_insert.mp e).elim (fun eq => eq.symm ▸ worth) (ih.2.2 i)⟩

private theorem exchange {x : A} (best : ∀ i ∈ xs, gain i ≤ gain x)
    {rival : Finset A} (ok : rival ⊆ xs) (fits : rival.card ≤ k+1) :
    ∃ rest ⊆ xs.erase x, rest.card ≤ k ∧
      ∑ i ∈ rival, gain i ≤ gain x + ∑ i ∈ rest, gain i := by
  rcases rival.eq_empty_or_nonempty with empty | nonempty
  · exact ⟨∅, by simp [empty]⟩
  have candidate : ∃ i ∈ rival, x ∈ rival → i = x := by
    by_cases mem : x ∈ rival
    · exact ⟨x,mem,fun _ => rfl⟩
    · obtain ⟨i,hi⟩ := nonempty
      exact ⟨i,hi,fun h => (mem h).elim⟩
  obtain ⟨i,hi,selected⟩ := candidate
  refine ⟨rival.erase i, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨ne,inSet⟩ := Finset.mem_erase.mp hj
    refine Finset.mem_erase.mpr ⟨?_,ok inSet⟩
    rintro rfl
    exact ne (selected inSet).symm
  · have := Finset.card_erase_add_one hi
    omega
  · rw [← Finset.add_sum_erase rival gain hi]
    exact Nat.add_le_add_right (best i (ok hi)) _

theorem Pick.optimal (h : Pick gain k xs ys) (other : Finset A) (legal : other ⊆ xs)
    (room : other.card ≤ k) : ∑ i ∈ other, gain i ≤ ∑ i ∈ ys, gain i := by
  induction h generalizing other with
  | full =>
    have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero room)
    simp [empty]
  | stop none =>
    have same := Finset.sum_eq_zero (s := other) (f := gain) (fun i hi => none i (legal hi))
    simp [same]
  | @take x entries winners n present _ highest later ih =>
    have fresh := fun (inSet : x ∈ winners) =>
      Finset.notMem_erase x entries (later.feasible.1 inSet)
    obtain ⟨rest,subset,bound,less⟩ := exchange highest legal room
    rw [Finset.sum_insert fresh]
    exact less.trans (Nat.add_le_add_left (ih rest subset bound) _)

/-- The first load pays for keeping the base in the register. -/
def saved (loads : A → ℕ) (i : A) := loads i - 1

omit [DecidableEq A] in
theorem worth_iff (loads : A → ℕ) (i : A) : 0 < saved loads i ↔ 2 ≤ loads i := by
  unfold saved
  omega

/-- Only legal registers participate, and each winner gets its own. -/
theorem Pick.allocate [DecidableEq R] {pool reserved : Finset R}
    (h : Pick gain (pool \ reserved).card xs ys) :
    ∃ loc : ↥ys ↪ R, (∀ i, loc i ∈ pool ∧ loc i ∉ reserved) ∧
      ∀ other : Finset A, other ⊆ xs → other.card ≤ (pool \ reserved).card →
        ∑ i ∈ other, gain i ≤ ∑ i ∈ ys, gain i := by
  have fits : Fintype.card ↥ys ≤ Fintype.card ↥(pool \ reserved) := by
    simpa only [Fintype.card_coe] using h.feasible.2.1
  obtain ⟨loc⟩ := Function.Embedding.nonempty_of_card_le fits
  exact ⟨⟨fun i => (loc i).val, fun _ _ e => loc.injective (Subtype.ext e)⟩,
    fun i => Finset.mem_sdiff.mp (loc i).property, h.optimal⟩

/-- A cold branch mentions one region three times. The other region
is read twice on a much hotter path. -/
theorem static_counts :
    let sites : Bool → ℕ := fun hot => if hot then 2 else 3
    let reads : Bool → ℕ := fun hot => if hot then 2000 else 3
    Pick (saved sites) 1 Finset.univ {false} ∧
      saved reads false < saved reads true := by
  intro sites reads
  exact ⟨.take (x := false) (Finset.mem_univ _)
    (by decide) (by intro i _; cases i <;> decide) .full,by decide⟩

end Bases

end Mettapedia.Machines.TIsa.Places
