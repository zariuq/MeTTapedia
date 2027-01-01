module

public import Mettapedia.Machines.EqualityReads

/-!
# When one equality test attains every minimum

If two slots matter, every deterministic test has to choose one of
them first, or spend a read on another key. An input differing at
only the other slot separates the test from the optimum on that input.
All statements in this file concern external reads of independent
coordinates of a total store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery.Equality

variable {K V A : Type} {make : (K → V) → A} {target : A}
  {p : Program K V Bool} {keys : List K} {row saved : K → V}

def Best (make : (K → V) → A) (target : A) (p : Program K V Bool) :=
  Checks make target p ∧ ∀ other, Checks make target other →
    ∀ row, (run row p).reads.length ≤ (run row other).reads.length

theorem impossible (outside : ∀ input, make input ≠ target) :
    Best make target (.pure false) := by
  refine ⟨fun input => iff_of_false Bool.false_ne_true (outside input),?_⟩
  intro _ _ _
  exact Nat.zero_le _

variable [DecidableEq K] [Nontrivial V] (support : ExactSupport make keys)
  (equal : V → V → Bool) (reflects : ∀ x y, equal x y = true ↔ x = y)

include support reflects

theorem scan_best (center : make saved = target) (short : keys.dedup.length ≤ 1) :
    Best make target (scan equal saved keys.dedup) := by
  refine ⟨check support equal reflects center,?_⟩
  intro other ok input
  by_cases yes : make input = target
  · obtain ⟨len,lower⟩ := positive support equal reflects center yes
    rw [len]
    exact lower _ ok
  · have one := (negative support equal reflects center yes).2 other ok
    exact (scan_limit equal saved input _).trans (short.trans one)

/-- Every needed position has to be the very first query. -/
theorem first (center : make saved = target) {k : K} {next : V → Program K V Bool}
    (best : Best make target (.read k next)) (i : K) (used : i ∈ keys) : i = k := by
  obtain ⟨v,diff⟩ := exists_ne (saved i)
  let changed := Function.update saved i v
  have wrong : make changed ≠ target := by
    intro same
    have unchanged := (support _ _).mp (same.trans center.symm) i used
    exact diff (by simpa [changed] using unchanged)
  obtain ⟨⟨alternative,checks,cost⟩,_⟩ := negative support equal reflects center wrong
  have short := (best.2 _ checks changed).trans cost.le
  obtain ⟨j,hit,_,ne⟩ := refuses_one support best.1 center wrong
  have sameKey : j = i := by
    by_contra other
    exact ne (Function.update_of_ne other _ _)
  subst j
  have rest : (run changed (next (changed k))).reads = [] := by
    apply List.length_eq_zero_iff.mp
    change ((k,changed k) :: (run changed (next (changed k))).reads).length ≤ 1 at short
    simpa using short
  simpa [addresses,run,rest] using hit

theorem simultaneous (center : make saved = target) :
    (∃ p, Best make target p) ↔ keys.dedup.length ≤ 1 := by
  refine ⟨?_,fun room => ⟨_,scan_best support equal reflects center room⟩⟩
  rintro ⟨p,best⟩
  cases p with
  | pure b =>
    have zero := (positive support equal reflects center center).2 _ best.1
    exact zero.trans (by simp [run])
  | read k next =>
    have sub : keys.dedup ⊆ [k] := by
      intro i used
      exact List.mem_singleton.mpr (first support equal reflects center best i (List.mem_dedup.mp used))
    exact (List.nodup_dedup keys).length_le_of_subset sub

theorem simultaneous_iff (goal : A) :
    (∃ p, Best make goal p) ↔ (∀ row, make row ≠ goal) ∨ keys.dedup.length ≤ 1 := by
  by_cases possible : ∃ center, make center = goal
  · obtain ⟨center,yes⟩ := possible
    rw [simultaneous support equal reflects yes,or_iff_right (fun h => h center yes)]
  · have no : ∀ row, make row ≠ goal := fun row yes => possible ⟨row,yes⟩
    exact iff_of_true ⟨_,impossible no⟩ (.inl no)

end Mettapedia.Machines.ReadOnlyQuery.Equality
