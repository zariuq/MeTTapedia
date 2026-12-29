module

public import Mettapedia.Logic.Relation.RankedRewriting

/-!
# Collisions in a set

Replacing two by one and one by zero can take either two or three steps
from the set containing one and two. The final set is the same. In the
presence of a binary consumer the moment of collision can change the
final set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.RankedRewriting.Examples

open _root_.Relation StrategyNeed Unary

def countDown : ℕ → Option (Finset ℕ)
  | 0 => none
  | i + 1 => some {i}

theorem smaller : ∀ ⦃x y⦄, Child countDown x y → y < x := by
  rintro (_ | x) y ⟨made, rule, hy⟩
  · cases rule
  · simp only [countDown, Option.some.injEq] at rule
    subst made
    obtain rfl := Finset.mem_singleton.mp hy
    exact Nat.lt_succ_self _

theorem countdown_step {s t : Finset ℕ} : Step countDown s t ↔
    ∃ n : ℕ, n + 1 ∈ s ∧ t = s.erase (n + 1) ∪ {n} := by
  constructor
  · rintro ⟨(_ | x), mem, made, rule, rfl⟩
    · cases rule
    · cases rule
      exact ⟨x, mem, rfl⟩
  · rintro ⟨n, mem, rfl⟩
    exact ⟨n+1, mem, {n}, rfl, rfl⟩

theorem merge : Step countDown {1,2} {1} := countdown_step.mpr ⟨1, by decide, by decide⟩
theorem separate : Step countDown {1,2} {0,2} := countdown_step.mpr ⟨0, by decide, by decide⟩
theorem last : Step countDown {1} {0} := countdown_step.mpr ⟨0, by decide, by decide⟩

theorem no_diamond : ¬ ∃ s, Step countDown {1} s ∧ Step countDown {0,2} s := by
  rintro ⟨s, left, right⟩
  obtain ⟨n, hx, rfl⟩ := countdown_step.mp left
  obtain ⟨m, hy, eq⟩ := countdown_step.mp right
  simp at hx hy
  subst n
  subst m
  exact (by decide : ({1} : Finset ℕ).erase (0 + 1) ∪ {0} ≠
    ({0,2} : Finset ℕ).erase (1 + 1) ∪ {1}) eq

theorem same_result : results (Step countDown) {1,2} = {{0}} := by
  obtain ⟨t, unique, _⟩ := unique_result id smaller {1,2}
  have reached : ({0} : Finset ℕ) ∈ results (Step countDown) {1,2} := by
    refine ⟨.head merge (.single last), normal_iff.mpr ?_⟩
    intro x h
    obtain rfl := Finset.mem_singleton.mp h
    rfl
  rw [unique] at reached
  rw [unique, Set.mem_singleton_iff.mp reached]

/-- Two different final sets when a binary consumer can take one and
its partner either before or after a second copy of one is produced. -/
inductive JoinStep : Finset ℕ → Finset ℕ → Prop where
  | produce {s} (mem : 2 ∈ s) : JoinStep s (s.erase 2 ∪ {1})
  | consume {s} (one : 1 ∈ s) (partner : 3 ∈ s) : JoinStep s ((s.erase 1).erase 3 ∪ {0})

theorem different_results :
    {0} ∈ results JoinStep {1,2,3} ∧ {0,1} ∈ results JoinStep {1,2,3} := by
  constructor
  · refine ⟨.head (.produce (by decide)) (.single ?_), ?_⟩
    · convert JoinStep.consume (s := ({1,2,3} : Finset ℕ).erase 2 ∪ {1}) (by decide) (by decide) using 1
      decide
    · intro s edge
      cases edge <;> simp_all
  · refine ⟨.head (.consume (by decide) (by decide)) (.single ?_), ?_⟩
    · convert JoinStep.produce (s := (({1,2,3} : Finset ℕ).erase 1).erase 3 ∪ {0}) (by decide) using 1
      decide
    · intro s edge
      cases edge <;> simp_all

end Mettapedia.Logic.Relation.RankedRewriting.Examples
