module

public import Mettapedia.Logic.Relation.KeyedWaves
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Card

/-!
# Finite and infinite arrays of independent clocks

Every subset of a finite array gives a different intermediate store.
Each clock can tick only once. An infinite array of waiting clocks gives
a counterexample to inferring termination from local termination alone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.KeyedInterleaving.Clocks

open _root_.Relation
open StrategyNeed (Terminates results)
open IndependentNormalization (Cyclic OneStepDiamond)

variable {Key : Type*}

def tick (_i : Key) (x y : Bool) : Prop := x = false ∧ y = true

theorem once (i : Key) : Terminates (tick i) false := by
  refine Acc.intro _ fun y first => Acc.intro y fun _ second => ?_
  exact (Bool.false_ne_true (second.1.symm.trans first.2)).elim

theorem deterministic (i : Key) : OneStepDiamond (tick i) :=
  fun ⦃_ _ _⦄ first second => .inl (first.2.trans second.2.symm)

abbrev single (Key : Type*) := Step (Cell := fun _ : Key => Bool) tick
abbrev simultaneous (Key : Type*) := Wave (Cell := fun _ : Key => Bool) tick

/-- All assignments of ticked and waiting are reachable. -/
theorem reachable [Fintype Key] (ticks : Key → Bool) :
    ReflTransGen (single Key) (fun _ => false) ticks := by
  apply reachable_iff.mpr
  refine ⟨⟨Finset.univ, by simp⟩, fun i => ?_⟩
  cases ticks i with
  | false => exact .refl
  | true => exact .single ⟨rfl, rfl⟩

/-- Exactly two to the power n reachable states in the full exploration. -/
theorem states (n : ℕ) :
    Set.ncard {t | ReflTransGen (single (Fin n)) (fun _ => false) t} = 2 ^ n := by
  have full : {t | ReflTransGen (single (Fin n)) (fun _ => false) t} = Set.univ :=
    Set.eq_univ_of_forall reachable
  rw [full, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi_const]
  simp

/-- One wave with n workers can take all the ticks. -/
theorem together [Fintype Key] [Nonempty Key] :
    simultaneous Key (fun _ => false) (fun _ => true) :=
  ⟨Finset.univ, Finset.univ_nonempty, fun _ _ => .single ⟨rfl, rfl⟩, by simp⟩

theorem terminal [Fintype Key] :
    results (simultaneous Key) (fun _ => false) = {fun _ => true} ∧
    Terminates (simultaneous Key) (fun _ => false) ∧
    ¬ Cyclic (simultaneous Key) (fun _ => false) := by
  have policy := all_waves (Cell := fun _ : Key => Bool) tick
  refine policy.unique_of_completed deterministic ?_
  rw [policy.outcomes]
  refine ⟨reachable _, normal_iff.mpr ?_⟩
  exact fun _ _ step => (Ne.symm Bool.false_ne_true) step.1

/-- Finishing in one wave is distinguishable by a one-step modality. -/
theorem two_need_two :
    simultaneous Bool (fun _ => false) (fun _ => true) ∧
    ¬ single Bool (fun _ => false) (fun _ => true) := by
  refine ⟨together, ?_⟩
  rintro ⟨i, _, frame⟩
  exact (Ne.symm Bool.false_ne_true) (frame (!i) (by cases i <;> decide))

/-- Local termination and absence of cycles both hold, but neither a
finite terminal execution nor termination of the family is possible. -/
theorem infinitely_active :
    (∀ i : ℕ, Terminates (tick i) false) ∧
    ¬ Cyclic (single ℕ) (fun _ => false) ∧
    ¬ Terminates (single ℕ) (fun _ => false) ∧
    results (single ℕ) (fun _ => false) = ∅ := by
  have many : ¬ FiniteActive (Cell := fun _ : ℕ => Bool) tick (fun _ => false) := by
    rintro ⟨keys, idle⟩
    obtain ⟨n, bound⟩ := keys.exists_nat_subset_range
    exact idle n (fun h => Finset.notMem_range_self (bound h)) true ⟨rfl, rfl⟩
  refine ⟨once, ?_, fun h => many (terminates_iff.mp h).1, ?_⟩
  · intro cycle
    obtain ⟨i, localCycle⟩ := cyclic_iff.mp cycle
    exact IndependentProduct.acyclic (once i) localCycle
  · exact Set.eq_empty_of_forall_notMem fun _ found => many (outcome_iff.mp found).1

end Mettapedia.Logic.Relation.KeyedInterleaving.Clocks
