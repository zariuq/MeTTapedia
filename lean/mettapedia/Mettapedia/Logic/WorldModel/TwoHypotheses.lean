module

public import Mettapedia.Logic.WorldModel.PositiveQueryCost
public import Mathlib.Data.Set.Card

/-!
# When do marginal counts determine whether a target can be learned?

In a catalogue of at most two hypotheses, every nonconstant binary
probe separates the hypotheses. Only the existence of such a probe
(and whether a probe is needed) matters for perfect identification.
This does not reconstruct the polarity of the correct decoder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.TwoHypotheses

open Satisfaction PositiveQueryCost Set
open Mettapedia.Logic.Metaphysics.Ultrainfinite
open scoped Classical

variable {M S : Type*} (sat : M → S → Prop) (C : Set M) (goal : S)
    (probe : ℕ → S) (allowed : Set ℕ)

def varies :=
  (counts sat C ∅ goal).1 ≠ 0 ∧ (counts sat C ∅ goal).2 ≠ 0

noncomputable def replies (m : M) (i : ℕ) : Bool := decide (sat m (probe i))

def learn (budget : ℕ) :=
  feasible C (fun m => sat m goal) (replies sat probe) allowed budget

theorem varies_iff (finite : C.Finite) :
    varies sat C goal ↔ ∃ x ∈ C, ∃ y ∈ C, sat x goal ∧ ¬ sat y goal := by
  have one := finite.subset (Set.inter_subset_right (s := (answer sat ∅ goal).supporting))
  have two := finite.subset (Set.inter_subset_right (s := (answer sat ∅ goal).refuting))
  rw [varies,counts]
  simp only [← Nat.pos_iff_ne_zero,Set.ncard_pos one,Set.ncard_pos two]
  constructor
  · rintro ⟨⟨x,⟨_,yes⟩,m⟩,y,⟨_,no⟩,n⟩
    exact ⟨x,m,y,n,yes,no⟩
  rintro ⟨x,m,y,n,yes,no⟩
  exact ⟨⟨x,⟨by simp,yes⟩,m⟩,y,⟨by simp,no⟩,n⟩

theorem constant (finite : C.Finite) (fixed : ¬ varies sat C goal) (n : ℕ) :
    learn sat C goal probe allowed n := by
  let already := ∃ x ∈ C, sat x goal
  refine ⟨.answer (decide already),fun x m => ⟨?_,Nat.zero_le _,by simp [asked,DecisionTree.trace]⟩⟩
  rw [DecisionTree.run,decide_eq_true_iff]
  constructor
  · rintro ⟨y,h,yes⟩
    by_contra no
    exact fixed ((varies_iff sat C goal finite).mpr ⟨y,h,x,m,yes,no⟩)
  exact fun h => ⟨x,m,h⟩

/-- Varying targets need some varying question, with no restriction
    on the number of hypotheses for this direction. -/
theorem necessary (finite : C.Finite) {n : ℕ} (ok : learn sat C goal probe allowed n)
    (openGoal : varies sat C goal) :
    0 < n ∧ ∃ i ∈ allowed, varies sat C (probe i) := by
  obtain ⟨x,m,y,k,yes,no⟩ := (varies_iff sat C goal finite).mp openGoal
  obtain ⟨d,h⟩ := ok
  have found : ∃ i ∈ asked d (replies sat probe x),
      replies sat probe y i ≠ replies sat probe x i := by
    by_contra! same
    have result : d.run (replies sat probe y) = d.run (replies sat probe x) := replay same
    exact no ((h _ k).1.mp (result.trans ((h _ m).1.mpr yes)))
  obtain ⟨i,used,diff⟩ := found
  obtain ⟨_,cost,authorized⟩ := h _ m
  refine ⟨lt_of_lt_of_le (List.length_pos_of_mem used) cost,i,authorized _ used,
    (varies_iff sat C _ finite).mpr ?_⟩
  by_cases a : sat x (probe i) <;> by_cases b : sat y (probe i)
  · simp [replies,a,b] at diff
  · exact ⟨x,m,y,k,a,b⟩
  · exact ⟨y,k,x,m,b,a⟩
  simp [replies,a,b] at diff

theorem small (finite : C.Finite) (bound : C.ncard ≤ 2) (n : ℕ) :
    learn sat C goal probe allowed n ↔
      (varies sat C goal → 0 < n ∧ ∃ i ∈ allowed, varies sat C (probe i)) := by
  refine ⟨necessary sat C goal probe allowed finite,?_⟩
  intro enough
  by_cases openGoal : varies sat C goal
  · obtain ⟨pos,i,permitted,test⟩ := enough openGoal
    obtain ⟨x,m,y,k,yes,no⟩ := (varies_iff sat C (probe i) finite).mp test
    have apart : x ≠ y := fun eq => no (eq ▸ yes)
    have full : {x,y} = C := Set.eq_of_subset_of_ncard_le
      (show ({x,y} : Set M) ⊆ C by
        intro z h
        rw [Set.mem_insert_iff,Set.mem_singleton_iff] at h
        rcases h with rfl|rfl <;> assumption)
      (by rwa [Set.ncard_pair apart]) finite
    refine ⟨.query i (.answer (decide (sat y goal))) (.answer (decide (sat x goal))),?_⟩
    intro w mem
    rw [← full,Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl|rfl <;>
      simp [replies,DecisionTree.run,asked,DecisionTree.trace,yes,no,permitted] <;> exact pos
  exact constant sat C goal probe allowed finite openGoal n

/-- Equal tables of individual counts cannot conceal a difference
    in the solvable budgets below three hypotheses. -/
theorem invariant {D : Set M} (finite : C.Finite) (other : D.Finite)
    (bound : C.ncard ≤ 2)
    (same : ∀ q, counts sat C ∅ q = counts sat D ∅ q) (n : ℕ) :
    learn sat C goal probe allowed n ↔ learn sat D goal probe allowed n := by
  have left := counts_add_up sat finite ∅ goal
  have right := counts_add_up sat other ∅ goal
  rw [same, Mettapedia.Logic.TheoryModel.models_empty,univ_inter] at left
  rw [Mettapedia.Logic.TheoryModel.models_empty,univ_inter] at right
  have limit := show D.ncard ≤ 2 by rw [← right,left]; exact bound
  rw [small _ _ _ _ _ finite bound,small _ _ _ _ _ other limit]
  simp only [varies,same]

namespace Controls

/-- Two assignments with a hidden second bit. In one catalogue
    it copies the first, in another it reverses the first. -/
def holds (p : Bool × Bool) (q : Bool) := (if q then p.2 else p.1) = true

def panel (flip : Bool) : Set (Bool × Bool) :=
  range fun i : Bool => (i,xor i flip)

theorem possibilities (flip q : Bool) :
    varies holds (panel flip) q := by
  apply (varies_iff _ _ _ (Set.finite_range _)).mpr
  cases flip <;> cases q
  · exact ⟨_,Set.mem_range_self true,_,Set.mem_range_self false,rfl,by simp [holds]⟩
  · exact ⟨_,Set.mem_range_self true,_,Set.mem_range_self false,rfl,by simp [holds]⟩
  · exact ⟨_,Set.mem_range_self true,_,Set.mem_range_self false,rfl,by simp [holds]⟩
  exact ⟨_,Set.mem_range_self false,_,Set.mem_range_self true,rfl,by simp [holds]⟩

theorem scores (flip q : Bool) : counts holds (panel flip) ∅ q = (1,1) := by
  have two : (panel flip).ncard = 2 := by
    have inj : Function.Injective (fun i : Bool => (i,xor i flip)) :=
      fun _ _ h => congrArg Prod.fst h
    rw [panel,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
    rfl
  have eq := counts_add_up holds (show (panel flip).Finite from Set.finite_range _) ∅ q
  rw [Mettapedia.Logic.TheoryModel.models_empty,univ_inter,two] at eq
  obtain ⟨yes,no⟩ := possibilities flip q
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem solvable (flip : Bool) :
    learn holds (panel flip) true (fun _ => false) {0} 1 := by
  have eq := counts_add_up holds (show (panel flip).Finite from Set.finite_range _) ∅ true
  rw [Mettapedia.Logic.TheoryModel.models_empty,univ_inter,scores] at eq
  exact (small _ _ _ _ _ (Set.finite_range _) eq.symm.le _).mpr
    (fun _ => ⟨Nat.zero_lt_one,0,rfl,possibilities flip false⟩)

theorem no_common_decoder :
    ¬ ∃ d : DecisionTree Bool, ∀ b, ∀ m ∈ panel b,
      d.run (replies holds (fun _ => false) m) = true ↔ holds m true := by
  rintro ⟨d,h⟩
  have left := h false _ (Set.mem_range_self true)
  have right := h true _ (Set.mem_range_self true)
  cases right.mp (left.mpr rfl)

end Controls

end Mettapedia.Logic.WorldModel.TwoHypotheses
