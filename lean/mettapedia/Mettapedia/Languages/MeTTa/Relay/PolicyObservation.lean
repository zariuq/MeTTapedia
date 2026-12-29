module

public import Mettapedia.Logic.WorldModel.FiniteViewCounts
public import Mettapedia.Machines.BranchLocalNeed.DemandOfferControls
public import Mettapedia.Languages.MeTTa.Relay.DynamicNeed

/-!
# Which promises survive replacing a family of schedulers?

Each alternative is a law on the choice policies of a need machine.
A finite test may ask about any predicate on a fixed finite set of
choices. Agreement of all such counts preserves the count of alternatives
that can miss any specified deadline. That suffices to transfer the
existence of a common deadline. It does *not* suffice to transfer
pointwise termination.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.PolicyObservation

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.Logic.WorldModel.ConditionalCounts
open NeedReference DemandOffers DemandCompactness

variable {O L K U V F N E : Type} (ext : NeedLocalSteps.Extension O L K U V F N E)
local notation "M" => Machine O L K U V F N E

def SameViews (xs ys : Multiset (Set Policy)) : Prop :=
  ∀ law, FinitelyRead law → hits xs law = hits ys law

theorem deadline_counts (m : M) (P : M → Prop) (n : ℕ)
    {xs ys : Multiset (Set Policy)} (same : SameViews xs ys) :
    hits xs (byTime ext m P n)ᶜ = hits ys (byTime ext m P n)ᶜ :=
  (open_tests_iff _ _).mpr ((finite_tests_iff _ _).mp same) _
    (clopen_byTime ext m P n).1.isOpen_compl

theorem deadline_iff (xs : Multiset (Set Policy)) (m : M) (P : M → Prop) (n : ℕ) :
    hits xs (byTime ext m P n)ᶜ = 0 ↔
      ∀ law ∈ xs, ∀ w ∈ law, ∃ t ≤ n, P (walk ext w m t) := by
  classical
  rw [← Nat.le_zero, ← Nat.not_lt, hits, Multiset.countP_pos]
  constructor
  · intro no law present w belongs
    by_contra miss
    exact no ⟨law,present,w,belongs,miss⟩
  · rintro deadline ⟨law, present, w, belongs, late⟩
    exact late (deadline law present w belongs)

/-- The observer can preserve a uniform promise without preserving the
set of permitted infinite schedules. -/
theorem transfer (m : M) (P : M → Prop) {xs ys : Multiset (Set Policy)}
    (same : SameViews xs ys) :
    (∃ n, ∀ law ∈ xs, ∀ w ∈ law, ∃ t ≤ n, P (walk ext w m t)) ↔
    (∃ n, ∀ law ∈ ys, ∀ w ∈ law, ∃ t ≤ n, P (walk ext w m t)) := by
  apply exists_congr
  intro n
  rw [← deadline_iff, ← deadline_iff, deadline_counts ext m P n same]

namespace Controls

open DemandOfferControls

def finiteRetries := Set.range succeedAfter

theorem same_counts_different_termination :
    SameViews {finiteRetries} {closure finiteRetries} ∧
    (∀ w ∈ finiteRetries, ∃ n, isHalted (walk DemandOfferControls.ext w start n) = true) ∧
    (∃ w ∈ closure finiteRetries, ∀ n, isHalted (walk DemandOfferControls.ext w start n) ≠ true) := by
  refine ⟨?_, ?_, retry, ?_, infinite_wait⟩
  · intro law test
    simpa only [Multiset.map_singleton] using
      (hits_closure ({finiteRetries} : Multiset (Set Policy)) test.open_set).symm
  · intro w hw
    obtain ⟨n,done⟩ := no_common_deadline.1 w hw
    refine ⟨n, ?_⟩
    cases state : (walk DemandOfferControls.ext w start n).control <;>
      simp [isHalted, haltedOutcome, state] at done ⊢
  · exact mem_closure_of_tendsto limit_policy
      (Filter.Eventually.of_forall (fun n => Set.mem_range_self n))

end Controls

end Mettapedia.Languages.MeTTa.Relay.PolicyObservation
