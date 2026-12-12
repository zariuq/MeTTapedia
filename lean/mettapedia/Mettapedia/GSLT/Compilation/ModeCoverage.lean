module

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

/-! # Admission of retained call groups

Mode bodies qualify locally before checking their deterministic calls.
Only a reachable unsupported body can prevent retention. Recursive groups
are admissible when every required body has a retained implementation.
This test concerns compilation to charged continuation frames. Termination
of a computation still depends on its rules and inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ModeCoverage

variable {Mode : Type} [DecidableEq Mode]

def Closed (dependencies : Mode → Finset Mode) (family : Finset Mode) : Prop :=
  ∀ mode ∈ family, dependencies mode ⊆ family

def prune (dependencies : Mode → Finset Mode) (family : Finset Mode) : Finset Mode :=
  family.filter fun mode => dependencies mode ⊆ family

theorem prune_subset (dependencies : Mode → Finset Mode) (family : Finset Mode) :
    prune dependencies family ⊆ family := Finset.filter_subset _ _

theorem closed_prune_eq {dependencies : Mode → Finset Mode} {family : Finset Mode} :
    Closed dependencies family ↔ prune dependencies family = family := by
  constructor
  · intro closed
    apply Finset.Subset.antisymm (prune_subset _ _)
    intro mode present
    exact Finset.mem_filter.mpr ⟨present,closed mode present⟩
  · intro same mode present
    have kept : mode ∈ prune dependencies family := by rwa [same]
    exact (Finset.mem_filter.mp kept).2

theorem survives_prune {dependencies : Mode → Finset Mode} {family candidate : Finset Mode}
    (closed : Closed dependencies family) (contained : family ⊆ candidate) :
    family ⊆ prune dependencies candidate := by
  intro mode present
  exact Finset.mem_filter.mpr ⟨contained present, Finset.Subset.trans (closed mode present) contained⟩

def settle (dependencies : Mode → Finset Mode) (candidate : Finset Mode) : Finset Mode :=
  if (prune dependencies candidate).card < candidate.card then settle dependencies (prune dependencies candidate)
  else candidate
termination_by candidate.card

/-- Start with all locally admissible bodies. Repeated pruning obtains
the greatest closed family of these bodies, including recursive groups. -/
theorem settle_exact (dependencies : Mode → Finset Mode) (candidate : Finset Mode) :
    settle dependencies candidate ⊆ candidate ∧ Closed dependencies (settle dependencies candidate) ∧
      ∀ family ⊆ candidate, Closed dependencies family → family ⊆ settle dependencies candidate := by
  induction sizeEq : candidate.card using Nat.strong_induction_on generalizing candidate with
  | ind n ih =>
    rw [settle]
    by_cases drops : (prune dependencies candidate).card < candidate.card
    · have smaller := ih (prune dependencies candidate).card (sizeEq ▸ drops) (prune dependencies candidate) rfl
      simp only [ite_eq_left drops]
      exact ⟨Finset.Subset.trans smaller.1 (prune_subset _ _),smaller.2.1,
        fun family contained closed => smaller.2.2 family (survives_prune closed contained) closed⟩
    · simp only [ite_eq_right drops]
      have same := Finset.eq_of_subset_of_card_le (prune_subset dependencies candidate) (Nat.le_of_not_gt drops)
      exact ⟨Finset.Subset.refl _,closed_prune_eq.mpr same,fun _ contained _ => contained⟩

/-- An in-place pass can erase a single mode as soon as one of its
callees is unavailable. The order of these erasures is unobservable. -/
def Eliminate (dependencies : Mode → Finset Mode) (source target : Finset Mode) : Prop :=
  ∃ mode ∈ source, ¬ dependencies mode ⊆ source ∧ target = source.erase mode

theorem survives_elimination {dependencies : Mode → Finset Mode} {source target family : Finset Mode}
    (closed : Closed dependencies family) (step : Eliminate dependencies source target)
    (contained : family ⊆ source) : family ⊆ target := by
  obtain ⟨mode,_,missing,rfl⟩ := step
  intro chosen member
  refine Finset.mem_erase.mpr ⟨?_,contained member⟩
  intro same
  subst chosen
  exact missing (Finset.Subset.trans (closed mode member) contained)

theorem in_place_exact {dependencies : Mode → Finset Mode} {source target : Finset Mode}
    (run : Relation.ReflTransGen (Eliminate dependencies) source target) (closed : Closed dependencies target) :
    target = settle dependencies source := by
  have inherits : ∀ family, Closed dependencies family → family ⊆ source → family ⊆ target := by
    clear closed
    intro family stable member
    induction run with
    | refl => exact member
    | tail _ step ih => exact survives_elimination stable step ih
  have subset : target ⊆ source := by
    clear closed inherits
    induction run with
    | refl => exact Finset.Subset.refl _
    | tail _ step ih =>
      obtain ⟨_,_,_,rfl⟩ := step
      exact Finset.Subset.trans (Finset.erase_subset _ _) ih
  obtain ⟨contained,stable,greatest⟩ := settle_exact dependencies source
  exact Finset.Subset.antisymm (greatest target subset closed) (inherits _ stable contained)

end Mettapedia.GSLT.Compilation.ModeCoverage
