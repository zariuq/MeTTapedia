module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.BranchIdentification
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CommitmentChoice

/-!
# Maximal withdrawal permissions for a typed fragment

The condition studied here deliberately asks for a *failure of universal
identification*, not confidentiality for each individual and not a
recommendation of a default. The specification is stated on actual
admitted sources. Its frontier is derived in terms of address sets.

The order compares permitted branch interventions, not the strength of
the type theory or the set of whole languages.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.BranchPermissionFrontier

open Mettapedia.GSLT.Dynamics
open ContextualEffectHandlers BranchLeaves BranchReconstruction
open Mettapedia.Languages.MeTTa.PrimeCandidates.Requirements
open Mettapedia.Enactive.Razor
open PublicObservations BranchDisclosure BranchIdentification

abbrev Access := Set BranchTrace

inductive Requirement where
  | requiredAccess | ambiguous
  deriving DecidableEq

def ambiguous (allow : Access) :=
  ∃ p q : Source, admitted p ∧ admitted q ∧ ∃ s t b,
    compatible .separate allow (run p s b) (run q t b) ∧
    release .linked .producer (run p s b) ≠ release .linked .producer (run q t b)

def spec (needed : Access) : Specification Access Requirement where
  required := [.requiredAccess,.ambiguous]
  holds r allow := match r with
    | .requiredAccess => needed ⊆ allow
    | .ambiguous => ambiguous allow

def space (needed : Access) := CommitmentChoice.study (spec needed) id

variable {needed allow more : Access} {i j : BranchTrace}

theorem ambiguous_iff : ambiguous allow ↔ ¬ hiddenChain allow := by
  rw [← linkage_iff]
  push Not
  rfl

theorem feasible :
    (spec needed).Satisfies allow ↔ needed ⊆ allow ∧
      ∃ i ∉ allow, ∃ j ∉ allow, apart i j := by
  have eq : (spec needed).Satisfies allow ↔ needed ⊆ allow ∧ ambiguous allow := by
    constructor
    · exact fun h => ⟨h .requiredAccess (by simp [spec]),h .ambiguous (by simp [spec])⟩
    rintro ⟨inc,unseen⟩ (_|_) _
    · exact inc
    exact unseen
  rw [eq,ambiguous_iff]
  unfold hiddenChain apart
  push Not
  rfl

def hide (i j : BranchTrace) : Access := {x | x ≠ i ∧ x ≠ j}

theorem avoids : allow ⊆ hide i j ↔ i ∉ allow ∧ j ∉ allow := by
  constructor
  · intro sub
    exact ⟨fun h => (sub h).1 rfl,fun h => (sub h).2 rfl⟩
  rintro ⟨hi,hj⟩ a m
  exact ⟨fun e => hi (e ▸ m),fun e => hj (e ▸ m)⟩

private theorem distinct (diff : apart i j) : i ≠ j :=
  fun eq => diff.1 ⟨[],by simp [eq]⟩

theorem hide_feasible (sub : needed ⊆ hide i j) (apart : apart i j) :
    (spec needed).Satisfies (hide i j) :=
  feasible.mpr ⟨sub,i,fun h => h.1 rfl,j,fun h => h.2 rfl,apart⟩

private theorem tight (sub : hide i j ⊆ more) (ok : (spec needed).Satisfies more) :
    more ⊆ hide i j := by
  obtain ⟨_,u,hu,v,hv,d⟩ := feasible.mp ok
  have one : u = i ∨ u = j := by
    by_contra! h
    exact hu (sub h)
  have two : v = i ∨ v = j := by
    by_contra! h
    exact hv (sub h)
  rw [avoids]
  have ne := distinct d
  rcases one with rfl|rfl <;> rcases two with rfl|rfl <;> simp_all

/-- Every feasible configuration lies below a maximal one, even
    with infinitely many branch names. -/
theorem maximal_iff :
    (space needed).semanticCriterion.IsMaximal allow ↔
      ∃ i j, apart i j ∧ needed ⊆ hide i j ∧ allow = hide i j := by
  change ((spec needed).Satisfies allow ∧ ¬ ∃ s, (spec needed).Satisfies s ∧
    allow ⊆ s ∧ ¬ s ⊆ allow) ↔ _
  constructor
  · rintro ⟨ok,best⟩
    obtain ⟨sub,i,hi,j,hj,d⟩ := feasible.mp ok
    have le := avoids.mpr (show i ∉ allow ∧ j ∉ allow from ⟨hi,hj⟩)
    have goal := sub.trans le
    refine ⟨i,j,d,goal,Set.Subset.antisymm le ?_⟩
    exact by_contra fun ne => best ⟨_,hide_feasible goal d,le,ne⟩
  rintro ⟨i,j,d,sub,rfl⟩
  refine ⟨hide_feasible sub d,?_⟩
  rintro ⟨other,ok,inc,ne⟩
  exact ne (tight inc ok)

theorem maximal_extension (ok : (spec needed).Satisfies allow) :
    ∃ a : Access, allow ⊆ a ∧ (space needed).semanticCriterion.IsMaximal a := by
  obtain ⟨sub,i,hi,j,hj,d⟩ := feasible.mp ok
  have le : allow ⊆ hide i j := avoids.mpr ⟨hi,hj⟩
  exact ⟨_,le,maximal_iff.mpr ⟨i,j,d,sub.trans le,rfl⟩⟩

theorem classification :
    (spec needed).Satisfies allow ↔
      needed ⊆ allow ∧ ∃ a, allow ⊆ a ∧ (space needed).semanticCriterion.IsMaximal a := by
  constructor
  · exact fun h => ⟨(feasible.mp h).1,maximal_extension h⟩
  rintro ⟨ok,a,sub,m⟩
  obtain ⟨i,j,d,_,rfl⟩ := maximal_iff.mp m
  have h := avoids.mp sub
  exact feasible.mpr ⟨ok,i,h.1,j,h.2,d⟩

/-- A greatest configuration exists just when there is exactly
    one admissible hidden pair, up to swapping its endpoints. -/
theorem greatest_iff :
    (space needed).semanticCriterion.IsOptimal allow ↔
      (space needed).semanticCriterion.IsMaximal allow ∧
      ∀ i j, apart i j → needed ⊆ hide i j → hide i j = allow := by
  rw [FormalizationSpace.isOptimal_semanticCriterion_iff]
  change ((spec needed).Satisfies allow ∧
    ∀ x, (spec needed).Satisfies x → x ⊆ allow) ↔ _
  constructor
  · rintro ⟨ok,top⟩
    refine ⟨⟨ok,?_⟩,fun i j d m => ?_⟩
    · rintro ⟨x,h,_,bad⟩
      exact bad (top x h)
    have le := top _ (hide_feasible m d)
    exact Set.Subset.antisymm le (tight le ok)
  rintro ⟨maximal,unique⟩
  refine ⟨maximal.1,fun x good => ?_⟩
  obtain ⟨a,le,best⟩ := maximal_extension good
  obtain ⟨i,j,d,m,rfl⟩ := maximal_iff.mp best
  rwa [← unique i j d m]

theorem impossible (chain : hiddenChain needed) :
    ¬ ∃ s, (spec needed).Satisfies s := by
  rintro ⟨s,ok⟩
  obtain ⟨inc,i,u,j,v,d⟩ := feasible.mp ok
  exact (chain i (fun h => u (inc h)) j (fun h => v (inc h))).elim d.1 d.2

theorem forced_pair (d : apart i j) :
    (space (hide i j)).semanticCriterion.IsOptimal (hide i j) := by
  rw [FormalizationSpace.isOptimal_semanticCriterion_iff]
  exact ⟨hide_feasible (Set.Subset.refl _) d,fun _ h => tight (feasible.mp h).1 h⟩

theorem plural :
    (space ∅).semanticCriterion.IsMaximal (hide [false] [true]) ∧
    (space ∅).semanticCriterion.IsMaximal (hide [false,false] [true,false]) ∧
    ¬ ∃ s, (space ∅).semanticCriterion.IsOptimal s := by
  refine ⟨maximal_iff.mpr ⟨_,_,siblings [],Set.empty_subset _,rfl⟩,
    maximal_iff.mpr ⟨_,_,siblings [false],Set.empty_subset _,rfl⟩,?_⟩
  rintro ⟨s,h⟩
  have one := (greatest_iff.mp h).2 _ _ (siblings []) (Set.empty_subset _)
  have two := (greatest_iff.mp h).2 _ _ (siblings [false]) (Set.empty_subset _)
  have visible : [false] ∈ hide [false,false] [true,false] := by simp [hide]
  rw [two, ← one] at visible
  exact visible.1 rfl

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.BranchPermissionFrontier
