module

public import Mettapedia.Logic.Relation.FiniteReachability
public import Mathlib.Data.List.Dedup

/-!
# Reachability inside a finite closed carrier

The ambient type may be infinite. If the seeds lie in a finite set closed
under successors, that set's size bounds the existing saturation. The
same algorithm works directly on the ambient keys, with no subtype
representation in its computed sets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation

open _root_.Relation
variable {α : Type*} [DecidableEq α]

private theorem step_in_closed_carrier {next : α → Finset α} {bound seeds : Finset α}
    (included : seeds ⊆ bound) (closed : ∀ key ∈ bound, next key ⊆ bound) :
    saturateStep next seeds ⊆ bound := by
  intro key reached
  rcases mem_saturateStep.mp reached with seed | ⟨source,inside,edge⟩
  · exact included seed
  · exact closed source (included inside) edge

theorem saturateStep_saturate_of_carrier (next : α → Finset α) (bound : Finset α)
    (closed : ∀ key ∈ bound, next key ⊆ bound) (rounds : Nat) (seeds : Finset α)
    (included : seeds ⊆ bound) (enough : bound.card ≤ rounds + seeds.card) :
    saturateStep next (saturate next rounds seeds) = saturate next rounds seeds := by
  induction rounds generalizing seeds with
  | zero =>
    have same : seeds = bound := Finset.eq_of_subset_of_card_le included (by simpa using enough)
    subst seeds
    exact Finset.Subset.antisymm (step_in_closed_carrier (Finset.Subset.refl _) closed) (subset_saturateStep _)
  | succ rounds ih =>
    rw [saturate]
    split_ifs with done
    · exact saturateStep_eq_of_card_le done
    · exact ih _ (step_in_closed_carrier included closed) (by omega)

theorem mem_saturate_of_carrier_iff {next : α → Finset α} {bound seeds : Finset α}
    (included : seeds ⊆ bound) (closed : ∀ key ∈ bound, next key ⊆ bound) {target : α} :
    target ∈ saturate next bound.card seeds ↔ ∃ start ∈ seeds, ReflTransGen (fun a b => b ∈ next a) start target := by
  constructor
  · classical
    let reached := bound.filter fun target => ∃ start ∈ seeds, ReflTransGen (fun a b => b ∈ next a) start target
    have initial : seeds ⊆ reached := fun key present =>
      Finset.mem_filter.mpr ⟨included present,key,present,.refl⟩
    have complete : ∀ key ∈ reached, next key ⊆ reached := by
      intro key found target edge
      obtain ⟨inBound,start,root,path⟩ := Finset.mem_filter.mp found
      exact Finset.mem_filter.mpr ⟨closed key inBound edge,start,root,path.tail edge⟩
    intro known
    exact (Finset.mem_filter.mp (saturate_subset_of_closed complete _ _ initial known)).2
  · rintro ⟨start,root,path⟩
    have saturated := saturateStep_saturate_of_carrier next bound closed bound.card seeds included (by omega)
    induction path with
    | refl => exact subset_saturate _ _ root
    | tail _ edge ih =>
      rw [← saturated]
      exact mem_saturateStep.mpr (.inr ⟨_,ih,edge⟩)

section Lists

def stepNames (next : α → List α) (seeds : List α) : List α :=
  (seeds ++ seeds.flatMap next).dedup

private theorem stepNames_nodup (next : α → List α) (seeds : List α) : (stepNames next seeds).Nodup :=
  List.nodup_dedup _

private theorem stepNames_refines (next : α → List α) (seeds : List α) :
    (stepNames next seeds).toFinset = saturateStep (fun key => (next key).toFinset) seeds.toFinset := by
  ext key
  simp only [stepNames,List.mem_toFinset,List.mem_dedup,List.mem_append,List.mem_flatMap,mem_saturateStep]

/-- A list realization of the same saturation, starting with distinct
seeds. The graph bound, not an arbitrary work quota, gives completeness. -/
def saturateNames (next : α → List α) : Nat → List α → List α
  | 0,seeds => seeds
  | rounds + 1,seeds =>
    let grown := stepNames next seeds
    if grown.length ≤ seeds.length then seeds else saturateNames next rounds grown

theorem saturateNames_unique (next : α → List α) (rounds : Nat) (seeds : List α) (unique : seeds.Nodup) :
    (saturateNames next rounds seeds).Nodup := by
  induction rounds generalizing seeds with
  | zero => exact unique
  | succ rounds ih =>
    rw [saturateNames]
    split
    · exact unique
    · exact ih _ (stepNames_nodup next seeds)

theorem saturateNames_refines (next : α → List α) (rounds : Nat) (seeds : List α) (unique : seeds.Nodup) :
    (saturateNames next rounds seeds).toFinset = saturate (fun key => (next key).toFinset) rounds seeds.toFinset := by
  induction rounds generalizing seeds with
  | zero => rfl
  | succ rounds ih =>
    have oldSize := List.toFinset_card_of_nodup unique
    have nextSize := List.toFinset_card_of_nodup (stepNames_nodup next seeds)
    rw [stepNames_refines] at nextSize
    rw [saturateNames,saturate,nextSize,oldSize]
    split_ifs
    · rfl
    · rw [ih _ (stepNames_nodup next seeds),stepNames_refines]

end Lists

#print axioms saturateStep_saturate_of_carrier
#print axioms mem_saturate_of_carrier_iff
#print axioms saturateNames_refines

end Mettapedia.Logic.Relation
