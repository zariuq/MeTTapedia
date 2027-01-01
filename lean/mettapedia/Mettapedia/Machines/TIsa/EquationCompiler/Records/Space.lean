module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Owners
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact live volume and a space lower bound

The records kept by the graph walk occupy disjoint intervals. Counting
each interval once charges both fixed words and every reference slot,
even when two slots point to a shared child. Within this record format
a collector that keeps distinct records distinct and preserves their
lengths cannot use fewer words. Changing the representation or merging
equal values is a different problem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Compact

variable {h g : Heap} {p q : Nat}

theorem separate (well : Layout h) (first : p ∈ h.starts) (second : q ∈ h.starts)
    (lt : p < q) : Disjoint (span h p) (span h q) := by
  obtain ⟨_,left⟩ := well.written _ first
  obtain ⟨_,right⟩ := well.written _ second
  have gap := well.apart left right lt
  refine Finset.disjoint_left.mpr fun i a b => ?_
  have hi := (Finset.mem_Ico.mp a).2
  have lo := (Finset.mem_Ico.mp b).1
  rw [left.size] at hi
  omega

theorem Plan.disjoint (plan : Plan h) :
    (plan.live : Set Nat).PairwiseDisjoint (span h) := by
  intro p hp q hq ne
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · exact separate plan.layout (plan.inside hp) (plan.inside hq) lt
  · exact (separate plan.layout (plan.inside hq) (plan.inside hp) lt).symm

theorem Plan.volume (plan : Plan h) :
    plan.words.card = ∑ p ∈ plan.live, (2 + (h.cells p).toNat) := by
  rw [words,slots,Finset.card_biUnion plan.disjoint]
  apply Finset.sum_congr rfl
  intro i hi
  have pos := plan.layout.host _ (plan.inside hi)
  rw [span,Nat.card_Ico]
  omega

theorem Plan.minimum (plan : Plan h) (layout : Layout g) (dest : Nat → Nat)
    (distinct : Set.InjOn dest plan.live)
    (same : ∀ p ∈ plan.live, dest p ∈ g.starts ∧ g.cells (dest p) = h.cells p) :
    plan.image.used ≤ g.used := by
  have inside : plan.live.image dest ⊆ g.starts := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact (same i hi).1
  let other : Plan g := ⟨plan.live.image dest,inside,layout⟩
  have bound := other.small
  rw [other.volume] at bound
  change (∑ p ∈ plan.live.image dest, (2 + (g.cells p).toNat)) ≤ g.used at bound
  rw [Finset.sum_image distinct] at bound
  change plan.words.card ≤ g.used
  rw [plan.volume]
  apply le_trans _ bound
  exact le_of_eq (Finset.sum_congr rfl fun p hp => by rw [(same p hp).2])

theorem Plan.attained (plan : Plan h) :
    Set.InjOn plan.move plan.live ∧
      ∀ p ∈ plan.live, plan.move p ∈ plan.image.starts ∧
        plan.image.cells (plan.move p) = h.cells p := by
  refine ⟨fun _ a _ b eq => plan.injective a b eq,?_⟩
  intro p hp
  obtain ⟨_,row⟩ := plan.layout.written _ (plan.inside hp)
  have moved := plan.row hp row
  exact ⟨moved.start,moved.length.trans row.length.symm⟩

end Compact

end Mettapedia.Machines.TIsa.EquationCompiler.Records
