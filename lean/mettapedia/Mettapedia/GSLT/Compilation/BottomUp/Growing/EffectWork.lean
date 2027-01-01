module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.EffectRows
public import Mettapedia.Machines.ResourceTraceWork

/-!
# Computing the affected effects on a finite graph

The old store supplies a materialized reverse index. The first worklist
starts at the changed heads. The second runs on the affected subgraph
with new seeds, including contributions entering from outside it.
The count concerns the worklist expansions and distinct edge visits.
It excludes constructing the adjacency lists, checking the boundary,
and the cost of the representation of sets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Effects.Finite

open Mettapedia.GSLT.Dynamics.StoreReachability (Store Reach)
open Mettapedia.Machines.ResourceOwnership (Cell Heap Roots Live)
open Mettapedia.Machines.ResourceOwnership.TraceWork

variable {H : Type} [LinearOrder H] [Fintype H]

structure Network (H : Type) where
  seed : Finset H
  callers : H → Finset H

def Network.store (g : Network H) : Store H where
  root i := i ∈ g.seed
  pointsTo i j := j ∈ g.callers i

/-- Only references determine propagation. The cell records the
vertex whose callers it enumerates. -/
def cells (g : Network H) : Heap H H where
  allocated := Finset.univ
  lookup i := some ⟨i,g.callers i,(g.callers i).card⟩
  allocated_iff := by intro i; simp
  closed := by intro _ _ _ _ _;exact Finset.mem_univ _

def starts (g : Network H) : Roots H H := g.seed.image (fun i => (i,i))

def scan (g : Network H) := trace (cells g) (starts g)
def marked (g : Network H) := (scan g).expanded.toFinset

theorem reached (g : Network H) (i : H) :
    i ∈ marked g ↔ Reach g.store i := by
  rw [marked,scan,List.mem_toFinset,trace_expanded_iff_live]
  constructor
  · intro live
    induction live with
    | root h =>
      apply Reach.root
      simpa [Network.store, Mettapedia.Machines.ResourceOwnership.rootAddresses,starts,
        Finset.image_image,Function.comp_def] using h.2
    | step _ edge ih =>
      apply Reach.step ih
      obtain ⟨c,fetch,member⟩ := edge
      obtain rfl := Option.some.inj fetch
      exact member
  · intro h
    induction h with
    | @root i hit =>
      apply Reach.root
      refine ⟨Finset.mem_univ _,?_⟩
      exact Finset.mem_image.mpr ⟨(i,i),Finset.mem_image.mpr ⟨i,hit,rfl⟩,rfl⟩
    | @step i j _ edge ih =>
      exact Reach.step ih ⟨⟨i,g.callers i,(g.callers i).card⟩,rfl,edge⟩

theorem work (g : Network H) :
    (scan g).expanded.Nodup ∧ (scan g).expanded.length = (marked g).card ∧
      (scan g).edgeVisits = ∑ i ∈ marked g, (g.callers i).card := by
  have once := trace_expanded_nodup (cells g) (starts g)
  refine ⟨once,(List.toFinset_card_of_nodup once).symm,?_⟩
  rw [scan,trace_edge_count,marked,scan,trace_expanded_toFinset]
  simp [successors,cells]

def region (g : Network H) (edited : Finset H) : Finset H :=
  marked {g with seed := edited}

theorem inside (old : Network H) (edited : Finset H) (i : H) :
    i ∈ region old edited ↔ affected old.store (· ∈ edited) i :=
  reached {old with seed := edited} i

def subgraph (now : Network H) (used : H → Finset H)
    (dirty saved : Finset H) : Network H where
  seed := dirty.filter fun i => i ∈ now.seed ∨
    ∃ j ∈ used i, j ∉ dirty ∧ j ∈ saved
  callers j := if j ∈ dirty then now.callers j ∩ dirty else ∅

/-- The order inside the frontier can be arbitrary. The previously
saved effects outside the affected region enter only at its boundary. -/
def refresh (old now : Network H) (used : H → Finset H)
    (edited saved : Finset H) : Finset H :=
  let dirty := region old edited
  (saved \ dirty) ∪ marked (subgraph now used dirty saved)

variable {old now : Network H} {used : H → Finset H} {edited : Finset H}

/-- The forward and reverse indexes describe the same current calls. -/
def Transpose (now : Network H) (used : H → Finset H) :=
  ∀ i j, j ∈ used i ↔ i ∈ now.callers j

theorem subgraph_eq (correct : Transpose now used) :
    (subgraph now used (region old edited) (marked old)).store =
      repair old.store now.store (· ∈ edited) := by
  unfold Network.store repair
  congr 1
  · funext i j
    apply propext
    change j ∈ (if i ∈ region old edited then now.callers i ∩ region old edited else ∅) ↔
      affected old.store (· ∈ edited) i ∧ affected old.store (· ∈ edited) j ∧ j ∈ now.callers i
    rw [← inside,← inside]
    split <;> simp_all [and_comm]
  · funext i
    apply propext
    change i ∈ ((region old edited).filter fun h => h ∈ now.seed ∨
      ∃ j ∈ used h, j ∉ region old edited ∧ j ∈ marked old) ↔
      affected old.store (· ∈ edited) i ∧ (i ∈ now.seed ∨
        ∃ j, ¬affected old.store (· ∈ edited) j ∧ Reach old.store j ∧ i ∈ now.callers j)
    simp only [Finset.mem_filter,inside,reached,correct i]
    apply and_congr_right
    intro _
    apply or_congr_right
    apply exists_congr
    intro j
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

theorem exact_result (correct : Transpose now used)
    (edit : Edit old.store now.store (· ∈ edited)) :
    refresh old now used edited (marked old) = marked now := by
  ext i
  rw [refresh,Finset.mem_union,Finset.mem_sdiff,inside,reached,reached,reached,
    subgraph_eq correct,restore edit]
  exact ⟨fun h => h.elim (fun p => .inr p.symm) .inl,
    fun h => h.elim .inr (fun p => .inl p.symm)⟩


/-- The second pass expands only vertices reached by the first one.
In particular, no old caller outside the affected region is rescanned. -/
theorem limited (correct : Transpose now used)
    (edit : Edit old.store now.store (· ∈ edited)) :
    marked (subgraph now used (region old edited) (marked old)) ⊆ region old edited := by
  intro i hit
  rw [reached,subgraph_eq correct,repaired edit] at hit
  exact (inside old edited i).mpr hit.1

theorem two_passes (correct : Transpose now used)
    (edit : Edit old.store now.store (· ∈ edited)) :
    let first := {old with seed := edited}
    let second := subgraph now used (region old edited) (marked old)
    (scan first).expanded.length + (scan second).expanded.length ≤
      2 * (region old edited).card := by
  intro a b
  have bound : (marked b).card ≤ (region old edited).card :=
    Finset.card_le_card (limited correct edit)
  rw [(work a).2.1,(work b).2.1]
  change (region old edited).card + (marked b).card ≤ _
  omega

/-- Count distinct reverse edges traversed. The second pass examines at
most the current edges leaving affected heads. -/
theorem visits (correct : Transpose now used)
    (edit : Edit old.store now.store (· ∈ edited)) :
    let first := {old with seed := edited}
    let second := subgraph now used (region old edited) (marked old)
    (scan first).edgeVisits + (scan second).edgeVisits ≤
      ∑ i ∈ region old edited, ((old.callers i).card + (now.callers i).card) := by
  intro a b
  rw [(work a).2.2,(work b).2.2,Finset.sum_add_distrib]
  apply Nat.add_le_add (Nat.le_refl _)
  have subset : marked b ⊆ region old edited := limited correct edit
  calc
    _ ≤ ∑ i ∈ marked b, (now.callers i).card := by
      apply Finset.sum_le_sum
      intro i hit
      have inside := subset hit
      simp only [b,subgraph,inside,ite_true]
      exact Finset.card_le_card Finset.inter_subset_left
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)

end Effects.Finite

end Mettapedia.GSLT.Compilation.BottomUp.Growing
