module

public import Mettapedia.GSLT.Dynamics.EpochReclamation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

/-!
# Finite sweep accounting for epoch reclamation

The heap safety theorem tells which epochs may be removed. A finite inventory and a census of
live holders let a sweep remove all such units and bound the remaining charges. An epoch's
charge is the entire allocated unit, including metadata, not the size of the roots pointing
into it. A new allocation window and private storage are separate charges.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.SweepAccounting

open Mettapedia.GSLT.Dynamics.StoreReachability (Reach)

variable {Cell Owner : Type}

/-- A finite representation of precisely the live owners and their epoch obligations. -/
structure Census (heap : Heap Cell Owner) where
  owners : Finset Owner
  epochs : Owner → Finset Nat
  live_exact : ∀ owner, owner ∈ owners ↔ heap.live owner
  held_exact : ∀ owner ∈ owners, ∀ epoch, epoch ∈ epochs owner ↔ heap.holds owner epoch

variable {heap : Heap Cell Owner}

def Census.protected (census : Census heap) : Finset Nat :=
  insert heap.current (census.owners.biUnion census.epochs)

theorem Census.freeable_iff (census : Census heap) (epoch : Nat) :
    heap.Freeable epoch ↔ epoch ∉ census.protected := by
  unfold Heap.Freeable Census.protected
  constructor
  · rintro ⟨old, unheld⟩ member
    rcases Finset.mem_insert.mp member with now | holds
    · exact old now
    · obtain ⟨o, live, held⟩ := Finset.mem_biUnion.mp holds
      exact unheld o ((census.live_exact o).mp live) ((census.held_exact o live epoch).mp held)
  · intro absent
    refine ⟨fun now => absent (Finset.mem_insert.mpr (.inl now)), ?_⟩
    intro owner live held
    have listed := (census.live_exact owner).mpr live
    exact absent (Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨owner, listed, (census.held_exact owner listed epoch).mpr held⟩)))

def Census.kept (census : Census heap) (resident : Finset Nat) : Finset Nat := resident ∩ census.protected

def Census.removed (census : Census heap) (resident : Finset Nat) : Finset Nat := resident \ census.protected

theorem Census.removed_exact (census : Census heap) (resident : Finset Nat) (epoch : Nat) :
    epoch ∈ census.removed resident ↔ epoch ∈ resident ∧ heap.Freeable epoch := by
  simp only [Census.removed, Finset.mem_sdiff, census.freeable_iff]

def sweepEpochs (heap : Heap Cell Owner) : List Nat → Heap Cell Owner
  | [] => heap
  | e :: later => sweepEpochs (heap.free e) later

/-- A completed batch of actual `Heap.free` operations is invisible at the reachable graph. -/
theorem sweepEpochs_safe (heap : Heap Cell Owner) (epochs : List Nat) (wf : heap.WellFormed)
    (safe : ∀ epoch ∈ epochs, heap.Freeable epoch) : (sweepEpochs heap epochs).WellFormed ∧
      ∀ cell, Reach (sweepEpochs heap epochs).store cell ↔ Reach heap.store cell := by
  induction epochs generalizing heap with
  | nil => exact ⟨wf, fun _ => Iff.rfl⟩
  | cons epoch later ih =>
    have tailSafe : ∀ e ∈ later, (heap.free epoch).Freeable e :=
      fun e member => safe e (List.mem_cons_of_mem _ member)
    have ⟨exactHeap, trace⟩ := ih (heap.free epoch) (Heap.free_wellFormed wf epoch) tailSafe
    refine ⟨exactHeap, fun cell => (trace cell).trans ?_⟩
    exact Heap.free_reach_iff wf (safe epoch (List.mem_cons_self ..)) cell

/-- Traverse the supplied allocation inventory, rather than choose an enumeration of a set. -/
def Census.queue (census : Census heap) (resident : List Nat) : List Nat :=
  resident.filter fun epoch => decide (epoch ∉ census.protected)

theorem Census.queue_exact (census : Census heap) (resident : List Nat) (epoch : Nat) :
    epoch ∈ census.queue resident ↔ epoch ∈ resident ∧ heap.Freeable epoch := by
  simp [Census.queue, census.freeable_iff]

theorem Census.queue_distinct (census : Census heap) {resident : List Nat} (distinct : resident.Nodup) :
    (census.queue resident).Nodup := distinct.filter _

/-- The heap after removing all freeable units in the charged inventory. -/
def Census.swept (census : Census heap) (resident : List Nat) : Heap Cell Owner :=
  sweepEpochs heap (census.queue resident)

theorem Census.swept_safe (census : Census heap) (resident : List Nat) (wf : heap.WellFormed) :
    (census.swept resident).WellFormed ∧
      ∀ cell, Reach (census.swept resident).store cell ↔ Reach heap.store cell := by
  apply sweepEpochs_safe heap _ wf
  intro epoch listed
  exact ((census.queue_exact resident epoch).mp listed).2

/-- When the final holder releases a retired unit, the next full sweep drops its charge. -/
theorem Census.released_is_not_kept (census : Census heap) (resident : Finset Nat) (epoch : Nat)
    (old : epoch ≠ heap.current) (released : ∀ owner, heap.live owner → ¬heap.holds owner epoch) :
    epoch ∉ census.kept resident :=
  fun member => (census.freeable_iff epoch).mp ⟨old, released⟩ (Finset.mem_inter.mp member).2

theorem Census.kept_bound (census : Census heap) (resident : Finset Nat) (perHolder : Nat)
    (bounded : ∀ owner ∈ census.owners, (census.epochs owner).card ≤ perHolder) :
    (census.kept resident).card ≤ 1 + census.owners.card * perHolder := by
  have unionBound := Finset.card_biUnion_le_card_mul census.owners census.epochs perHolder bounded
  calc
    (census.kept resident).card ≤ census.protected.card := Finset.card_le_card Finset.inter_subset_right
    _ ≤ (census.owners.biUnion census.epochs).card + 1 := Finset.card_insert_le _ _
    _ ≤ 1 + census.owners.card * perHolder := by omega

/-- The bound is independent of the size of the historical inventory. `unitCharge` includes
metadata. An allocation window between full sweeps and independent private storage may add their
own bounded charges. The bound is conditional on performing a sweep and bounding the obligations,
not on a bound for the number of reachable roots alone. -/
theorem Census.bytes_bound (census : Census heap) (resident : Finset Nat)
    (perHolder maxBytes privateBytes windowBytes : Nat) (unitCharge : Nat → Nat)
    (bounded : ∀ owner ∈ census.owners, (census.epochs owner).card ≤ perHolder)
    (unitBound : ∀ epoch ∈ resident, unitCharge epoch ≤ maxBytes) :
    (∑ epoch ∈ census.kept resident, unitCharge epoch) + privateBytes + windowBytes ≤
      (1 + census.owners.card * perHolder) * maxBytes + privateBytes + windowBytes := by
  have pointwise : (∑ epoch ∈ census.kept resident, unitCharge epoch) ≤
      ∑ _epoch ∈ census.kept resident, maxBytes :=
    Finset.sum_le_sum fun epoch member => unitBound epoch (Finset.mem_inter.mp member).1
  have total : (∑ _epoch ∈ census.kept resident, maxBytes) ≤
      (1 + census.owners.card * perHolder) * maxBytes := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using
      Nat.mul_le_mul_right maxBytes (census.kept_bound resident perHolder bounded)
  exact Nat.add_le_add_right (Nat.add_le_add_right (pointwise.trans total) privateBytes) windowBytes

end Mettapedia.GSLT.Dynamics.EpochReclamation.SweepAccounting
