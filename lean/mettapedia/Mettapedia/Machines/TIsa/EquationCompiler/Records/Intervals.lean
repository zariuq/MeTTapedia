module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Reachable
public import Mettapedia.Machines.CellHeapPacking
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Compacting complete variable-sized records

A marked record retains the host slot immediately before its header
and every field, including duplicate references. Relative order of
retained slots determines the forwarding map. The target address
is the rank of the old one in the set of occupied words. Therefore
a record only needs one forwarding address, at its header.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Compact

open Mettapedia.Machines.CellHeapPacking (rank rank_mono retained_rank_lt_of_lt
  ranks_injective_on_retained)

def span (h : Heap) (p : Nat) := Finset.Ico (p-1) (p+1+(h.cells p).toNat)
def slots (h : Heap) (live : Finset Nat) := live.biUnion (span h)

structure Plan (h : Heap) where
  live : Finset Nat
  inside : live ⊆ h.starts
  layout : Layout h

variable {h : Heap} {p q n : Nat} {s : Finset Nat} (plan : Plan h)

def Plan.words (plan : Plan h) := slots h plan.live
def Plan.move (plan : Plan h) := rank plan.words

theorem Plan.small : plan.words.card ≤ h.used := by
  have within : plan.words ⊆ Finset.range h.used := by
    intro i mem
    obtain ⟨p,kept,here⟩ := Finset.mem_biUnion.mp mem
    obtain ⟨n,row⟩ := plan.layout.written _ (plan.inside kept)
    have last := (Finset.mem_Ico.mp here).2
    rw [row.size] at last
    exact Finset.mem_range.mpr (last.trans_le row.whole)
  exact (Finset.card_le_card within).trans (Finset.card_range h.used).le

theorem rank_next {i : Nat} (inside : i ∈ s) :
    rank s (i+1) = rank s i + 1 := by
  have eq : s.filter (· < i+1) = insert i (s.filter (· < i)) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨mem,lt⟩
      by_cases same : x = i
      · exact .inl same
      · exact .inr ⟨mem,by omega⟩
    · rintro (rfl|⟨mem,lt⟩)
      · exact ⟨inside,Nat.lt_succ_self _⟩
      · exact ⟨mem,by omega⟩
  rw [rank,rank,eq,Finset.card_insert_of_notMem (by simp)]

theorem consecutive (start count : Nat) (all : ∀ i < count, start+i ∈ s) :
    rank s (start+count) = rank s start + count := by
  induction count with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,rank_next (all _ (Nat.lt_succ_self _)),
      ih (fun i hi => all i (by omega)),Nat.add_assoc]

variable {plan}

theorem Plan.retain (mem : p ∈ plan.live) {i : Nat}
    (inside : i ∈ span h p) : i ∈ plan.words :=
  Finset.mem_biUnion.mpr ⟨p,mem,inside⟩

theorem Plan.header (mem : p ∈ plan.live) : p ∈ plan.words :=
  plan.retain mem (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

theorem Plan.metadata (mem : p ∈ plan.live) : p-1 ∈ plan.words :=
  plan.retain mem (Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)

theorem Plan.kept (mem : p ∈ plan.live) (row : Row h p n) (i : Nat) (le : i ≤ n) :
    p + i ∈ plan.words :=
  plan.retain mem (Finset.mem_Ico.mpr ⟨by omega,by rw [row.size];omega⟩)

theorem Plan.linear (mem : p ∈ plan.live) (row : Row h p n) (i : Nat) (le : i ≤ n+1) :
    plan.move (p+i) = plan.move p + i :=
  consecutive _ _ (fun j lt => plan.kept mem row j (by omega))

theorem Plan.host (mem : p ∈ plan.live) : plan.move (p-1) + 1 = plan.move p := by
  have positive := plan.layout.host _ (plan.inside mem)
  rw [move,← rank_next (plan.metadata mem),Nat.sub_add_cancel positive]

theorem Plan.injective (left : p ∈ plan.live) (right : q ∈ plan.live)
    (same : plan.move p = plan.move q) : p = q :=
  ranks_injective_on_retained (plan.header left) (plan.header right) same

theorem Plan.inside_image {i : Nat} (kept : i ∈ plan.words) :
    plan.move i < plan.words.card := by
  have small := retained_rank_lt_of_lt kept (Nat.lt_succ_self i)
  exact small.trans_le (Finset.card_filter_le _ _)

theorem Plan.representable (kept : p ∈ plan.live) : plan.move p < 2^61 :=
  (plan.inside_image (plan.header kept)).trans_le (plan.small.trans h.fits.le)

theorem Plan.last (mem : p ∈ plan.live) (row : Row h p n) :
    plan.move p + 1 + n ≤ plan.words.card := by
  have bound := plan.inside_image (plan.kept mem row n le_rfl)
  rw [plan.linear mem row n (by omega)] at bound
  omega

end Compact

end Mettapedia.Machines.TIsa.EquationCompiler.Records
