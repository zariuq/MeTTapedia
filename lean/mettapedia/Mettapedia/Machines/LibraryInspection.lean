module

public import Mettapedia.Machines.InspectionBound
public import Mathlib.Data.Finset.Sort
public import Mettapedia.Logic.TierZero.QMetagraph.Library

/-!
# Sharp frame-read bounds for selective proof libraries

The verifier has the authenticated block directory. Its query may
adapt to previously read frames. A missing frame is a legal input
and prevents acceptance when a required block is in it. A negative
answer here means failure to establish the whole request. In particular
it does not distinguish a missing proof from a refutation.

Each storage unit can contain several declarations or a mutually
recursive block. Premises and declaration dependencies both count for
readback, and repeated occurrences are passed to the supplied checker.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.LibraryInspection

open Mettapedia.Logic.TierZero
open QMetagraph.Library DeclarationSlice ChronologicalClosure
open ReadOnlyQuery ReadOnlyQuery.Inspection
open VariableCells (answer addresses)

variable {D Frame : Type}

private theorem closed_range (bound pc : Nat) (rs : List Row)
    (room : pc + rs.length ≤ bound) (prior : Earlier Row.all pc rs) :
    Closed Row.all (Finset.range bound) pc rs := by
  induction rs generalizing pc with
  | nil => trivial
  | cons r rs ih =>
    rw [List.length_cons] at room
    exact ⟨fun _ i used => Finset.mem_range.mpr ((prior.1 i used).trans (by omega)),
      ih (pc+1) (by omega) prior.2⟩

private theorem present (check : Nat → D → List D → Bool) (load : Nat → Option D)
    (keep : Finset Nat) (pc : Nat) (rs : List Row)
    (ok : verify check load keep pc rs = true) {j : Nat} (wanted : j ∈ keep)
    (lo : pc ≤ j) (hi : j < pc + rs.length) : load j ≠ none := by
  induction rs generalizing pc with
  | nil => simp at hi; omega
  | cons r rs ih =>
    rw [List.length_cons] at hi
    rw [verify] at ok
    by_cases atRow : pc = j
    · subst pc
      intro missing
      simp [wanted, missing] at ok
    · apply ih (pc+1) _ (by omega) (by omega)
      split at ok
      · split at ok
        · exact ((Bool.and_eq_true _ _).mp ok).2
        · contradiction
      · exact ok

theorem required_block (check : Nat → D → List D → Bool) (load : Nat → Option D)
    (rows : List Row) (roots : Finset Nat)
    (ok : accept check load rows roots = true) {i : Nat} (mem : i ∈ blocks rows roots) :
    load i ≠ none := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq, timely_iff] at ok
  have within : roots ⊆ Finset.range rows.length :=
    fun k hk => Finset.mem_range.mpr (ok.1.2 k hk)
  have bound : blocks rows roots ⊆ Finset.range rows.length :=
    (least roots roots Finset.Subset.rfl 0 rows ok.1.1).1.2.2 _ within
      (closed_range _ _ rows (by simp) ok.1.1)
  exact present check load _ _ _ ok.2 mem (Nat.zero_le _) (by simpa using bound mem)

abbrev Data (D : Type) := Nat → Option D

variable [DecidableEq Frame]
  (check : Nat → D → List D → Bool) (address : Nat → Frame)
  (rows : List Row) (roots : Finset Nat)

def frames := (blocks rows roots).image address

def verifyFrames (input : Frame → Data D) :=
  accept check (fun i => input (address i) i) rows roots

theorem enough (input : Frame → Data D) :
    Protects Set.univ (verifyFrames check address rows roots) input (frames address rows roots) := by
  intro next _ agree
  apply selective_exact
  intro i seen
  exact congrFun (agree (address i) (Finset.mem_image_of_mem address seen)) i

/-- Deleting all entries of just this frame invalidates the accepted
request, even when other frames contain repeated copies of the data. -/
theorem critical {input : Frame → Data D} (ok : verifyFrames check address rows roots input)
    (frame : Frame) (used : frame ∈ frames address rows roots) :
    Sensitive Set.univ (verifyFrames check address rows roots) input frame := by
  obtain ⟨i, needed, rfl⟩ := Finset.mem_image.mp used
  refine ⟨Function.update input (address i) (fun _ => none), Set.mem_univ _,
    fun j different => (Function.update_of_ne different _ _).symm, ?_⟩
  intro equal
  have accepted := equal.symm.trans ok
  exact required_block _ _ _ _ accepted needed (by simp)

theorem exact_cut {input : Frame → Data D} (ok : verifyFrames check address rows roots input)
    (probes : Finset Frame) :
    Protects Set.univ (verifyFrames check address rows roots) input probes ↔
      frames address rows roots ⊆ probes := by
  constructor
  · intro cert k mem
    exact required cert (critical check address rows roots ok _ mem)
  · intro sub other legal agree
    exact enough check address rows roots input other legal fun i h => agree i (sub h)

def plan := ((blocks rows roots).sort (· ≤ ·) |>.map address).dedup

theorem plan_exact (k : Frame) : k ∈ plan address rows roots ↔ k ∈ frames address rows roots := by
  simp [plan, frames, Finset.mem_image]

theorem plan_length : (plan address rows roots).length = (frames address rows roots).card := by
  have eq : (plan address rows roots).toFinset = frames address rows roots := by
    ext k
    rw [List.mem_toFinset, plan_exact]
  rw [← eq, List.toFinset_card_of_nodup (by exact List.nodup_dedup _)]

/-- Load each selected frame once into private memory, then run the
ordinary checker with its original order, repeated edges and policy. -/
def query : Program Frame (Data D) Bool :=
  gather (verifyFrames check address rows roots) (fun _ _ => none)
    (plan address rows roots)

theorem correct : Correct Set.univ (verifyFrames check address rows roots)
    (query check address rows roots) := by
  intro input valid
  rw [answer, query, gather_answer]
  symm
  apply enough check address rows roots input _ (Set.mem_univ _)
  intro k hit
  simp [plan_exact, hit]

theorem reads_once (input : Frame → Data D) :
    addresses input (query check address rows roots) = (plan address rows roots) := by
  rw [addresses, query, gather_reads, samples, List.map_map]
  exact List.map_id _

theorem optimal {input : Frame → Data D} (ok : verifyFrames check address rows roots input)
    (other : Program Frame (Data D) Bool)
    (right : Correct Set.univ (verifyFrames check address rows roots) other) :
    (addresses input (query check address rows roots)).length ≤ (addresses input other).length := by
  rw [reads_once, plan_length]
  exact sensitive_lower right (Set.mem_univ _) _ (critical check address rows roots ok)

theorem bytes {input : Frame → Data D} (ok : verifyFrames check address rows roots input)
    (other : Program Frame (Data D) Bool)
    (right : Correct Set.univ (verifyFrames check address rows roots) other) (size : Frame → Nat) :
    (∑ k ∈ frames address rows roots, size k) ≤
      ∑ k ∈ (addresses input other).toFinset, size k := by
  have sub := (exact_cut check address rows roots ok _).mp (reads_protect right (Set.mem_univ _))
  exact Finset.sum_le_sum_of_subset sub

theorem shared_roots (earlier : Earlier Row.all 0 rows) (first second : Finset Nat) :
    frames address rows (first ∪ second) = frames address rows first ∪ frames address rows second := by
  rw [frames, (batch rows earlier first second).1, Finset.image_union]
  rfl

end Mettapedia.Machines.LibraryInspection
