module

public import Mettapedia.GSLT.Coordination.Dispatch

/-!
# Latency and work of two competing requests

The first evaluation starts at zero and takes a ticks. The second arrives
at gap and takes b ticks. A worker assigned to one evaluation supplies one
unit of work per tick. The two speculative evaluations have separate
workers. Decision and publication are instantaneous in this cost model.

First compare dispatch policies on the same readiness times. Then vary a
separate implementation choice. A reservation can defer the rival's
evaluation altogether, or both can evaluate speculatively while respecting
the same publication order.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Dispatch.Timing

def pair (gap a b : ℕ) (accept : Bool) : ℕ → Job Bool
  | 0 => ⟨0,some (a,accept),false⟩
  | _ => ⟨gap,some (b,true),true⟩

abbrev pool : Finset ℕ := {0,1}

def overlap (shared : Bool) (_ _ : Bool) : Prop := shared = true

instance (s : Bool) : DecidableRel (overlap s) := fun _ _ => inferInstanceAs (Decidable (s = true))

variable (gap a b t : ℕ)

theorem arrived :
    Pick .arrival (pair gap a b true) (overlap true) t pool 0 ↔ a ≤ t := by
  rw [arrival_pick,arrival_iff]
  simp [pool,Job.Ready,Job.Active,Job.status,Job.bound,pair,key,Prod.Lex.toLex_le_toLex]
  omega

theorem order (j : ℕ) (hj : j ∈ pool) :
    key .ready (pair gap a b true) j =
      toLex ((if j = 0 then a else gap + b),j) := by
  simp [pool] at hj
  rcases hj with rfl|rfl <;> simp [key,pair,Job.bound]

theorem ready_left :
    Pick .ready (pair gap a b true) (overlap true) t pool 0 ↔
      a ≤ t ∧ a ≤ gap + b := by
  let work := pair gap a b true
  have left : Can .ready work (overlap true) t pool 0 ↔ a ≤ t := by
    rw [ready_iff]
    simp [work,Job.Ready,Job.status,Job.bound,pair,pool]
  have right : Can .ready work (overlap true) t pool 1 ↔ gap + b ≤ t := by
    rw [ready_iff]
    simp [work,Job.Ready,Job.status,Job.bound,pair,pool]
  have cmp : key .ready work 0 ≤ key .ready work 1 ↔ a ≤ gap + b := by
    simp [key,work,pair,Job.bound,Prod.Lex.toLex_le_toLex]
    omega
  constructor
  · intro choice
    have le := left.mp choice.1
    refine ⟨le,?_⟩
    by_cases h : gap + b ≤ t
    · exact cmp.mp (choice.2 1 (right.mpr h))
    · omega
  · rintro ⟨live,le⟩
    refine ⟨left.mpr live,fun i hi => ?_⟩
    have mem := hi.1
    simp [pool] at mem
    rcases mem with rfl|rfl
    · exact le_rfl
    · exact cmp.mpr le

theorem ready_right :
    Pick .ready (pair gap a b true) (overlap true) t pool 1 ↔
      gap + b ≤ t ∧ gap + b < a := by
  let work := pair gap a b true
  have right : Can .ready work (overlap true) t pool 1 ↔ gap + b ≤ t := by
    rw [ready_iff]
    simp [work,Job.Ready,Job.status,Job.bound,pair,pool]
  constructor
  · intro choice
    have le := right.mp choice.1
    refine ⟨le,?_⟩
    by_contra slow
    have earlier := (ready_left gap a b t).mpr ⟨by omega,by omega⟩
    exact (by decide : (0 : ℕ) ≠ 1) (earlier.unique choice)
  · rintro ⟨live,le⟩
    refine ⟨right.mpr live,fun i hi => ?_⟩
    have mem := hi.1
    simp [pool] at mem
    rcases mem with rfl|rfl
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by simpa [work,pair,Job.bound] using le))
    · exact le_rfl

/-- This is the first dispatch opportunity at an otherwise untouched
cut. It counts neither later validation nor any queue management time. -/
theorem first_ready :
    (∃ i, Pick .ready (pair gap a b true) (overlap true) t pool i) ↔
      min a (gap+b) ≤ t := by
  constructor
  · rintro ⟨i,h⟩
    have mem := h.1.1
    simp [pool] at mem
    rcases mem with rfl|rfl
    · exact le_trans (min_le_left _ _) ((ready_left ..).mp h).1
    · exact le_trans (min_le_right _ _) ((ready_right ..).mp h).1
  · intro h
    rcases le_or_gt a (gap+b) with l|r
    · exact ⟨0,(ready_left ..).mpr ⟨by omega,l⟩⟩
    · exact ⟨1,(ready_right ..).mpr ⟨by omega,r⟩⟩

theorem reservation :
    Pick .reserve (pair gap a b true) (overlap true) t pool 0 ↔ a ≤ t := by
  refine ⟨fun h => ?_,fun le => arrival_reserves ((arrived ..).mpr le)⟩
  have h0 := h.1.2.1
  simpa [Job.Ready,pair,Job.status,Job.bound] using h0

theorem release_after_failure :
    Pick .reserve (pair gap a b false) (overlap true) t pool 1 ↔
      max a (gap+b) ≤ t := by
  let w := pair gap a b false
  have notReady : ¬ (w 0).Ready t := by
    simp [w,pair,Job.Ready,Job.status,Job.bound]
  have active : (w 0).Active t ↔ t < a := by
    simp [w,pair,Job.Active,Job.status,Job.bound]
  have right : (w 1).Ready t ↔ gap+b ≤ t := by
    simp [w,pair,Job.Ready,Job.status,Job.bound]
  have lt : key .reserve w 0 < key .reserve w 1 := by
    simp [key,w,pair,Prod.Lex.toLex_lt_toLex]; omega
  constructor
  · intro pick
    have no : ¬ (w 0).Active t :=
      fun h => pick.1.2.2 0 (by decide) h lt rfl
    rw [active] at no
    exact max_le (by omega) (right.mp pick.1.2.1)
  · intro le
    rw [max_le_iff] at le
    refine ⟨⟨by decide,right.mpr le.2,?_⟩,?_⟩
    · intro i mem h earlier
      simp [pool] at mem
      rcases mem with rfl|rfl
      · exact (Nat.not_lt.mpr le.1 (active.mp h)).elim
      · exact (lt_irrefl _ earlier).elim
    · intro i h
      have mem := h.1
      simp [pool] at mem
      rcases mem with rfl|rfl
      · exact (notReady h.2.1).elim
      · exact le_rfl

/-- Consumed work by a wall clock cut, for the two eager workers. -/
def work (gap a b horizon : ℕ) : ℕ := min horizon a + min (horizon-gap) b

def useful (gap a b : ℕ) : ℕ := if a ≤ gap+b then a else b

theorem cancellation :
    work gap a b (min a (gap+b)) =
      useful gap a b + (if a ≤ gap+b then a-gap else gap+b) := by
  unfold work useful
  split <;> omega

theorem finish_both (h : max a (gap+b) ≤ t) : work gap a b t = a+b := by
  unfold work
  omega

theorem rejection_penalty :
    max a gap + b = max a (gap+b) + min (a-gap) b := by omega

theorem overtaking_cost (wins : gap+b < a) :
    min a (gap+b) < a ∧ work gap a b (min a (gap+b)) = b + (gap+b) := by
  unfold work
  omega

end Mettapedia.GSLT.Coordination.Dispatch.Timing
