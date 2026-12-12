module

public import Mettapedia.Machines.EquationCut
public import Mettapedia.Machines.TIsa.StoreInstructions.WordRegion

/-!
# A cut on a segment of open choices

The logical stack is an oldest-first list of record handles. The arena
has a separate allocation frontier. The holder list accounts for
physical references retained by the continuations outside the stack;
cut does not discharge those references. Reusing a suffix of an arena
is different from dropping a suffix of the stack.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceSegment

open Mettapedia.Machines.EquationCut

universe u
variable {Frame : Type u}

structure Segment (Frame : Type u) where
  records : List Frame
  active : List Nat
  held : List Nat

structure Segment.Valid (seg : Segment Frame) : Prop where
  active : ∀ i ∈ seg.active, i < seg.records.length
  held : ∀ i ∈ seg.held, i < seg.records.length
  ordered : seg.active.Pairwise (· < ·)

/-- The least prefix containing all the listed physical slots. -/
def floor : List Nat → Nat
  | [] => 0
  | first :: rest => max (first+1) (floor rest)

theorem floor_le_iff (slots : List Nat) (width : Nat) :
    floor slots ≤ width ↔ ∀ i ∈ slots, i < width := by
  induction slots with
  | nil => simp [floor]
  | cons first rest ih => simp [floor, ih]

theorem below_floor {slots : List Nat} {i : Nat} (member : i ∈ slots) : i < floor slots :=
  (floor_le_iff _ _).mp le_rfl i member

def activeFloor (seg : Segment Frame) (depth : Nat) : Nat :=
  floor (seg.active.take depth)

def heldFloor (seg : Segment Frame) : Nat := floor seg.held

def reuseFloor (seg : Segment Frame) (depth : Nat) : Nat :=
  max (activeFloor seg depth) (heldFloor seg)

theorem reuse_floor_le_iff (seg : Segment Frame) (depth width : Nat) :
    reuseFloor seg depth ≤ width ↔
      (∀ i ∈ seg.active.take depth, i < width) ∧ (∀ i ∈ seg.held, i < width) := by
  rw [reuseFloor, max_le_iff, activeFloor, heldFloor, floor_le_iff, floor_le_iff]

theorem reuse_inside {seg : Segment Frame} (valid : seg.Valid) (depth : Nat) :
    reuseFloor seg depth ≤ seg.records.length :=
  (reuse_floor_le_iff _ _ _).mpr
    ⟨fun _ member => valid.active _ ((List.take_sublist _ _).subset member), valid.held⟩

/-- This changes the two extents, not the memory of their retained
records. The prefix of the arena that can still be named remains. -/
def cut (seg : Segment Frame) (depth : Nat) : Segment Frame :=
  ⟨seg.records.take (reuseFloor seg depth), seg.active.take depth, seg.held⟩

theorem retained_length {seg : Segment Frame} (valid : seg.Valid) (depth : Nat) :
    (cut seg depth).records.length = reuseFloor seg depth := by
  simp [cut, Nat.min_eq_left (reuse_inside valid depth)]

theorem kept_handle {seg : Segment Frame} (depth : Nat) {i : Nat}
    (kept : i ∈ seg.active.take depth ∨ i ∈ seg.held) :
    i < reuseFloor seg depth := by
  obtain ⟨active, held⟩ := (reuse_floor_le_iff seg depth (reuseFloor seg depth)).mp le_rfl
  exact kept.elim (active i) (held i)

theorem cut_valid {seg : Segment Frame} (valid : seg.Valid) (depth : Nat) : (cut seg depth).Valid := by
  refine ⟨?_, ?_, valid.ordered.sublist (List.take_sublist _ _)⟩
  · intro i here
    rw [retained_length valid]
    exact kept_handle depth (Or.inl here)
  · intro i here
    rw [retained_length valid]
    exact kept_handle depth (Or.inr here)

theorem same_record {seg : Segment Frame} {depth i : Nat}
    (retained : i < reuseFloor seg depth) :
    (cut seg depth).records[i]? = seg.records[i]? := by
  simp [cut, retained]

theorem held_read_unchanged {seg : Segment Frame} (depth : Nat) {i : Nat}
    (holder : i ∈ seg.held) :
    (cut seg depth).records[i]? = seg.records[i]? :=
  same_record (kept_handle depth (Or.inr holder))

/-- Allocating in the reclaimed suffix cannot hit an active or held
handle. No proof of deadness is inferred from logical truncation alone. -/
theorem reusable_unheld {seg : Segment Frame} (depth : Nat) {i : Nat}
    (reusable : reuseFloor seg depth ≤ i) : i ∉ seg.held ∧ i ∉ seg.active.take depth :=
  ⟨fun held => Nat.not_lt_of_ge reusable (kept_handle depth (Or.inr held)),
    fun active => Nat.not_lt_of_ge reusable (kept_handle depth (Or.inl active))⟩

/-- Source choices have their newest frame first. -/
def view (seg : Segment Frame) : List Frame :=
  (seg.active.filterMap (fun i => seg.records[i]?)).reverse

private theorem map_take_owned (records : List Frame) (slots : List Nat) (n : Nat)
    (resident : ∀ i ∈ slots, i < records.length) :
    ((slots.take n).filterMap fun i => records[i]?) = (slots.filterMap fun i => records[i]?).take n := by
  induction slots generalizing n with
  | nil => simp
  | cons first rest ih =>
    cases n with
    | zero => simp
    | succ n =>
      have old := resident first List.mem_cons_self
      simp only [List.take_succ_cons, List.filterMap_cons, List.getElem?_eq_getElem old]
      simp only [List.cons.injEq, true_and]
      exact ih n (fun i member => resident i (List.mem_cons_of_mem _ member))

theorem view_cut {seg : Segment Frame} (valid : seg.Valid) (depth : Nat) :
    view (cut seg depth) = trunc depth (view seg) := by
  unfold view
  have before : ((cut seg depth).active.filterMap fun i => (cut seg depth).records[i]?) =
      ((seg.active.take depth).filterMap fun i => seg.records[i]?) := by
    change ((seg.active.take depth).filterMap _) = _
    apply List.filterMap_congr
    intro i member
    exact same_record (kept_handle depth (Or.inl member))
  rw [before, map_take_owned _ _ _ valid.active]
  simp [trunc, Mettapedia.Machines.ScopedCommit.retainBottom, List.reverse_take]

/-- A new choice opens at the actual arena end, with one fresh handle. -/
def push (seg : Segment Frame) (frame : Frame) : Segment Frame :=
  ⟨seg.records ++ [frame], seg.active ++ [seg.records.length], seg.held⟩

theorem push_valid {seg : Segment Frame} (valid : seg.Valid) (frame : Frame) : (push seg frame).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro i member
    change i ∈ seg.active ++ [seg.records.length] at member
    rcases List.mem_append.mp member with old | new
    · have bound := valid.active i old
      simp [push]; omega
    · obtain rfl := List.mem_singleton.mp new
      simp [push]
  · intro i member
    have bound := valid.held i member
    simp [push]; omega
  · exact List.pairwise_append.mpr ⟨valid.ordered, by simp,
      by intro i old j latest; obtain rfl := List.mem_singleton.mp latest; exact valid.active i old⟩

theorem push_view {seg : Segment Frame} (valid : seg.Valid) (frame : Frame) :
    view (push seg frame) = frame :: view seg := by
  unfold view
  change ((seg.active ++ [seg.records.length]).filterMap fun i => (seg.records ++ [frame])[i]?).reverse = _
  rw [List.filterMap_append, List.reverse_append]
  have same : (seg.active.filterMap (fun i => (seg.records ++ [frame])[i]?)) =
      seg.active.filterMap (fun i => seg.records[i]?) := by
    apply List.filterMap_congr
    intro i live
    rw [List.getElem?_append_left (valid.active i live)]
  simp [same]

theorem push_after_cut {seg : Segment Frame} (valid : seg.Valid) (depth : Nat) (frame : Frame) :
    view (push (cut seg depth) frame) = frame :: trunc depth (view seg) ∧
      reuseFloor seg depth ∉ seg.held := by
  exact ⟨(push_view (cut_valid valid depth) frame).trans (congrArg (frame :: ·) (view_cut valid depth)),
    (reusable_unheld depth le_rfl).1⟩

/-! ## The actual equation-machine transition -/

theorem equation_cut_exact {Local : Type u} (P : EquationCut.Program Local)
    {seg : Segment (EquationCut.Frame Local)} (valid : seg.Valid)
    (fuel depth : Nat) (k : EquationCut.Body Local) (locals : Local) (rets : List (EquationCut.Ret Local)) :
    EquationCut.step P ⟨some ⟨fuel, .cut k, locals, depth, rets⟩, view seg⟩ =
      (none, ⟨some ⟨fuel, k, locals, depth, rets⟩, view (cut seg depth)⟩) := by
  rw [view_cut valid]
  rfl

theorem expanded_cut_exact {Source : Type*} {seg : Segment Frame} (valid : seg.Valid)
    (expand : Source → List Frame) (source : List Source) (depth : Nat)
    (represented : view seg = source.flatMap expand) :
    view (cut seg (expandedBarrier expand depth source)) = (trunc depth source).flatMap expand := by
  rw [view_cut valid, represented, trunc_expanded]

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceSegment
