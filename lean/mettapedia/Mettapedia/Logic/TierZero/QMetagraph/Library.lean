module

public import Mettapedia.Logic.TierZero.DeclarationSlice
public import Mathlib.Data.Finset.Union

/-!
# Sharing library reads across independently checked proofs

Rows are declaration blocks. A mutually recursive block has one address.
Its dependencies include every signature, conversion and environment
observation on which replay relies. A premise is also a dependency, but
only premise edges propagate the foundational grade. Block identifiers
are logical addresses, independent of physical frame layout.

Selection is relative to an authenticated catalogue with explicit reads.
A selected validation neither establishes catalogue completeness nor
reports on unread blocks.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph.Library

open ChronologicalClosure DeclarationSlice

private theorem closed_union {α : Type*} (parents : α → List Nat)
    (a b : Finset Nat) (pc : Nat) (rows : List α)
    (ha : Closed parents a pc rows) (hb : Closed parents b pc rows) :
    Closed parents (a ∪ b) pc rows := by
  induction rows generalizing pc with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨?_,ih _ ha.2 hb.2⟩
    intro m i mem
    rcases Finset.mem_union.mp m with h | h
    · exact Finset.mem_union_left _ (ha.1 h i mem)
    · exact Finset.mem_union_right _ (hb.1 h i mem)

theorem live_union {α : Type*} (parents : α → List Nat) (a b : Finset Nat)
    (pc : Nat) (rows : List α) (early : Earlier parents pc rows) :
    live parents (a ∪ b) pc rows = live parents a pc rows ∪ live parents b pc rows := by
  obtain ⟨xa, ca, la⟩ := least_closed parents a pc rows early
  obtain ⟨xb, cb, lb⟩ := least_closed parents b pc rows early
  obtain ⟨xab, cab, lab⟩ := least_closed parents (a ∪ b) pc rows early
  exact Finset.Subset.antisymm
    (lab _ (Finset.union_subset_union xa xb) (closed_union _ _ _ _ _ ca cb))
    (Finset.union_subset (la _ (Finset.Subset.trans Finset.subset_union_left xab) cab)
      (lb _ (Finset.Subset.trans Finset.subset_union_right xab) cab))

abbrev blocks (rows : List Row) (roots : Finset Nat) := (mark roots roots 0 rows).1
abbrev logical (rows : List Row) (roots : Finset Nat) := (mark roots roots 0 rows).2

theorem batch (rows : List Row) (early : Earlier Row.all 0 rows) (a b : Finset Nat) :
    blocks rows (a ∪ b) = blocks rows a ∪ blocks rows b ∧
    logical rows (a ∪ b) = logical rows a ∪ logical rows b := by
  have earlier (pc : Nat) (rs : List Row) (h : Earlier Row.all pc rs) :
      Earlier Row.premises pc rs := by
    induction rs generalizing pc with
    | nil => trivial
    | cons r rest ih =>
      exact ⟨fun i m => h.1 i (List.mem_append_left _ m), ih _ h.2⟩
  have spec (s : Finset Nat) := mark_spec s s Finset.Subset.rfl 0 rows
  exact ⟨by simp only [blocks, (spec _).1, live_union _ _ _ _ _ early],
    by simp only [logical, (spec _).2.1, live_union _ _ _ _ _ (earlier _ _ early)]⟩

variable {P : Type*} [DecidableEq P]

/-- Classify a submitted proof by its actual declared logical ancestors. -/
def grade (uses : Nat → Finset P) (rows : List Row) (roots : Finset Nat) :=
  (logical rows roots).biUnion uses

theorem admitted_iff (uses : Nat → Finset P) (rows : List Row)
    (roots : Finset Nat) (budget : Finset P) :
    grade uses rows roots ⊆ budget ↔ ∀ i ∈ logical rows roots, uses i ⊆ budget := by
  simp only [grade, Finset.biUnion_subset_iff_forall_subset]

theorem grade_batch (uses : Nat → Finset P) (rows : List Row)
    (early : Earlier Row.all 0 rows) (a b : Finset Nat) :
    grade uses rows (a ∪ b) = grade uses rows a ∪ grade uses rows b := by
  ext p
  simp only [grade, (batch rows early a b).2, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨i,hi,h⟩
    exact hi.elim (fun h' => .inl ⟨i,h',h⟩) (fun h' => .inr ⟨i,h',h⟩)
  · rintro (⟨i,hi,h⟩ | ⟨i,hi,h⟩)
    · exact ⟨i,.inl hi,h⟩
    · exact ⟨i,.inr hi,h⟩

variable {D : Type*}

/-- Read exactly the selected rows and their ordered operand values.
A block checker sees the full block and each declared input, including
repeated occurrences. Missing data fails even for an unused operand. -/
def verify (check : Nat → D → List D → Bool) (load : Nat → Option D)
    (keep : Finset Nat) (pc : Nat) : List Row → Bool
  | [] => true
  | r :: rs =>
    let next := verify check load keep (pc+1) rs
    if pc ∈ keep then
      match load pc, r.all.mapM load with
      | some block, some args => check pc block args && next
      | _, _ => false
    else next

private theorem read_args (before after : Nat → Option D) (args : List Nat)
    (same : ∀ i ∈ args, before i = after i) :
    args.mapM before = args.mapM after := by
  induction args with
  | nil => rfl
  | cons i is ih =>
    simp only [List.mapM_cons, same i List.mem_cons_self,
      ih (fun j m => same j (List.mem_cons_of_mem _ m))]

theorem verify_local (check : Nat → D → List D → Bool)
    (before after : Nat → Option D) (keep : Finset Nat) (pc : Nat) (rows : List Row)
    (closed : Closed Row.all keep pc rows)
    (same : ∀ i ∈ keep, before i = after i) :
    verify check before keep pc rows = verify check after keep pc rows := by
  induction rows generalizing pc with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : pc ∈ keep
    · simp only [verify, h, ↓reduceIte, ih _ closed.2, same pc h,
        read_args before after r.all (fun i m => same i (closed.1 h i m))]
    · simp only [verify, h, ↓reduceIte, ih _ closed.2]

/-- Refuse out-of-range requests before examining any selected evidence. -/
def accept (check : Nat → D → List D → Bool) (load : Nat → Option D)
    (rows : List Row) (roots : Finset Nat) : Bool :=
  timely 0 rows && decide (∀ i ∈ roots, i < rows.length) &&
    verify check load (blocks rows roots) 0 rows

theorem selective_exact (check : Nat → D → List D → Bool)
    (before after : Nat → Option D) (rows : List Row) (roots : Finset Nat)
    (same : ∀ i ∈ blocks rows roots, before i = after i) :
    accept check before rows roots = accept check after rows roots := by
  cases h : timely 0 rows with
  | false => simp [accept,h]
  | true =>
    have closed := (least roots roots Finset.Subset.rfl 0 rows ((timely_iff _ _).mp h)).1.2.1
    exact congrArg (fun ok => timely 0 rows && decide (∀ i ∈ roots, i < rows.length) && ok)
      (verify_local check before after _ _ _ closed same)

end Mettapedia.Logic.TierZero.QMetagraph.Library
