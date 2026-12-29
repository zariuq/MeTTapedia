module

public import Mettapedia.Languages.C11.ObjectLayout
public import Mettapedia.Machines.ArenaHeldResources

/-!
# Uniform allocations and resource recovery

A uniform arena keeps one kind of cell per allocation. Only the active
prefix of a block counts. A reset can leave arbitrary bytes after it.
Reusing a cell changes its value, not its occurrence.

The geometry test decides whether all prefixes can be divided into
complete strides and account for the reported live byte count. The
owner still has to establish a representation at the cell addresses.
Under that invariant a scan recovers exactly the active cells. With
an accurate count of owned external values it may stop early.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.UniformArena

open Mettapedia.Languages.C11.ObjectLayout
open Mettapedia.Machines.ArenaHeldResources (logHolds)

variable {α R : Type} {size limit step total : Nat}

/-- The size of an array is rounded once, after multiplication. -/
def allocation (limit alignment count width : Nat) : Option Nat :=
  if 0 < count ∧ 0 < width ∧ count ≤ limit / width ∧
      count * width ≤ limit - (alignment - 1) then
    some (roundUp (count * width) alignment)
  else none

/-- On a machine whose addressable extent is an integral number of
alignment units, checking the padding bound is exact. -/
theorem padding {a : Nat} (positive : 0 < a) (whole : a ∣ limit + 1) :
    size ≤ limit - (a - 1) ↔ roundUp size a ≤ limit := by
  have fits := Nat.le_of_dvd (by omega) whole
  have eq : limit - (a - 1) = limit + 1 - a := by omega
  constructor
  · intro space
    have aligned : a ∣ limit - (a - 1) := eq.symm ▸ Nat.dvd_sub whole (dvd_refl _)
    exact (roundUp_le _ _ _ positive aligned space).trans (Nat.sub_le _ _)
  · intro ok
    have gap := Nat.dvd_sub whole (roundUp_aligned size a)
    have := Nat.le_of_dvd (by omega) gap
    have := roundUp_ge size a positive
    omega

theorem allocation_iff {a n width : Nat} (positive : 0 < a) (whole : a ∣ limit + 1) :
    allocation limit a n width = some size ↔
      0 < n ∧ 0 < width ∧ size = roundUp (n * width) a ∧ size ≤ limit := by
  unfold allocation
  simp only [padding positive whole]
  split
  · rename_i h
    exact ⟨fun eq => ⟨h.1, h.2.1, (Option.some.inj eq).symm, by rw [← Option.some.inj eq]; exact h.2.2.2⟩,
      fun ok => congrArg some ok.2.2.1.symm⟩
  · rename_i no
    refine iff_of_false (by nofun) ?_
    rintro ⟨nPos, wPos, rfl, fits⟩
    exact no ⟨nPos, wPos, (Nat.le_div_iff_mul_le wPos).mpr
      ((roundUp_ge _ _ positive).trans fits), fits⟩

/-- Storage beyond the used prefix is deliberately unconstrained. -/
structure Block (α : Type) where
  capacity : Nat
  used : Nat
  slot : Nat → Option α

def valid (step : Nat) : Nat → List (Block α) → Bool
  | left, [] => left == 0
  | left, b :: bs => decide (b.used ≤ b.capacity ∧ b.used ≤ left ∧ step ∣ b.used) &&
      valid step (left - b.used) bs

theorem valid_iff {bs : List (Block α)} :
    valid step total bs = true ↔
      total = (bs.map Block.used).sum ∧ ∀ b ∈ bs, b.used ≤ b.capacity ∧ step ∣ b.used := by
  induction bs generalizing total with
  | nil => simp [valid]
  | cons b bs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons,
      List.forall_mem_cons]
    constructor
    · rintro ⟨⟨capacity, inside, alignment⟩, rest, more⟩
      exact ⟨by omega, ⟨capacity, alignment⟩, more⟩
    · rintro ⟨eq, ⟨capacity, alignment⟩, more⟩
      exact ⟨⟨capacity, by omega, alignment⟩, by omega, more⟩

def row (step : Nat) (b : Block α) : Nat → Nat → Option (List α)
  | _, 0 => some []
  | offset, n + 1 => do
    let x ← b.slot offset
    return x :: (← row step b (offset + step) n)

def scan (step : Nat) : List (Block α) → Option (List α)
  | [] => some []
  | b :: bs => do
    let xs ← row step b 0 (b.used / step)
    return xs ++ (← scan step bs)

def read (step total : Nat) (bs : List (Block α)) : Option (List α) :=
  if 0 < step ∧ valid step total bs then scan step bs else none

/-- A cell is recoverable at its own byte address. This is stronger
than a claim about total size or alignment alone. -/
structure Stores (step : Nat) (b : Block α) (xs : List α) : Prop where
  space : b.used ≤ b.capacity
  exactSize : b.used = xs.length * step
  atCell : ∀ i < xs.length, b.slot (i * step) = xs[i]?

theorem row_exact {b : Block α} {xs : List α} {offset : Nat}
    (stored : ∀ i < xs.length, b.slot (offset + i * step) = xs[i]?) :
    row step b offset xs.length = some xs := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    have first := stored 0 (by simp)
    simp only [Nat.zero_mul, Nat.add_zero, List.getElem?_cons_zero] at first
    have rest := ih (offset := offset + step) (by
      intro i lt
      have atNext := stored (i+1) (Nat.succ_lt_succ lt)
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm _ step, ← Nat.add_assoc] at atNext
      exact atNext)
    rw [List.length_cons, row, first]
    simp only [Option.bind_eq_bind, Option.bind_some, rest, Option.pure_def]

theorem Stores.row {b : Block α} {xs : List α} (stored : Stores step b xs)
    (positive : 0 < step) : row step b 0 (b.used / step) = some xs := by
  rw [stored.exactSize, Nat.mul_div_cancel _ positive]
  apply row_exact
  simpa only [Nat.zero_add] using stored.atCell

theorem scan_exact {bs : List (Block α)} {chunks : List (List α)}
    (stored : List.Forall₂ (Stores step) bs chunks) (positive : 0 < step) :
    scan step bs = some chunks.flatten := by
  induction stored with
  | nil => rfl
  | cons h _ ih => simp [scan, h.row positive, ih]

theorem read_exact {bs : List (Block α)} {chunks : List (List α)}
    (stored : List.Forall₂ (Stores step) bs chunks) (positive : 0 < step) :
    read step total bs = some chunks.flatten ↔ total = chunks.flatten.length * step := by
  have exactSize : (bs.map Block.used).sum = chunks.flatten.length * step ∧
      ∀ b ∈ bs, b.used ≤ b.capacity ∧ step ∣ b.used := by
    induction stored with
    | nil => simp
    | cons h _ ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, Nat.add_mul,
        List.forall_mem_cons]
      exact ⟨by rw [h.exactSize, ih.1], ⟨h.space, h.exactSize.symm ▸ dvd_mul_left _ _⟩, ih.2⟩
  unfold read
  split
  · rename_i h
    exact iff_of_true (scan_exact stored positive) ((valid_iff.mp h.2).1.trans exactSize.1)
  · rename_i h
    exact iff_of_false (by nofun) (fun eq =>
      h ⟨positive, valid_iff.mpr ⟨eq.trans exactSize.1.symm, exactSize.2⟩⟩)


/-- Reset can leave old values in storage. None is observed beyond
the shortened prefix. -/
theorem Stores.reset {b : Block α} {xs : List α} (stored : Stores step b xs)
    {k : Nat} (inside : k ≤ xs.length) :
    Stores step {b with used := k * step} (xs.take k) where
  space := (Nat.mul_le_mul_right step inside).trans
    (stored.exactSize.symm ▸ stored.space)
  exactSize := by simp [Nat.min_eq_left inside]
  atCell := by
    intro i hit
    have := (List.length_take_le k xs).trans inside
    rw [List.getElem?_take_of_lt (hit.trans_le (List.length_take_le k xs))]
    exact stored.atCell i (hit.trans_le this)

/-- The counter records remaining external values. A cell from which
a value was already released now carries none. -/
def release (owns : α → Option R) : Nat → List α → List R
  | 0, _ | _, [] => []
  | n + 1, x :: xs =>
    match owns x with
    | none => release owns (n+1) xs
    | some r => r :: release owns n xs

theorem release_exact (owns : α → Option R) (xs : List α) (left : Nat)
    (enough : (xs.filterMap owns).length ≤ left) :
    release owns left xs = xs.filterMap owns := by
  induction xs generalizing left with
  | nil => cases left <;> rfl
  | cons x xs ih =>
    cases left with
    | zero =>
      have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
      exact empty.symm
    | succ left =>
      cases h : owns x with
      | none =>
        simp only [List.filterMap_cons, h] at enough
        simpa [release, h] using ih (left+1) enough
      | some r =>
        simp only [List.filterMap_cons, h, List.length_cons, Nat.succ_le_succ_iff] at enough
        simp [release, h, ih left enough]

theorem multiplicity [DecidableEq R] (owns : α → Option R) (xs : List α) (r : R) :
    (xs.filterMap owns).count r = logHolds (xs.map (fun x => (owns x).toList)) r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold logHolds at *
    cases h : owns x <;> simp [h, List.count_cons, ih, Nat.add_comm]

/-- Every outstanding hold is released once, including separate cells
with equal values. This conclusion needs no acyclicity of a graph of
references between the cells. -/
theorem releases [DecidableEq R] {bs : List (Block α)} {chunks : List (List α)}
    (stored : List.Forall₂ (Stores step) bs chunks) (positive : 0 < step)
    (bytes : total = chunks.flatten.length * step) (owns : α → Option R) (r : R)
    {left : Nat} (live : left = (chunks.flatten.filterMap owns).length) :
    ((read step total bs).map (fun xs => (release owns left xs).count r)) =
      some (logHolds (chunks.flatten.map (fun x => (owns x).toList)) r) := by
  rw [(read_exact stored positive).mpr bytes, Option.map_some, release_exact owns _ left live.ge]
  exact congrArg some (multiplicity owns _ r)


/-- A nonempty array may fit as payload without fitting as an aligned
allocation. Multiplication and the final padding each have a boundary. -/
theorem allocation_controls :
    allocation 255 8 31 8 = some 248 ∧
    allocation 255 8 83 3 = none ∧
    allocation 255 8 32 8 = none ∧
    allocation 255 8 0 8 = none := by decide +kernel

/-- Two occurrences own the same value. The cell just beyond the
active prefix still contains an old value. -/
def exampleBlock : Block (Option Nat) :=
  ⟨64, 48, fun offset => match offset with
    | 0 | 32 => some (some 7)
    | 16 => some none
    | 48 => some (some 9)
    | _ => none⟩

theorem repeated :
    (read 16 48 [exampleBlock]).map (release id 2) = some [7,7] ∧
    (read 16 32 [{exampleBlock with used := 32}]).map (release id 1) = some [7] ∧
    (read 16 48 [exampleBlock]).map (release id 1) ≠ some [7,7] := by
  decide +kernel

theorem malformed :
    read 16 47 [exampleBlock] = none ∧
    read 16 56 [exampleBlock, {exampleBlock with used := 8}] = none ∧
    read 16 80 [{exampleBlock with used := 80}] = none := by
  decide +kernel

/-- Two adjacent records of different sizes can have the right total
and no cell starting at the second claimed position. -/
theorem geometry_alone :
    let mixed : Block Nat := ⟨32, 32, fun offset =>
      if offset = 0 then some 1 else if offset = 8 then some 2 else none⟩
    valid 16 32 [mixed] = true ∧ read 16 32 [mixed] = none := by
  decide +kernel

end Mettapedia.Machines.UniformArena
