module

public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceSegment
public import Mettapedia.Machines.TIsa.StoreInstructions.WordFrameTransfer
public import Mettapedia.Machines.TIsa.StoreInstructions.PackedOccurrences

/-!
# Word layout of a scoped cut

The header publishes the active depth and the reusable arena frontier.
The operand record contains the retained depth and two independently
computed physical bounds. The instruction takes their maximum; it
does not reclaim memory merely because its logical choice was pruned.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory

open ChoiceSegment
open PackedOccurrences (Codes)
open WordFrameTransfer (address)
open X86PlacedMemory (footprint)

universe u
variable {Frame : Type u}
variable {stackSlots recordSlots n m : Nat}

def Aside (a : WordRegion.Region n) (b : WordRegion.Region m) : Prop :=
  a.pointer.toNat + 8*n ≤ b.pointer.toNat ∨ b.pointer.toNat + 8*m ≤ a.pointer.toNat

theorem Aside.words {a : WordRegion.Region n} {b : WordRegion.Region m} (disjoint : Aside a b)
    (i : Fin n) (j : Fin m) : address a i ≠ address b j := by
  have iLt := i.isLt
  have jLt := j.isLt
  unfold address WordRegion.offset
  rcases disjoint with first | second <;> omega

/-- A word of the second bank shares no byte with a word of the first. -/
theorem Aside.apart {a : WordRegion.Region n} {b : WordRegion.Region m} (disjoint : Aside a b)
    (i : Fin n) (j : Fin m) : address b j + 8 ≤ address a i ∨ address a i + 8 ≤ address b j := by
  have iLt := i.isLt
  have jLt := j.isLt
  unfold address WordRegion.offset
  rcases disjoint with first | second <;> omega

theorem Aside.bytes {a : WordRegion.Region n} {b : WordRegion.Region m} (disjoint : Aside a b)
    (i : Fin n) (j : Fin m) :
    Disjoint (footprint (a.cell i).address) (footprint (b.cell j).address) := by
  rcases disjoint with first | second
  · exact a.separate_banks b first i j
  · exact (b.separate_banks a second j i).symm

structure Layout (stackSlots recordSlots : Nat) where
  header : WordRegion.Region 2
  operands : WordRegion.Region 3
  handles : WordRegion.Region stackSlots
  arena : WordRegion.Region recordSlots
  separateOperands : Aside header operands
  separateHandles : Aside header handles
  separateArena : Aside header arena

def word (n : Nat) : Word := BitVec.ofNat 64 n

def operands (seg : Segment Frame) (depth : Nat) : Fin 3 → Word
  | i => match i.val with
    | 0 => word (min depth seg.active.length)
    | 1 => word (activeFloor seg depth)
    | _ => word (heldFloor seg)

def wordMax (a b : Word) : Word := if a < b then b else a

theorem word_max_exact (a b : Nat) (smallA : a < 2^64) (smallB : b < 2^64) :
    wordMax (word a) (word b) = word (max a b) := by
  have exactA : (word a).toNat = a := by rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallA]
  have exactB : (word b).toNat = b := by rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallB]
  by_cases smaller : a < b
  · have less : word a < word b := by change (word a).toNat < (word b).toNat; rwa [exactA, exactB]
    simp [wordMax, less, Nat.max_eq_right (Nat.le_of_lt smaller)]
  · have notLess : ¬ word a < word b := by change ¬ (word a).toNat < (word b).toNat; rwa [exactA, exactB]
    simp [wordMax, notLess, Nat.max_eq_left (Nat.le_of_not_gt smaller)]

abbrev Reader := {n : Nat} → WordRegion.Region n → Fin n → Word → Prop

structure Represents (read : Reader) (layout : Layout stackSlots recordSlots)
    (codec : Codes Frame) (seg : Segment Frame) : Prop where
  stackRoom : seg.active.length ≤ stackSlots
  recordRoom : seg.records.length ≤ recordSlots
  depth : read layout.header 0 (word seg.active.length)
  next : read layout.header 1 (word seg.records.length)
  handles : ∀ i, ∀ live : i < seg.active.length,
    read layout.handles ⟨i, live.trans_le stackRoom⟩ (word seg.active[i])
  records : ∀ i, ∀ live : i < seg.records.length,
    ∃ handle, codec.encode seg.records[i] = some handle ∧
      read layout.arena ⟨i, live.trans_le recordRoom⟩ handle

theorem prepared_max_exact {codec : Codes Frame} {seg : Segment Frame} {read : Reader}
    {layout : Layout stackSlots recordSlots} (valid : seg.Valid)
    (resident : Represents read layout codec seg) (depth : Nat) :
    wordMax (operands seg depth 1) (operands seg depth 2) = word (reuseFloor seg depth) := by
  have width := layout.arena.shortOffset
  have bound := (reuse_inside valid depth).trans resident.recordRoom
  have first : activeFloor seg depth < 2^64 := by
    have limited := le_max_left (activeFloor seg depth) (heldFloor seg)
    change max (activeFloor seg depth) (heldFloor seg) ≤ recordSlots at bound
    omega
  have second : heldFloor seg < 2^64 := by
    have limited := le_max_right (activeFloor seg depth) (heldFloor seg)
    change max (activeFloor seg depth) (heldFloor seg) ≤ recordSlots at bound
    omega
  exact word_max_exact _ _ first second

/-- Applying the measured header writes to the unchanged resident
records realizes the cut. Held records that are no longer searchable
are still represented in the arena prefix. -/
theorem Represents.after_cut {read nextRead : Reader} {layout : Layout stackSlots recordSlots}
    {seg : Segment Frame} {codec : Codes Frame} (before : Represents read layout codec seg)
    (valid : seg.Valid) (depth : Nat) (newDepth : nextRead layout.header 0 (operands seg depth 0))
    (newEnd : nextRead layout.header 1 (wordMax (operands seg depth 1) (operands seg depth 2)))
    (keepHandles : ∀ i v, read layout.handles i v → nextRead layout.handles i v)
    (keepRecords : ∀ i v, read layout.arena i v → nextRead layout.arena i v) :
    Represents nextRead layout codec (cut seg depth) := by
  have height : (cut seg depth).active.length = min depth seg.active.length := by simp [cut]
  have high := retained_length valid depth
  have heightLe : (cut seg depth).active.length ≤ seg.active.length := by rw [height]; exact Nat.min_le_right _ _
  have highLe : (cut seg depth).records.length ≤ seg.records.length := high.trans_le (reuse_inside valid depth)
  refine ⟨heightLe.trans before.stackRoom, highLe.trans before.recordRoom, ?_, ?_, ?_, ?_⟩
  · rw [height]
    exact newDepth
  · rw [high]
    exact (prepared_max_exact valid before depth) ▸ newEnd
  · intro i live
    have previously := before.handles i (live.trans_le heightLe)
    simpa only [cut, List.getElem_take] using keepHandles _ _ previously
  · intro i live
    obtain ⟨handle, encoded, source⟩ := before.records i (live.trans_le highLe)
    refine ⟨handle, ?_, keepRecords _ _ source⟩
    simpa only [cut, List.getElem_take] using encoded

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory
