module

public import Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory

/-!
# Placing a new choice in a segment

A prepared opening names one unused handle slot and one reusable arena
slot. The payload is written before either extent is published. Older
handles and records need not be copied.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory

open ChoiceSegment (Segment push)
open PackedOccurrences (Codes)
open WordFrameTransfer (address)

universe u
variable {Frame : Type u} {stackSlots recordSlots n : Nat}
variable {layout : Layout stackSlots recordSlots} {seg : Segment Frame}

structure OpenSite (layout : Layout stackSlots recordSlots) (seg : Segment Frame) : Prop where
  stack : seg.active.length < stackSlots
  records : seg.records.length < recordSlots
  separated : Aside layout.handles layout.arena

def OpenSite.handle (site : OpenSite layout seg) : Fin stackSlots := ⟨seg.active.length, site.stack⟩
def OpenSite.payload (site : OpenSite layout seg) : Fin recordSlots := ⟨seg.records.length, site.records⟩

theorem distinct_words (bank : WordRegion.Region n) {i j : Fin n} (different : i ≠ j) :
    address bank i ≠ address bank j := by
  intro same
  apply different
  apply Fin.ext
  unfold address WordRegion.offset at same
  omega

/-- Two different words of a bank share no byte. -/
theorem apart_words (bank : WordRegion.Region n) {i j : Fin n} (different : i ≠ j) :
    address bank i + 8 ≤ address bank j ∨ address bank j + 8 ≤ address bank i := by
  have values : i.val ≠ j.val := fun same => different (Fin.ext same)
  unfold address WordRegion.offset
  omega

theorem Represents.after_open {read nextRead : Reader} {codec : Codes Frame}
    (before : Represents read layout codec seg) (site : OpenSite layout seg)
    (frame : Frame) (code : Word) (encoded : codec.encode frame = some code)
    (depth : nextRead layout.header 0 (word (seg.active.length + 1)))
    (endWord : nextRead layout.header 1 (word (seg.records.length + 1)))
    (handle : nextRead layout.handles site.handle (word seg.records.length))
    (payload : nextRead layout.arena site.payload code)
    (oldHandles : ∀ i v, i ≠ site.handle → read layout.handles i v → nextRead layout.handles i v)
    (oldRecords : ∀ i v, i ≠ site.payload → read layout.arena i v → nextRead layout.arena i v) :
    Represents nextRead layout codec (push seg frame) := by
  have hlen : (push seg frame).active.length = seg.active.length + 1 := by simp [push]
  have rlen : (push seg frame).records.length = seg.records.length + 1 := by simp [push]
  refine ⟨by rw [hlen]; exact site.stack, by rw [rlen]; exact site.records, ?_, ?_, ?_, ?_⟩
  · rwa [hlen]
  · rwa [rlen]
  · intro i live
    by_cases old : i < seg.active.length
    · have value := before.handles i old
      have same : (push seg frame).active[i]'live = seg.active[i]'old := List.getElem_append_left old
      rw [same]
      exact oldHandles _ _ (by intro same; exact (Nat.ne_of_lt old) (congrArg Fin.val same)) value
    · have equal : i = seg.active.length := by rw [hlen] at live; omega
      subst i
      have same : (push seg frame).active[seg.active.length]'live = seg.records.length :=
        List.getElem_concat_length rfl _
      rw [same]
      exact handle
  · intro i live
    by_cases old : i < seg.records.length
    · obtain ⟨existing, someExisting, present⟩ := before.records i old
      refine ⟨existing, ?_, oldRecords _ _ (by
        intro same; exact (Nat.ne_of_lt old) (congrArg Fin.val same)) present⟩
      have same : (push seg frame).records[i]'live = seg.records[i]'old := List.getElem_append_left old
      rw [same]
      exact someExisting
    · have equal : i = seg.records.length := by rw [rlen] at live; omega
      subst i
      have same : (push seg frame).records[seg.records.length]'live = frame :=
        List.getElem_concat_length rfl _
      exact ⟨code, same.symm ▸ encoded, payload⟩

end Mettapedia.Machines.TIsa.StoreInstructions.ChoiceCutMemory
