module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingVisit
public import Mettapedia.Machines.TIsa.StoreInstructions.IndexedPremisePostings

/-!
# Fetched enumeration of an entire posting window

The native loop visits each ordinal in the directory's
order. A proof trace identifies the intermediate state of
each observed occurrence; the program does not allocate
that trace or rewrite the occurrence array.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePostingEnumeration

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (CodeApart Controls footprint)
open NativeArenaGeometry (Region)
open NativePostingWindow (Window)
open NativePostingCursor (Header Ready positionBytes)
open NativeOccurrenceFrame (Placement)
open NativePostingVisit (Observation Placed)
open PackedOccurrences (Codes)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {packed : PackedOccurrences.Layout} {index : PackedIndex.Layout} {queryKey cap : ℕ}
variable {image : NativeImage.View} {base : BitVec 48}

def decode {V : Type*} (codes : Codes V) (packed : PackedOccurrences.Layout) (words : List Word) : Option (List (ℕ × V)) :=
  words.mapM fun word => PackedOccurrences.at? codes packed word.toNat

theorem drop_next (window : Window index queryKey) {pos : ℕ} (inside : pos < window.count) :
    window.entries.toList.drop pos =
      (window.entries[pos]'(window.length.symm ▸ inside)) :: window.entries.toList.drop (pos + 1) := by
  have fits : pos < window.entries.toList.length := by rw [Array.length_toList, window.length]; exact inside
  simpa only [Array.getElem_toList] using List.drop_eq_getElem_cons fits

theorem drop_done (window : Window index queryKey) :
    window.entries.toList.drop window.count = [] := by
  rw [← window.length, ← Array.length_toList, List.drop_length]

noncomputable abbrev handlers := X86IndexedAddress.handlers

theorem fetched {V : Type*} (codes : Codes V) (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) (header : Header) (region : Region cap) (window : Window index queryKey)
    (layout : Placement packed) {start done invalid : ℕ} (code : Placed layout image start done invalid)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin cap, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (separate : layout.Apart (positionBytes header))
    (pos : ℕ) {before : Native} (point : At image before base start) (controls : Controls before)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready header region window pos before) (snapshot : layout.Ready before)
    {answers : List (ℕ × V)} (meaning : decode codes packed (window.entries.toList.drop pos) = some answers) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ (after : Native) (visits : List (Word × Native)),
      (X86FuelPrefix.fetches (19 * (window.count - pos) + 5)).run before = .ok () after ∧
      X86StateFrame.Frame NativePostingVisit.clobbers (positionBytes header) before after ∧
      visits.map Prod.fst = window.entries.toList.drop pos ∧
      List.Forall₂ (fun (w, state) (id, value) => Observation codes layout w state id value) visits answers ∧
      (∀ i : ℕ, ∀ h : i < visits.length,
        (X86FuelPrefix.fetches (19 * i + 18)).run before = .ok () (visits[i]'h).2) ∧
      Ready header region window window.count after ∧ layout.Ready after ∧ Nonempty (At image after base done) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  by_cases inside : pos < window.count
  · let word := window.entries[pos]'(window.length.symm ▸ inside)
    have listEq : window.entries.toList.drop pos = word :: window.entries.toList.drop (pos + 1) := drop_next window inside
    rw [listEq, decode, List.mapM_cons] at meaning
    obtain ⟨⟨id, value⟩, found, remaining⟩ := Option.bind_eq_some_iff.mp meaning
    obtain ⟨answersLater, decoded, exact⟩ := Option.bind_eq_some_iff.mp remaining
    obtain rfl := (Option.some.inj exact).symm
    obtain ⟨middle, visited, ran, intermediate, frame, visit, leading, afterSnapshot, ⟨atNext⟩⟩ :=
      NativePostingVisit.fetched codes other extra vector header region window layout point controls code cursor one ready snapshot
        safe outside separate inside id value found
    obtain ⟨after, later, body, narrow, rest, observations, positions, atEnd, kept, endpoint⟩ :=
      fetched codes other extra vector header region window layout code safe outside separate (pos + 1) atNext
        (controls.transport frame NativePostingVisit.clobbers_data)
        ((frame.lookup 6 NativePostingVisit.keeps_cursor).trans cursor)
        ((frame.lookup 13 NativePostingVisit.keeps_one).trans one) leading afterSnapshot decoded
    have count : 19 + (19 * (window.count - (pos + 1)) + 5) = 19 * (window.count - pos) + 5 := by omega
    have trace := X86FuelPrefix.fetches_then 19 (19 * (window.count - (pos + 1)) + 5) before middle after ran body
    refine ⟨after, (word, visited) :: later, count ▸ trace, ?_, ?_, .cons visit observations, ?_, atEnd, kept, endpoint⟩
    · simpa only [Finset.union_self] using frame.trans narrow
    · simp only [List.map_cons, rest, listEq]
    · intro i h
      cases i with
      | zero => exact intermediate
      | succ n =>
        have within : n < later.length := Nat.lt_of_succ_lt_succ h
        have timing : 19 * (n + 1) + 18 = 19 + (19 * n + 18) := by omega
        rw [timing]
        exact X86FuelPrefix.fetches_then 19 (19 * n + 18) before middle (later[n]'within).2 ran (positions n within)
  · have endAt : pos = window.count := Nat.le_antisymm ready.bounded (Nat.le_of_not_gt inside)
    have empty : window.entries.toList.drop pos = [] := endAt.symm ▸ drop_done window
    rw [empty] at meaning
    obtain rfl : [] = answers := Option.some.inj meaning
    obtain ⟨after, ran, untouched, stopped⟩ :=
      NativePostingCursor.fetched other extra vector header region window point controls code.cursor cursor one ready safe outside
    rw [NativePostingCursor.cost, if_neg inside] at ran
    rw [NativePostingCursor.writes, if_neg inside] at untouched
    unfold NativePostingCursor.Reached at stopped
    rw [dif_neg inside] at stopped
    have saved : X86StateFrame.Frame NativePostingVisit.clobbers (positionBytes header) before after :=
      untouched.mono (by decide) (Finset.empty_subset _)
    refine ⟨after, [], ?_, saved, empty.symm, .nil, fun i h => (Nat.not_lt_zero i h).elim, ?_,
      snapshot.kept saved separate, stopped.2.2⟩
    · simpa only [endAt, Nat.sub_self, Nat.mul_zero, Nat.zero_add] using ran
    · exact endAt ▸ stopped.2.1
termination_by window.count - pos
decreasing_by omega

end Mettapedia.Machines.TIsa.StoreInstructions.NativePostingEnumeration
