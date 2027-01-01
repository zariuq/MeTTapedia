module

public import Mettapedia.Machines.BindingRepresentativeBits
public import Mettapedia.Machines.BindingRepresentativeControls

/-!
# Displacements at a word boundary and below a function binder
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Representative.Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Thinnings.ContextualPatterns

/-- Position 63 crosses to the second word. The first 12 binders in
the term do not belong to either word. -/
theorem crossing {H : Type} (h : H) :
    let first := Signature.binders h (.idx (63 + 12)) 12
    let second := Signature.binders h (.idx (64 + 12)) 12
    read 0 (fun i => .idx (move 63 1 80 4 i)) first = second := by
  obtain ⟨left, a⟩ := deep h 63 12
  obtain ⟨right, b⟩ := deep h 64 12
  apply (many_words left right 64 63 1 80 4).mpr
  refine ⟨a.trans b.symm, ?_⟩
  simp only [GuardBitmap.bit, List.mem_singleton]
  intro i hi
  subst i
  rfl

/-- Equal representatives with different gaps do not suffice. -/
theorem one_short {H : Type} (h : H) :
    let first := Signature.binders h (.idx (63 + 12)) 12
    let second := Signature.binders h (.idx (62 + 12)) 12
    compress [63] 0 first = compress [62] 0 second ∧
    read 0 (fun i => .idx (move 63 1 80 4 i)) first ≠ second := by
  obtain ⟨left, a⟩ := deep h 63 12
  obtain ⟨right, b⟩ := deep h 62 12
  refine ⟨a.trans b.symm, fun same => ?_⟩
  have cmp := (one_word (width := 64) (first := 63) (rest := 80) (byCount := 1) (extra := 4)
    left right (by decide) (by simp) (by decide)).mp same
  exact (by decide : movedBits 64 63 1 (movedBits 64 80 4 (mask 64 [63])) ≠ mask 64 [62]) cmp.2

/-- Inserting the lower block first would move a position across the
second cutoff and displace it twice. -/
theorem reversed_order :
    movedBits 64 2 4 (movedBits 64 5 7 (mask 64 [1,3,6])) = mask 64 [1,7,17] ∧
    movedBits 64 5 7 (movedBits 64 2 4 (mask 64 [1,3,6])) ≠ mask 64 [1,7,17] := by
  decide +kernel

/-- Losing a high bit is possible, but cannot simulate a different
variable at the other end of the word. -/
theorem no_wrap :
    movedBits 64 0 64 (mask 64 [0,63]) = 0 ∧
    movedBits 64 0 64 (mask 64 [0,63]) ≠ mask 64 [0,63] ∧
    movedBits 64 64 1 (mask 64 [0,63]) = mask 64 [0,63] := by
  decide +kernel

end Mettapedia.Machines.Delayed.BindingTrees.Representative.Controls
