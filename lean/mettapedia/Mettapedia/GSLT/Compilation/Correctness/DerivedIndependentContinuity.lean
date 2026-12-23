module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentRetain

/-!
# Moving a history of selected receipts to another installation

Replay may choose a new locator at each occurrence. Reading the same
saved claims forces the original input and receiving event words.
The claim refers to the displayed events. A semantic identification
of the two languages requires an interpretation as well.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Reader

variable {κ α : Type} [DecidableEq α] (r : Annotated f κ α)

theorem readback {ks : List (κ × Record α)} {rs : List (Row f)}
    (ok : List.Forall₂ (reads (retained r)) ks rs) :
    ks.map (fun k => k.2.input) = source rs ∧
    ks.flatMap (fun k => k.2.image) = target rs := by
  induction ok with
  | nil => exact ⟨rfl,rfl⟩
  | @cons a row keys rows hit more ih =>
    obtain ⟨_,first,last⟩ := (retained_iff r row.input a.1 a.2 row.output).mp hit
    exact ⟨congrArg₂ List.cons first ih.1,congrArg₂ List.append last ih.2⟩

theorem restore {ks : List (κ × Record α)} {p : History A} {q : History B}
    (ok : play (retained r) p ks = some q) :
    ks.map (fun k => k.2.input) = word p.block.val ∧
      ks.flatMap (fun k => k.2.image) = word q.block.val := by
  obtain ⟨rs,seg,yes⟩ := (played ..).mp ok
  have h := readback r yes
  exact ⟨h.1.trans seg.2.2.1,h.2.trans seg.2.2.2⟩

/-- Neither the key language nor the source and receiving stages need
coincide. A change of catalogue can require a different locator for
each of the retained claims. -/
theorem continued {D E : Stage} {g : State D → State E} {ι : Type}
    (s : Annotated g ι α)
    {ks : List (κ × Record α)} {ls : List (ι × Record α)}
    {p : History A} {q : History B} {u : History D} {v : History E}
    (old : play (retained r) p ks = some q) (current : play (retained s) u ls = some v)
    (same : ks.map Prod.snd = ls.map Prod.snd) :
    word p.block.val = word u.block.val ∧ word q.block.val = word v.block.val := by
  obtain ⟨a,b⟩ := restore _ old
  obtain ⟨c,d⟩ := restore _ current
  have left := congrArg (List.map Record.input) same
  have right := congrArg (List.flatMap Record.image) same
  rw [List.map_map,List.map_map] at left
  rw [List.flatMap_map,List.flatMap_map] at right
  exact ⟨a.symm.trans (left.trans c),b.symm.trans (right.trans d)⟩

theorem retained_history (p : History A) (q : History B) :
    (∃ ks, play (retained r) p ks = some q) ↔ ∃ is, play (forget r) p is = some q := by
  rw [exact,exact,same_policy]

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
