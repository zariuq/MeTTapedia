module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameLedger

/-!
# Complete checked event histories from a boundary ledger

A whole proof route is available exactly when there is at least one
selected event and each gap is convertible. Its length and the ordered
selected proofs survive, including duplicate occurrences.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Route

open Ordered.Native.Copying.Converting (Proof Ledger check check_iff Satisfies)
open Prefixes

variable (A : Stage) (x y : State A) (es : List Event)

/-- The inputs to this operation are already checked at their selected
focus. Only their intervening conversions and adjacency remain. -/
def issued (hs : Ledger) (inside : ∀ e ∈ es, Event.program A (core e))
    (ok : check A.provider A.definition 0 (gaps x y es) hs) : List (Firing A) :=
  (install 0 hs x y es).attach.map fun v => ⟨v.val,active A inside ok v.val v.property⟩

theorem issued_word (hs : Ledger) (inside : ∀ e ∈ es, Event.program A (core e))
    (ok : check A.provider A.definition 0 (gaps x y es) hs) :
    (issued A x y es hs inside ok).map Subtype.val = install 0 hs x y es := by
  simp [issued,Function.comp_def]

def issue (hs : Ledger) (inside : ∀ e ∈ es, Event.program A (core e)) :
    Option (Block A x y) :=
  if ok : check A.provider A.definition 0 (gaps x y es) hs then
    blockAt x y (issued A x y es hs inside ok)
  else none

theorem issued_iff (hs : Ledger) (inside : ∀ e ∈ es, Event.program A (core e)) (p : Block A x y) :
    issue A x y es hs inside = some p ↔
      check A.provider A.definition 0 (gaps x y es) hs ∧ word p.val = install 0 hs x y es := by
  unfold issue
  split
  · rename_i h
    rw [and_iff_right h,block_iff,issued_word]
  · rename_i h
    simp [h]

theorem exact (hs : Ledger) (inside : ∀ e ∈ es, Event.program A (core e)) :
    (issue A x y es hs inside).isSome ↔
      es ≠ [] ∧ check A.provider A.definition 0 (gaps x y es) hs := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨ok,eq⟩ := (issued_iff ..).mp h
    refine ⟨?_,ok⟩
    intro empty
    have nonempty := nonempty_word p
    rw [eq,empty] at nonempty
    change 0 < 0 at nonempty
    contradiction
  · rintro ⟨ne,ok⟩
    have steps := active A inside ok
    have realizable := (Live.written_iff (A := A) (x := x) (y := y) (install 0 hs x y es)).mp
    have present : install 0 hs x y es ≠ [] := by
      intro empty
      have faithful := restore 0 hs x y es
      rw [empty,List.map_nil] at faithful
      exact ne (List.map_eq_nil_iff.mp faithful.symm)
    obtain ⟨p,read,_⟩ := realizable ⟨present,joined _ _ _ _ _ ne,steps⟩
    exact ⟨p,(issued_iff ..).mpr ⟨ok,read⟩⟩

theorem available (inside : ∀ e ∈ es, Event.program A (core e)) :
    (∃ hs, (issue A x y es hs inside).isSome) ↔
      es ≠ [] ∧ Satisfies (equivalentSetoid A.provider A.definition) (gaps x y es) := by
  simp only [exact,exists_and_left,check_iff]

theorem original {hs : Ledger} {inside : ∀ e ∈ es, Event.program A (core e)}
    {p : Block A x y} (hit : issue A x y es hs inside = some p) :
    (word p.val).map core = es.map core := by
  rw [((issued_iff ..).mp hit).2]
  exact restore 0 hs x y es

theorem count {hs : Ledger} {inside : ∀ e ∈ es, Event.program A (core e)}
    {p : Block A x y} (hit : issue A x y es hs inside = some p) :
    p.val.pathLength _ = es.length := by
  have length := congrArg List.length (original A x y es hit)
  simp only [word,List.length_map,sites_length] at length
  exact length

end Route

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
