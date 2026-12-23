module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixSupport

/-!
# Cutting a checked history at the last block

A nonempty prefix of a successful segmentation itself determines
two histories. The endpoints at the cut are forced by the head of
the remaining nonempty block.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open Live (joined)

theorem split_join {xs ys : List Event} {x y : Pattern} (j : joined x y (xs ++ ys)) :
    ∃ z, joined x z xs ∧ joined z y ys := by
  induction xs generalizing x with
  | nil => exact ⟨x,rfl,j⟩
  | cons e xs ih =>
    obtain ⟨first,tail⟩ := j
    obtain ⟨z,left,right⟩ := ih tail
    exact ⟨z,⟨first,left⟩,right⟩

theorem before_block {p : History A} {z : State A} (last : Block A z p.finish)
    (xs : List Event) (ne : xs ≠ []) (eq : word p.block.val = xs ++ word last.val) :
    ∃ b : Block A p.start z, word b.val = xs := by
  obtain ⟨j,valid⟩ := Live.reads p.block.val
  rw [eq] at j valid
  obtain ⟨v,left,right⟩ := split_join j
  have a := (boundaries (nonempty_word last) right).1
  have b := (boundaries (nonempty_word last) (Live.reads last.val).1).1
  have same := Option.some.inj (a.symm.trans b)
  subst v
  exact ((Live.written_iff ..).mp ⟨ne,left,fun e h => valid e (List.mem_append_left _ h)⟩).exists

theorem last_piece {p : History A} {q : History B} {rs : List (Row f)} {r : Row f}
    (eq : Segments p q (rs ++ [r])) : r.input.val.finish = p.finish := by
  have endAt := (boundaries (nonempty_word p.block) (Live.reads p.block.val).1).2
  rw [← eq.2.2.1] at endAt
  apply Option.some.inj
  simpa [source] using endAt

theorem front {p : History A} {q : History B} {rs : List (Row f)} {r : Row f}
    (ne : rs ≠ []) (eq : Segments p q (rs ++ [r])) :
    ∃ s t, Segments s t rs := by
  have right : r.input.val.finish = p.finish := last_piece eq
  let sourceLast : Block A r.input.val.start p.finish := single r.input (Prod.ext rfl right)
  have sw : word p.block.val = source rs ++ word sourceLast.val := by
    rw [← eq.2.2.1]
    simp [source,sourceLast,single,word,Mettapedia.GSLT.Core.InteractionComposition.EventPath.sites]
    rfl
  obtain ⟨a,ma⟩ := before_block sourceLast (source rs) (by simpa [source] using ne) sw
  have receiving : f r.input.val.finish = q.finish :=
    (congrArg f right).trans eq.2.1.symm
  have cut : ∃ t : Block B (f r.input.val.start) q.finish, word t.val = word r.output.val := by
    rw [← receiving]
    exact ⟨r.output,rfl⟩
  obtain ⟨last,hl⟩ := cut
  have tw : word q.block.val = target rs ++ word last.val := by
    rw [hl,← eq.2.2.2]
    simp [target]
  have present : target rs ≠ [] := by
    cases rs with
    | nil => contradiction
    | cons h t =>
      simp only [target,List.flatMap_cons,ne_eq,List.append_eq_nil_iff]
      exact fun void => (List.ne_nil_of_length_pos (nonempty_word h.output)) void.1
  obtain ⟨b,mb⟩ := before_block last (target rs) present tw
  exact ⟨⟨_,_,a⟩,⟨_,_,b⟩,eq.1,rfl,ma.symm,mb.symm⟩

theorem licensed_append (R : History A → History B → Prop) {rs : List (Row f)}
    {p : History A} {q : History B} {r : Row f}
    (h : Licensed R rs) (seg : Segments p q (rs ++ [r])) (ok : R p q) :
    Licensed R (rs ++ [r]) := by
  intro us pre a b parts
  by_cases short : us.length ≤ rs.length
  · have eq := List.prefix_iff_eq_take.mp pre
    rw [List.take_append_of_le_length short] at eq
    exact h us (List.prefix_iff_eq_take.mpr eq) a b parts
  · have le := pre.length_le
    have same := pre.eq_of_length (by simp only [List.length_append,List.length_singleton] at le ⊢;omega)
    subst us
    have x := same_history a p (parts.2.2.1.symm.trans seg.2.2.1)
    have y := same_history b q (parts.2.2.2.symm.trans seg.2.2.2)
    rwa [x,y]

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
