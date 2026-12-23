module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixBoundary

/-!
# A local criterion for an entire relation

Each related pair needs a predecessor, except when the source has
length one. The predecessor removes one source event and a nonempty
suffix of the receiving events. This criterion does not quantify over
controllers or search partitions of the entire receiving word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

variable (R : History A → History B → Prop) (f : State A → State B)

/-- A possible last controller transition. Both prefixes are given in full. -/
def Extends (p : History A) (q : History B) (xs ys : List Event) : Prop :=
  ∃ r : Row f, word p.block.val = xs ++ [r.input.val] ∧
    word q.block.val = ys ++ word r.output.val

def Local : Prop :=
  ∀ p q, R p q → endpoints f p q = true ∧
    (Extends f p q [] [] ∨
      ∃ s t, R s t ∧ Extends f p q (word s.block.val) (word t.block.val))

variable {f} {p : History A} {q : History B}

theorem extend_iff (rs : List (Row f)) :
    endpoints f p q = true ∧ Extends f p q (source rs) (target rs) ↔
      ∃ r, Segments p q (rs ++ [r]) := by
  rw [endpoints_iff]
  constructor
  · rintro ⟨⟨l,r⟩,s,a,b⟩
    refine ⟨s,l,r,?_,?_⟩
    · simpa [source] using a.symm
    · simpa [target] using b.symm
  · rintro ⟨s,l,r,a,b⟩
    refine ⟨⟨l,r⟩,s,?_,?_⟩
    · simpa [source] using a.symm
    · simpa [target] using b.symm

private theorem lastRow {V : Type} (rs : List V) (ne : rs ≠ []) : ∃ us r, rs = us ++ [r] := by
  induction rs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton rs r _ => exact ⟨rs,r,rfl⟩

theorem necessary (h : Segmented R f) : Local R f := by
  intro p q ok
  obtain ⟨rs,safe,seg⟩ := h p q ok
  have ne : rs ≠ [] := by
    intro eq
    have length := nonempty_word p.block
    rw [← seg.2.2.1,eq] at length
    exact (Nat.lt_irrefl 0) length
  obtain ⟨us,r,rfl⟩ := lastRow rs ne
  obtain ⟨ends,step⟩ := (extend_iff us).mpr ⟨r,seg⟩
  refine ⟨ends,?_⟩
  by_cases empty : us = []
  · subst us; exact Or.inl step
  obtain ⟨a,b,cuts⟩ := front empty seg
  exact Or.inr ⟨a,b,safe us ⟨[r],rfl⟩ a b cuts,by rw [← cuts.2.2.1,← cuts.2.2.2];exact step⟩

theorem shorter {s : History A} {ys : List Event}
    (h : Extends f p q (word s.block.val) ys) :
    (word s.block.val).length < (word p.block.val).length := by
  obtain ⟨_,eq,_⟩ := h
  rw [eq,List.length_append,List.length_singleton]
  omega

theorem sufficient (h : Local R f) : Segmented R f := by
  intro p q ok
  suffices ∀ n, ∀ (a : History A) (b : History B), R a b → (word a.block.val).length ≤ n →
      ∃ rs : List (Row f), Licensed R rs ∧ Segments a b rs from
    this _ p q ok le_rfl
  intro n
  induction n with
  | zero =>
    exact fun a _ _ bound => (Nat.not_lt_of_ge bound (nonempty_word a.block)).elim
  | succ n ih =>
    intro a b meets bound
    obtain ⟨ends,alone|⟨s,t,inside,step⟩⟩ := h a b meets
    · obtain ⟨r,last⟩ := (extend_iff (f := f) (p := a) (q := b) []).mp ⟨ends,alone⟩
      have empty : Licensed R ([] : List (Row f)) := by
        intro us small p q seg
        have none : us = [] := by simpa using small
        have length := nonempty_word p.block
        rw [← seg.2.2.1,none] at length
        exact (Nat.lt_irrefl 0 length).elim
      exact ⟨_,licensed_append R empty last meets,last⟩
    · have lt := shorter step
      obtain ⟨rs,safe,seg⟩ := ih s t inside (by omega)
      rw [← seg.2.2.1,← seg.2.2.2] at step
      obtain ⟨r,last⟩ := (extend_iff rs).mp ⟨ends,step⟩
      exact ⟨_,licensed_append R safe last meets,last⟩

theorem local_iff : Local R f ↔ Segmented R f :=
  ⟨sufficient R,necessary R⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
