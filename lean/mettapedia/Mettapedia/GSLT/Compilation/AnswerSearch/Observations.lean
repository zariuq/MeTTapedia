module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Bags
public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingAdequacy
public import Mettapedia.GSLT.Core.RegionQueries

/-!
# Reading a completed search

Collection and absence see exactly the bag queries on the completed
region. First success need only wait for the first offer. Whenever
the producer also finishes, that offer really belongs to the bag of
the same execution. In particular these facts do not postulate that
an arbitrary partial observation can be extended to a finite ending.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

open Mettapedia.GSLT.Core.RegionQueries

universe u v w
variable {Q : Type u} {V : Type v} {W : Type w}

namespace Search

theorem collect_query (p : Search V) (k : Multiset V → Search W) (out : Multiset W) :
    ends (gather p k) out ↔ ∃ b, ends p b ∧ ends (k (collectQuery b)) out := by
  simp only [collectQuery_eq]
  constructor
  · rintro ⟨xs,h,rfl⟩
    obtain ⟨m,e,f⟩ := (collect_done ..).mp h
    exact ⟨_,e,xs,f,rfl⟩
  · rintro ⟨m,e,ys,h,rfl⟩
    exact ⟨_,(collect_done ..).mpr ⟨_,e,h⟩,rfl⟩

theorem no_member (b : Multiset V) :
    noneQuery (fun _ => true) b = true ↔ b = 0 := by
  rw [noneQuery_eq_true_iff]
  induction b using Multiset.induction_on with
  | empty => simp
  | cons x xs =>
    exact iff_of_false (fun h => Bool.noConfusion (h x (by simp)))
      (ne_zero_of_mem (show x ∈ x ::ₘ xs by simp))

theorem negative_query (p next : Search V) (out : Multiset V) :
    ends (Clause.negative p next) out ↔
      ∃ b, ends p b ∧
        (if noneQuery (fun _ => true) b then ends next out else out = 0) := by
  have zero := (no_member (0 : Multiset V)).mpr rfl
  have nonzero (x : V) (xs : List V) : noneQuery (fun _ => true) (↑(x :: xs) : Multiset V) ≠ true :=
    fun hit => (ne_zero_of_mem (show x ∈ (↑(x :: xs) : Multiset V) by simp)) ((no_member _).mp hit)
  constructor
  · rintro ⟨ys,(⟨h,g⟩ | ⟨x,xs,h,e⟩ | ⟨_,e⟩),rfl⟩
    · exact ⟨0,⟨[],h,rfl⟩,by rw [ite_eq_left zero];exact ⟨_,g,rfl⟩⟩
    · cases e
      exact ⟨_,⟨x::xs,h,rfl⟩,by rw [ite_eq_right (nonzero x xs)];rfl⟩
    · cases e
  · rintro ⟨_,⟨xs,h,rfl⟩,g⟩
    cases xs with
    | nil =>
      rw [Multiset.coe_nil,ite_eq_left zero] at g
      obtain ⟨ys,k,rfl⟩ := g
      exact ⟨_,Or.inl ⟨h,k⟩,rfl⟩
    | cons x xs =>
      rw [ite_eq_right (nonzero x xs)] at g
      subst out
      exact ⟨[],Or.inr (Or.inl ⟨x,xs,h,rfl⟩),rfl⟩

/-- An empty output needs a completed failed search. A single answer
can be justified by either a finite prefix or an ended search. -/
theorem first_query (p : Search V) (out : Multiset V) :
    ends (once p) out ↔
      (out = 0 ∧ ends p 0) ∨ ∃ x r, out = {x} ∧ p r ∧ r.visible.head? = some x := by
  constructor
  · rintro ⟨ys,⟨r,h,e⟩,rfl⟩
    rcases first_ending r e.symm with ⟨rfl,rfl⟩ | ⟨x,rfl,g⟩
    · exact Or.inl ⟨rfl,[],h,rfl⟩
    · exact Or.inr ⟨_,_,rfl,h,g⟩
  · rintro (⟨rfl,xs,h,e⟩ | ⟨x,r,rfl,h,g⟩)
    · obtain rfl : xs = [] := by simpa using e
      exact ⟨[],(once_empty _).mpr h,rfl⟩
    · exact ⟨[x],(once_singleton ..).mpr ⟨_,h,g⟩,rfl⟩

end Search

namespace Stream

open Producer

theorem first_when_done (P : Equations Q V) (q : Q) {xs ys : List V}
    (h : P.runs .written q (.done xs)) :
    Search.once (P.runs .written q) (.done ys) ↔ ys = xs.take 1 := by
  have take : Search.first (.done xs) = .done (xs.take 1) := by cases xs <;> rfl
  constructor
  · rintro ⟨r,g,e⟩
    obtain ⟨n,both⟩ := (run_covers P q _ h).both (run_covers P q _ g)
    obtain ⟨full,part⟩ := both n le_rfl
    have fst := part.first
    rw [← e] at fst
    have hit := fst.complete
    rw [report_first,full.complete,take] at hit
    exact (Report.done.inj hit).symm
  · rintro rfl
    exact ⟨_,h,take.symm⟩

theorem first_mem (P : Equations Q V) (q : Q) (b : Multiset V)
    (h : P.Returns .written q b) (x : V)
    (g : Search.once (P.runs .written q) (.done [x])) :
    x ∈ b := by
  obtain ⟨xs,he,rfl⟩ := h
  have e := (first_when_done P q he).mp g
  cases xs with
  | nil => cases e
  | cons y ys =>
    obtain rfl : x = y := (List.cons.inj e).1
    simp

/-- Project any decidable predicate. Equal observations of the list up
to permutation do not change these tests, including the empty case. -/
theorem tests_when_done (P : Equations Q V) (q : Q) {xs : List V}
    (h : P.runs .written q (.done xs)) (p : V → Bool) (b : Multiset V)
    (ended : P.Returns .written q b) :
    (existsQuery p b = true ↔ ∃ x ∈ xs, p x = true) ∧
    (noneQuery p b = true ↔ ∀ x ∈ xs, p x = false) ∧
    (forallQuery p b = true ↔ ∀ x ∈ xs, p x = true) ∧
    countQuery b = xs.length := by
  obtain ⟨ys,g,rfl⟩ := ended
  rw [unique_end P q g h,existsQuery_eq_true_iff,noneQuery_eq_true_iff,forallQuery_eq_true_iff,
    countQuery_eq_card]
  simp

end Stream

end Mettapedia.GSLT.Compilation.AnswerSearch
