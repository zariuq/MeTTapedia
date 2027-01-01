module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Bags

/-!
# When two individually invisible edits produce an answer

A producer calls a second judgment on each value. One edit adds
derivations at the producer. A second adds derivations at the consumer.
For complete finite searches, the mixed term is exactly the answers of
the new consumer clauses on the new producer occurrences. No answer
deduplication is allowed. A new copy of an existing answer still counts.

The theorem requires additive extension at both ports. An observation
of first success, an absence test or a replacement of an existing rule
can invalidate that premise. The proof does not infer a semantic
extension from a textual addition of a rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PairedEdits

open Search

variable {A B : Type*}

/-- Every completed report has this exact stream, and at least one
completion is possible. Partial observations remain unrestricted. -/
def Finishes (s : Search A) (xs : List A) : Prop :=
  ∀ ys, s (.done ys) ↔ ys = xs

theorem finite_series {k : A → Search B} {reply : A → List B}
    (exactAt : ∀ a, Finishes (k a) (reply a)) (xs : List A) (ys : List B) :
    series k (exactList []) xs (.done ys) ↔ ys = xs.flatMap reply := by
  induction xs generalizing ys with
  | nil => simp [series,exactList]
  | cons a xs ih =>
    simp [series, Search.append, ih, exactAt a _]

theorem finishes_bind {s : Search A} {xs : List A} {k : A → Search B} {reply : A → List B}
    (producer : Finishes s xs) (consumer : ∀ a, Finishes (k a) (reply a)) :
    Finishes (Search.bind s k) (xs.flatMap reply) := by
  intro ys
  simp [bind_done,producer _,finite_series consumer]

def answers (xs : List A) (k : A → List B) : Multiset B := ↑(xs.flatMap k)

theorem observed {s : Search A} {xs : List A} {k : A → Search B} {reply : A → List B}
    (producer : Finishes s xs) (consumer : ∀ a, Finishes (k a) (reply a)) (bag : Multiset B) :
    ends (Search.bind s k) bag ↔ answers xs reply = bag := by
  simp [ends, finishes_bind producer consumer _,answers]

def extend (k extra : A → List B) (a : A) := k a ++ extra a

theorem row_add (xs : List A) (k extra : A → List B) :
    answers xs (extend k extra) = answers xs k + answers xs extra := by
  induction xs with
  | nil => simp [answers]
  | cons x xs ih =>
    simp only [answers, List.flatMap_cons, ← Multiset.coe_add] at ih ⊢
    rw [ih]
    simp only [extend, ← Multiset.coe_add]
    ac_rfl

theorem inputs_add (xs more : List A) (k : A → List B) :
    answers (xs ++ more) k = answers xs k + answers more k := by
  simp [answers]

/-- Fourth corner of the square, with all four sources of occurrences. -/
theorem square (xs more : List A) (k extra : A → List B) :
    answers (xs ++ more) (extend k extra) =
      answers xs k + answers xs extra + answers more k + answers more extra := by
  rw [inputs_add, row_add, row_add, ← add_assoc]

theorem invisible {xs more : List A} {k extra : A → List B}
    (left : answers (xs ++ more) k = answers xs k)
    (right : answers xs (extend k extra) = answers xs k) :
    answers (xs ++ more) (extend k extra) = answers xs k + answers more extra := by
  rw [inputs_add] at left
  rw [row_add] at right
  rw [square, right, left]

theorem dormant {xs more : List A} {k extra : A → List B}
    (left : answers (xs ++ more) k = answers xs k)
    (right : answers xs (extend k extra) = answers xs k) :
    answers (xs ++ more) (extend k extra) ≠ answers xs k ↔
      ∃ a ∈ more, ∃ b, b ∈ extra a := by
  rw [invisible left right]
  constructor
  · intro different
    have nonempty : answers more extra ≠ 0 := by
      intro none
      exact different (by rw [none,add_zero])
    obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero nonempty
    obtain ⟨a,ha,found⟩ := List.mem_flatMap.mp (Multiset.mem_coe.mp hb)
    exact ⟨a,ha,b,found⟩
  · rintro ⟨a,ha,b,found⟩ same
    have zero : answers more extra = 0 := add_left_cancel (same.trans (add_zero _).symm)
    have member : b ∈ answers more extra :=
      Multiset.mem_coe.mpr (List.mem_flatMap.mpr ⟨a,ha,found⟩)
    simp [zero] at member

/-- Count a repeated occurrence even when the original search already
returned the same data. The test which checks only support misses it. -/
theorem same_support_different_bag (a : A) :
    (∀ x, x ∈ answers [a] (fun u => [u]) ↔ x ∈ answers [a,a] (fun u => [u])) ∧
    answers [a] (fun u => [u]) ≠ answers [a,a] (fun u => [u]) := by
  constructor
  · simp [answers]
  · intro h
    have eq := congrArg Multiset.card h
    simp [answers] at eq

end Mettapedia.GSLT.Compilation.AnswerSearch.PairedEdits
