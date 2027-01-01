module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Installed
public import Mettapedia.GSLT.Compilation.AnswerSearch.Bags

/-!
# Any order for completed bags of alternatives

A function has a list of code fragments for each possible question.
Their relative order, including the orders of recursive uses, can
change. The theorem covers completed bags with multiplicity. It
requires each component to observe subcalls in that mode. In
particular, changing the order behind a committed first answer is a
different question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace BagPrograms

open AnswerSearch AnswerSearch.Search AnswerSearch.Bags Programs

variable {Q V : Type*}

theorem order {xs ys : List (Code Q V)} (perm : xs.Perm ys)
    (ρ : Replies Q V) (o : Order) (b : Multiset V) :
    ends ((generate xs).eval o ρ) b ↔ ends ((generate ys).eval o ρ) b := by
  induction perm generalizing b with
  | nil => rfl
  | cons x _ ih =>
    simp only [generate,List.foldr_cons,Code.eval,ends_choice] at ih ⊢
    simp only [ih]
  | swap x y more =>
    simp only [generate,List.foldr_cons,Code.eval,ends_choice]
    constructor
    · rintro ⟨a,_,x,⟨b,c,y,z,rfl⟩,rfl⟩
      exact ⟨b,_,y,⟨a,c,x,z,rfl⟩,add_left_comm ..⟩
    · rintro ⟨a,_,x,⟨b,c,y,z,rfl⟩,rfl⟩
      exact ⟨b,_,y,⟨a,c,x,z,rfl⟩,add_left_comm ..⟩
  | trans _ _ left right => exact (left b).trans (right b)

theorem composed {xs : List (Code Q V)} (safe : ∀ x ∈ xs, UsesBags x) :
    UsesBags (generate xs) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    exact .alt (safe _ (List.mem_cons_self ..))
      (ih fun y hy => safe y (List.mem_cons_of_mem _ hy))

def assemble (clauses : Q → List (Code Q V)) : Equations Q V :=
  fun i => generate (clauses i)

variable {src target : Q → List (Code Q V)}

/-- Induction on the source report avoids a termination hypothesis
on either program. The target may choose a different search order. -/
theorem included (safe : ∀ i c, c ∈ src i → UsesBags c)
    (permuted : ∀ i, (src i).Perm (target i)) (o o' : Order) (q : Q) :
    Included ((assemble src).runs o q) ((assemble target).runs o' q) := by
  let replies := (assemble target).runs o'
  let ok : Replies Q V := fun i r => ∀ xs, r = .done xs → ends (replies i) xs
  have move : (assemble src).runs o ≤ ok := by
    refine Reported.least (fun _ _ h => by cases h) ?_
    intro answers all i r step xs eq
    subst r
    have le : ∀ k, Included (answers k) (replies k) := by
      rintro k _ ⟨ys,observed,rfl⟩
      exact all k _ observed _ rfl
    have same := respects (composed (safe i)) le o o' _ ⟨xs,step,rfl⟩
    have result := (order (permuted i) replies o' _).mp same
    change ends ((assemble target).runs o' i) xs
    rw [Equations.unfold_at]
    exact result
  rintro _ ⟨xs,h,rfl⟩
  exact move q _ h xs rfl

theorem returns_iff (safe : ∀ i c, c ∈ src i → UsesBags c)
    (permuted : ∀ i, (src i).Perm (target i))
    (o o' : Order) (q : Q) (b : Multiset V) :
    (assemble src).Returns o q b ↔ (assemble target).Returns o' q b :=
  ⟨included safe permuted o o' q b,
    included (fun i c hc => safe i c ((permuted i).mem_iff.mpr hc))
      (fun i => (permuted i).symm) o' o q b⟩

end BagPrograms

end Mettapedia.GSLT.Compilation.BottomUp.Growing
