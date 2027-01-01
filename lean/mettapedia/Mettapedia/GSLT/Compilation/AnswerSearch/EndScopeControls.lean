module

public import Mettapedia.GSLT.Compilation.AnswerSearch.EndScope
public import Mathlib.Data.Multiset.Count

/-!
# Multiplicity, exhaustion and an endless neighboring task

The fourth question asks the first twice. Its first call has three
ways to reach the second. They share the code of the continuation
but remain three occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PrivateBags.Examples

open Multiset

variable {R : Type}

inductive Question where
  | a | b | c | d

inductive Answer where
  | a | b
  deriving DecidableEq

inductive Job where
  | ask (q : Question) (k : Answer → Job ⊕ Answer)

def work : Task Job Answer
  | .ask .a k => {k .a,k .b,k .a}
  | .ask .b _ => 0
  | .ask .c k => {k .a,.inl (.ask .c k)}
  | .ask .d k => {.inl (.ask .a (fun _ => .inl (.ask .a k)))}

def question (q : Question) : Bag Job Answer := {.inl (.ask q .inr)}

def three : Multiset Answer := {.a,.b,.a}
def nine := three + (three + three)

theorem sizes : nine.count .a = 6 ∧ nine.count .b = 3 := by decide +kernel

theorem finite_a : Finishes work (question .a) three := by
  refine (collect_iff _ _ _ (packed _)).mpr ⟨1,?_⟩
  simp [rounds,every,question,work,three,pack]

theorem finite_b : Finishes work (question .b) 0 := by
  refine (collect_iff _ _ _ (packed _)).mpr ⟨1,?_⟩
  simp [rounds,every,question,work,pack]

theorem finite_d : Finishes work (question .d) nine := by
  refine (collect_iff _ _ _ (packed _)).mpr ⟨3,?_⟩
  simp [rounds,every,question,work,nine,three,pack]

theorem exactly_two (k : Answer → R) (x : R) :
    Close work (question .d) k x ↔ x = k .a ∨ x = k .b := by
  rw [closes work finite_d]
  simp [nine,three,eq_comm,or_left_comm,or_comm]

theorem all_nine (k : Multiset Answer → R) (x : R) :
    Gather work (question .d) k x ↔ x = k nine :=
  gathers work finite_d k x

theorem no_first (k : Answer → R) (x : R) :
    ¬Close work (question .b) k x := by simp [closes work finite_b]

theorem empty_bag (k : Multiset Answer → R) : Gather work (question .b) k (k 0) :=
  (gathers work finite_b k _).mpr rfl

theorem loop_remains (n : Nat) :
    Sum.inl (Job.ask .c Sum.inr) ∈ rounds work n (question .c) := by
  induction n with
  | zero => simp [rounds,question]
  | succ n ih =>
    rw [advance]
    apply mem_bind.mpr
    exact ⟨_,ih,by simp [work]⟩

theorem productive (k : Answer → R) : Close work (question .c) k (k .a) := by
  apply Close.select (one_round work (question .c))
  simp [every,question,work]

theorem never_done (k : Multiset Answer → R) (x : R) :
    ¬Gather work (question .c) k x := by
  rintro ⟨path⟩
  obtain ⟨n,eq⟩ := Finishes.exactly work path
  have here := loop_remains n
  rw [eq] at here
  exact packed _ _ here

end Mettapedia.GSLT.Compilation.AnswerSearch.PrivateBags.Examples
