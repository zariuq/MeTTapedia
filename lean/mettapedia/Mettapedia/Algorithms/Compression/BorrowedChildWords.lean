module

public import Mettapedia.Algorithms.Compression.CompactDag

/-!
# One contiguous child read and repeated indexed reads

An expression can lend its child coordinates in written order to an
admission into a different heap. The order and multiplicities are the
same as individual lookups. A logical growing prefix is weaker than a
physical loan: moving the source invalidates the old loan even when all
the old indices still denote the same children.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.Compression.BorrowedChildWords

open CompactDag (gather)

universe u
variable {Child : Type u}

def word (pool : List Child) (start width : Nat) : List Child :=
  (pool.drop start).take width

theorem indexed_eq_word (pool : List Child) (start width : Nat)
    (valid : start + width ≤ pool.length) :
    gather pool (List.range' start width) = some (word pool start width) := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    have inside : start < pool.length := by omega
    rw [List.range'_succ, gather, List.getElem?_eq_getElem inside,
      ih (start + 1) (by omega)]
    unfold word
    conv_rhs => rw [List.drop_eq_getElem_cons inside]
    rfl

/-- Growing the logical pool after the child word retains every coordinate. -/
theorem word_append (pool more : List Child) (start width : Nat)
    (valid : start + width ≤ pool.length) :
    word (pool ++ more) start width = word pool start width := by
  unfold word
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  simp
  omega

structure Pool (Child : Type u) where
  generation : Nat
  items : List Child

structure Span where
  generation : Nat
  start : Nat
  width : Nat

def issue (pool : Pool Child) (start width : Nat) : Option Span :=
  if start + width ≤ pool.items.length then
    some ⟨pool.generation, start, width⟩
  else none

def read (pool : Pool Child) (span : Span) : Option (List Child) :=
  if pool.generation = span.generation ∧ span.start + span.width ≤ pool.items.length then
    some (word pool.items span.start span.width)
  else none

theorem issued_exact {pool : Pool Child} {start width : Nat} {span : Span}
    (issued : issue pool start width = some span) :
    read pool span = gather pool.items (List.range' start width) := by
  unfold issue at issued
  split at issued
  · rename_i valid
    obtain rfl := Option.some.inj issued
    rw [indexed_eq_word _ _ _ valid]
    simp [read, valid]
  · contradiction

/-- The moving allocator can preserve the logical prefix, or even move
without changing a single value. Its new base is not the previous loan. -/
def move (pool : Pool Child) (more : List Child) : Pool Child :=
  ⟨pool.generation + 1, pool.items ++ more⟩

theorem moved_refuses {pool : Pool Child} {start width : Nat} {span : Span}
    (issued : issue pool start width = some span) (more : List Child) :
    read (move pool more) span = none := by
  unfold issue at issued
  split at issued
  · obtain rfl := Option.some.inj issued
    simp [read, move]
  · contradiction

theorem reacquired_exact (pool : Pool Child) (start width : Nat) (more : List Child)
    (valid : start + width ≤ pool.items.length) :
    ((issue (move pool more) start width).bind (read (move pool more))) =
      gather pool.items (List.range' start width) := by
  rw [indexed_eq_word _ _ _ valid]
  have extended : start + width ≤ pool.items.length + more.length := by omega
  simp [issue, read, move, extended, word_append _ _ _ _ valid]

theorem duplicate_children_remain_in_order :
    (issue (⟨1, [5, 7, 5, 8]⟩ : Pool Nat) 0 3).bind
      (read (⟨1, [5, 7, 5, 8]⟩ : Pool Nat)) = some [5, 7, 5] := by decide

theorem identical_contents_do_not_keep_an_old_loan :
    let pool : Pool Nat := ⟨1, [5, 7, 5, 8]⟩
    (move pool []).items = pool.items ∧
      (issue pool 0 3).bind (read (move pool [])) = none := by decide

end Mettapedia.Algorithms.Compression.BorrowedChildWords
