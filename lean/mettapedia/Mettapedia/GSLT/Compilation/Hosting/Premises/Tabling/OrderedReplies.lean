module

public import Mathlib.Data.List.Basic

/-! A consumer of a tabled premise can retain its reply ceiling and current
position. Publishing more replies preserves the ordered replies still owed to
that consumer. A subsequent wake can see the newly published suffix. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling

/-- Visit a saved reply sequence in order. A denied charge ends this read. -/
def forEachPaid {m : Type → Type} [Monad m] {Reply : Type} (pay : m Bool)
    (visit : Reply → m Unit) : List Reply → m Unit
  | [] => pure ()
  | reply :: later => do
    unless ← pay do return ()
    visit reply
    forEachPaid pay visit later

namespace ReplyCursor

structure Cursor where
  next : Nat
  ceiling : Nat
  bounded : next ≤ ceiling

variable {Reply : Type*}

def begin (answers : List Reply) : Cursor := ⟨0, answers.length, Nat.zero_le _⟩

def advance (cursor : Cursor) (live : List Reply) (allowance : Nat) : Cursor × List Reply :=
  let used := min allowance (cursor.ceiling - cursor.next)
  (⟨cursor.next + used, cursor.ceiling, by have := cursor.bounded; omega⟩,
    (live.drop cursor.next).take used)

theorem advance_append (cursor : Cursor) (captured added : List Reply) (allowance : Nat)
    (available : cursor.ceiling ≤ captured.length) :
    advance cursor (captured ++ added) allowance = advance cursor captured allowance := by
  unfold advance
  dsimp only
  congr 1
  rw [List.take_drop, List.take_drop,
    List.take_append_of_le_length (by have := cursor.bounded; omega)]

theorem delivered_count (cursor : Cursor) (live : List Reply) (allowance : Nat)
    (available : cursor.ceiling ≤ live.length) :
    (advance cursor live allowance).2.length = min allowance (cursor.ceiling - cursor.next) := by
  simp only [advance, List.length_take, List.length_drop]
  omega

theorem advance_split (cursor : Cursor) (live : List Reply) (first more : Nat) :
    advance cursor live (first + more) =
      let part := advance cursor live first
      let rest := advance part.1 live more
      (rest.1, part.2 ++ rest.2) := by
  have used :
      min (first + more) (cursor.ceiling - cursor.next) =
        min first (cursor.ceiling - cursor.next) +
        min more (cursor.ceiling - (cursor.next + min first (cursor.ceiling - cursor.next))) := by
    omega
  apply Prod.ext
  · unfold advance
    dsimp only
    congr 1
    omega
  · simp only [advance, used, List.take_add, List.drop_drop]

theorem resume_after_publication (cursor : Cursor) (captured added : List Reply) (first more : Nat)
    (available : cursor.ceiling ≤ captured.length) :
    let part := advance cursor captured first
    let rest := advance part.1 (captured ++ added) more
    (rest.1, part.2 ++ rest.2) = advance cursor captured (first + more) := by
  dsimp only
  rw [advance_append _ _ _ _ (show (advance cursor captured first).1.ceiling ≤ captured.length
    from available)]
  exact (advance_split cursor captured first more).symm

theorem finish (captured : List Reply) :
    (advance (begin captured) captured captured.length).2 = captured := by
  simp [advance, begin]

namespace Controls

example :
    let captured := [7, 7, 9]
    let part := advance (begin captured) captured 1
    let rest := advance part.1 (captured ++ [5, 6]) 10
    (part.2, rest.2) = ([7], [7, 9]) := by decide +kernel

example : (advance (begin [7, 9]) [9, 7] 2).2 ≠ (advance (begin [7, 9]) [7, 9] 2).2 := by
  decide +kernel

end Controls

end ReplyCursor

/-- Visit a suffix by array index, paying before visiting each reply. -/
def scanIndexed {m : Type → Type} [Monad m] {Reply : Type} (pay : m Bool) (attempt : Reply → m Unit)
    (replies : Array Reply) : Nat → Nat → m Unit
  | 0, _ => pure ()
  | fuel + 1, index =>
    if inside : index < replies.size then do
      unless ← pay do return ()
      attempt replies[index]
      scanIndexed pay attempt replies fuel (index + 1)
    else pure ()

theorem scanIndexed_refines {m : Type → Type} [Monad m] {Reply : Type} (pay : m Bool) (attempt : Reply → m Unit)
    (replies : Array Reply) (fuel index : Nat) (enough : replies.size - index ≤ fuel) :
    scanIndexed pay attempt replies fuel index = forEachPaid pay attempt (replies.toList.drop index) := by
  induction fuel generalizing index with
  | zero =>
      have past : replies.toList.length ≤ index := by rw [Array.length_toList]; omega
      simp [scanIndexed, List.drop_eq_nil_of_le past, forEachPaid]
  | succ fuel ih =>
      by_cases inside : index < replies.size
      · have inList : index < replies.toList.length := by simpa only [Array.length_toList] using inside
        have row : replies.toList.drop index = replies[index] :: replies.toList.drop (index + 1) := by
          rw [List.drop_eq_getElem_cons inList, Array.getElem_toList inList]
        have tail := ih (index + 1) (by omega)
        simp only [scanIndexed, inside, dite_true, row, forEachPaid, tail]
      · have past : replies.toList.length ≤ index := by rw [Array.length_toList]; omega
        simp [scanIndexed, inside, List.drop_eq_nil_of_le past, forEachPaid]

end Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling
