module

public import Mettapedia.Machines.Specialization.ScopedCandidateChoice

/-! # Preserve the enumeration contract of a broad posting

The ordinary dispatcher uses a different enumerator for a broad posting.
Even two complete enumerators can expose different first matches. Choose
between secondary postings only on the side where source order is already
the contract. No assumption about the fallback's ordering is needed.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Machines.Specialization.PostingOrder

open ScopedCandidateChoice

variable {α β : Type}

def cutoff (size : Nat) := size - size / 4

def dispatch (size : Nat) (primary fallback : List α) :=
  if cutoff size ≤ primary.length then fallback else primary

def choose (size : Nat) (primary secondary : List α) :=
  if cutoff size ≤ primary.length then primary else shorter primary secondary

theorem dispatch_choice (size : Nat) (a b fallback : List α) :
    dispatch size (choose size a b) fallback =
      if cutoff size ≤ a.length then fallback else shorter a b := by
  by_cases broad : cutoff size ≤ a.length
  · simp [dispatch, choose, broad]
  · have small : (shorter a b).length < cutoff size := by
      unfold shorter
      split <;> omega
    simp [dispatch, choose, broad, Nat.not_le.mpr small]

theorem ordered_read {S : Mettapedia.OSLF.Binding.Signature} {m n : Nat}
    (a : Coordinate α S n) (b : Coordinate α S m)
    (rank : α → Nat) (rows fallback : List α)
    (order : rows.Pairwise (fun i j => rank i < rank j)) (one : α → Option (List β))
    (miss : ∀ x ∈ rows, ¬ (a.available x ∧ b.available x) → one x = some []) :
    let first := a.candidates rank rows
    let second := b.candidates rank rows
    let after := choose rows.length first second
    ((dispatch rows.length after fallback).mapM one).map List.flatten =
      ((dispatch rows.length first fallback).mapM one).map List.flatten := by
  dsimp only
  rw [dispatch_choice, dispatch]
  split
  · rfl
  · exact (shorter_exact a b rank rows order one miss).2.trans
      (a.traversal rank rows order one (fun x mem h =>
        miss x mem (fun pair => h pair.1))).symm

/-- Two matching rows in a four-row store. Moving the broadness
decision after secondary selection would change the first answer. -/
theorem first_control :
    let primary := [0,1,2,3]
    let secondary := [0,1]
    let fallback := [1,0,2,3]
    let answers := fun xs : List Nat => xs.filter (· < 2)
    answers (dispatch 4 primary fallback) = [1,0] ∧
    answers (dispatch 4 (shorter primary secondary) fallback) = [0,1] ∧
    answers (dispatch 4 (choose 4 primary secondary) fallback) = [1,0] := by
  decide +kernel

/-- A column is built by linking selected positions at the front. -/
def link (keepRow : α → Bool) (chain : List α) (row : α) : List α :=
  if keepRow row then row :: chain else chain

/-- Visiting positions from the end while prepending is a stable build.
The result is relative to the table as it stands at construction. -/
theorem fill (keepRow : α → Bool) (rows tail : List α) :
    rows.reverse.foldl (link keepRow) tail = rows.filter keepRow ++ tail := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    cases h : keepRow x <;> simp [link, h]

/-- A complete secondary posting for each of two columns. Either
selection gives the original traversal for any requested prefix. -/
theorem first_visits (a b : α → Bool) (rows : List α) (n : Nat) :
    let left := (rows.reverse.foldl (link a) []).filter b
    let right := (rows.reverse.foldl (link b) []).filter a
    (shorter left right).take n = (rows.filter (fun x => a x && b x)).take n := by
  have same : (fun x => b x && a x) = (fun x => a x && b x) := by
    funext x
    exact Bool.and_comm ..
  simp only [fill, List.append_nil, List.filter_filter, same]
  unfold shorter
  split <;> rfl

theorem prepend_control :
    let rows := [0,1,2,3,4]
    let even := fun x : Nat => x % 2 == 0
    (rows.foldl (link even) []).head? = some 4 ∧
    (rows.reverse.foldl (link even) []).head? = some 0 := by
  decide +kernel

end Mettapedia.Machines.Specialization.PostingOrder
