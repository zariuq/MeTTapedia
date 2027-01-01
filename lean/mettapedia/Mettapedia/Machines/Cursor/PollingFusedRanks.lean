module

public import Mettapedia.Machines.Cursor.PollingFused

/-!
# Copy numbers of adjacent equal entries in a retained posting

A cursor entering a subrange needs the ordinal among copies in the
original captured view, even when the subrange starts inside a run.
Counting backwards at every position can be quadratic. A forward scan
computes all local ordinals with one equality test per adjacent pair.
It supports both a retained streaming state and a table for random
access. Changing the view requires changing the table with it.

The algorithm needs no ordering on keys. Distinct runs of a repeated
key restart from zero, so distinct identity additionally requires
one contiguous run per key or an extra occurrence identifier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling.Fused.Ranks

variable {K : Type} [DecidableEq K]

/-- Count the preceding equal copies, with the most recent first. -/
def backward (x : K) : List K → Nat
  | [] => 0
  | y::ys => if x = y then backward x ys + 1 else 0

def fromLast (x : K) : Option (K × Nat) → Nat
  | none => 0
  | some (y,i) => if x = y then i+1 else 0

def lastCopy : List K → Option (K × Nat)
  | [] => none
  | x::xs => some (x,backward x xs)

theorem one (x : K) (history : List K) :
    fromLast x (lastCopy history) = backward x history := by
  cases history with
  | nil => rfl
  | cons y ys => by_cases h : x = y <;> simp [h,fromLast,lastCopy,backward]

/-- A position is tagged before any candidate filter runs. -/
def fill : Option (K × Nat) → List K → List Nat
  | _, [] => []
  | prior,x::xs =>
      let i := fromLast x prior
      i :: fill (some (x,i)) xs

theorem fill_size (prior : Option (K × Nat)) (xs : List K) :
    (fill prior xs).length = xs.length := by
  induction xs generalizing prior with
  | nil => rfl
  | cons _ _ ih => rw [fill,List.length_cons,ih,List.length_cons]

theorem resume (front history rest : List K) :
    fill (lastCopy history) (front ++ rest) =
      fill (lastCopy history) front ++ fill (lastCopy (front.reverse ++ history)) rest := by
  induction front generalizing history with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,fill,fill,one,List.cons_append,List.reverse_cons,List.append_assoc]
    exact congrArg (List.cons _) (ih (x::history))

theorem at_position (front : List K) (x : K) (rest : List K) :
    (fill none (front ++ x::rest))[front.length]? = some (backward x front.reverse) := by
  rw [show (none : Option (K × Nat)) = lastCopy [] by rfl, resume,
    List.getElem?_append_right (by rw [fill_size]),fill_size,Nat.sub_self,
    List.append_nil,fill,one]
  rfl

def table (xs : List K) : Array Nat := (fill none xs).toArray

theorem indexed (xs : List K) (i : Nat) (inside : i < xs.length) :
    (table xs)[i]? = some (backward xs[i] (xs.take i).reverse) := by
  have found := at_position (xs.take i) xs[i] (xs.drop (i+1))
  rw [← List.drop_eq_getElem_cons inside,List.take_append_drop,List.length_take,
      Nat.min_eq_left (Nat.le_of_lt inside)] at found
  simpa only [table,List.getElem?_toArray] using found

/-- The scan carries only the last key and its ordinal. -/
def forwardCost : Bool → List K → Nat
  | _,[] => 0
  | prior,_::xs => (if prior then 1 else 0) + forwardCost true xs

omit [DecidableEq K] in
theorem forward (xs : List K) :
    forwardCost true xs = xs.length ∧ forwardCost false xs = xs.length - 1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp [forwardCost,ih.1,Nat.add_comm]

/-- Count equality tests, including the first mismatch. -/
def comparisons (x : K) : List K → Nat
  | [] => 0
  | y::ys => 1 + if x = y then comparisons x ys else 0

def rescan : List K → List K → Nat
  | _,[] => 0
  | history,x::rest => comparisons x history + rescan (x::history) rest

theorem cost_upper (x : K) (xs : List K) : comparisons x xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih => rw [comparisons,List.length_cons]; split <;> omega

theorem same_cost (x : K) (n : Nat) : comparisons x (List.replicate n x) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,comparisons,ih,Nat.add_comm]

theorem exact_repeated (x : K) (n h : Nat) :
    2 * rescan (List.replicate h x) (List.replicate n x) + n =
      2 * h * n + n * n := by
  induction n generalizing h with
  | zero => simp [rescan]
  | succ n ih =>
    rw [List.replicate_succ,rescan,same_cost,← List.replicate_succ]
    have prev := ih (h+1)
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul] at prev
    rw [Nat.mul_add,Nat.mul_succ (2*h),Nat.succ_mul n (n+1),Nat.mul_succ n n]
    omega

theorem prices (x : K) (n : Nat) :
    2 * rescan [] (List.replicate n x) + n = n*n ∧
      forwardCost false (List.replicate n x) = n-1 := by
  exact ⟨by simpa using exact_repeated x n 0,by simp [(forward _).2]⟩

theorem resumed_copy (x : K) : (table [x,x])[1]? = some 1 ∧ fill none [x] = [0] := by
  rw [indexed _ _ (by simp)]
  simp [backward,fill,fromLast]

end Mettapedia.Machines.Cursor.Polling.Fused.Ranks
