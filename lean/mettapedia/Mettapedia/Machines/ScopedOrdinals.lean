module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fintype.Card

/-!
# Fresh coordinates for nested binders

A variable is named by a key and the number of earlier live binders
with that key. Only the active scope counts. The same allocation is
obtained by scanning the scope, saving and restoring a local count, or
using a sparse map over the keys with nonzero counts. A definition
installed directly as a value need not allocate a variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ScopedOrdinals

variable {K : Type} [DecidableEq K]

abbrev Book (K : Type) := K → Nat

def counts (active : List K) : Book K := fun k => active.count k

def issue (k : K) (book : Book K) : K × Nat := (k,book k)

def push (k : K) (book : Book K) : Book K := Function.update book k (book k + 1)

def pop (k : K) (book : Book K) : Book K := Function.update book k (book k - 1)

theorem push_counts (k : K) (active : List K) :
    push k (counts active) = counts (k :: active) := by
  funext j
  by_cases same : j = k
  · subst j; simp [push,counts]
  · simp [push,counts,same,Ne.symm same]

theorem restore (k : K) (book : Book K) : pop k (push k book) = book := by
  funext j
  by_cases h : j = k <;> simp [push,pop,h]

theorem pop_counts (k : K) (active : List K) :
    pop k (counts (k :: active)) = counts active := by rw [← push_counts,restore]

/-- The order of the list is the order of de Bruijn indices. -/
def names : List K → List (K × Nat)
  | [] => []
  | k :: ks => issue k (counts ks) :: names ks

theorem issued (active : List K) (k : K) (i : Nat) :
    (k,i) ∈ names active ↔ i < counts active k := by
  induction active with
  | nil => simp [names,counts]
  | cons h t ih =>
    rw [names,List.mem_cons,ih,← push_counts]
    by_cases same : k = h
    · subst k
      simp only [issue,push,Prod.mk.injEq,true_and,Function.update_self]
      omega
    · simp [issue,push,same]

theorem fresh (k : K) (active : List K) : issue k (counts active) ∉ names active :=
  fun h => (Nat.lt_irrefl _) ((issued ..).mp h)

theorem unique (active : List K) : (names active).Nodup := by
  induction active with
  | nil => exact .nil
  | cons h t ih => exact List.nodup_cons.mpr ⟨fresh h t,ih⟩

theorem stable (outer inner : List K) : names outer <:+ names (inner ++ outer) := by
  induction inner with
  | nil => exact List.suffix_refl _
  | cons h _ ih => exact ih.trans (List.suffix_cons _ _)

/-- A different encoding may permute the second coordinates. Its
capacity must still cover every live occurrence for the selected key. -/
theorem least {n : Nat} (active : List K) (k : K)
    (encode : (K × Nat) → Fin n)
    (separate : ∀ i j, (k,i) ∈ names active → (k,j) ∈ names active →
      encode (k,i) = encode (k,j) → i = j) :
    counts active k ≤ n := by
  let code := fun i : Fin (counts active k) => encode (k,i.val)
  have injective : Function.Injective code := by
    intro i j eq
    exact Fin.ext (separate _ _ ((issued ..).mpr i.isLt) ((issued ..).mpr j.isLt) eq)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code injective

/-- Only aliases of the current key can affect the count. -/
theorem relabel {V : Type} [DecidableEq V] (f : K → V) (active : List K) (k : K) :
    counts (active.map f) (f k) = counts active k ↔
      ∀ a ∈ active, f a = f k → a = k := by
  induction active with
  | nil => simp [counts]
  | cons a xs ih =>
    by_cases eq : a = k
    · subst a; simpa [counts] using ih
    by_cases hit : f a = f k
    · have h := List.count_le_count_map (l := xs) (f := f) (x := k)
      simp [counts,eq,hit]
      omega
    · simp [counts] at ih
      simpa [counts,List.count_cons,eq,hit] using ih

theorem active_only :
    issue 5 (counts ([5,7,5] : List Nat)) = (5,2) ∧
    issue 5 (pop 5 (counts ([5,7,5] : List Nat))) = (5,1) ∧
    issue 5 (counts ([7,5] : List Nat)) ∈ names ([5,7,5] : List Nat) := by decide

end Mettapedia.Machines.ScopedOrdinals
