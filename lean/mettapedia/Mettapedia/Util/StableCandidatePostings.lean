module

import all Init.Data.List.Sort.Basic
public import Mettapedia.Util.ListBuckets

/-! # Ordered postings with a wildcard bucket
Store unkeyed occurrences just once. A keyed probe merges exactly two
subsequences by their original ordinal; collisions only add candidates.
An unkeyed probe returns the original stream. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Util.StableCandidatePostings
open ListBuckets
variable {α : Type}

/-- Merge two disjoint projections of one strictly ordered stream. -/
theorem merge_filters (rank : α → Nat) (left right : α → Bool)
    (exclusive : ∀ a, left a = true → right a = false) (xs : List α)
    (ordered : xs.Pairwise (fun a b => rank a < rank b)) :
    (xs.filter left).merge (xs.filter right) (fun a b => rank a ≤ rank b) =
      xs.filter (fun a => left a || right a) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨afterX, ordered⟩ := List.pairwise_cons.mp ordered
    specialize ih ordered
    cases l : left x with
    | true =>
      have r := exclusive x l
      simp only [List.filter_cons, l, r, Bool.false_eq_true, ite_false, ite_true,
        Bool.true_or] at ⊢
      cases h : xs.filter right with
      | nil => simpa [h] using congrArg (x :: ·) ih
      | cons y ys =>
        have lt := afterX y (List.mem_filter.mp (h ▸ List.mem_cons_self)).1
        simpa [h, List.merge, Nat.le_of_lt lt] using congrArg (x :: ·) ih
    | false =>
      cases r : right x with
      | false => simpa [List.filter_cons,l,r] using ih
      | true =>
        simp only [List.filter_cons, l, r, Bool.false_eq_true, ite_false, ite_true, Bool.false_or]
        cases h : xs.filter left with
        | nil => simpa [h] using congrArg (x :: ·) ih
        | cons y ys =>
          have lt := afterX y (List.mem_filter.mp (h ▸ List.mem_cons_self)).1
          simpa [h, List.merge, Nat.not_le_of_lt lt] using congrArg (x :: ·) ih

structure Table (α : Type) where
  all : List α
  buckets : Array (List α)

def number {n : Nat} : Option (Fin n) → Nat
  | none => 0
  | some k => k.val + 1

def prepare {n : Nat} (bucket : α → Option (Fin n)) (xs : List α) : Table α :=
  ⟨xs, build (fun a => number (bucket a)) (n+1) xs⟩

def probe {n : Nat} (rank : α → Nat) (t : Table α) : Option (Fin n) → List α
  | none => t.all
  | some k => (t.buckets[0]?.getD []).merge (t.buckets[k.val+1]?.getD [])
      (fun a b => rank a ≤ rank b)

def keep {n : Nat} (key query : Option (Fin n)) : Bool :=
  match key,query with
  | some a,some b => a == b
  | _,_ => true

theorem probe_exact {n : Nat} (bucket : α → Option (Fin n)) (rank : α → Nat) (xs : List α)
    (ordered : xs.Pairwise (fun a b => rank a < rank b)) (q : Option (Fin n)) :
    probe rank (prepare bucket xs) q = xs.filter (fun a => keep (bucket a) q) := by
  cases q with
  | none => simp [probe, prepare, keep]
  | some k =>
    have inside : k.val+1 < n+1 := Nat.succ_lt_succ k.isLt
    simp only [probe, prepare, build_eq, Array.getElem?_ofFn, Nat.zero_lt_succ,
      inside, ↓reduceDIte, Option.getD_some]
    rw [merge_filters _ _ _ _ _ ordered]
    · apply List.filter_congr
      intro a _
      cases h : bucket a <;> simp [number,keep,Fin.ext_iff]
    · intro a h
      cases ha : bucket a <;> simp_all [number]

theorem ordinal_order (xs : List α) (start : Nat := 0) :
    (xs.zipIdx start).Pairwise (fun a b => a.2 < b.2) := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.pairwise_cons]
    exact ⟨fun y h => List.le_snd_of_mem_zipIdx h,ih _⟩

/-- Removing certified empty blocks preserves a partial ordered traversal,
including a decline from any retained occurrence. -/
theorem traverse_exact {β : Type} (f : α → Option (List β)) (include_ : α → Bool)
    (xs : List α) (absent : ∀ a ∈ xs, include_ a = false → f a = some []) :
    ((xs.filter include_).mapM f).map List.flatten = (xs.mapM f).map List.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (fun a h => absent a (List.mem_cons_of_mem _ h))
    cases h : include_ x <;> simp [h,List.mapM_cons]
    · rw [absent x List.mem_cons_self h]
      cases l : xs.mapM f <;> simp_all
    · cases first : f x <;> simp
      cases l : xs.mapM f <;> cases r : (xs.filter include_).mapM f <;> simp_all

end Mettapedia.Util.StableCandidatePostings

