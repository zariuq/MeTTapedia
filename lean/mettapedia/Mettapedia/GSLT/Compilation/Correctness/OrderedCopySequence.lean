module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyOrigins

/-!
# Reindexing exact proof and observation sequences

Expansion keeps every copy at a determined target index. Its
converse recovers the original position, even for equal data at
adjacent positions. The list operation respects composition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Order

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

variable {α β γ : Type} (k l : Counts) (f : α → β) (g : β → γ)

def expand : Nat → List α → List β
  | _,[] => []
  | j,x :: xs => List.replicate (k j) (f x) ++ expand (j+1) xs

theorem repeated (x : α) (xs : List α) (j n : Nat) :
    expand k f j (List.replicate n x ++ xs) =
      List.replicate (span k j n) (f x) ++ expand k f (j+n) xs := by
  induction n generalizing j with
  | zero => simp [span]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,expand,ih,← List.append_assoc,
      List.replicate_append_replicate,span_succ,show j + n.succ = j+1+n by omega]

theorem expand_comp (j : Nat) (xs : List α) :
    expand (comp k l) (g ∘ f) j xs =
      expand l g (rank k j) (expand k f j xs) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [expand,expand,repeated,ih,rank]
    rfl

theorem index_aux {xs : List α} {x : α} {m n j : Nat}
    (seen : xs[n]? = some x) (origin : Origin k (j+n) (rank k j + m)) :
    (expand k f j xs)[m]? = some (f x) := by
  induction xs generalizing j n m with
  | nil => contradiction
  | cons a xs ih =>
    rw [expand]
    cases n with
    | zero =>
      obtain rfl := Option.some.inj seen
      rw [Origin,Nat.add_zero,rank] at origin
      have use : m < k j := by omega
      rw [List.getElem?_append_left (by rw [List.length_replicate];exact use),
        List.getElem?_replicate_of_lt use]
    | succ n =>
      have eq : j+(n+1) = j+1+n := by omega
      rw [eq] at origin
      have le := (monotone k (Nat.le_add_right (j+1) n)).trans origin.1
      rw [rank] at le
      rw [List.getElem?_append_right (by rw [List.length_replicate];omega),List.length_replicate]
      apply ih (n := n) seen
      rw [show rank k (j+1) + (m - k j) = rank k j + m by rw [rank];omega]
      exact origin

theorem origin_aux {xs : List α} {y : β} {m j : Nat}
    (hit : (expand k f j xs)[m]? = some y) :
    ∃ (n : Nat), ∃ x, xs[n]? = some x ∧ Origin k (j+n) (rank k j + m) ∧ f x = y := by
  induction xs generalizing j m with
  | nil => contradiction
  | cons a xs ih =>
    rw [expand] at hit
    by_cases small : m < k j
    · rw [List.getElem?_append_left (by rw [List.length_replicate];exact small),
        List.getElem?_replicate_of_lt small] at hit
      exact ⟨0,a,rfl,by rw [Origin,Nat.add_zero,rank];omega,Option.some.inj hit⟩
    · rw [List.getElem?_append_right (by rw [List.length_replicate];omega),
        List.length_replicate] at hit
      obtain ⟨n,x,atN,origin,same⟩ := ih hit
      rw [show rank k (j+1) + (m - k j) = rank k j + m by rw [rank];omega] at origin
      exact ⟨n+1,x,atN,by rwa [show j+(n+1) = j+1+n by omega],same⟩

theorem index {xs : List α} {x : α} {m n : Nat}
    (seen : xs[n]? = some x) (origin : Origin k n m) :
    (expand k f 0 xs)[m]? = some (f x) := by
  exact index_aux k f seen (by simpa [rank])

theorem origin {xs : List α} {y : β} {m : Nat}
    (hit : (expand k f 0 xs)[m]? = some y) :
    ∃ (n : Nat), ∃ x, xs[n]? = some x ∧ Origin k n m ∧ f x = y := by
  simpa [rank] using origin_aux k f hit

theorem mem {xs : List α} {y : β} :
    y ∈ expand k f 0 xs ↔ ∃ (n : Nat), ∃ x, xs[n]? = some x ∧ 0 < k n ∧ f x = y := by
  constructor
  · intro h
    obtain ⟨_,atM⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨n,x,atN,prior,same⟩ := origin k f atM
    exact ⟨n,x,atN,prior.used,same⟩
  · rintro ⟨n,x,atN,used,rfl⟩
    exact List.mem_of_getElem? (index k f atN (first used))

theorem expand_once (j : Nat) (xs : List α) :
    expand once f j xs = xs.map f := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih => rw [expand,ih];rfl

def count (keep : Nat → Bool) : Counts := fun n => if keep n then 1 else 0

theorem expand_count (keep : Nat → Bool) (j : Nat) (xs : List α) :
    expand (count keep) f j xs = Layout.select keep f j xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [expand,ih,Layout.select,count]
    split <;> rfl

#print axioms expand_comp
#print axioms origin
#print axioms index

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Order
