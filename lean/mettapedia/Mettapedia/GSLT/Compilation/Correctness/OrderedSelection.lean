module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPanels

/-!
# Stable subsequences with explicit ordinal transport

A later use of the same declaration addresses premises by their new
positions. The rank counts all preceding selected positions, including
earlier equal premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Layout

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

variable {α β γ : Type} (k l : Nat → Bool) (f : α → β) (g : β → γ)

def rank : Nat → Nat
  | 0 => 0
  | n + 1 => rank n + if k n then 1 else 0

def select : Nat → List α → List β
  | _,[] => []
  | j,x :: xs =>
    if k j then f x :: select (j+1) xs else select (j+1) xs

def both (j : Nat) := k j && l (rank k j)

theorem select_comp (j : Nat) (xs : List α) :
    select (both k l) (g ∘ f) j xs =
      select l g (rank k j) (select k f j xs) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [select,select,ih,rank,both]
    by_cases h : k j <;> simp [h,select]

theorem rank_le (j m : Nat) : rank k j ≤ rank k (j+m) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [Nat.add_succ,rank]; omega

theorem index_aux {xs : List α} {x : α} {m : Nat} (j : Nat)
    (atX : xs[m]? = some x) (ok : k (j+m)) :
    (select k f j xs)[rank k (j+m) - rank k j]? = some (f x) := by
  induction xs generalizing j m with
  | nil => contradiction
  | cons y ys ih =>
    cases m with
    | zero =>
      obtain rfl := Option.some.inj atX
      simp only [Nat.add_zero] at ok
      simp [select,ok]
    | succ m =>
      have eq : j + (m+1) = j+1+m := by omega
      rw [eq] at ok ⊢
      have tail := ih (j+1) (m := m) atX ok
      have le := rank_le k (j+1) m
      rw [select]
      split
      · rename_i h
        have add : rank k (j+1+m) - rank k j =
            (rank k (j+1+m) - rank k (j+1)) + 1 := by
          have step : rank k (j+1) = rank k j + 1 := by simp [rank,h]
          omega
        rw [add,List.getElem?_cons_succ]
        exact tail
      · rename_i no
        have step : rank k (j+1) = rank k j := by simp [rank,no]
        rw [← step]
        exact tail

theorem index {xs : List α} {x : α} {m : Nat} (atX : xs[m]? = some x) (ok : k m) :
    (select k f 0 xs)[rank k m]? = some (f x) := by
  simpa [rank] using index_aux k f 0 atX (by simpa)

theorem mem_aux {xs : List α} {y : β} {j : Nat} (hit : y ∈ select k f j xs) :
    ∃ (m : Nat), ∃ x, xs[m]? = some x ∧ k (j+m) ∧ f x = y := by
  induction xs generalizing j with
  | nil => contradiction
  | cons x xs ih =>
    rw [select] at hit
    have later (h : y ∈ select k f (j+1) xs) :
        ∃ (m : Nat), ∃ z, (x::xs)[m]? = some z ∧ k (j+m) ∧ f z = y := by
      obtain ⟨m,z,atZ,yes,out⟩ := ih h
      exact ⟨m+1,z,atZ,by rwa [show j+(m+1) = j+1+m by omega],out⟩
    split at hit
    · rename_i ok
      rcases List.mem_cons.mp hit with rfl | tail
      · exact ⟨0,x,rfl,ok,rfl⟩
      · exact later tail
    · exact later hit

theorem select_iff {xs : List α} {y : β} :
    y ∈ select k f 0 xs ↔ ∃ (m : Nat), ∃ x, xs[m]? = some x ∧ k m ∧ f x = y := by
  constructor
  · intro hit
    simpa using mem_aux k f hit
  · rintro ⟨m,x,atX,yes,rfl⟩
    exact List.mem_of_getElem? (index k f atX yes)

theorem select_all (xs : List α) (j : Nat) :
    select (fun _ => true) f j xs = xs.map f := by
  induction xs generalizing j <;> simp [select, *]

#print axioms select_comp
#print axioms index

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Layout
