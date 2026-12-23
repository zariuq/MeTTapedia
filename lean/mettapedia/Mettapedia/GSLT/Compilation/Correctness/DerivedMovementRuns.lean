module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementScripts
public import Mathlib.Order.WellFounded

/-!
# Infinite executions and the progress visible at a receiver

A cut carries a finite checked word at the displayed endpoints. It can
be empty and it can contain only changes of representative. Progress
counts proper firings, including a firing whose two endpoints agree.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

structure Run (X : Object) where
  state : ℕ → Pattern
  part : ℕ → Word
  checked : ∀ i, Checked X.stage (state i) (state (i+1)) (part i)

namespace Run

variable {X Y Z : Object} (t : Run X)

def segment (i : ℕ) : ℕ → Word
  | 0 => []
  | n+1 => segment i n ++ t.part (i+n)

theorem legal (i n : ℕ) : Checked X.stage (t.state i) (t.state (i+n)) (t.segment i n) := by
  induction n with
  | zero => exact (nil ..).mpr rfl
  | succ n ih =>
    rw [segment]
    exact (split ..).mpr ⟨_,ih,t.checked _⟩

def take (i n : ℕ) : Path X.stage :=
  ⟨_,_,_,t.legal i n⟩

def count (n : ℕ) := (proper (t.segment 0 n)).length

theorem tick (i : ℕ) :
    t.count (i+1) = t.count i + (proper (t.part i)).length := by
  simp only [count,segment,Nat.zero_add,proper,List.filterMap_append,List.length_append]

theorem monotone : Monotone t.count := by
  apply monotone_nat_of_le_succ
  intro i
  rw [tick]
  exact Nat.le_add_right ..

theorem stopped (i : ℕ) :
    t.count (i+1) = t.count i ↔ Silent (t.part i) := by
  rw [tick]
  simp [Silent]

theorem silence (i n : ℕ) :
    Silent (t.segment i n) ↔ ∀ k, i ≤ k → k < i+n → Silent (t.part k) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ => by omega,fun _ => rfl⟩
  | succ n ih =>
    rw [segment,show Silent (t.segment i n ++ t.part (i+n)) ↔
        Silent (t.segment i n) ∧ Silent (t.part (i+n)) by
      simp only [Silent,proper,List.filterMap_append,List.append_eq_nil_iff],ih]
    constructor
    · rintro ⟨earlier,last⟩ k lo hi
      by_cases endAt : k = i+n
      · exact endAt.symm ▸ last
      · exact earlier _ lo (by omega)
    exact fun h => ⟨fun k lo hi => h k lo (by omega),h _ (by omega) (by omega)⟩

def Active := ∀ n, ∃ i, n ≤ i ∧ ¬ Silent (t.part i)

theorem unbounded : t.Active ↔ ∀ n, ∃ k, n ≤ t.count k := by
  constructor
  · intro activity n
    induction n with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨k,le⟩ := ih
      obtain ⟨i,later,live⟩ := activity k
      have strict : t.count i < t.count (i+1) := lt_of_le_of_ne (t.monotone (by omega))
        (fun eq => live ((t.stopped _).mp eq.symm))
      exact ⟨_,Nat.succ_le_of_lt (lt_of_le_of_lt (le.trans (t.monotone later)) strict)⟩
  · intro many j
    by_contra! h
    have constant : ∀ i, j ≤ i → t.count i = t.count j := by
      intro i le
      induction i,le using Nat.le_induction with
      | base => rfl
      | succ i ij ih => exact ((t.stopped _).mpr (h i ij)).trans ih
    obtain ⟨k,le⟩ := many (t.count j+1)
    have big := le.trans (t.monotone (le_max_left k j))
    rw [constant _ (le_max_right ..)] at big
    omega

end Run

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
