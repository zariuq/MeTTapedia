module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentPower

/-!
# Reachable maxima separate the images at every later stage

All term maps are identity maps. At the proof observation, expansions
from one retry have maximum length exactly two to the number of rounds.
Advancing both sides to a common stage cannot erase this difference.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace RetryTrial

open Series
open Trials (h L)
open Derived.Growth (strict)
open _root_.CategoryTheory

abbrev diagram := tower retryReader

def longest : ℕ → ℕ
  | 0 => 0
  | n+1 => longest n + longest n + 1

theorem maximal_length (n : ℕ) : (word (h (longest n)).block.val).length = 2^n := by
  rw [viewed,List.length_replicate]
  induction n with
  | zero => rfl
  | succ n ih => rw [longest,pow_succ];omega

theorem peak (n : ℕ) :
    (atDepth retryReader n).carries (h 0) (h (longest n)) := by
  induction n with
  | zero =>
    rw [zero]
    exact image_id _
  | succ n ih =>
    rw [succ]
    exact ⟨_,ih,doubled _⟩

theorem bound (n : ℕ) (q : History L)
    (yes : (atDepth retryReader n).carries (h 0) q) :
    (word q.block.val).length ≤ 2^n := by
  have limit := power_bound _ at_most_two n _ _ yes
  change _ ≤ 1 * 2^n at limit
  rwa [one_mul] at limit

def replies (n : ℕ) := histories.direct (atDepth retryReader n) {h 0}

theorem distinct_replies {m n : ℕ} (same : replies m = replies n) : m = n := by
  have le (i j : ℕ) (eq : replies i = replies j) : i ≤ j := by
    have mem : h (longest i) ∈ replies i := ⟨_,Set.mem_singleton _,peak i⟩
    rw [eq] at mem
    obtain ⟨_,pr,hit⟩ := mem
    obtain rfl := Set.mem_singleton_iff.mp pr
    have cmp := bound j _ hit
    rw [maximal_length] at cmp
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cmp
  exact le_antisymm (le _ _ same) (le _ _ same.symm)

theorem later {i j : ℕ} (u : i ⟶ j) (n : ℕ) :
    histories.direct (diagram.F.map u) (replies n) = replies (n+(j-i)) := by
  unfold replies
  rw [add,strict.direct_comp]

theorem separated {m n : ℕ} (i : ℕ)
    (same : strict.pack diagram i (replies m) = strict.pack diagram i (replies n)) :
    m = n := by
  obtain ⟨j,u,v,eq⟩ := (strict.pack_eq ..).mp same
  erw [later u,later v] at eq
  exact Nat.add_right_cancel (distinct_replies eq)

theorem term_fixed (n : ℕ) : (atDepth retryReader n).term = id := by
  induction n with
  | zero => rw [zero];rfl
  | succ n ih =>
    rw [succ]
    change retryReader.term ∘ (atDepth retryReader n).term = _
    rw [ih];rfl

end RetryTrial

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
