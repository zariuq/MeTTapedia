module

public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceLimits
public import Mathlib.Data.List.Range

/-!
# Raising a reader allowance can keep an answer perpetually waiting

Zero can move to any positive number. Every target is a normal form.
Allowance b puts b new candidates before 1. Every single listing
contains 1, but a fresh run of b visits with allowance b never examines
its row. Keeping older passes live recovers every positive number.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch.Search

open Relation Control.FairOccurrenceEnumeration
universe u

/-- Until all the earlier requests have had their turn, the queued
request stays on the queue, even as new states are discovered. -/
theorem waits {X : Type u} [DecidableEq X] (read : X → Row X)
    {x : X} {s : Search X} (before after : List X)
    (position : s.queue = before ++ x :: after) (n : Nat) (early : n ≤ before.length) :
    x ∈ (run read n s).queue := by
  induction n generalizing s before after with
  | zero => simp [run,position]
  | succ n ih =>
    cases before with
    | nil => simp at early
    | cons y ys =>
      rw [run]
      let fresh := (read y).targets.dedup.filter fun z => decide (z ∉ s.found)
      exact ih ys (after ++ fresh) (by simp [visit,position,fresh]) (Nat.le_of_succ_le_succ early)

theorem Valid.awaiting {X : Type u} {step : X → X → Prop} {s : Search X} {r x : X}
    (v : s.Valid step r) (pending : x ∈ s.queue) : x ∉ s.forms := by
  intro h
  obtain ⟨row,p,_,_⟩ := mem_forms.mp h
  exact (List.nodup_append'.mp v.unique).2.2 (List.mem_map_of_mem p) pending

namespace Moving

def edge (x y : Nat) := x = 0 ∧ 0 < y

def offer (b x : Nat) : Row Nat :=
  if x = 0 then ⟨List.range' 2 b ++ [1],false⟩ else ⟨[],true⟩

theorem ok (b x : Nat) : (offer b x).Valid edge x := by
  by_cases root : x = 0
  · subst x
    constructor
    · intro y h
      simp [offer,List.mem_range'_1] at h
      exact ⟨rfl,by omega⟩
    · simp [offer]
  · constructor <;> simp [offer,root,edge]

theorem grows (x : Nat) :
    Enumerates (fun b => (offer b x).targets) (edge x) := by
  refine ⟨fun b => (ok b x).sound, ?_⟩
  rintro y ⟨rfl,pos⟩
  refine ⟨y,fun b hb => ?_⟩
  simp [offer,List.mem_range'_1]
  omega

theorem root_queue (b : Nat) :
    (visit (offer b) (beginAt 0)).queue = List.range' 2 b ++ [1] := by
  have unique : (List.range' 2 b ++ [1]).Nodup :=
    (List.nodup_range' 1).append (by simp) (by simp [List.mem_range'_1])
  change ((List.range' 2 b ++ [1]).dedup.filter (fun y => decide (y ∉ [0]))) = _
  rw [List.dedup_eq_self.mpr unique]
  apply List.filter_eq_self.mpr
  intro y h
  simp [List.mem_range'_1] at h
  simp only [decide_eq_true_eq,List.mem_singleton]
  omega

theorem diagonal_misses (b : Nat) : 1 ∉ (run (offer b) b (beginAt 0)).forms := by
  cases b with
  | zero => simp [run,beginAt,forms]
  | succ n =>
    apply (initial.run (ok (n+1)) (n+1)).awaiting
    rw [run]
    exact waits _ (List.range' 2 (n+1)) [] (root_queue _) _ (by simp)

theorem every_positive (y : Nat) (positive : 0 < y) :
    ∃ k, ∀ n ≥ k, y ∈ reports offer 0 n := by
  have endings : ∀ x, (¬∃ z, edge x z) → ∃ k, ∀ b ≥ k, (offer b x).complete = true := by
    intro x h
    have neq : x ≠ 0 := fun eq => h ⟨1,eq,by decide⟩
    exact ⟨0,fun _ _ => by simp [offer,neq]⟩
  exact (reports_exact ok grows endings 0).complete y
    ⟨.single ⟨rfl,positive⟩,fun ⟨_,eq,_⟩ => (Nat.ne_of_gt positive) eq⟩

end Moving
end Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch.Search
