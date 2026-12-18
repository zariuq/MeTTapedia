module

public import Mathlib.Computability.Halting
public import Mettapedia.CategoryTheory.DelayedDiagram

/-!
# Cancellation and decidability in a family of filtered diagrams

Fix one arrow. A finite stage either has not yet used the arrow or
has passed through it. The choice at a given stage is primitive
recursive in a program code and the stage number.

For a fixed pair of incoming maps, equality in the filtered target is
recursively enumerable as a predicate of that code. For *every* fixed
pair, inequality is also recursively enumerable exactly when the arrow
is a monomorphism. The positive direction concerns one pair at a time.
It does not assume or produce an equality algorithm on the hom-sets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.DelayedDiagram

open _root_.CategoryTheory
open Nat.Partrec (Code)

universe u

def signal (c : Code) (n : ℕ) := (c.evaln n 0).isSome

theorem signal_effective : Primrec fun p : Code × ℕ => signal p.1 p.2 :=
  Primrec.option_isSome.comp
    (Code.primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))

theorem level_at (c : Code) (n : ℕ) :
    level (signal c) n = bif signal c (n-1) then 1 else 0 := by
  rw [level_eq]
  have atBound : (∃ i ∈ Finset.range n, signal c i = true) ↔ signal c (n-1) = true := by
    constructor
    · rintro ⟨i,inside,event⟩
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp event
      have lt := Finset.mem_range.mp inside
      exact Option.isSome_iff_exists.mpr ⟨v,Code.evaln_mono (by omega : i ≤ n-1) hv⟩
    · intro event
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp event
      have pos := Code.evaln_bound hv
      exact ⟨n-1,Finset.mem_range.mpr (by omega),event⟩
  rw [if_congr atBound rfl rfl]
  cases signal c (n-1) <;> rfl

theorem level_effective : Primrec fun p : Code × ℕ => level (signal p.1) p.2 := by
  simp only [level_at]
  exact Primrec.cond
    (signal_effective.comp (Primrec.fst.pair (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))))
    (Primrec.const 1) (Primrec.const 0)

theorem signal_iff (c : Code) : (∃ n, signal c n = true) ↔ (c.eval 0).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v,Code.evaln_sound hv⟩
  · rintro ⟨v,hv⟩
    obtain ⟨n,seen⟩ := Code.evaln_complete.mp hv
    exact ⟨n,Option.isSome_iff_exists.mpr ⟨v,seen⟩⟩

private theorem fixed (p : Prop) : ComputablePred (fun _ : Code => p) := by
  classical
  exact ComputablePred.computable_iff.mpr ⟨fun _ => decide p,Computable.const _,
    funext fun _ => propext (decide_eq_true_iff.symm)⟩

variable {C : Type u} [Category.{0} C] {A B D : C} (e : B ⟶ D) (a b : A ⟶ B)

theorem comparison (c : Code) :
    identified e a b (signal c) ↔ a = b ∨ (a ≫ e = b ≫ e ∧ (c.eval 0).Dom) := by
  rw [identified_iff,signal_iff]

theorem enumerable : REPred (fun c => identified e a b (signal c)) := by
  by_cases same : a = b
  · exact (fixed True).to_re.of_eq (fun c => by simp [comparison,same])
  by_cases merge : a ≫ e = b ≫ e
  · exact (ComputablePred.halting_problem_re 0).of_eq (fun c => by simp [comparison,same,merge])
  · exact (fixed False).to_re.of_eq (fun c => by simp [comparison,same,merge])

theorem not_enumerable (different : a ≠ b) (merged : a ≫ e = b ≫ e) :
    ¬ REPred (fun c => ¬ identified e a b (signal c)) := by
  intro recognized
  exact ComputablePred.halting_problem_not_re 0
    (recognized.of_eq (fun c => by simp [comparison,different,merged]))

theorem negative_iff_mono :
    (∀ (A : C) (a b : A ⟶ B), REPred (fun c => ¬ identified e a b (signal c))) ↔ Mono e := by
  constructor
  · intro detect
    refine ⟨fun a b same => ?_⟩
    by_contra different
    exact not_enumerable e a b different same (detect _ a b)
  · intro mono A a b
    apply (fixed (a ≠ b)).to_re.of_eq
    intro c
    by_cases h : a = b <;> simp [comparison,cancel_mono e,h]

theorem decision_iff_mono :
    (∀ (A : C) (a b : A ⟶ B), ComputablePred (fun c => identified e a b (signal c))) ↔ Mono e := by
  constructor
  · intro decide
    exact (negative_iff_mono e).mp (fun A a b => (decide A a b).not.to_re)
  · intro mono A a b
    apply (fixed (a = b)).of_eq
    intro c
    by_cases h : a = b <;> simp [comparison,cancel_mono e,h]

#print axioms level_effective
#print axioms enumerable
#print axioms negative_iff_mono
#print axioms decision_iff_mono

end Mettapedia.CategoryTheory.DelayedDiagram
