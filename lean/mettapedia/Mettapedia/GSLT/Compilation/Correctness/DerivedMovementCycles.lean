module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementCost
public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementQuiet

/-!
# Evidence size at fixed conversion depth

A certificate can traverse its actual equation in both directions
before continuing. Each such pair of traversals contributes a
known number of primitive requests. The maximum depth stays fixed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Check

open EngineCoded.Schematic.Uniform.Conversion (Claim Label)
open Engine (RelationEnv)

def turn (x y : Pattern) (p : Proof) : ℕ → Proof
  | 0 => p
  | n+1 => .trans y p (.trans x p.reverse (turn x y p n))

variable {env : RelationEnv} {lang : LanguageDef.Source} {x y : Pattern} {p : Proof}

theorem honest (ok : p.verify env lang (.conv x y)) (n : ℕ) :
    (turn x y p n).verify env lang (.conv x y) := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    rw [turn,Proof.trans_iff,Proof.trans_iff,Proof.reverse_iff]
    exact ⟨ok,ok,ih⟩

theorem depth (x y : Pattern) (p : Proof) (n : ℕ) :
    (turn x y p n).depth = p.depth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [turn,Proof.trans,Proof.reverse,Proof.depth,Proof.depthList,Label.cost,ih]

theorem length (x y : Pattern) (p : Proof) (n : ℕ) :
    nodes (turn x y p n) = nodes p + (2 * nodes p + 3) * n := by
  induction n with
  | zero => simp [turn]
  | succ n ih =>
    simp only [turn,Proof.trans,Proof.reverse,nodes,nodesList,ih,Nat.mul_succ]
    omega

theorem separate (x y : Pattern) (p : Proof) : Function.Injective (turn x y p) := by
  intro i j h
  have eq := congrArg nodes h
  rw [length,length] at eq
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel eq)

theorem still_waiting (ok : p.verify env lang (.conv x y)) (n : ℕ) :
    status (visit env lang n (some [(.conv x y,turn x y p (n+1))])).1 = .pending := by
  apply paused
  · simp [valid,honest ok]
  · simp only [work,List.map_cons,List.map_nil,nodesList,length,Nat.mul_succ]
    have h := Nat.mul_le_mul_right n (show 1 ≤ 2 * nodes p + 3 by omega)
    omega

/-- For any verified conversion there is no fuel bound depending
only on the two terms and the actual depth of the displayed proof. -/
theorem unbounded (ok : p.verify env lang (.conv x y))
    (bound : Pattern → Pattern → ℕ → ℕ) :
    ∃ q : Proof, q.verify env lang (.conv x y) ∧ q.depth = p.depth ∧
      status (visit env lang (bound x y q.depth) (some [(.conv x y,q)])).1 = .pending := by
  refine ⟨turn x y p (bound x y p.depth + 1),honest ok _,depth ..,?_⟩
  rw [depth]
  exact still_waiting ok _

end Check

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
