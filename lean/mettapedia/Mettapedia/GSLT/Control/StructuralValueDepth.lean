module

public import Mettapedia.GSLT.Control.StructuralValueMachine

/-! # A bounded observation can miss a recursive value obligation

Following the inspected field of a constructor can require looking arbitrarily
deep even when all other fields are fixed. An observer which truncates the tree
at a fixed depth cannot decide whether to publish a returned value.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues
open Mettapedia.OSLF.MeTTaIL.Syntax

/-- Preserve every constructor and child up to depth n. Other pattern forms
are opaque to the evaluation strategy and are kept when visible. -/
def cut : Nat → Pattern → Pattern
  | 0,_ => .bvar 0
  | n+1,.apply c args => .apply c (args.map (cut n))
  | _+1,t => t

def nest (c : String) (suffix_ : List Pattern) : Nat → Pattern → Pattern
  | 0,t => t
  | n+1,t => .apply c (nest c suffix_ n t :: suffix_)

theorem same_cut (c : String) (xs : List Pattern) (n : Nat) (v t : Pattern) :
    cut n (nest c xs n v) = cut n (nest c xs n t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nest,cut,ih]

theorem nested_value {r : Rules TermView.ofPattern} {c : String} (d : r c = some [0]) (xs : List Pattern)
    (n : Nat) (t : Pattern) :
    Value r (nest c xs n t) ↔ Value r t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nest,show Pattern.apply c (nest c xs n t :: xs) = TermView.ofPattern.build c (nest c xs n t :: xs) from rfl,
      value_build]
    simp [d,ih]

/-- Every finite horizon has a separating pair. The constructor, suffix
fields, and the two leaf terms can be fixed independently of the horizon. -/
theorem no_depth_classifier {r : Rules TermView.ofPattern} {c : String} (d : r c = some [0]) (xs : List Pattern)
    {v t : Pattern} (yes : Value r v) (no : ¬ Value r t) (n : Nat) :
    ¬ ∃ classify : Pattern → Bool, ∀ x, classify (cut n x) = true ↔ Value r x := by
  rintro ⟨classify,works⟩
  have seen := (works _).mpr ((nested_value d xs n v).mpr yes)
  rw [same_cut c xs n v t] at seen
  exact no ((nested_value d xs n t).mp ((works _).mp seen))

end Mettapedia.GSLT.Control.StructuralValues
