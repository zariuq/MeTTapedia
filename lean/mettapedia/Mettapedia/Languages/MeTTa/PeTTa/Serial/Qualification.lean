module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Static

/-!
# Verifying a program in parts

Each piece checks its equations against the whole remaining suffix,
including equations in other pieces. Bodies see the entire program. This
lets the kernel release the temporary work of a reduction between pieces.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

open SpaceSemantics (Equation)

def checkPart (p : Program) (depth : Nat) : Nat → List Equation → Bool
  | 0, _ | _, [] => true
  | n+1, eq :: rest => rest.all (separate eq) && bodyOK p depth eq && checkPart p depth n rest

structure Qualified (p : Program) (depth : Nat) (eqs : List Equation) : Prop where
  separated : Serial.separated eqs = true
  checked : eqs.all (bodyOK p depth) = true

variable {p : Program} {depth : Nat} {eqs : List Equation}

theorem Qualified.part (size : Nat) (piece : checkPart p depth size eqs = true)
    (tail : Qualified p depth (eqs.drop size)) : Qualified p depth eqs := by
  induction size generalizing eqs with
  | zero => exact tail
  | succ n ih =>
    cases eqs with
    | nil => exact ⟨rfl, rfl⟩
    | cons eq rest =>
      simp only [checkPart, Bool.and_eq_true] at piece
      obtain ⟨distinct, valid⟩ := ih piece.2 tail
      exact ⟨by rw [Serial.separated, piece.1.1, distinct]; rfl,
        by rw [List.all_cons, piece.1.2, valid]; rfl⟩

theorem Qualified.end_of_program (empty : eqs.isEmpty = true) : Qualified p depth eqs := by
  cases eqs with
  | nil => exact ⟨rfl, rfl⟩
  | cons => contradiction

theorem Qualified.ready (checked : Qualified p depth p.equations) : Ready p :=
  Ready.of_checks checked.separated checked.checked

end Mettapedia.Languages.MeTTa.PeTTa.Serial
