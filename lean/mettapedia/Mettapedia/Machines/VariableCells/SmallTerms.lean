module

public import Mettapedia.Machines.VariableCells.Branches

/-!
# Small terms, and runs that can be computed

The examples of this folder use terms with numbers as variables, and versions that are lists. Then a run
of the machine and the same run with separate environments can be computed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells.Controls

/-- Terms for the examples. Variables are numbers. -/
inductive Tiny where
  | var (x : ℕ)
  | num (n : ℕ)
  | pair (a b : Tiny)
  deriving DecidableEq

/-- The variables of a term. -/
def Tiny.vars : Tiny → List ℕ
  | .var x => [x]
  | .num _ => []
  | .pair a b => a.vars ++ b.vars

/-- The term with other names for its variables. -/
def Tiny.rename (ρ : ℕ → ℕ) : Tiny → Tiny
  | .var x => .var (ρ x)
  | .num n => .num n
  | .pair a b => .pair (a.rename ρ) (b.rename ρ)

theorem Tiny.vars_rename (ρ : ℕ → ℕ) (t : Tiny) : (t.rename ρ).vars = t.vars.map ρ := by
  induction t with
  | var x => rfl
  | num n => rfl
  | pair a b ha hb => simp [Tiny.rename, Tiny.vars, ha, hb]

/-- Put values in the place of variables. -/
def Tiny.subst (σ : ℕ → Option Tiny) : Tiny → Tiny
  | .var x => (σ x).getD (.var x)
  | .num n => .num n
  | .pair a b => .pair (a.subst σ) (b.subst σ)

/-- The term as somebody reads it who finds the values with `look`, after `n` steps from variables to their
values. A variable that is free, or not there, stands for itself. -/
def Tiny.read (look : ℕ → Option (Option Tiny)) (n : ℕ) (t : Tiny) : Tiny :=
  (Tiny.subst fun x => (look x).join)^[n] t

/-- Operations for the examples, each with the number of the branch that does it. -/
abbrev Ops := List (ℕ × Op ℕ Tiny)

/-- A branch of the machine, with versions that are lists. -/
abbrev Cells := Branch ℕ Tiny (List (ℕ × Option Tiny))

/-- A run of the machine. -/
abbrev machine (ops : Ops) : List Cells := run (Branch.step Versions.lists Tiny.vars) (begin Versions.lists) ops

/-- The same run with separate environments. -/
abbrev separate (ops : Ops) : List (Separate ℕ Tiny) := run (Separate.step Tiny.vars) [{}] ops

/-- What branch `i` gets when it asks for `x` after a run of the machine. -/
abbrev get (ops : Ops) (i x : ℕ) : Option (Option Tiny) := ask (Branch.look Versions.lists) (machine ops) i x

end Mettapedia.Machines.VariableCells.Controls
