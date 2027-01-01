module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Live

/-!
# Negative controls for reusing a compiled group

Introducing the first equation of a head can change a constructor
into a call. Checking only the definitions that were present misses
that change. Also, a positive check made on an earlier state does
not license attaching an unrelated, more recent revision to it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

namespace Live.Examples

open Mettapedia.Machines.ReadOnlyQuery (Program checkReads)
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)

inductive Key where
  | outer | helper | absent | ignored
  deriving DecidableEq

inductive Observation where
  | data (n : Nat)
  | result (n : Nat)
  | missing
  deriving DecidableEq

/-- Two positive lookups followed by a negative one. -/
def lookup (n : Nat) : Program Key (Option Nat) Observation :=
  .read .outer fun
    | none => .pure .missing
    | some a => .read .helper fun
      | none => .pure .missing
      | some b => .read .absent fun
        | none => .pure (.data (n+a+b))
        | some c => .pure (.result (n+a+b+c))

def world (t : Cut 3) : Key → Option Nat
  | .outer => some 0
  | .helper => some 1
  | .absent => if t.val = 2 then some 99 else none
  | .ignored => if t.val = 0 then none else some 4

def counters (t : Cut 3) : Key → Nat
  | .outer | .helper => 0
  | .absent => t.val - 1
  | .ignored => min 1 t.val

theorem unrelated :
    held (lookup 7) 0 0 world id counters 1 = true ∧
    (read (world 1) (lookup 7)).answer = .data 8 := by decide +kernel

theorem new_head :
    let rows := (read (world 0) (lookup 7)).reads
    checkReads (world 2) (rows.filter (fun pair => pair.2.isSome)) = true ∧
      checkReads (world 2) rows = false ∧
      (read (world 0) (lookup 7)).answer = .data 8 ∧
      (read (world 2) (lookup 7)).answer = .result 107 := by decide +kernel

theorem mixed_cuts :
    let rows := (read (world 0) (lookup 7)).reads
    checkReads (world 1) rows = true ∧
      checkStamp counters 2 (takeStamp id counters 2 rows) = true ∧
      held (lookup 7) 0 1 world id counters 2 = false ∧
      choose (lookup 7) 0 1 world id counters 2 false = .result 107 := by decide +kernel

theorem restored :
    let rows := (read (world 0) (lookup 7)).reads
    checkStamp counters 3 (takeStamp id counters 0 rows) = false ∧
      checkReads (world 3) rows = true ∧ held (lookup 7) 0 3 world id counters 3 = true ∧
      choose (lookup 7) 0 0 world id counters 3 true = .data 8 := by decide +kernel

end Live.Examples

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
