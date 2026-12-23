module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixTables
public import Mettapedia.GSLT.Compilation.Correctness.DerivedRetryPositions

/-!
# The installed retry language distinguishes three proof tables

The same event occurs twice. A target with three occurrences can
be cut as one then two, or two then one. Which cuts are legal
depends on the supplied policy for observing the first source event.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Trials

abbrev L := Retry.stage .empty

def h (n : ℕ) : History L := Retry.history Retry.pulse (x := Retry.retry) ⟨rfl⟩ n

def missing : Table L L := [(h 1,h 2)]
def first : Table L L := [(h 0,h 1),(h 1,h 2)]
def either : Table L L := [(h 0,h 0),(h 0,h 1),(h 1,h 2)]

def sizes (t : Table L L) :=
  (accepted (lookup t) (id : State L → State L) (h 1) (h 2)).map fun rs =>
    rs.map fun r => (word r.output.val).length

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem alternatives :
    sizes missing = [] ∧ sizes first = [[2,1]] ∧ sizes either = [[1,2],[2,1]] := by
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem tables :
    (uncovered (id : State L → State L) missing).isEmpty = false ∧
    (uncovered (id : State L → State L) first).isEmpty = true ∧
    (uncovered (id : State L → State L) either).isEmpty = true := by
  decide +kernel

end Trials

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
