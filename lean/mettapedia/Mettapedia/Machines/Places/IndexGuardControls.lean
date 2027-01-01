module

public import Mettapedia.Machines.Places.IndexGuard
public import Mettapedia.Machines.Places.IndexDecisionControls

/-!
# An arbitrary row width and a comparison that charges a reduction
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Index.Examples

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees
open Controls (plain applied closedCall)
open Canonical.Examples (cache safe active)

def far (width : Nat) (last : Tree Nat) : Question Nat :=
  ⟨[plain],0,List.replicate width closedCall ++ [last],.idx width⟩

theorem read_last (n : Nat) (t : Tree Nat) :
    fill (far n t).args 0 (far n t).template = t := by
  simp [far,fill,Term.substituteMany_idx,slots]

/-- Every intervening slot contains an application. Only the last
slot is needed. The bound is on visits to pairs of views and does
not charge the representation's indexing operation. -/
theorem one_visit (n k : Nat) :
    fromDeclaration (spelling cache 1) (k+1) (far n applied) = some k := by
  have yes : spelling cache 1 (weakened 0 plain)
      (domain (far n applied).args (far n applied).template) := by
    apply (Canonical.machine.attempt_iff cache safe (space := 1) (fuel := 1)
      (x := (true,weakened 0 plain)) le_rfl le_rfl).mpr
    change plain = form (fill (far n applied).args 0 (far n applied).template)
    rw [read_last]
    rfl
  change (if !hasCall plain && spelling cache 1 (weakened 0 plain)
      (domain (far n applied).args (far n applied).template) then some k else none) = some k
  rw [yes]
  rfl

theorem moving_call (n k bound : Nat) :
    fromDeclaration (spelling cache bound) (k+1) (far n closedCall) ≠ some k := by
  intro wrong
  have forced := (largest_positive cache safe _ _ _).mp ⟨bound,wrong⟩
  have noCall := (quiet_iff ..).mp (Question.necessary forced).2.1
  rw [read_last] at noCall
  contradiction

/-- The family with a single binding field acts here as an identity
function. Contracting the displayed application costs one unit. -/
def contract : Apply Nat Nat
  | _, .cons 0 (.node (.family 0) (.cons 1 (.idx 0) .nil)) (.cons 0 u .nil), k+1 => some (u,k)
  | _, _, _ => none

def afterStep : Compare Nat := fun x y =>
  match compute contract 0 1 (Images.read x), compute contract 0 1 (Images.read y) with
  | some (s,_), some (t,_) => Images.same s t
  | _, _ => false

/-- A comparison after computation cannot take the place of equality
of the images. It could obtain the right sort after consuming work. -/
theorem extra_unit :
    fromDeclaration afterStep 1 active = some 0 ∧
    fromArguments afterStep 1 active = none ∧
    active.usual contract Images.same 1 = none ∧
    active.usual contract Images.same 2 = some (true,0) := by
  decide +kernel

end Mettapedia.Machines.SortSpelling.Index.Examples
