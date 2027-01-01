module

public import Mettapedia.Machines.Places.UnusedField
public import Mettapedia.Machines.Places.IndexDecisionControls

/-!
# Open fields, bounded comparison and checks that still have to run
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Spine.Examples

open Delayed.BindingTrees ImageAgreement Cursor.LiveAdmission
open Controls (plain atIndex closedCall spend allow)
open Canonical.Examples (cache safe)
open Window

/-- Slot zero and slot 32 have the same bit. The conservative mask
refuses to skip a slot even if only position 32 occurs. -/
theorem wrapped :
    let highOnly : Tree Nat := .idx 32
    let withZero := addUse 0 highOnly
    summary 32 highOnly = summary 32 withZero ∧
    skips (some (summary 32 highOnly)) = false ∧
    quiet [closedCall] 0 highOnly ∧ ¬ quiet [closedCall] 0 withZero := by
  refine ⟨(Window.same ?_).symm,?_⟩ <;> decide +kernel

theorem absent_and_empty :
    skips none = false ∧ skips (some (summary 32 plain)) ∧
    allows none [closedCall] = false ∧ allows (some (summary 32 plain)) [closedCall] := by
  decide +kernel

/-- Ignoring slot zero does not entitle us to remove a position from
the row. The next slot would then have a different meaning. -/
theorem retain_width (x : Tree Nat) :
    let t := atIndex (.idx 1)
    skips (some (summary 32 t)) ∧ fill [x,Controls.applied] 0 t = atIndex Controls.applied ∧
      fill [Controls.applied] 0 t = atIndex (.idx 0) := by
  exact ⟨rfl,rfl,rfl⟩

/-- A non-index caller with its own unit charge. It also checks the
application example without permitting a free extra visit. -/
def full (_ : Nat) (x expected : Tree Nat) (n : Nat) :=
  if n = 0 then none
  else some (Images.same (if Images.same x closedCall then plain else form x) expected,n-1)

def service : Service Nat :=
  ⟨[atIndex plain,plain],spend,Images.same,fun _ _ => true,full⟩

def exactAt (limit : Nat) : Index.Choose service.test :=
  fun _ _ => Index.both cache safe stop limit

def positiveAt (limit : Nat) : Index.Choose service.test :=
  fun _ _ => Index.worker stop Images.same (fun _ => (Images.same_iff ..).mpr rfl) cache safe limit

def run (limit : Nat) := applyPending service (exactAt limit) allow

/-- The second argument is open and unused in the remainder. The result
reads the first. A mismatch on the second and a short allowance are
distinguished even when the shortcut is unavailable. -/
theorem two_fields (k : Nat) :
    let check := run k (atIndex (.idx 1)) [plain,atIndex (.idx 0)]
    check [plain,.idx 0] [] 2 = some (.value (atIndex plain) 0) ∧
    check [plain,.idx 1] [] 2 = some (.wrongDomain 0 0) ∧
    check [plain,.idx 0] [] 1 = none := by
  simp only [run,applied]
  exact ⟨rfl,rfl,rfl⟩

theorem too_many (k : Nat) :
    run k plain [plain] [plain,.idx 0] [] 2 = some (.noProduct 0 1) := by
  rw [run,applied]
  rfl

/-- The computed tail takes a unit only if it reads the supplied call.
Resuming by checking that argument again would lose the first success. -/
theorem resume (k : Nat) :
    run k (atIndex (.idx 0)) [plain] [closedCall] [] 2 = some (.value (atIndex plain) 0) ∧
    run k (atIndex (.idx 0)) [plain] [closedCall] [] 1 = none ∧
    run k (atIndex plain) [plain] [closedCall] [] 1 = some (.value (atIndex plain) 0) := by
  simp only [run,applied]
  exact ⟨rfl,rfl,rfl⟩

/-- A separate obligation rejects the very same index when the full
service is required. Structural agreement on its own is insufficient. -/
def guarded : Service Nat := { service with simple := fun _ _ => false }

theorem extra_duty :
    run 4 plain [plain] [.idx 1] [] 1 = some (.value plain 0) ∧
    applyPending guarded (positiveAt 4) allow plain [plain] [.idx 1] [] 1 =
      some (.wrongDomain 0 0) := by
  simp only [run,applied]
  exact ⟨rfl,rfl⟩

end Mettapedia.Machines.SortSpelling.Spine.Examples
