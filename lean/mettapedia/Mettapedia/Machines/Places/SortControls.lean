module

public import Mettapedia.Machines.Places.DelayedSpine

/-!
# Index and telescope boundary cases
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees ImageAgreement

abbrev Place := Binders.View (Tree Nat)
def reader := Images.machine (H := Head Nat)
def table := History.window (V := Place) (fun _ more => !more.isEmpty) 2
  (fun old now => reader.shared old.1 now.1 && reader.shared old.2 now.2)

theorem legal_table : table.hits ⊆ reader.earlyRegion := by
  rintro ⟨p, q⟩ found
  have yes : reader.shared p.1 q.1 && reader.shared p.2 q.2 :=
    History.window_hits _ _ _ found
  obtain ⟨one, two⟩ := (Bool.and_eq_true _ _).mp yes
  exact reader.same_images (reader.shortcut _ _ one) (reader.shortcut _ _ two)

def context := [plain, atIndex (.idx 0), plain]

/-- At index one, the domain mentions the next outer variable. It
must be raised across both the current binder and its own declaration. -/
theorem one_visit :
    Index.direct table 10 context 1 [.idx 2] (atIndex (.idx 0)) 5 = some 4 ∧
    Index.direct table 10 context 1 [.idx 1] (atIndex (.idx 0)) 5 = none ∧
    Index.direct table 10 context 1 [.idx 2] (atIndex (.idx 0)) 0 = none ∧
    Index.direct table 10 context 3 [] plain 5 = none := by decide +kernel

theorem same_allowance (call : Apply Nat Nat) :
    Index.ordinary call Images.same context 1 (fill [.idx 2] 0 (atIndex (.idx 0))) 5 =
      some (true, 4) :=
  (Index.units_exact table legal_table call Images.same
    (fun t => (Images.same_iff t t).mpr rfl) one_visit.1).1

def spend : Apply Nat Nat := fun _ _ budget =>
  if budget = 0 then none else some (plain, budget - 1)

def takeUnit : Spine.Ask Nat Nat := fun _ _ n => if n = 0 then none else some (n-1)

def allow : Spine.Policy Nat := fun _ _ _ => true

/-- The second domain and the result depend on the first argument. Reversing the
argument list at the interface would change the result. -/
theorem order :
    Spine.delayed spend takeUnit allow (atIndex (.idx 1))
        [plain, atIndex (.idx 0)] [plain, applied] [] 2 = some (atIndex plain, 0) ∧
    Spine.delayed spend takeUnit allow (atIndex (.idx 1))
        [plain, atIndex (.idx 0)] [applied, plain] [] 2 = some (atIndex applied, 0) ∧
    Spine.delayed spend takeUnit allow (atIndex (.idx 1))
        [plain, atIndex (.idx 0)] [plain, applied] [] 1 = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- A closed call used in the tail requires a second unit. With only
one, the approach that postponed it unconditionally would falsely
report success. If it is unused, one unit is sufficient. -/
theorem used_argument :
    Spine.delayed spend takeUnit allow (atIndex (.idx 0)) [plain] [closedCall] [] 1 = none ∧
    Spine.delayed spend takeUnit allow (atIndex (.idx 0)) [plain] [closedCall] [] 2 =
      some (atIndex plain, 0) ∧
    Spine.delayed spend takeUnit allow (atIndex plain) [plain] [closedCall] [] 1 =
      some (atIndex plain, 0) := by
  exact ⟨rfl, rfl, rfl⟩

end Mettapedia.Machines.SortSpelling.Controls
