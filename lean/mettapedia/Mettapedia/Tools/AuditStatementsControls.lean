module

public import Mettapedia.Tools.AuditStatements

/-! Each finding of the statement audit on a declaration that has the fault,
next to a declaration that uses all its hypotheses. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.AuditStatements.Controls

theorem all_used {p q : Prop} (left : p) (right : q) : q ∧ p := ⟨right,left⟩

set_option linter.unusedVariables false in
theorem one_unused {p q : Prop} (left : p) (right : q) : p ∨ q := .inl left

theorem assumed {p q : Prop} (both : p ∧ q) : p ∧ q := both

def double (n : Nat) : Nat := n+n

theorem double_eq (n : Nat) : double n = n+n := rfl

def Holds : Nat → Prop := fun _ => True

/--
info: Holds: the proposition is True by definition
assumed: the hypothesis both is the conclusion
double_eq: the proof is reflexivity
one_unused: 1 unused argument:
  argument 4: (right : q)
Examined 6 declarations, 0 of them theorems without an imported proof. Findings 4.
-/
#guard_msgs in
#audit_current_statements

end Mettapedia.Tools.AuditStatements.Controls
