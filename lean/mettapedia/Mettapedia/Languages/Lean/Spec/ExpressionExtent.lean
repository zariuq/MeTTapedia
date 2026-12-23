module

public import Mettapedia.Languages.Lean.Spec.Expr

/-!
# Size and free indices of a Lean expression

The check on a delayed substitution uses the number of open slots.
A reader bounding expansion also needs the number of nodes as a tree.
These measures count a binder and its domain separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Expr.Extent

def count : Expr → Nat
  | .app f a | .lam f a | .forallE f a => count f + count a + 1
  | .letE A v b => count A + count v + count b + 1
  | .proj _ _ s => count s + 1
  | _ => 1

/-- Number of loose de Bruijn slots above an expression. -/
def loose : Expr → Nat
  | .bvar i => i + 1
  | .app f a => max (loose f) (loose a)
  | .lam A b | .forallE A b => max (loose A) (loose b - 1)
  | .letE A v b => max (loose A) (max (loose v) (loose b - 1))
  | .proj _ _ s => loose s
  | _ => 0

theorem scope (e : Expr) (cut : Nat) : loose e ≤ cut ↔ e.ClosedN cut := by
  induction e generalizing cut <;> simp_all [loose,ClosedN,Nat.max_le,Nat.sub_le_iff_le_add,Nat.succ_le_iff]

end Mettapedia.Languages.Lean.Spec.Expr.Extent
