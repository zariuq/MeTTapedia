module

public import Mettapedia.Languages.Lean.Spec.RecursorComparison
public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# An independently written recursor and a misplaced method

For the one-field structure Pt, the minor premise is a function from
the field to the motive at the constructed point. The conclusion of the
type applies binder 2 to binder 0. The computation instead applies
binder 1 to binder 0. The table shares the resulting application nodes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorComparison.Controls

open ExpressionComparison ConstructorOrder
open Mettapedia.Machines.SyntaxView

def rows : Rows ExpressionView.Layer 22 where
  cell
    | ⟨0,_⟩ => .const `Pt []
    | ⟨1,_⟩ => .sort (.param 0)
    | ⟨2,_⟩ => .forallE 0 1
    | ⟨3,_⟩ => .const `Bool []
    | ⟨4,_⟩ => .const `Pt.mk []
    | ⟨5,_⟩ => .bvar 0
    | ⟨6,_⟩ => .bvar 1
    | ⟨7,_⟩ => .app 4 5
    | ⟨8,_⟩ => .app 6 7
    | ⟨9,_⟩ => .forallE 3 8
    | ⟨10,_⟩ => .bvar 2
    | ⟨11,_⟩ => .app 10 5
    | ⟨12,_⟩ => .forallE 0 11
    | ⟨13,_⟩ => .forallE 9 12
    | ⟨14,_⟩ => .forallE 2 13
    | ⟨15,_⟩ => .app 6 5
    | ⟨16,_⟩ => .lam 3 15
    | ⟨17,_⟩ => .lam 9 16
    | ⟨18,_⟩ => .lam 2 17
    | ⟨19,_⟩ => .lam 3 11
    | ⟨20,_⟩ => .lam 9 19
    | ⟨21,_⟩ => .lam 2 20
    | ⟨_ + 22,h⟩ => by omega

def slot : Slot :=
  ⟨0,0,⟨`Pt.mk, [], [⟨.const `Bool [], .const `Bool [], .succ .zero, .nonrecursive⟩], []⟩⟩

theorem located : (table ptDecl)[0]? = some slot := rfl

theorem type_hit : agrees rows 14 32 (signature ptDecl 0) = true := by decide +kernel

theorem rule_hit : agrees rows 18 32 (rule ptDecl 0 slot) = true := by decide +kernel

theorem matches_type : rows.decode ExpressionView.build 14 = ptDecl.recType 0 :=
  type_positive rows 14 32 type_hit

theorem matches_rule :
    ∃ eqn, ptDecl.iotaRules[0]? = some eqn ∧ rows.decode ExpressionView.build 18 = eqn.rhs :=
  rule_positive rows 18 32 located rule_hit

theorem wrong_method (limit : Nat) :
    agrees rows 21 limit (rule ptDecl 0 slot) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨eqn, pos, ok⟩ := matches_rule
  obtain ⟨other, pos', bad⟩ := rule_positive rows 21 limit located hit
  rw [pos] at pos'
  cases pos'
  exact (by decide +kernel : rows.decode ExpressionView.build 18 ≠
    rows.decode ExpressionView.build 21) (ok.trans bad.symm)

/-- A miss at zero budget cannot be used to reject even this correct input. -/
theorem short_budget :
    agrees rows 18 0 (rule ptDecl 0 slot) = false ∧
      decideWith rows 18 0 true Expr.eqB (rule ptDecl 0 slot) = true := by
  refine ⟨by decide +kernel, ?_⟩
  rw [preserve rows 18 0 true Expr.eqB (fun _ => Expr.eqB_iff.mpr rfl), Expr.eqB_iff]
  exact probe rows rule_hit

end Mettapedia.Languages.Lean.Spec.RecursorComparison.Controls
