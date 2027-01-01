module

public import Mettapedia.Languages.Lean.Spec.AbstractHandler
public import Mettapedia.Languages.Lean.Spec.NatShapeLogRel

/-!
# Separating examples for the index of a method result

At Type the indices Prop and (Prop → Prop) have distinct shapes.
The shape inversion theorem for the admitted natural-number theory
separates them in the typing judgment itself. Specializing the method
to a constant, in contrast, makes those two applications equal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RetainedIndices.Controls

open Lean4Lean Expr
open Revision (Derives)
open NatWeakHead
open NatShapeLogRel

local notation "J" => Derives natTheory 0 _root_.Lean.DefinitionSafety.safe

def prop := Expr.sort .zero
def one := Expr.sort (.succ .zero)
def two := Expr.sort (.succ (.succ .zero))
def arrow := Expr.forallE prop prop

theorem lower (Γ : List LocalDecl) : J Γ prop prop one :=
  .sortDF trivial trivial rfl

theorem upper (Γ : List LocalDecl) : J Γ one one two :=
  .sortDF (by decide) (by decide) rfl

theorem function_space (Γ : List LocalDecl) : J Γ arrow arrow one :=
  .defeqDF (.sortDF (l := .imax (.succ .zero) (.succ .zero)) (l' := .succ .zero)
      (by decide) (by decide) VLevel.imax_self)
    (.forallEDF (lower Γ) (lower _))

theorem distinct : ¬ J [] prop arrow one := by
  intro eq
  exact nat_sort_forallE_false (U := 0) .nil (TypePath.one eq)

/-- The two arguments after the indices can be different. The method
is free and its carrier does not appear in the earlier environment. -/
theorem variable_handler :
    ¬ J (scope [] (.succ (.succ .zero)) one one)
      (result (.bvar 0) prop prop) (result (.bvar 0) arrow arrow) (.bvar 1) := by
  intro eq
  exact distinct (reflect_abstract (B := one) (x := prop) (y := arrow)
    natTheory_closed (upper []) (upper _) (lower []) (function_space [])
    (lower _) (function_space _) eq)

/-- Before specializing the method, its call cannot be equal to
an independent value if its result type separates two terms. -/
theorem independent_value :
    ¬ J [.cdecl (operator one one one)] (result (.bvar 0) prop prop) arrow one := by
  intro eq
  exact distinct (arbitrary_result (B := one) (x := prop) (y := arrow) (T := one)
    natTheory_closed (upper []) (upper _) (lower []) (lower _) eq (lower []))

theorem constant_handler :
    J [] (result (constant one one prop) prop prop)
      (result (constant one one prop) arrow arrow) one := by
  have step (i : Expr) (typed : J [] i i one) :
      J [] (result (constant one one prop) i i) prop one :=
    constant_result (B := one) natTheory_closed (upper _) (lower []) typed typed
  exact (step prop (lower [])).trans (step arrow (function_space [])).symm

/-- At one index proof arguments of the same proposition still agree.
The proposition is a local hypothesis, followed by its two proofs. -/
def proofs := [LocalDecl.cdecl (.bvar 1),.cdecl (.bvar 0),.cdecl prop]
def proofScope := scope proofs (.succ (.succ .zero)) one (.bvar 4)

theorem proof_payload :
    J proofScope (result (.bvar 0) prop (.bvar 2))
      (result (.bvar 0) prop (.bvar 3)) (.bvar 1) := by
  have P : J proofScope (.bvar 4) (.bvar 4) prop :=
    .bvar (.succ (.succ (.succ (.succ .zeroC))))
  have left : J proofScope (.bvar 2) (.bvar 2) (.bvar 4) := .bvar (.succ (.succ .zeroC))
  have right : J proofScope (.bvar 3) (.bvar 3) (.bvar 4) := .bvar (.succ (.succ (.succ .zeroC)))
  have op : J proofScope (.bvar 0) (.bvar 0) (action one (.bvar 4)).lift := .bvar .zeroC
  have partialCall : J proofScope (.app (.bvar 0) prop) (.app (.bvar 0) prop)
      (.forallE (.bvar 4) (.bvar 2)) :=
    .appDF (A := one) (B := .forallE (.bvar 5) (.bvar 3)) op (lower _)
  exact .appDF (B := .bvar 2) partialCall (.proofIrrel P left right)

/-- An index below the fresh binder is visible. The fresh field itself
cannot be read as if it were the same rigid index at every instantiation. -/
theorem field_matters :
    observation ((result (.bvar 2) (.bvar 1) (.bvar 0)).inst prop) =
      observation ((result (.bvar 2) (.bvar 1) (.bvar 0)).inst arrow) ∧
    observation ((result (.bvar 2) (.bvar 0) (.bvar 1)).inst prop) ≠
      observation ((result (.bvar 2) (.bvar 0) (.bvar 1)).inst arrow) := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.RetainedIndices.Controls
