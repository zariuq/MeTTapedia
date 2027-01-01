module

public import Mettapedia.Languages.Lean.Spec.RetainedIndices

/-!
# Probing a handler with an abstract result type

In a declaration with A fixed, assume a carrier T and a method
H : (i : A) → B T i → T. A derivation under these hypotheses must
survive the choice T := A and H := fun i _ => i. The domain B can
depend on both T and i, and the two payloads can use H recursively.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RetainedIndices

open Lean4Lean Expr
open Revision (Theory Derives)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A B D x y i j : Expr} {u v : VLevel}

local notation "J" => Derives t U s

/-- B is in scope under the input and the carrier. -/
def action (A B : Expr) := Expr.forallE A.lift (.forallE B (.bvar 2))

def scope (Γ : List LocalDecl) (u : VLevel) (A B : Expr) :=
  .cdecl (action A B) :: .cdecl (.sort u) :: Γ

theorem action_at (A B : Expr) : (action A B).inst A = handler A (B.inst A 1) := by
  change Expr.forallE (A.lift.inst A) (.forallE (B.inst A 1) (A.liftN 2)) = _
  rw [lift,inst_lift_self,handler,lift,lift,liftN_liftN_merge A 1 1 0 0 (by decide) (by decide)]

theorem plug (closed : EnvClosed t.visible t.equations)
    (dom : J Γ A A (.sort u)) (h : J (scope Γ u A B) x y D) :
    J (.cdecl (handler A (B.inst A 1)) :: Γ) (x.inst A 1) (y.inst A 1) (D.inst A 1) := by
  have move := h.supply (d := .cdecl (.sort u)) (a := A) (base := Γ) closed dom
    (.succ (d := .cdecl (action A B)) .zero)
  rw [LocalDecl.inst,action_at] at move
  exact move

theorem payload_at (A B i : Expr) :
    (B.inst i.lift).lift.inst A 1 = ((B.inst A 1).inst i).lift := by
  rw [lift,← liftN_inst_lo _ _ 1 0 0 (by decide),inst_inst_hi B i.lift A 0 0,
    lift,inst_lift_self]

theorem reflect_abstract (closed : EnvClosed t.visible t.equations)
    (domain : J Γ A A (.sort u))
    (payload : J (.cdecl A.lift :: .cdecl (.sort u) :: Γ) B B (.sort v))
    (left : J Γ i i A) (right : J Γ j j A)
    (lx : J (scope Γ u A B) x x (B.inst i.lift).lift)
    (ry : J (scope Γ u A B) y y (B.inst j.lift).lift)
    (eq : J (scope Γ u A B)
      (result (.bvar 0) i.lift.lift x) (result (.bvar 0) j.lift.lift y) (.bvar 1)) :
    J Γ i j A := by
  have body := payload.supply (d := .cdecl (.sort u)) (a := A) (base := Γ)
    closed domain (.succ (d := .cdecl A.lift) .zero)
  rw [LocalDecl.inst,lift,inst_lift_self] at body
  have l := plug closed domain lx
  have r := plug closed domain ry
  rw [payload_at] at l r
  have e := plug closed domain eq
  have lower (k : Expr) : k.lift.lift.inst A 1 = k.lift := by
    rw [lift,← liftN_inst_lo _ _ 1 0 0 (by decide),lift,inst_lift_self]
  change J _ (result (.bvar 0) (i.lift.lift.inst A 1) (x.inst A 1))
    (result (.bvar 0) (j.lift.lift.inst A 1) (y.inst A 1)) A.lift at e
  rw [lower,lower] at e
  exact reflect_indices closed domain body left right l r e

/-- An operation with an arbitrary result type. Its second argument
may depend on the first, but the result type is fixed. -/
def operator (A B T : Expr) := Expr.forallE A (.forallE B T.lift.lift)
def constant (A B z : Expr) := Expr.lam A (.lam B z.lift.lift)

variable {T z : Expr}

theorem constant_typed (closed : EnvClosed t.visible t.equations)
    (dom : J Γ A A (.sort u)) (args : J (.cdecl A :: Γ) B B (.sort v))
    (value : J Γ z z T) :
    J Γ (constant A B z) (constant A B z) (operator A B T) :=
  .lamDF dom (.lamDF args ((value.weak closed (.cdecl A)).weak closed (.cdecl B)))

theorem constant_result (closed : EnvClosed t.visible t.equations)
    (args : J (.cdecl A :: Γ) B B (.sort v))
    (value : J Γ z z T) (arg : J Γ i i A) (other : J Γ x x (B.inst i)) :
    J Γ (result (constant A B z) i x) z T := by
  have body := Revision.Derives.lamDF args ((value.weak closed (.cdecl A)).weak closed (.cdecl B))
  have start := Revision.Derives.beta body arg
  have lower (e : Expr) : e.lift.lift.inst i 1 = e.lift := by
    rw [lift,← liftN_inst_lo _ _ 1 0 0 (by decide),lift,inst_lift_self]
  change J Γ _ (.lam (B.inst i) (z.lift.lift.inst i 1))
    (.forallE (B.inst i) (T.lift.lift.inst i 1)) at start
  rw [lower,lower] at start
  have endStep := Revision.Derives.beta (value.weak closed (.cdecl (B.inst i))) other
  have total := (Revision.Derives.appDF start other).trans endStep
  simpa only [constant,result,lift,inst_lift_self] using total

/-- If a handler call were equal to a term independent of the handler,
every inhabitant of its result type would have to equal that term. -/
theorem arbitrary_result (closed : EnvClosed t.visible t.equations)
    (dom : J Γ A A (.sort u)) (args : J (.cdecl A :: Γ) B B (.sort v))
    (arg : J Γ i i A)
    (other : J (.cdecl (operator A B T) :: Γ) x x (B.inst i).lift)
    (eq : J (.cdecl (operator A B T) :: Γ) (result (.bvar 0) i.lift x) y.lift T.lift)
    (value : J Γ z z T) : J Γ z y T := by
  have test := constant_typed closed dom args value
  have field := other.inst_cdecl closed test
  rw [lift,inst_lift_self] at field
  have use := eq.inst_cdecl closed test
  change J Γ (result ((Expr.bvar 0).inst (constant A B z))
    (i.lift.inst (constant A B z)) (x.inst (constant A B z))) _ _ at use
  rw [inst_bvar_self,liftN_zero,lift,inst_lift_self,lift,inst_lift_self,
      lift,inst_lift_self] at use
  exact (constant_result closed args value arg field).symm.trans use

end Mettapedia.Languages.Lean.Spec.RetainedIndices
