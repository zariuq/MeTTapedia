module

public import Mettapedia.Languages.Lean.Spec.AbstractHandler

/-!
# Comparing typed proof eliminations by an index they preserve

A branch is checked once with an arbitrary field. The eliminator
into propositions supplies that field from the actual proof. The
result may contain a recursive computation depending on the field.
Only the head and the index are fixed throughout this construction.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RetainedIndices

open Lean4Lean Expr
open Revision (Theory Derives)

structure Branch (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (T H i payloadType : Expr) where
  proposition : Expr
  fieldType : Expr
  major : Expr
  consume : Expr
  project : Expr
  constructor : Expr
  body : Expr
  prop : Derives t U s Γ proposition proposition (.sort .zero)
  proof : Derives t U s Γ major major proposition
  applied : Derives t U s Γ consume consume (.forallE proposition T.lift)
  projection : Derives t U s Γ project project (.forallE proposition fieldType.lift)
  intro : Derives t U s (.cdecl fieldType :: Γ) constructor constructor proposition.lift
  payload : Derives t U s (.cdecl fieldType :: Γ) body body payloadType.lift
  computes : Derives t U s (.cdecl fieldType :: Γ)
    (.app consume.lift constructor) (result H.lift i.lift body) T.lift

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {T H i j D : Expr}

local notation "J" => Derives t U s

namespace Branch

variable (b : Branch t U s Γ T H i D)

def call := Expr.app b.consume b.major
def field := Expr.app b.project b.major
def rest := b.body.inst b.field

theorem field_typed : J Γ b.field b.field b.fieldType := by
  have h := Derives.appDF b.projection b.proof
  rw [lift,inst_lift_self] at h
  exact h

theorem rest_typed (closed : EnvClosed t.visible t.equations) :
    J Γ b.rest b.rest D := by
  have h := b.payload.inst_cdecl closed b.field_typed
  rw [lift,inst_lift_self] at h
  exact h

theorem observe (closed : EnvClosed t.visible t.equations) :
    J Γ b.call (result H i b.rest) T :=
  specialize (x := b.call) closed
    (under_field closed b.prop b.applied b.proof b.intro b.computes) b.field_typed

end Branch

variable {A B : Expr} {u v : VLevel}

/-- These are implications of a proposed equality. Neither a bound
on conversion search nor a failure to expose a constructor is used. -/
theorem branch_indices (closed : EnvClosed t.visible t.equations)
    (domain : J Γ A A (.sort u))
    (payload : J (.cdecl A.lift :: .cdecl (.sort u) :: Γ) B B (.sort v))
    (left : J Γ i i A) (right : J Γ j j A)
    (x : Branch t U s (scope Γ u A B) (.bvar 1) (.bvar 0) i.lift.lift (B.inst i.lift).lift)
    (y : Branch t U s (scope Γ u A B) (.bvar 1) (.bvar 0) j.lift.lift (B.inst j.lift).lift)
    (same : J (scope Γ u A B) x.call y.call (.bvar 1)) :
    J Γ i j A :=
  reflect_abstract closed domain payload left right
    (x.rest_typed closed) (y.rest_typed closed)
    ((x.observe closed).symm.trans (same.trans (y.observe closed)))

theorem branch_against_value (closed : EnvClosed t.visible t.equations)
    (domain : J Γ A A (.sort u)) (payload : J (.cdecl A :: Γ) B B (.sort v))
    (left : J Γ i i A)
    (x : Branch t U s (.cdecl (operator A B T) :: Γ)
      T.lift (.bvar 0) i.lift (B.inst i).lift)
    {y a b : Expr} (va : J Γ a a T) (vb : J Γ b b T) (apart : ¬ J Γ a b T) :
    ¬ J (.cdecl (operator A B T) :: Γ) x.call y.lift T.lift := by
  intro same
  have obs := (x.observe closed).symm.trans same
  have one := arbitrary_result closed domain payload left (x.rest_typed closed) obs va
  have two := arbitrary_result closed domain payload left (x.rest_typed closed) obs vb
  exact apart (one.trans two.symm)

end Mettapedia.Languages.Lean.Spec.RetainedIndices
