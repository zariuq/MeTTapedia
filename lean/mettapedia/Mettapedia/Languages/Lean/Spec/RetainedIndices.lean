module

public import Mettapedia.Languages.Lean.Spec.Versions.ContextAction
public import Mettapedia.Languages.Lean.Spec.SubstitutionObservations
public import Mettapedia.Languages.Lean.Spec.ExpressionSupport

/-!
# The index visible in a constructor equation

A computation can wait for a proof. A change of proof at one index
may expose the equation without changing the value. For a method
returning H i r, the more useful question is whether H and i depend
on the missing field. The last argument r can still depend on it.

The last section treats H as a free parameter returning a value of
the index type. A typed substitution that projects the first argument
reflects equality back to the indices, even when the other arguments
use H. It is important that H can be assigned a value.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RetainedIndices

open Lean4Lean Expr
open Revision (Theory Derives)

def result (op i r : Expr) := Expr.app (.app op i) r

def observation : Expr → Option (Expr × Expr)
  | .app (.app op i) _ => some (op,i)
  | _ => none

/-- Substitution may change both the payload and its size. Only the
two selected components need to be invariant. -/
theorem stable_iff (op i r : Expr) :
    (∀ a b, observation ((result op i r).inst a) = observation ((result op i r).inst b)) ↔
      op.hasLooseBVar 0 = false ∧ i.hasLooseBVar 0 = false := by
  have two : Expr.bvar 0 ≠ Expr.bvar 1 := by decide
  simp only [result,inst,observation,Option.some.injEq,Prod.mk.injEq]
  constructor
  · intro h
    obtain ⟨f,x⟩ := h (.bvar 0) (.bvar 1)
    exact ⟨(inst_eq_iff_unused two op 0).mp f,(inst_eq_iff_unused two i 0).mp x⟩
  · rintro ⟨f,x⟩ a b
    by_cases same : a = b
    · simp [same]
    exact ⟨(inst_eq_iff_unused same op 0).mpr f,(inst_eq_iff_unused same i 0).mpr x⟩

theorem expose {op i r : Expr}
    (stable : ∀ a b, observation ((result op i r).inst a) =
      observation ((result op i r).inst b)) :
    ∃ h j, ∀ a, (result op i r).inst a = result h j (r.inst a) := by
  obtain ⟨f,x⟩ := (stable_iff ..).mp stable
  have drop (e : Expr) (unused : e.hasLooseBVar 0 = false) : ∃ t : Expr, t.lift = e := by
    apply (skips_iff_lift e 0 1).mp
    intro k hit
    have : k = 0 := by omega
    subst k
    exact unused
  obtain ⟨h,rfl⟩ := drop _ f
  obtain ⟨j,rfl⟩ := drop _ x
  exact ⟨h,j,fun a => by simp only [result,inst,lift,inst_lift_self]⟩

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f A B P H i j x y h c r T : Expr} {u v : VLevel}

local notation "J" => Derives t U s

/-- A constructor can be offered under the missing field without any
claim that the original proof reduces. The comparison holds there for
every proof of P, including a variable on which evaluation is blocked. -/
theorem under_field (closed : EnvClosed t.visible t.equations)
    (prop : J Γ P P (.sort .zero)) (fn : J Γ f f (.forallE P T.lift))
    (major : J Γ h h P)
    (formed : J (.cdecl A :: Γ) c c P.lift)
    (branch : J (.cdecl A :: Γ) (.app f.lift c) (result H.lift i.lift r) T.lift) :
    J (.cdecl A :: Γ) (Expr.app f h).lift (result H.lift i.lift r) T.lift := by
  have funTy := fn.weak closed (.cdecl A)
  have shift : T.lift.liftN 1 1 = T.lift.lift := by
    unfold lift
    rw [liftN_liftN_merge T 1 1 0 1 (by decide) (by decide),
        liftN_liftN_merge T 1 1 0 0 (by decide) (by decide)]
  change J _ _ _ (.forallE P.lift (T.lift.liftN 1 1)) at funTy
  rw [shift] at funTy
  have step := Revision.Derives.appDF funTy
    (.proofIrrel (prop.weak closed (.cdecl A)) (major.weak closed (.cdecl A)) formed)
  rw [show (T.lift.lift).inst h.lift = T.lift from inst_lift_self ..] at step
  exact step.trans branch

/-- Supplying an actual field lets the observation escape the binder. -/
theorem specialize (closed : EnvClosed t.visible t.equations)
    (openEq : J (.cdecl A :: Γ) x.lift (result H.lift i.lift r) T.lift)
    (field : J Γ y y A) : J Γ x (result H i (r.inst y)) T := by
  have step := openEq.inst_cdecl closed field
  simpa only [result,inst,lift,inst_lift_self] using step

def handler (A B : Expr) := Expr.forallE A (.forallE B A.lift.lift)
def first (A B : Expr) := Expr.lam A (.lam B (.bvar 1))

theorem first_typed (domain : J Γ A A (.sort u))
    (payload : J (.cdecl A :: Γ) B B (.sort v)) :
    J Γ (first A B) (first A B) (handler A B) :=
  .lamDF domain (.lamDF payload (.bvar (.succ .zeroC)))

theorem first_result (closed : EnvClosed t.visible t.equations)
    (payload : J (.cdecl A :: Γ) B B (.sort v))
    (arg : J Γ i i A) (other : J Γ x x (B.inst i)) :
    J Γ (result (first A B) i x) i A := by
  have body : J (.cdecl A :: Γ) (.lam B (.bvar 1)) (.lam B (.bvar 1))
      (.forallE B A.lift.lift) := .lamDF payload (.bvar (.succ .zeroC))
  have start := Revision.Derives.beta body arg
  have gap : A.lift.lift.inst i 1 = A.lift := by
    unfold lift
    rw [liftN_liftN_merge A 1 1 0 0 (by decide) (by decide)]
    exact inst_liftN_gap A i 1 0 1 (by decide) (by decide)
  change J Γ _ (.lam (B.inst i) i.lift) (.forallE (B.inst i) (A.lift.lift.inst i 1)) at start
  rw [gap] at start
  have applied := Revision.Derives.appDF start other
  have done := Revision.Derives.beta (arg.weak closed (.cdecl (B.inst i))) other
  have total := applied.trans done
  simpa only [result,first,lift,inst_lift_self] using total

/-- Equality under an arbitrary handler implies equality of the indices.
The payload can depend on both the handler and the chosen index. -/
theorem reflect_indices (closed : EnvClosed t.visible t.equations)
    (domain : J Γ A A (.sort u)) (payload : J (.cdecl A :: Γ) B B (.sort v))
    (left : J Γ i i A) (right : J Γ j j A)
    (lx : J (.cdecl (handler A B) :: Γ) x x (B.inst i).lift)
    (ry : J (.cdecl (handler A B) :: Γ) y y (B.inst j).lift)
    (eq : J (.cdecl (handler A B) :: Γ)
      (result (.bvar 0) i.lift x) (result (.bvar 0) j.lift y) A.lift) :
    J Γ i j A := by
  have test := first_typed domain payload
  have l := lx.inst_cdecl closed test
  have r := ry.inst_cdecl closed test
  have e := eq.inst_cdecl closed test
  simp only [lift,inst_lift_self] at l r
  simp only [result,inst,lift,inst_lift_self] at e
  have head : instVar 0 (first A B) 0 = first A B := by
    change (Expr.bvar 0).inst (first A B) = first A B
    rw [inst_bvar_self,liftN_zero]
  rw [head] at e
  exact (first_result closed payload left l).symm.trans
    (e.trans (first_result closed payload right r))

end Mettapedia.Languages.Lean.Spec.RetainedIndices
