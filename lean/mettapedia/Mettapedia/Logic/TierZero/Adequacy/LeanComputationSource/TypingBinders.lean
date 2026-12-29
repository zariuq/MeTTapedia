module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingAction

/-!
# Comparing the two result types of a binder rule

Application and local definition compute the result type at the
left argument. Its type at the right argument can be different as
an expression. A local definition needs a genuine change of context,
since a proof inside the binder may use its stored value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives)
open RevisionProducts (Formed)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A A' B v v' x y T : Expr} {l : VLevel}

theorem applied (domain : Formed t s U Γ A) (body : Formed t s U (.cdecl A :: Γ) B)
    (arg : Derives t U s Γ v v' A) : Path t U s Γ (B.inst v) (B.inst v') := by
  obtain ⟨_,dom⟩ := domain
  obtain ⟨u,ty⟩ := body
  exact Path.one (l := u) ((Derives.beta ty (arg.trans arg.symm)).symm.trans
    ((Derives.appDF (.lamDF dom ty) arg).trans (.beta ty (arg.symm.trans arg))))

variable (closed : EnvClosed t.visible t.equations)
include closed

theorem change_let (domain : Derives t U s Γ A A' (.sort l))
    (value : Derives t U s Γ v v' A) (body : Derives t U s (.ldecl A v :: Γ) x y T) :
    Derives t U s (.ldecl A' v' :: Γ) x y T := by
  have weaken : LiftCtx 1 1 (.ldecl A v :: Γ) (.ldecl A.lift v.lift :: .ldecl A' v' :: Γ) :=
    LiftCtx.succ (d := .ldecl A v) LiftCtx.one
  have first : Derives t U s (.ldecl A' v' :: Γ) (.bvar 0) v.lift A.lift :=
    (Derives.defeqDF (domain.symm.weak closed (.ldecl A' v')) (.bvarZeta .zero)).trans
      (value.symm.weak closed _)
  have next := (body.weakN closed weaken).inst_ldecl closed first
  rwa [Expr.inst_self_lift x 0,Expr.inst_self_lift y 0,Expr.inst_self_lift T 0] at next

theorem supplied (domain : Derives t U s Γ A A' (.sort l))
    (value : Derives t U s Γ v v' A) (body : Formed t s U (.ldecl A v :: Γ) B) :
    Path t U s Γ (B.inst v) (B.inst v') := by
  obtain ⟨u,ty⟩ := body
  have right := change_let closed domain value ty
  have typed := Derives.defeqDF domain (value.symm.trans value)
  exact Path.one (l := u) ((Derives.zeta (value.trans value.symm) ty).symm.trans
    ((Derives.letDF domain value ty).trans (.zeta typed right)))

theorem lambda (domain : Derives t U s Γ A A' (.sort l))
    (body : Derives t U s (.cdecl A :: Γ) x y B) (formed : Formed t s U (.cdecl A :: Γ) B) :
    Generated t U s Γ (.lam A' y) (.forallE A B) := by
  obtain ⟨_,ty⟩ := formed
  have right := RevisionProducts.change closed domain (body.symm.trans body)
  exact (Shape.lambda (domain.symm.trans domain) right).generated.cast
    (Derives.forallEDF domain ty).symm

theorem local_definition (domain : Derives t U s Γ A A' (.sort l))
    (value : Derives t U s Γ v v' A)
    (body : Derives t U s (.ldecl A v :: Γ) x y B)
    (formed : Formed t s U (.ldecl A v :: Γ) B) :
    Generated t U s Γ (.letE A' v' y) (B.inst v) := by
  have right := change_let closed domain value (body.symm.trans body)
  have typed := Derives.defeqDF domain (value.symm.trans value)
  exact (Shape.define (domain.symm.trans domain) typed right).generated.follow
    (supplied closed domain value formed).symm

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
