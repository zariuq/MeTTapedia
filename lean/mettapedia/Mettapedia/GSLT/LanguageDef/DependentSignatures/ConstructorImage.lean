module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.PermutationApplication

/-!
# Constructor images at lexical occurrences

An image can be read before the surrounding type declarations have
been resolved. It records only the declaration identity and the
permutation of argument positions. Once the types are available, a
checked telescope permutation identifies the scope, product domain,
and result of the same image. Both whole functions and applications
therefore use a single declaration interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive (DeclarationSpine)

variable {H : Type} {p q r : Profile H} {n m : Nat}

namespace ConstructorImage

open TelescopeAbstraction

def abstractAll : (n : Nat) → Tm H n → Tm H 0
  | 0,t => t
  | k+1,t => abstractAll k (.lam t)

def applyAll : {n : Nat} → Sub H n m → Tm H m → Tm H m
  | 0,_,t => t
  | _+1,σ,t => .app (applyAll (fun i => σ i.succ) t) (σ 0)

theorem close (Γ : Ctx H n) (t : Tm H n) : abstractAll n t = closeTerm Γ t := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih => exact ih _

theorem application (Γ : Ctx H n) (σ : Sub H n m) (t : Tm H m) :
    applyAll σ t = applyClosed Γ σ t := by
  induction Γ with
  | nil => rfl
  | snoc Γ a ih =>
    rw [applyAll,applyClosed]
    exact congrArg (Tm.app · (σ 0)) (ih _)

variable (label : DeclName)

def invoke (positions : Fin n ≃ Fin m) {k : Nat} (σ : Sub H n k) : Tm H k :=
  applyAll (fun i => σ (positions.symm i)) (.const label)

def sectionTerm (positions : Fin n ≃ Fin m) : Tm H 0 :=
  abstractAll n (invoke label positions ids)

variable (f : TelescopePermutation p q)

theorem interpreted (σ : Sub H p.arity n) :
    invoke label f.slots σ = q.apply (.const label) (f.move σ) :=
  application q.arguments _ _

theorem section_eq : sectionTerm (H := H) label f.slots = f.abstraction label := by
  rw [sectionTerm,close p.arguments,interpreted]
  rfl

theorem natural (σ : Sub H p.arity n) (τ : Sub H n m) :
    subst τ (invoke label f.slots σ) = invoke label f.slots (subComp τ σ) := by
  rw [interpreted,interpreted,Profile.apply,applyClosed_subst]
  rfl

theorem specialized (σ : Sub H p.arity n) :
    BetaSteps (p.apply (liftClosed (sectionTerm label f.slots)) σ) (invoke label f.slots σ) := by
  rw [section_eq,interpreted]
  exact f.reduction _ _

theorem typed {R : Rules H} {Γ : Ctx H n}
    (symbol : DeclarationSpine R Γ (.const label) (liftClosed q.type))
    {σ : Sub H p.arity n} (terms : FormationSensitive.CtxMor R p.arguments Γ σ) :
    DeclarationSpine R Γ (invoke label f.slots σ) (subst σ p.result) := by
  rw [interpreted]
  exact f.application symbol terms

end ConstructorImage

end Mettapedia.GSLT.LanguageDef.DependentSignatures

#print axioms Mettapedia.GSLT.LanguageDef.DependentSignatures.ConstructorImage.typed
#print axioms Mettapedia.GSLT.LanguageDef.DependentSignatures.ConstructorImage.specialized
