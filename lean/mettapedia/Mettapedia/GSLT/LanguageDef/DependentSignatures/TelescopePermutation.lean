module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures
public import Mathlib.Data.Fintype.EquivFin

/-!
# Typed permutations of a dependent operation telescope

A renaming of positions must carry the type of every field and the
result of the operation. Checking these identities in the full
telescope accounts for all earlier dependencies of a field.

The renaming moves positions forwards. An argument assignment moves
by precomposition with its inverse. The same action applies to a
closed argument, a section, or an entire open substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive (DeclarationSpine)

variable {H : Type} {p q r : Profile H} {n m : Nat}

structure TelescopePermutation (p q : Profile H) where
  slots : Fin p.arity ≃ Fin q.arity
  fields : CtxRen p.arguments q.arguments slots
  result : rename slots p.result = q.result

namespace TelescopePermutation

def identity (p : Profile H) : TelescopePermutation p p where
  slots := Equiv.refl _
  fields _ := (rename_id _).symm
  result := rename_id _

variable (f : TelescopePermutation p q)

include f in
theorem arity : p.arity = q.arity := by
  simpa using Fintype.card_congr f.slots

def inverse : TelescopePermutation q p where
  slots := f.slots.symm
  fields i := by
    have old := f.fields (f.slots.symm i)
    rw [f.slots.apply_symm_apply] at old
    rw [old,rename_comp]
    simp only [Equiv.symm_apply_apply]
    exact (rename_id _).symm
  result := by
    rw [← f.result,rename_comp]
    simp only [Equiv.symm_apply_apply]
    exact rename_id _

def further (g : TelescopePermutation q r) : TelescopePermutation p r where
  slots := f.slots.trans g.slots
  fields i := by
    change r.arguments.lookup (g.slots (f.slots i)) = _
    rw [g.fields,f.fields,rename_comp]
    rfl
  result := by
    rw [← g.result,← f.result,rename_comp]
    rfl

def move (σ : Sub H p.arity n) : Sub H q.arity n := fun i => σ (f.slots.symm i)

theorem round_trip (σ : Sub H p.arity n) : f.inverse.move (f.move σ) = σ := by
  funext i
  simp [move,inverse]

theorem composed (g : TelescopePermutation q r) (σ : Sub H p.arity n) :
    (f.further g).move σ = g.move (f.move σ) := by
  funext i
  simp [move,further]

theorem below_binder (σ : Sub H p.arity n) :
    liftSub (f.move σ) = fun j => liftSub σ (liftRen f.slots.symm j) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem substitute (σ : Sub H p.arity n) (x : Tm H p.arity) :
    subst (f.move σ) (rename f.slots x) = subst σ x := by
  rw [subst_rename]
  simp [move]

theorem field (σ : Sub H p.arity n) (i : Fin q.arity) :
    subst (f.move σ) (q.arguments.lookup i) =
      subst σ (p.arguments.lookup (f.slots.symm i)) := by
  have previous := f.fields (f.slots.symm i)
  rw [f.slots.apply_symm_apply] at previous
  rw [previous,f.substitute]

theorem conclusion (σ : Sub H p.arity n) :
    subst (f.move σ) q.result = subst σ p.result := by
  rw [← f.result,f.substitute]

theorem typed {R : Rules H} {Γ : Ctx H n} {σ : Sub H p.arity n}
    (argumentsOk : FormationSensitive.CtxMor R p.arguments Γ σ) :
    FormationSensitive.CtxMor R q.arguments Γ (f.move σ) := by
  intro i
  rw [f.field]
  exact argumentsOk (f.slots.symm i)

theorem typed_iff (R : Rules H) (Γ : Ctx H n) (σ : Sub H p.arity n) :
    FormationSensitive.CtxMor R q.arguments Γ (f.move σ) ↔
      FormationSensitive.CtxMor R p.arguments Γ σ := by
  constructor
  · intro yes
    have back := f.inverse.typed yes
    rwa [f.round_trip] at back
  · exact f.typed

/-- A receiving operation with these fields supplies the result at
the original index, in the original ambient context. -/
theorem application {R : Rules H} {Γ : Ctx H n} {head : Tm H n}
    (declared : DeclarationSpine R Γ head (liftClosed q.type))
    {σ : Sub H p.arity n} (argumentsOk : FormationSensitive.CtxMor R p.arguments Γ σ) :
    DeclarationSpine R Γ (q.apply head (f.move σ)) (subst σ p.result) := by
  rw [← f.conclusion]
  exact q.application _ declared (f.typed argumentsOk)

end TelescopePermutation

end Mettapedia.GSLT.LanguageDef.DependentSignatures

#print axioms Mettapedia.GSLT.LanguageDef.DependentSignatures.TelescopePermutation.application
#print axioms Mettapedia.GSLT.LanguageDef.DependentSignatures.TelescopePermutation.typed_iff
