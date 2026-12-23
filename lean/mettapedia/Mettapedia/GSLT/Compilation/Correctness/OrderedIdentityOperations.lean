module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityBinders

/-!
# Reversal and application of an open operation to a path

The application can mention any parameter of the current context.
The arguments at either end are substituted below actual binders.
These actions and concatenation can interpret the additional
constructors in a displayed path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

namespace Family

open AccessibleRecursion (transport)

variable {n m : Nat} {Γ : Context n} {A B x y p : Term n} {f : Term (n+1)}

def reverse (A x y p : Term n) :=
  transport J A x y p (.id (rename wk A) (.var 0) (rename wk x)) (.refl x)

theorem reverse_typed (hA : Has Γ A (.head U)) (tx : Has Γ x A) (ty : Has Γ y A)
    (path : Has Γ p (.id A x y)) :
    Has Γ (reverse A x y p) (.id A y x) := by
  let C := Tm.id (rename wk A) (.var 0) (rename wk x)
  have opens (a : Term n) : inst0 a C = .id A a x := by
    change Tm.id (inst0 a (rename wk A)) a (inst0 a (rename wk x)) = _
    rw [inst0_rename_wk,inst0_rename_wk]
  have ok : Has (Γ.snoc A) C (.head U) :=
    .idForm hA.weaken (.sort _) (.var 0) tx.weaken
  have start : Has Γ (.refl x) (inst0 x C) := by
    rw [opens]
    exact .reflIntro tx
  rw [← opens]
  exact eliminator.transport_typed hA tx ty path ok start

def apply (A B : Term n) (f : Term (n+1)) (x y p : Term n) :=
  transport J A x y p
    (.id (rename wk B) (rename wk (inst0 x f)) f) (.refl (inst0 x f))

theorem open_term (hf : Has (Γ.snoc A) f (rename wk B)) (tx : Has Γ x A) :
    Has Γ (inst0 x f) B := by
  have ok := hf.substitute (TypedEquality.SubstMor.single tx)
  change Has Γ (inst0 x f) (inst0 x (rename wk B)) at ok
  rwa [inst0_rename_wk] at ok

theorem apply_typed (hA : Has Γ A (.head U)) (hB : Has Γ B (.head U))
    (hf : Has (Γ.snoc A) f (rename wk B))
    (tx : Has Γ x A) (ty : Has Γ y A) (path : Has Γ p (.id A x y)) :
    Has Γ (apply A B f x y p) (.id B (inst0 x f) (inst0 y f)) := by
  let C := Tm.id (rename wk B) (rename wk (inst0 x f)) f
  have opens (a : Term n) : inst0 a C = .id B (inst0 x f) (inst0 a f) := by
    change Tm.id (inst0 a (rename wk B)) (inst0 a (rename wk (inst0 x f))) (inst0 a f) = _
    rw [inst0_rename_wk,inst0_rename_wk]
  have old := open_term hf tx
  have ok : Has (Γ.snoc A) C (.head U) :=
    .idForm hB.weaken (.sort _) old.weaken hf
  have start : Has Γ (.refl (inst0 x f)) (inst0 x C) := by
    rw [opens]
    exact .reflIntro old
  rw [← opens]
  exact eliminator.transport_typed hA tx ty path ok start

theorem reverse_subst (σ : Assignment n m) (A x y p : Term n) :
    subst σ (reverse A x y p) = reverse (subst σ A) (subst σ x) (subst σ y) (subst σ p) := by
  simp only [reverse,transport,AccessibleRecursion.transportMotive,
    AccessibleRecursion.subst_jSpine,subst,subst_liftSub_wk]
  rfl

theorem apply_subst (σ : Assignment n m) (A B : Term n) (f : Term (n+1)) (x y p : Term n) :
    subst σ (apply A B f x y p) =
      apply (subst σ A) (subst σ B) (subst (liftSub σ) f)
        (subst σ x) (subst σ y) (subst σ p) := by
  simp only [apply,transport,AccessibleRecursion.transportMotive,
    AccessibleRecursion.subst_jSpine,subst,subst_liftSub_wk,subst_inst0]

end Family

#print axioms Family.reverse_typed
#print axioms Family.apply_typed
#print axioms Family.apply_subst

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
