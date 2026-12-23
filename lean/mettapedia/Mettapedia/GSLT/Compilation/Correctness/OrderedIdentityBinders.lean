module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityRepresentatives
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Validity

/-!
# A displayed family written under its own binder

Abstract the actual family body and its section. The applications of
those abstractions are beta equal to the original substitutions.
The resulting comparison is typed at the substituted fibre, with
both substituted terms retained literally.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

namespace Binder

variable {n m : Nat} {Γ : Context n} {A x y z u p q : Term n} {B b : Term (n+1)}

abbrev Join : Tower.Head := .sort (.max Tower.zero Tower.zero)
abbrev Higher : Tower.Head := .sort (.max Tower.zero (.succ Tower.zero))

theorem domain (hA : Has Γ A (.head U)) : Has Γ (.pi A (.head U)) (.head Higher) :=
  .piForm hA (.sort _) (.headType (.sort _)) (.sort _) (.sorts _ _)

theorem family (hA : Has Γ A (.head U)) (hB : Has (Γ.snoc A) B (.head U)) :
    Family.FamilyAt Γ A (.lam B) :=
  .lamIntro (domain hA) (.sort _) hB

theorem at_arg (hA : Has Γ A (.head U)) (hB : Has (Γ.snoc A) B (.head U))
    (tx : Has Γ x A) : Equal extension Γ (.app (.lam B) x) (inst0 x B) (.head U) :=
  TypedEquality.Derivable.betaPi (domain hA) (.sort _) hB tx

theorem at_var (hA : Has Γ A (.head U)) (hB : Has (Γ.snoc A) B (.head U)) :
    Equal extension (Γ.snoc A) (Family.applied (.lam B)) B (.head U) := by
  have up : Has ((Γ.snoc A).snoc (rename wk A)) (rename (liftRen wk) B) (.head U) :=
    TypedEquality.Typed.rename hB (CtxRen.snoc (CtxRen.wk Γ A) A)
  have eq := at_arg hA.weaken up (.var 0)
  rw [inst0_var_rename_liftRen_wk] at eq
  exact eq

theorem section_fn (hA : Has Γ A (.head U)) (hB : Has (Γ.snoc A) B (.head U))
    (hb : Has (Γ.snoc A) b B) :
    Family.Member Γ A (.lam B) (.lam b) :=
  .lamIntro (.piForm hA (.sort _) (Family.app (family hA hB).weaken (.var 0))
    (.sort _) (.sorts _ _)) (.sort _) (.conv hb (.symm (at_var hA hB)) (.sort _))

theorem point (hA : Has Γ A (.head U)) (hB : Has (Γ.snoc A) B (.head U))
    (hb : Has (Γ.snoc A) b B) (tx : Has Γ x A) :
    Equal extension Γ (.app (.lam b) x) (inst0 x b) (.app (.lam B) x) :=
  .convEq (.betaPi (.piForm hA (.sort _) hB (.sort _) (.sorts _ _)) (.sort _) hb tx)
    (.symm (at_arg hA hB tx)) (.sort _)

def move (A : Term n) (B : Term (n+1)) (x y p u : Term n) :=
  Family.move A (.lam B) x y p u

def compare (A : Term n) (B b : Term (n+1)) (x y p : Term n) :=
  Family.compare A (.lam B) (.lam b) x y p

def coherence (A : Term n) (B : Term (n+1)) (x y z p q u : Term n) :=
  Family.coherence A (.lam B) x y z p q u

theorem move_typed (hA : Has Γ A (.head U)) (hB : Has (Γ.snoc A) B (.head U))
    (tx : Has Γ x A) (ty : Has Γ y A) (hp : Has Γ p (.id A x y))
    (hu : Has Γ u (inst0 x B)) :
    Has Γ (move A B x y p u) (inst0 y B) :=
  .conv (Family.move_typed hA (family hA hB) tx ty hp
    (.conv hu (.symm (at_arg hA hB tx)) (.sort _))) (at_arg hA hB ty) (.sort _)

theorem compare_typed (hA : Has Γ A (.head U)) (hB : Has (Γ.snoc A) B (.head U))
    (hb : Has (Γ.snoc A) b B) (tx : Has Γ x A) (ty : Has Γ y A)
    (hp : Has Γ p (.id A x y)) :
    Has Γ (compare A B b x y p)
      (.id (inst0 y B) (move A B x y p (inst0 x b)) (inst0 y b)) :=
  Family.compare_values hA (family hA hB) (section_fn hA hB hb) tx ty hp
    (point hA hB hb tx) (point hA hB hb ty) (at_arg hA hB ty)

theorem coherence_typed (hA : Has Γ A (.head U)) (hB : Has (Γ.snoc A) B (.head U))
    (tx : Has Γ x A) (ty : Has Γ y A) (tz : Has Γ z A)
    (hp : Has Γ p (.id A x y)) (hq : Has Γ q (.id A y z))
    (hu : Has Γ u (inst0 x B)) :
    Has Γ (coherence A B x y z p q u) (.id (inst0 z B)
      (move A B x z (Family.concat A x y z p q) u)
      (move A B y z q (move A B x y p u))) := by
  have hf := family hA hB
  have initial : Has Γ u (.app (.lam B) x) :=
    .conv hu (.symm (at_arg hA hB tx)) (.sort _)
  have left := Family.move_typed hA hf tx tz (Family.concat_typed hA tx ty tz hp hq) initial
  have right := Family.move_typed hA hf ty tz hq (Family.move_typed hA hf tx ty hp initial)
  exact .conv (Family.coherence_typed hA hf tx ty tz hp hq initial)
    (.idCong (at_arg hA hB tz) (.sort _) (.refl left) (.refl right)) (.sort _)

theorem compare_subst (σ : Assignment n m) (A : Term n) (B b : Term (n+1)) (x y p : Term n) :
    subst σ (compare A B b x y p) = compare (subst σ A) (subst (liftSub σ) B)
      (subst (liftSub σ) b) (subst σ x) (subst σ y) (subst σ p) :=
  Family.compare_subst σ A (.lam B) (.lam b) x y p

end Binder

#print axioms Binder.compare_typed
#print axioms Binder.coherence_typed
#print axioms Binder.compare_subst

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
