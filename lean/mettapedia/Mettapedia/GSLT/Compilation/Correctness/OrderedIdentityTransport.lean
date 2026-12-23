module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityFamily

/-!
# Typed transport and the displayed constructor path

An input path induces a path under Succ. Transport by J moves a
value of TagValue from the actual index to the displayed index.
A second induction on that very path yields a term identifying the
transported constructor with the displayed constructor. This last
comparison is an identity proof in the destination fibre.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

open AccessibleRecursion (transport)

variable {n m : Nat} {Γ : Context n} {x y p u : Term n}

def along (x y p u : Term n) :=
  transport J nat x y p (value (.var 0)) u

def shift (x y p : Term n) :=
  transport J nat x y p
    (.id nat (succ (rename wk x)) (succ (.var 0))) (.refl (succ x))

theorem along_typed (tx : Has Γ x nat) (ty : Has Γ y nat)
    (path : Has Γ p (.id nat x y)) (field : Has Γ u (value x)) :
    Has Γ (along x y p u) (value y) :=
  eliminator.transport_typed (B := value (.var 0)) natural tx ty path (family (.var 0)) field

theorem shift_typed (tx : Has Γ x nat) (ty : Has Γ y nat)
    (path : Has Γ p (.id nat x y)) :
    Has Γ (shift x y p) (.id nat (succ x) (succ y)) := by
  let B : Term (n+1) := .id nat (succ (rename wk x)) (succ (.var 0))
  have inst (z : Term n) : inst0 z B = .id nat (succ x) (succ z) := by
    change Tm.id nat (succ (inst0 z (rename wk x))) (succ z) = _
    rw [inst0_rename_wk]
  have motive : Has (.snoc Γ nat) B (.head U) :=
    .idForm natural (.sort _) (successor tx.weaken) (successor (.var 0))
  have first : Has Γ (.refl (succ x)) (inst0 x B) := by
    rw [inst]
    exact .reflIntro (successor tx)
  rw [← inst]
  exact eliminator.transport_typed natural tx ty path motive first

theorem along_subst (σ : Assignment n m) (x y p u : Term n) :
    subst σ (along x y p u) = along (subst σ x) (subst σ y) (subst σ p) (subst σ u) := rfl

theorem shift_subst (σ : Assignment n m) (x y p : Term n) :
    subst σ (shift x y p) = shift (subst σ x) (subst σ y) (subst σ p) := by
  simp only [shift,transport,AccessibleRecursion.transportMotive,
    AccessibleRecursion.subst_jSpine,subst,Rows.succ,subst_liftSub_wk]
  rfl

theorem along_refl (tx : Has Γ x nat) (field : Has Γ u (value x)) :
    Equal extension Γ (along x x (.refl x) u) u (value x) :=
  .root declared.rule (along_typed tx tx (.reflIntro tx) field) field

theorem shift_refl (tx : Has Γ x nat) :
    Equal extension Γ (shift x x (.refl x)) (.refl (succ x)) (.id nat (succ x) (succ x)) :=
  .root declared.rule (shift_typed tx tx (.reflIntro tx)) (.reflIntro (successor tx))

def compare (x y p : Term n) :=
  Family.compare nat (.const `TagValue) (.const `Tag) x y p

theorem compare_typed (tx : Has Γ x nat) (ty : Has Γ y nat)
    (path : Has Γ p (.id nat x y)) :
    Has Γ (compare x y p) (.id (value y) (along x y p (tag x)) (tag y)) :=
  Family.compare_typed natural constructor_type constructor_term tx ty path

theorem compare_subst (σ : Assignment n m) (x y p : Term n) :
    subst σ (compare x y p) = compare (subst σ x) (subst σ y) (subst σ p) :=
  Family.compare_subst σ nat (.const `TagValue) (.const `Tag) x y p

#print axioms shift_typed
#print axioms along_typed
#print axioms compare_typed
#print axioms compare_subst

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
