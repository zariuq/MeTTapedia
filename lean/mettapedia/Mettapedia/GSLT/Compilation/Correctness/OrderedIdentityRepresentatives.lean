module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityCoherence

/-!
# Moving chosen representatives of a section

The filed value and the requested value may be beta presentations
of the pointwise section. When they are typed equal to those points,
the original comparison proof can be used at the displayed type.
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

variable {n : Nat} {Γ : Context n} {A F f x y u v p B : Term n}

theorem move_value (hA : Has Γ A (.head U)) (hf : FamilyAt Γ A F)
    (tx : Has Γ x A) (ty : Has Γ y A) (path : Has Γ p (.id A x y))
    (field : Has Γ u (.app F x)) (same : Equal extension Γ u v (.app F x)) :
    Equal extension Γ (move A F x y p u) (move A F x y p v) (.app F y) := by
  let Δ := Γ.snoc (.app F x)
  have lifted : Has Δ
      (move (rename wk A) (rename wk F) (rename wk x) (rename wk y) (rename wk p) (.var 0))
      (rename wk (.app F y)) :=
    move_typed hA.weaken hf.weaken tx.weaken ty.weaken path.weaken (.var 0)
  have act (r : Term n) :
      inst0 r (move (rename wk A) (rename wk F) (rename wk x)
        (rename wk y) (rename wk p) (.var 0)) = move A F x y p r := by
    rw [inst0,move_subst]
    change move (inst0 r (rename wk A)) (inst0 r (rename wk F)) (inst0 r (rename wk x))
      (inst0 r (rename wk y)) (inst0 r (rename wk p)) r = _
    simp only [inst0_rename_wk]
  have eq := TypedEquality.Typed.instantiateEq lifted field same
  rwa [act,act,inst0_rename_wk] at eq

theorem compare_values (hA : Has Γ A (.head U)) (hf : FamilyAt Γ A F)
    (hs : Member Γ A F f) (tx : Has Γ x A) (ty : Has Γ y A) (path : Has Γ p (.id A x y))
    (inValue : Equal extension Γ (.app f x) u (.app F x))
    (outValue : Equal extension Γ (.app f y) v (.app F y))
    (result : Equal extension Γ (.app F y) B (.head U)) :
    Has Γ (compare A F f x y p) (.id B (move A F x y p u) v) :=
  .conv (compare_typed hA hf hs tx ty path)
    (.idCong result (.sort _) (move_value hA hf tx ty path (member hs tx) inValue) outValue)
    (.sort _)

end Family

#print axioms Family.move_value
#print axioms Family.compare_values

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
