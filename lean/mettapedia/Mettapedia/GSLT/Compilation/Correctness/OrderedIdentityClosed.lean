module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityCanonicity
import all Init.Prelude
import all Init.Data.String.Basic

/-!
# Closed identity proofs and the shifted endpoints

In this package closed identity evidence forces typed equality.
The algorithm compares the spine arguments of a neutral application
to Succ. At the shifted request those arguments still have distinct
heads, even in a context containing a Down variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

variable {n : Nat} {Γ : Context n}

theorem closed_identity {A x y p : Term 0} (tx : Has .nil x A) (ty : Has .nil y A)
    (proof : Has .nil p (.id A x y)) : Equal extension .nil x y A := by
  obtain ⟨r,h⟩ := Typed.reducible (S := setting) laws constants proof .nil
  obtain ⟨rA,l⟩ := Typed.reducible (S := setting) laws constants tx .nil
  obtain ⟨_,u⟩ := Typed.reducible (S := setting) laws constants ty .nil
  rw [r.unique laws (rA.ident laws l u)] at h
  obtain ⟨t,reduces,_,h⟩ := h
  rcases h with ⟨z,_,_,one,two⟩ | ⟨neutral,_⟩
  · have e := rA.escape laws
    exact .trans (e.eqTm one) (.symm (e.eqTm two))
  · exact False.elim (Canonical.no_neutral_identity neutral reduces.target)

theorem closed_iff {A x y : Term 0} (hA : Has .nil A (.head U))
    (tx : Has .nil x A) (ty : Has .nil y A) :
    (∃ p, Has .nil p (.id A x y)) ↔ Equal extension .nil x y A := by
  refine ⟨fun ⟨_,proof⟩ => closed_identity tx ty proof,?_⟩
  intro eq
  exact ⟨.refl x,.conv (.reflIntro tx) (.idCong (.refl hA) (.sort _) (.refl tx) eq) (.sort _)⟩

theorem next_heads {x y : Term n} (nx : Neutral setting.roles x)
    (ny : Neutral setting.roles y)
    (alg : Algorithmic extension setting.roles (.terms Γ (succ x) (succ y) nat)) :
    eliminationHead x = eliminationHead y := by
  have typ : Neutral setting.roles (nat (n:=n)) := .rigid [] (by rfl)
  have left : Neutral setting.roles (succ x) := .rigid [x] (by rfl)
  have right : Neutral setting.roles (succ y) := .rigid [y] (by rfl)
  cases alg with
  | terms redA _ redX redY terms =>
    have a := WhRed.eq_of_whnf (S := setting) (typ.whnf setting.shape) redA.red
    have l := WhRed.eq_of_whnf (S := setting) (left.whnf setting.shape) redX.red
    have r := WhRed.eq_of_whnf (S := setting) (right.whnf setting.shape) redY.red
    subst a l r
    cases terms with
    | spine _ _ _ _ _ chain =>
      cases chain with
      | spinesW pair _ _ =>
        cases pair with
        | app _ comparison => exact comparison.neutralHeadsAgree (S := setting) nx ny

theorem shifted_separated (formed : CtxFormed extension Γ) :
    ¬ Equal extension Γ offered asked nat := by
  intro eq
  have nx : Neutral setting.roles (succ (zero (n:=n))) := .rigid [zero] (by rfl)
  have ny : Neutral setting.roles (zero (n:=n)) := .rigid [] (by rfl)
  have same := next_heads nx ny (complete formed eq)
  exact (by decide : (`Succ : DeclName) ≠ `Zero) (Tm.const.inj same)

theorem no_closed_shift (p : Term 0) : ¬ Has .nil p (.id nat offered asked) :=
  fun proof => shifted_separated .nil (closed_identity (successor (successor origin))
    (successor origin) proof)

theorem apart_even_with_input :
    Has context (raised (.var 0)) (.id nat offered asked) ∧
    ¬ Equal extension context offered asked nat :=
  ⟨parameter.1,shifted_separated formed⟩

theorem type_argument {x y : Term n}
    (alg : Algorithmic extension setting.roles (.types Γ (value x) (value y))) :
    Algorithmic extension setting.roles (.terms Γ x y nat) := by
  have left : Neutral setting.roles (value x) := .rigid [x] (by rfl)
  have right : Neutral setting.roles (value y) := .rigid [y] (by rfl)
  cases alg with
  | types redX redY _ _ types =>
    have l := WhRed.eq_of_whnf (S := setting) (left.whnf setting.shape) redX.red
    have r := WhRed.eq_of_whnf (S := setting) (right.whnf setting.shape) redY.red
    subst l r
    cases types with
    | neutralTypes _ _ _ chain =>
      cases chain with
      | spinesW pair _ _ =>
        cases pair with
        | app fn comparison =>
          cases fn with
          | spinesW head reduced _ =>
            cases head with
            | const known _ =>
              rw [show extension.constantType `TagValue = some (.pi nat (.head U)) from
                included.constantType declarations.2.2.2.2.1] at known
              cases known
              have same := WhRed.eq_of_whnf (S := setting) (pi_whnf setting.shape (nat (n:=n)) (.head U)) reduced.red
              cases same
              exact comparison

theorem distinct_fibres (formed : CtxFormed extension Γ) :
    ¬ TypeEq extension Γ (value offered) (value asked) := by
  intro eq
  have nx : Neutral setting.roles (succ (zero (n:=n))) := .rigid [zero] (by rfl)
  have ny : Neutral setting.roles (zero (n:=n)) := .rigid [] (by rfl)
  have same := next_heads nx ny (type_argument (complete.types (S := setting) eq formed))
  exact (by decide : (`Succ : DeclName) ≠ `Zero) (Tm.const.inj same)

#print axioms closed_iff
#print axioms no_closed_shift
#print axioms apart_even_with_input
#print axioms distinct_fibres

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
