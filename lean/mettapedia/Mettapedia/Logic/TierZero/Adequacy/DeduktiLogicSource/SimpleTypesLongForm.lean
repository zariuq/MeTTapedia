module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesConversion
public import Mettapedia.GSLT.Dedukti.Interpretation

/-!
# `⇒` and `∀` as functions that take all their arguments

The translation of a term of simple type theory writes `⇒` with both arguments and `∀` with an abstraction. A term of
the λΠ-calculus can also contain `⇒` alone, or `∀ a p` for a variable `p`, and reduction has no `η` that would relate
these to the other forms.

`long` replaces the two constants by the functions `λp. λq. p ⇒ q` and `λa. λp. ∀ a (λx. p x)`. This keeps conversions
(`long_respects`), does not change the simple types (`long_codeOf`), and sends the translation of a term to a term
convertible to it (`long_termOf`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.Logic
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0)
open Mettapedia.GSLT.Dedukti hiding Step
open Calculus

/-- `⇒` as `λp. λq. p ⇒ q`, and `∀` as `λa. λp. ∀ a (λx. p x)`. Every other name stays. -/
def longForm : String → LF.Term
  | "imp" => .lam prop (.lam prop (imp (.var 1) (.var 0)))
  | "all" =>
    .lam set (.lam (.pi (el (.var 0)) prop) (all (.var 1) (.lam (el (.var 1)) (.app (.var 1) (.var 0)))))
  | name => .con name

theorem longForm_closed (name : String) : Dedukti.Closed (longForm name) := by
  unfold longForm
  split <;> first | exact .con | exact wellScoped_of_test _ 0 (by decide)

/-- The replacement of the two constants. -/
def long : Interpretation := ⟨longForm, longForm_closed⟩

theorem long_imp (p q : LF.Term) : Conv simpleTypes (.app (.app (longForm "imp") p) q) (imp p q) := by
  have first : Conv simpleTypes (.app (longForm "imp") p) (.lam prop (imp (lift 1 0 p) (.var 0))) :=
    Conv.beta prop (.lam prop (imp (.var 1) (.var 0))) p
  have second : Conv simpleTypes (.app (.lam prop (imp (lift 1 0 p) (.var 0))) q)
      (imp (subst 0 q (lift 1 0 p)) q) := Conv.beta prop (imp (lift 1 0 p) (.var 0)) q
  rw [subst_lift_cancel] at second
  exact .trans _ _ _ (Conv.app first (.refl _)) second

/-- `∀` applied to a code only. -/
theorem long_all_one (a : LF.Term) : Conv simpleTypes (.app (longForm "all") a)
    (.lam (.pi (el a) prop) (all (lift 1 0 a) (.lam (el (lift 1 0 a)) (.app (.var 1) (.var 0))))) :=
  Conv.beta set (.lam (.pi (el (.var 0)) prop) (all (.var 1) (.lam (el (.var 1)) (.app (.var 1) (.var 0))))) a

theorem long_all (a p : LF.Term) :
    Conv simpleTypes (.app (.app (longForm "all") a) p) (all a (.lam (el a) (.app (lift 1 0 p) (.var 0)))) := by
  have second : Conv simpleTypes
      (.app (.lam (.pi (el a) prop) (all (lift 1 0 a) (.lam (el (lift 1 0 a)) (.app (.var 1) (.var 0))))) p)
      (all (subst 0 p (lift 1 0 a)) (.lam (el (subst 0 p (lift 1 0 a))) (.app (lift 1 0 p) (.var 0)))) :=
    Conv.beta (.pi (el a) prop) (all (lift 1 0 a) (.lam (el (lift 1 0 a)) (.app (.var 1) (.var 0)))) p
  rw [subst_lift_cancel] at second
  exact .trans _ _ _ (Conv.app (long_all_one a) (.refl _)) second

/-- **The replacement keeps the conversions.** -/
theorem long_respects : long.Respects simpleTypes simpleTypes where
  body name _ found := by
    rw [undefined name] at found
    cases found
  rule r member assignment := by
    have member : r ∈ rewriteRules := member
    simp only [rewriteRules, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [inst, inst, long.apply_instantiate, long.apply_instantiate]
    generalize (fun index => long.apply (assignment index)) = γ
    rcases member with rfl | rfl | rfl | rfl
    · exact .trans _ _ _ (Conv.app (.refl _) (long_imp (inst γ (.var 1)) (inst γ (.var 0)))) (Conv.rule impRule_mem γ)
    · exact .trans _ _ _ (Conv.app (.refl _) (long_all (inst γ (.var 1)) (inst γ (.var 0))))
        (.trans _ _ _ (prf_all_lam allRule_mem _ _ _)
          (.trans _ _ _ (.symm _ _ (prf_all allRule_mem _ _)) (Conv.rule allRule_mem γ)))
    · exact Conv.rule oRule_mem γ
    · exact Conv.rule arrRule_mem γ

theorem long_codeOf : ∀ σ : HOL.Ty Unit, long.apply (codeOf σ) = codeOf σ
  | .prop => rfl
  | .base _ => rfl
  | .arr σ τ => congrArg₂ arr (long_codeOf σ) (long_codeOf τ)

/-- The translation of a term does not change. -/
theorem long_termOf {Γ : HOL.Ctx Unit} {τ : HOL.Ty Unit} {t : HOL.Term NoConstant Γ τ} (h : Minimal t) :
    Conv simpleTypes (long.apply (termOf t)) (termOf t) := by
  have domain (σ : HOL.Ty Unit) : Conv simpleTypes (long.apply (el (codeOf σ))) (el (codeOf σ)) :=
    .of_eq (congrArg el (long_codeOf σ))
  induction t with
  | var _ => exact .refl _
  | const c => exact Empty.elim c
  | app _ _ f a => exact Conv.app (f h.1) (a h.2)
  | @lam σ _ _ _ t => exact Conv.lam (domain σ) (t h)
  | imp _ _ p q => exact .trans _ _ _ (long_imp _ _) (Conv.app (Conv.app (.refl _) (p h.1)) (q h.2))
  | @all σ _ b p =>
    refine .trans _ _ _ (long_all _ _) (Conv.app (Conv.app (.refl _) (.of_eq (long_codeOf σ)))
      (Conv.lam (domain σ) (.trans _ _ _ ?_ (p h))))
    have contracted := Conv.beta (theory := simpleTypes) (lift 1 0 (long.apply (el (codeOf σ))))
      (lift 1 1 (long.apply (termOf b))) (.var 0)
    rwa [subst0_var_lift] at contracted
  | _ => exact h.elim

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
