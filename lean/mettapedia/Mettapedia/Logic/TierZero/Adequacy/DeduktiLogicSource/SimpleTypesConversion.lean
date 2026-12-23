module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesProofs
public import Mettapedia.GSLT.Dedukti.HOLHubAdequacyForall

/-!
# What is convertible in `simpleTypes`

Reduction in `simpleTypes` is confluent, so two terms that have normal forms are convertible exactly when the normal
forms are equal. This file computes the normal forms of the terms and types that come from simple type theory: of the
translation of a term, of `El σ` for a simple type `σ`, and of `Prf φ` for a formula `φ`. Terms and formulas are built
with `⇒` and `∀` only (`Minimal`); the other connectives are translated by their definitions.

* `conv_iff`: two terms are convertible exactly when they are β-convertible in simple type theory.
* `el_injective`, `prf_injective`: `El σ` determines `σ`, and `Prf φ` determines `φ` up to β-conversion.
* `set_ne_el`, `set_ne_prf`, `el_ne_prf`, `srt_ne_set`, `srt_ne_el`, `srt_ne_prf`, `set_ne_pi`: no two of `Set`, `El σ`,
  `Prf φ` and the sorts are convertible, and `Set` is no product.
* `pi_el`: a product is convertible to `El σ` only if `σ` is a type of functions, and then its parts are the expected
  ones. `pi_prf`: it is convertible to `Prf φ` only if `φ` is an implication or a universal formula, up to β-conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.Logic
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (lift)
open Mettapedia.GSLT.Dedukti hiding Step
open Mettapedia.GSLT.Dedukti.HOLHub
open Mettapedia.Logic.Relation (IsNormal IsNormalFormOf)
open Calculus

variable {Γ : HOL.Ctx Unit} {τ : HOL.Ty Unit}

/-! ## Terms with `⇒` and `∀` only -/

/-- The term is built from variables, application, abstraction, `⇒` and `∀`. -/
def Minimal : {Γ : HOL.Ctx Unit} → {τ : HOL.Ty Unit} → HOL.Term NoConstant Γ τ → Prop
  | _, _, .var _ => True
  | _, _, .app f a => Minimal f ∧ Minimal a
  | _, _, .lam t => Minimal t
  | _, _, .imp p q => Minimal p ∧ Minimal q
  | _, _, .all p => Minimal p
  | _, _, _ => False

namespace Minimal

/-- Conversion of proofs applies to such terms. -/
theorem core {t : HOL.Term NoConstant Γ τ} : Minimal t → t.isCore = true := by
  induction t with
  | var _ => exact fun _ => rfl
  | const _ => exact fun _ => rfl
  | app _ _ f a => exact fun h => Bool.and_eq_true_iff.mpr ⟨f h.1, a h.2⟩
  | lam _ t => exact t
  | imp _ _ p q => exact fun h => Bool.and_eq_true_iff.mpr ⟨p h.1, q h.2⟩
  | all _ p => exact p
  | _ => exact fun h => h.elim

theorem rename_iff {Γ' : HOL.Ctx Unit} (ρ : HOL.Rename Unit Γ Γ') (t : HOL.Term NoConstant Γ τ) :
    Minimal (HOL.rename ρ t) ↔ Minimal t := by
  induction t generalizing Γ' with
  | app _ _ f a => exact and_congr (f ρ) (a ρ)
  | lam _ t => exact t (HOL.Rename.lift ρ)
  | imp _ _ p q => exact and_congr (p ρ) (q ρ)
  | all _ p => exact p (HOL.Rename.lift ρ)
  | _ => exact Iff.rfl

theorem subst {Γ' : HOL.Ctx Unit} {θ : HOL.Subst NoConstant Γ Γ'}
    (images : ∀ {σ : HOL.Ty Unit} (v : HOL.Var Γ σ), Minimal (θ v)) {t : HOL.Term NoConstant Γ τ} (h : Minimal t) :
    Minimal (HOL.subst θ t) := by
  have lifted : ∀ {Γ Γ' : HOL.Ctx Unit} {θ : HOL.Subst NoConstant Γ Γ'} {ρ : HOL.Ty Unit},
      (∀ {σ : HOL.Ty Unit} (v : HOL.Var Γ σ), Minimal (θ v)) →
        ∀ {σ : HOL.Ty Unit} (v : HOL.Var (ρ :: Γ) σ), Minimal (HOL.Subst.lift θ v) := by
    intro _ _ _ _ images _ v
    cases v with
    | vz => exact trivial
    | vs v => exact (rename_iff _ _).mpr (images v)
  induction t generalizing Γ' with
  | var v => exact images v
  | const c => exact Empty.elim c
  | app _ _ f a => exact ⟨f images h.1, a images h.2⟩
  | lam _ t => exact t (lifted images) h
  | imp _ _ p q => exact ⟨p images h.1, q images h.2⟩
  | all _ p => exact p (lifted images) h
  | _ => exact h.elim

theorem instantiate {σ : HOL.Ty Unit} {a : HOL.Term NoConstant Γ σ} {t : HOL.Term NoConstant (σ :: Γ) τ}
    (argument : Minimal a) (h : Minimal t) : Minimal (HOL.instantiate a t) :=
  h.subst fun v => by
    cases v with
    | vz => exact argument
    | vs _ => exact trivial

theorem step {s t : HOL.Term NoConstant Γ τ} (step : HOL.ContextualTrinity.BetaStep s t) (h : Minimal s) :
    Minimal t := by
  induction step with
  | beta _ _ => exact Minimal.instantiate h.2 h.1
  | appFun _ _ ih => exact ⟨ih h.1, h.2⟩
  | appArg _ _ ih => exact ⟨h.1, ih h.2⟩
  | lam _ ih => exact ih h
  | impLeft _ _ ih => exact ⟨ih h.1, h.2⟩
  | impRight _ _ ih => exact ⟨h.1, ih h.2⟩
  | all _ ih => exact ih h
  | _ => exact h.elim

theorem reduces {s t : HOL.Term NoConstant Γ τ} (steps : HOL.BetaNormalization.ReducesStar s t) (h : Minimal s) :
    Minimal t := by
  induction steps with
  | refl => exact h
  | tail _ one ih => exact one.elim fun one => ih.step one

end Minimal

/-! ## The encoding of the library on these terms -/

theorem code_eq : ∀ σ : HOL.Ty Unit, encoding.code σ = codeOf σ
  | .prop => rfl
  | .base _ => rfl
  | .arr σ τ => congrArg₂ Calculus.arr (code_eq σ) (code_eq τ)

theorem codeOf_closed : ∀ σ : HOL.Ty Unit, LF.WellScoped 0 (codeOf σ)
  | .prop => .con
  | .base _ => .con
  | .arr σ τ => .app (.app .con (codeOf_closed σ)) (codeOf_closed τ)

/-- Such a term does not mention the seven names of the encoding that `simpleTypes` does not have. -/
theorem translate_minimal {t : HOL.Term NoConstant Γ τ} (h : Minimal t) : encoding.translate t = termOf t := by
  induction t with
  | var _ => rfl
  | app _ _ f a => exact congrArg₂ LF.Term.app (f h.1) (a h.2)
  | @lam σ _ _ _ t => exact congrArg₂ (fun A b => LF.Term.lam (Calculus.el A) b) (code_eq σ) (t h)
  | imp _ _ p q => exact congrArg₂ Calculus.imp (p h.1) (q h.2)
  | @all σ _ _ p => exact congrArg₂ (fun A b => Calculus.all A (.lam (Calculus.el A) b)) (code_eq σ) (p h)
  | const c => exact Empty.elim c
  | _ => exact h.elim

/-- The normal form of `El` of a name: `Prop` for `o`, and `El i` for `i`. -/
def elOf : Symbol Unit NoConstant → LF.Term
  | .bool => Calculus.prop
  | s => Calculus.el (.con (spelling s))

/-- **`simpleTypes` computes the types of simple type theory in the sense of the library.** -/
def hub : HubTheory encoding where
  theory := simpleTypes
  headed := headed
  confluent := confluent
  rigid s := by
    rintro (defined | ⟨r, member, head⟩)
    · exact defined (undefined _)
    · have member : r ∈ rewriteRules := member
      have fresh := spelling_fresh s
      simp only [rewriteRules, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact fresh.2.2.1 (Option.some.inj head).symm
      · exact fresh.2.2.1 (Option.some.inj head).symm
      · exact fresh.2.1 (Option.some.inj head).symm
      · exact fresh.2.1 (Option.some.inj head).symm
  elAt := elOf
  elAt_reduces s := by
    cases s with
    | bool => exact .single (Dedukti.Step.root (.rule (rule := oRule) (fun _ => Calculus.prop) oRule_mem))
    | _ => exact .refl
  elAt_normal s := by
    cases s with
    | sort _ => exact el_i_normal
    | const c => exact Empty.elim c
    | bool => exact prop_normal
    | _ => exact normal_of_normalTest cover _ (by decide)
  elAt_closed s := by
    cases s with
    | bool => exact .con
    | _ => exact .app .con .con
  elAt_injective := by
    intro s s' same
    cases s with
    | const c => exact Empty.elim c
    | _ =>
      cases s' with
      | const c => exact Empty.elim c
      | _ => first | rfl | exact absurd same (by simp [elOf, spelling, Calculus.el, Calculus.prop])
  elAt_not_pi s domain body := by cases s <;> exact fun same => nomatch same
  arrow_reduces σ τ := .single (encoding.step_El_code_arr arrRule_mem σ τ)

/-- Terms with `⇒` and `∀` only are convertible in `simpleTypes` exactly when they are β-convertible. -/
theorem conv_iff {s t : HOL.Term NoConstant Γ τ} (left : Minimal s) (right : Minimal t) :
    Conv simpleTypes (termOf s) (termOf t) ↔ BetaConv s t := by
  rw [← translate_minimal left, ← translate_minimal right]
  exact hub.translate_conv_iff s t

/-! ## Normal forms -/

theorem reduces_of_conv {A N : LF.Term} (h : Conv simpleTypes A N) (normal : IsNormal (Dedukti.Step simpleTypes) N) :
    Reduces simpleTypes A N := by
  obtain ⟨_, left, right⟩ := (conv_iff_joinable confluent).mp h
  rwa [normal.reflTransGen_eq right] at left

/-- Convertible terms have the same normal form. -/
theorem normalForm_unique {A B N M : LF.Term} (h : Conv simpleTypes A B)
    (left : IsNormalFormOf (Dedukti.Step simpleTypes) A N) (right : IsNormalFormOf (Dedukti.Step simpleTypes) B M) :
    N = M :=
  (Mettapedia.Logic.Relation.conv_iff_normalForm_eq_of_confluent confluent left right).mp h

theorem srt_form (s : LF.Srt) : IsNormalFormOf (Dedukti.Step simpleTypes) (.srt s) (.srt s) :=
  ⟨.refl, srt_normal headed s⟩

theorem set_form : IsNormalFormOf (Dedukti.Step simpleTypes) set set :=
  ⟨.refl, normal_of_normalTest cover set (by decide)⟩

/-- The normal form of `El σ`. -/
def elNF : HOL.Ty Unit → LF.Term := Encoding.elNF elOf

theorem el_form (σ : HOL.Ty Unit) : IsNormalFormOf (Dedukti.Step simpleTypes) (el (codeOf σ)) (elNF σ) := by
  have h : Reduces simpleTypes (encoding.El (encoding.code σ)) (elNF σ) := hub.reduces_El_code σ
  rw [code_eq] at h
  exact ⟨h, hub.elNF_normal σ⟩

theorem conv_elNF (σ : HOL.Ty Unit) : Conv simpleTypes (el (codeOf σ)) (elNF σ) := Reduces.conv (el_form σ).1

/-- The normal form of `Prf φ` for a β-normal formula `φ`. -/
def prfNF : {Γ : HOL.Ctx Unit} → {τ : HOL.Ty Unit} → HOL.Term NoConstant Γ τ → LF.Term
  | _, _, .imp p q => .pi (prfNF p) (lift 1 0 (prfNF q))
  | _, _, .all (σ := σ) p => .pi (elNF σ) (prfNF p)
  | _, _, t => prf (encoding.translateNF elOf t)

theorem conv_prfNF {t : HOL.Term NoConstant Γ τ} (h : Minimal t) : Conv simpleTypes (prf (termOf t)) (prfNF t) := by
  have other {Γ : HOL.Ctx Unit} {τ : HOL.Ty Unit} {t : HOL.Term NoConstant Γ τ} (h : Minimal t) :
      Conv simpleTypes (prf (termOf t)) (prf (encoding.translateNF elOf t)) :=
    Conv.app (.refl _) (translate_minimal h ▸ (hub.reduces_translateNF t).conv)
  induction t with
  | imp p q ihp ihq =>
    exact .trans _ _ _ (prf_imp impRule_mem _ _) (Conv.pi (ihp h.1) ((ihq h.2).lift closedBodies 1 0))
  | @all σ _ _ ih => exact .trans _ _ _ (prf_all_lam allRule_mem _ _ _) (Conv.pi (conv_elNF σ) (ih h))
  | _ => exact other h

/-- `Prf X` is a redex only for an implication or a universal formula. -/
theorem prf_normal {X : LF.Term} (normal : IsNormal (Dedukti.Step simpleTypes) X) (notImp : ∀ p q, X ≠ imp p q)
    (notAll : ∀ a p, X ≠ all a p) : IsNormal (Dedukti.Step simpleTypes) (prf X) := by
  intro _ step
  rcases step.app_inv with root | ⟨_, inner, _⟩ | ⟨_, inner, _⟩
  · obtain ⟨r, _, member, shape, -⟩ := rootStep_app_con_rule root
    have member : r ∈ rewriteRules := member
    simp only [rewriteRules, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact notImp _ _ (LF.Term.app.inj shape).2.symm
    · exact notAll _ _ (LF.Term.app.inj shape).2.symm
    · exact absurd (LF.Term.app.inj shape).1 (by simp [instantiate])
    · exact absurd (LF.Term.app.inj shape).1 (by simp [instantiate])
  · exact normal_of_normalTest cover (.con "Prf") (by decide) _ inner
  · exact normal _ inner

theorem prfNF_normal {t : HOL.Term NoConstant Γ τ} (h : Minimal t) (normal : HOL.BetaNormalization.Normal t) :
    IsNormal (Dedukti.Step simpleTypes) (prfNF t) := by
  induction t with
  | const c => exact Empty.elim c
  | var _ => exact prf_var_normal _
  | app f a _ _ =>
    have notNamed (s : Symbol Unit NoConstant) (x y : LF.Term) :
        encoding.translateNF elOf (.app f a) ≠ .app (.app (.con (encoding.name s)) x) y := fun same =>
      have ⟨_, c, _⟩ := encoding.translateNF_arrow_app_con elOf f s x (LF.Term.app.inj same).1
      Empty.elim c
    exact prf_normal (hub.translateNF_normal _ normal) (notNamed .imp) (notNamed .all)
  | lam _ _ =>
    exact prf_normal (hub.translateNF_normal _ normal) (fun _ _ same => nomatch same) fun _ _ same => nomatch same
  | imp p q ihp ihq =>
    intro _ step
    rcases step.pi_inv with root | ⟨_, inner, _⟩ | ⟨_, inner, _⟩
    · exact RootStep.not_pi headed root
    · exact ihp h.1 (normal_of_congr (fun x => HOL.Term.imp x q) (fun one => .impLeft q one) normal) _ inner
    · exact normal_lift _ 0
        (ihq h.2 (normal_of_congr (fun x => HOL.Term.imp p x) (fun one => .impRight p one) normal)) _ inner
  | @all σ _ _ ih =>
    intro _ step
    rcases step.pi_inv with root | ⟨_, inner, _⟩ | ⟨_, inner, _⟩
    · exact RootStep.not_pi headed root
    · exact (el_form σ).2 _ inner
    · exact ih h (normal_of_congr HOL.Term.all (fun one => .all one) normal) _ inner
  | _ => exact h.elim

/-- `Prf φ` has a normal form, which comes from the β-normal form of `φ`. -/
theorem prf_form {φ : HOL.Formula NoConstant Γ} (h : Minimal φ) :
    ∃ n : HOL.Formula NoConstant Γ, Minimal n ∧ HOL.BetaNormalization.ReducesStar φ n ∧
      IsNormalFormOf (Dedukti.Step simpleTypes) (prf (termOf φ)) (prfNF n) := by
  obtain ⟨n, reduces, normal⟩ := exists_normalForm φ
  have minimal := h.reduces reduces
  have translated : Reduces simpleTypes (encoding.translate φ) (encoding.translate n) :=
    Encoding.translate_reduces reduces
  rw [translate_minimal h, translate_minimal minimal] at translated
  have isNormal := prfNF_normal minimal normal
  exact ⟨n, minimal, reduces,
    reduces_of_conv (.trans _ _ _ (Conv.app (.refl _) translated.conv) (conv_prfNF minimal)) isNormal, isNormal⟩

/-! ## Normal forms of different types are different -/

theorem elNF_cases : ∀ σ : HOL.Ty Unit, (∃ A B, elNF σ = .pi A B) ∨ elNF σ = prop ∨ elNF σ = el i
  | .prop => .inr (.inl rfl)
  | .base _ => .inr (.inr rfl)
  | .arr _ _ => .inl ⟨_, _, rfl⟩

theorem prfNF_cases (t : HOL.Term NoConstant Γ τ) : (∃ A B, prfNF t = .pi A B) ∨ ∃ X, prfNF t = prf X := by
  cases t with
  | imp _ _ => exact .inl ⟨_, _, rfl⟩
  | all _ => exact .inl ⟨_, _, rfl⟩
  | _ => exact .inr ⟨_, rfl⟩

theorem prfNF_ne_elNF (t : HOL.Term NoConstant Γ τ) : ∀ σ : HOL.Ty Unit, prfNF t ≠ elNF σ := by
  have other {X : LF.Term} : ∀ σ : HOL.Ty Unit, prf X ≠ elNF σ := fun σ same => by
    rcases elNF_cases σ with ⟨_, _, h⟩ | h | h <;> rw [h] at same <;> simp [prf, prop, el] at same
  induction t with
  | imp _ _ ihp _ =>
    intro σ same
    cases σ with
    | arr σ₁ _ => exact ihp σ₁ (LF.Term.pi.inj same).1
    | _ => cases same
  | all _ ih =>
    intro σ same
    cases σ with
    | arr _ σ₂ => exact ih σ₂ (LF.Term.pi.inj same).2
    | _ => cases same
  | _ => exact other

theorem prfNF_injective {s t : HOL.Term NoConstant Γ τ} (same : prfNF s = prfNF t) : s = t := by
  have other {Γ : HOL.Ctx Unit} {τ : HOL.Ty Unit} {s t : HOL.Term NoConstant Γ τ}
      (same : prf (encoding.translateNF elOf s) = prf (encoding.translateNF elOf t)) : s = t :=
    eq_of_heq (encoding.translateNF_injective elOf hub.elAt_injective hub.elAt_not_pi _ _ (LF.Term.app.inj same).2).2
  induction s with
  | imp p _ ihp ihq =>
    cases t with
    | imp _ _ =>
      have parts := LF.Term.pi.inj same
      rw [ihp parts.1, ihq (lift_injective parts.2)]
    | all _ => exact absurd (LF.Term.pi.inj same).1 (prfNF_ne_elNF p _)
    | _ => cases same
  | all _ ih =>
    cases t with
    | all _ =>
      have parts := LF.Term.pi.inj same
      obtain rfl := Encoding.elNF_injective elOf hub.elAt_injective hub.elAt_not_pi parts.1
      rw [ih parts.2]
    | imp p _ => exact absurd (LF.Term.pi.inj same).1.symm (prfNF_ne_elNF p _)
    | _ => cases same
  | _ => cases t <;> first | exact other same | cases same

/-! ## Types that are not convertible -/

section
variable {φ : HOL.Formula NoConstant Γ} {σ : HOL.Ty Unit}

theorem set_ne_el : ¬ Conv simpleTypes set (el (codeOf σ)) := fun h => by
  have same := normalForm_unique h set_form (el_form σ)
  rcases elNF_cases σ with ⟨_, _, form⟩ | form | form <;> rw [form] at same <;> simp [Calculus.set, prop, el] at same

theorem set_ne_prf (minimal : Minimal φ) : ¬ Conv simpleTypes set (prf (termOf φ)) := fun h => by
  obtain ⟨n, _, _, form⟩ := prf_form minimal
  have same := normalForm_unique h set_form form
  rcases prfNF_cases n with ⟨_, _, shape⟩ | ⟨_, shape⟩ <;> rw [shape] at same <;> cases same

theorem el_ne_prf (minimal : Minimal φ) : ¬ Conv simpleTypes (el (codeOf σ)) (prf (termOf φ)) := fun h =>
  have ⟨n, _, _, form⟩ := prf_form minimal
  prfNF_ne_elNF n σ (normalForm_unique h (el_form σ) form).symm

theorem srt_ne_set {s : LF.Srt} : ¬ Conv simpleTypes (.srt s) set := fun h =>
  nomatch normalForm_unique h (srt_form s) set_form

theorem srt_ne_el {s : LF.Srt} : ¬ Conv simpleTypes (.srt s) (el (codeOf σ)) := fun h => by
  have same := normalForm_unique h (srt_form s) (el_form σ)
  rcases elNF_cases σ with ⟨_, _, form⟩ | form | form <;> rw [form] at same <;> cases same

theorem srt_ne_prf {s : LF.Srt} (minimal : Minimal φ) : ¬ Conv simpleTypes (.srt s) (prf (termOf φ)) := fun h => by
  obtain ⟨n, _, _, form⟩ := prf_form minimal
  have same := normalForm_unique h (srt_form s) form
  rcases prfNF_cases n with ⟨_, _, shape⟩ | ⟨_, shape⟩ <;> rw [shape] at same <;> cases same

theorem set_ne_pi {A B : LF.Term} : ¬ Conv simpleTypes set (.pi A B) := fun h =>
  have ⟨_, _, same, _⟩ := (reduces_of_conv (.symm _ _ h) set_form.2).pi_inv headed
  nomatch same

theorem srt_ne_pi {s : LF.Srt} {A B : LF.Term} : ¬ Conv simpleTypes (.srt s) (.pi A B) :=
  Conv.srt_ne_pi confluent headed

/-! ## What a type determines -/

/-- `El σ` determines `σ`. -/
theorem el_injective {σ' : HOL.Ty Unit} (h : Conv simpleTypes (el (codeOf σ)) (el (codeOf σ'))) : σ = σ' :=
  Encoding.elNF_injective elOf hub.elAt_injective hub.elAt_not_pi (normalForm_unique h (el_form σ) (el_form σ'))

/-- `Prf φ` determines `φ` up to conversion, in the form in which natural deduction uses it. -/
theorem prf_injective {ψ : HOL.Formula NoConstant Γ} (left : Minimal φ) (right : Minimal ψ)
    (h : Conv simpleTypes (prf (termOf φ)) (prf (termOf ψ))) : HOL.CoreConversion [] φ ψ := by
  obtain ⟨n, _, toN, formN⟩ := prf_form left
  obtain ⟨m, _, toM, formM⟩ := prf_form right
  obtain rfl := prfNF_injective (normalForm_unique h formN formM)
  exact .of_normalForm toN toM left.core right.core

/-- **Products that are types of terms.** -/
theorem pi_el {A B : LF.Term} (h : Conv simpleTypes (.pi A B) (el (codeOf σ))) :
    ∃ σ₁ σ₂, σ = .arr σ₁ σ₂ ∧ Conv simpleTypes A (el (codeOf σ₁)) ∧ Conv simpleTypes B (el (codeOf σ₂)) := by
  obtain ⟨_, _, same, left, right⟩ :=
    (reduces_of_conv (.trans _ _ _ h (conv_elNF σ)) (el_form σ).2).pi_inv headed
  cases σ with
  | arr σ₁ σ₂ =>
    obtain ⟨rfl, rfl⟩ := LF.Term.pi.inj same
    exact ⟨σ₁, σ₂, rfl, .trans _ _ _ left.conv (.symm _ _ (conv_elNF σ₁)),
      .trans _ _ _ right.conv (.symm _ _ (conv_elNF σ₂))⟩
  | _ => cases same

/-- **Products that are types of proofs.** -/
theorem pi_prf {A B : LF.Term} (minimal : Minimal φ) (h : Conv simpleTypes (.pi A B) (prf (termOf φ))) :
    (∃ p q : HOL.Formula NoConstant Γ, Minimal p ∧ Minimal q ∧ HOL.CoreConversion [] φ (.imp p q) ∧
      Conv simpleTypes A (prf (termOf p)) ∧ Conv simpleTypes B (lift 1 0 (prf (termOf q)))) ∨
    ∃ (σ : HOL.Ty Unit) (p : HOL.Formula NoConstant (σ :: Γ)), Minimal p ∧ HOL.CoreConversion [] φ (.all p) ∧
      Conv simpleTypes A (el (codeOf σ)) ∧ Conv simpleTypes B (prf (termOf p)) := by
  obtain ⟨n, minimalN, toN, form⟩ := prf_form minimal
  have converted := HOL.CoreConversion.of_reducesStar toN minimal.core
  obtain ⟨_, _, same, left, right⟩ :=
    (reduces_of_conv (.trans _ _ _ h (Reduces.conv form.1)) form.2).pi_inv headed
  cases n with
  | imp p q =>
    obtain ⟨rfl, rfl⟩ := LF.Term.pi.inj same
    exact .inl ⟨p, q, minimalN.1, minimalN.2, converted, .trans _ _ _ left.conv (.symm _ _ (conv_prfNF minimalN.1)),
      .trans _ _ _ right.conv (.symm _ _ ((conv_prfNF minimalN.2).lift closedBodies 1 0))⟩
  | all p =>
    obtain ⟨rfl, rfl⟩ := LF.Term.pi.inj same
    exact .inr ⟨_, p, minimalN, converted, .trans _ _ _ left.conv (.symm _ _ (conv_elNF _)),
      .trans _ _ _ right.conv (.symm _ _ (conv_prfNF minimalN))⟩
  | _ => cases same

end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
