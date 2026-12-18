module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionDevelopmentComplete
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.OpaqueRelatorExtension

/-!
# The constant-free lambda fragment inside native identity and relator conversion

A conversion path between pure terms need not itself be pure.
Join its endpoints by parallel reduction, project the forward paths,
and only then forget the extra root computations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeLambdaConservativity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open NativeIndexedFamilies NativeRelatorConversionCompletion NativeRelatorConversionParallel

inductive Lambda : {n : ℕ} → Tower.Tm n → Prop where
  | var {n : ℕ} (i : Fin n) : Lambda (.var i)
  | lam {n : ℕ} {b : Tower.Tm (n+1)} : Lambda b → Lambda (.lam b)
  | app {n : ℕ} {f x : Tower.Tm n} : Lambda f → Lambda x → Lambda (.app f x)

variable {n m : ℕ}

theorem Lambda.rename {t : Tower.Tm n} (h : Lambda t) (ρ : Ren n m) :
    Lambda (Presentation.rename ρ t) := by
  induction h generalizing m with
  | var i => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ik => exact .app (ih _) (ik _)

theorem Lambda.substitute {t : Tower.Tm n} (h : Lambda t) {σ : Sub Tower.Head n m}
    (values : ∀ i, Lambda (σ i)) : Lambda (subst σ t) := by
  induction h generalizing m with
  | var i => exact values i
  | lam _ ih =>
    refine .lam (ih ?_)
    intro i
    refine Fin.cases (.var 0) (fun j => ?_) i
    exact (values j).rename wk
  | app _ _ ih ik => exact .app (ih values) (ik values)

theorem Lambda.instantiate {x : Tower.Tm n} {t : Tower.Tm (n+1)}
    (body : Lambda t) (arg : Lambda x) : Lambda (inst0 x t) := by
  apply body.substitute
  intro i
  refine Fin.cases arg (fun j => ?_) i
  exact .var j

/-- Only the head of the application spine is needed to exclude
the eliminator rules from a forward reduction. -/
def boundHead : Tower.Tm n → Bool
  | .app f _ => boundHead f
  | .var _ | .lam _ => true
  | _ => false

theorem Lambda.bound {t : Tower.Tm n} (h : Lambda t) : boundHead t = true := by
  induction h with
  | app _ _ left _ => exact left
  | _ => rfl

theorem project {x y : Tower.Tm n} (step : Par x y) :
    Lambda x → Lambda y ∧ Conv Tower.HeadEq x y := by
  induction step with
  | var i => exact fun _ => ⟨.var i,.refl _⟩
  | lam _ inner =>
    intro h
    cases h with | lam b =>
      obtain ⟨target,same⟩ := inner b
      exact ⟨.lam target, Conv.congLam same⟩
  | app _ _ left right =>
    intro h
    cases h with | app f a =>
      obtain ⟨f',ef⟩ := left f
      obtain ⟨a',ea⟩ := right a
      exact ⟨.app f' a',Conv.congApp ef ea⟩
  | betaPi _ _ body arg =>
    intro h
    cases h with | app funH a =>
      cases funH with | lam b =>
        obtain ⟨b',eb⟩ := body b
        obtain ⟨a',ea⟩ := arg a
        exact ⟨b'.instantiate a',.trans _ _ _ (Conv.congApp (Conv.congLam eb) ea)
          (.rel _ _ (.betaPi _ _))⟩
  | _ =>
    intro h
    exact Bool.false_ne_true h.bound |>.elim

theorem project_path {x y : Tower.Tm n} (steps : ParStar x y) (start : Lambda x) :
    Lambda y ∧ Conv Tower.HeadEq x y := by
  induction steps with
  | refl => exact ⟨start,.refl _⟩
  | tail _ step ih =>
    obtain ⟨live,ok⟩ := project step ih.1
    exact ⟨live,.trans _ _ _ ih.2 ok⟩

theorem native_iff {x y : Tower.Tm n} (hx : Lambda x) (hy : Lambda y) :
    AuthoredConv x y ↔ Conv Tower.HeadEq x y := by
  constructor
  · intro native
    obtain ⟨_,l,r⟩ := conversion_join native
    exact .trans _ _ _ (project_path l hx).2 (.symm _ _ (project_path r hy).2)
  · exact Declaration.Conv.includeSignature Tower.rules IntrinsicRelator.rawSignature

theorem extension_iff {sig : Declaration.Signature Tower.Head}
    (opaqueDecls : OpaqueRelatorExtension.Opacity sig) {x y : Tower.Tm n}
    (hx : Lambda x) (hy : Lambda y) :
    Conv (OpaqueRelatorExtension.rules sig).headEq x y
        (OpaqueRelatorExtension.rules sig).computation ↔
      Conv Tower.HeadEq x y :=
  (OpaqueRelatorExtension.conversion_iff opaqueDecls).trans (native_iff hx hy)

theorem sealed_step {x y : Tower.Tm n}
    (move : Step NativeRelatorConversionCompletion.rules.headEq x y
      NativeRelatorConversionCompletion.rules.computation) :
    Lambda x → Step Tower.HeadEq x y := by
  induction move with
  | betaPi => exact fun _ => .betaPi _ _
  | root red =>
    intro h
    change Root _ _ at red
    cases red <;> exact (Bool.false_ne_true h.bound).elim
  | congLam _ ih =>
    intro h
    cases h with | lam b => exact .congLam (ih b)
  | congAppFun _ ih =>
    intro h
    cases h with | app f _ => exact .congAppFun (ih f)
  | congAppArg _ ih =>
    intro h
    cases h with | app _ a => exact .congAppArg (ih a)
  | _ => intro h; exact (Bool.false_ne_true h.bound).elim

theorem step_iff {sig : Declaration.Signature Tower.Head}
    (opac : OpaqueRelatorExtension.Opacity sig) {x y : Tower.Tm n} (hx : Lambda x) :
    Step (OpaqueRelatorExtension.rules sig).headEq x y
        (OpaqueRelatorExtension.rules sig).computation ↔ Step Tower.HeadEq x y := by
  rw [OpaqueRelatorExtension.step_iff opac]
  exact ⟨fun h => sealed_step (conservative.step_inclusion h) hx,
    Declaration.StepCore.includeSignature Tower.rules IntrinsicRelator.rawSignature⟩

theorem step_closed {sig : Declaration.Signature Tower.Head}
    (opac : OpaqueRelatorExtension.Opacity sig) {x y : Tower.Tm n} (hx : Lambda x)
    (h : Step (OpaqueRelatorExtension.rules sig).headEq x y
      (OpaqueRelatorExtension.rules sig).computation) : Lambda y :=
  (project (authored_step_to_par ((OpaqueRelatorExtension.step_iff opac).mp h)) hx).1

section Controls

def identityCall : Tower.Tm 1 := .app (.lam (.var 0)) (.var 0)

def detour : Tower.Tm 1 := .app (.lam (.var 1)) (.const Intrinsic.eliminateName)

theorem beta_kept :
    Lambda identityCall ∧ AuthoredConv identityCall (.var 0) :=
  ⟨.app (.lam (.var 0)) (.var 0),.rel _ _ (.betaPi _ _)⟩

theorem path_can_leave : AuthoredConv (.var 0) detour ∧ ¬ Lambda detour := by
  refine ⟨.symm _ _ (.rel _ _ (.betaPi _ _)),?_⟩
  intro lang
  cases lang with | app _ a => cases a

theorem variable_fixed (i : Fin n) {t : Tower.Tm n} (steps : ParStar (.var i) t) :
    t = .var i := by
  induction steps with
  | refl => rfl
  | tail _ step ih => subst ih; cases step; rfl

theorem separate_names : ¬ AuthoredConv (.var (0 : Fin 2)) (.var 1) := by
  intro eq
  obtain ⟨_,l,r⟩ := conversion_join eq
  exact (by decide : (0 : Fin 2) ≠ 1)
    (Tm.var.inj ((variable_fixed _ l).symm.trans (variable_fixed _ r)))

end Controls

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeLambdaConservativity
