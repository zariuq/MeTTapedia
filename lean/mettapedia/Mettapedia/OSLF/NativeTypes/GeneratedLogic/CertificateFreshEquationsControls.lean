module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CertificateFreshEquations

/-!
# Controls: a certificate for the η-law

A language of abstractions and applications with the η-law `Lam (λx. App F x) = F` (`etaCalc`). The value of `F` on the
left side could use `x`, which the right side does not bind, so the law is read from right to left (`eta_read`): every
term is its expansion, and an abstraction is contracted when it is the expansion of a term, so when `x` is not free in
`F`.

- **The certificate passes the check** (`eta_checked`). Its model reads an abstraction as whether it is constant, `Lam`
  as negation, and `App f a` as `a` when `f` holds and as true otherwise. So it respects every reading of the law
  (`eta_respected`).
- **The law relates what it should**: every function is its expansion (`eta_expands`), so `Lam (λx. App K x)` is `K`
  (`eta_closed`), and below a binder `y`, `Lam (λx. App y x)` is `y` (`eta_open`).
- **It does not relate what it should not**: `Lam (λx. App x x)` is not a variable. Below a binder the certificate tells
  `Lam (λy. Lam (λx. App x x))` from `Lam (λy. y)` (`apart`), so they are not equivalent in any reading
  (`self_application_apart`), the syntax theory included.
- **A model that breaks η is refused** (`identity_refused`): with `Lam` read as the identity, the check fails.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.FreshEquationControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.Framework.FiniteModels (FiniteModel value)
open Mettapedia.OSLF.MeTTaIL.Match (applyBindingsScoped)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.GSLT.LanguageDef.WellSorted (isObjectPattern)

/-- `Lam (λ. body)`. -/
def lam (body : Pattern) : Pattern := .apply "Lam" [.lambda none body]

/-- `App function argument`. -/
def app (function argument : Pattern) : Pattern := .apply "App" [function, argument]

/-- The constant `K`. -/
def konst : Pattern := .apply "K" []

/-- **The η-law** `Lam (λx. App F x) = F`. -/
def eta : Equation :=
  { name := "Eta", typeContext := [("F", .base "Term")], premises := [], left := lam (app (.fvar "F") (.bvar 0)),
    right := .fvar "F" }

/-- Abstractions, applications, a constant, and η. -/
def etaCalc : LanguageDef :=
  { name := "Eta", types := ["Term"],
    terms := [
      { label := "Lam", category := "Term", params := [.abstraction "body" (.arrow (.base "Term") (.base "Term"))],
        syntaxPattern := [] },
      { label := "App", category := "Term", params := [.simple "f" (.base "Term"), .simple "a" (.base "Term")],
        syntaxPattern := [] },
      { label := "K", category := "Term", params := [], syntaxPattern := [] }],
    equations := [eta], rewrites := [] }

/-- **The law is read from right to left only**: from left to right it would take the value of `F` out from under `x`. -/
theorem eta_read : readsOriented eta .reverse = true ∧ readsOriented eta .forward = false := by decide +kernel

/-! ## The certificate -/

/-- An abstraction is whether it is constant; `Lam` negates; `App f a` is `a` when `f` holds, and true otherwise. -/
def etaModel : FiniteModel Bool where
  junk := false
  lam function := function false == function true
  operation
    | "Lam", [body] => !body
    | "App", [function, argument] => if function then argument else true
    | _, _ => false

def etaCertificate : Mettapedia.OSLF.Framework.FiniteModels.Certificate Bool where
  elements := [false, true]
  complete := by decide
  model := etaModel
  below first second := first == second

theorem eta_contextual : etaCertificate.contextualValid etaCalc = true := by
  decide +kernel

/-- **The certificate passes the check for η.** -/
theorem eta_checked : Certificate.binderEquationsValid etaCertificate etaCalc = true := by
  decide +kernel

/-- **It respects η**, in every reading. -/
theorem eta_respected (reading : LanguageReading) :
    RespectsEquations etaCertificate RelationEnv.empty etaCalc reading :=
  respectsEquations_of_binderEquationsValid eta_contextual eta_checked reading

/-! ## What the law relates -/

/-- **Every term is its expansion**, anywhere in a term. -/
theorem eta_expands (context : OneHoleContext) (function : Pattern) :
    EquationStep RelationEnv.empty etaCalc (context.fill function)
      (context.fill (lam (app (liftBVars 0 1 function) (.bvar 0)))) := by
  have expanded := AuthoredEquation.reverse (relEnv := RelationEnv.empty) (language := etaCalc) (equation := eta)
    (source := function) (initial := [("F", function)]) (List.mem_singleton_self _) eta_read.1
    (by simp [eta, Mettapedia.OSLF.MeTTaIL.Match.matchPattern]) (PremisesValid.nil _)
  have target : applyBindingsScoped (captureSitesOf eta.right eta.premises) [("F", function)] 0 eta.left =
      lam (app (liftBVars 0 1 function) (.bvar 0)) := by
    simp [eta, lam, app, applyBindingsScoped, captureSitesOf, Mettapedia.OSLF.MeTTaIL.Match.captureDepth,
      Mettapedia.OSLF.MeTTaIL.Match.captureDepthList, List.find?]
  rw [target] at expanded
  exact .inContext context (.inl expanded)

/-- **`Lam (λx. App K x)` is `K`.** -/
theorem eta_closed : ObjectEquivalent RelationEnv.empty etaCalc .syntax (lam (app konst (.bvar 0))) konst :=
  .symm _ _ (.rel _ _ ⟨rfl, rfl, eta_expands .hole konst⟩)

/-- **Below a binder `y`, `Lam (λx. App y x)` is `y`**: the value may use the variables of the context. -/
theorem eta_open : ObjectEquivalent RelationEnv.empty etaCalc .syntax (lam (lam (app (.bvar 1) (.bvar 0))))
    (lam (.bvar 0)) :=
  .symm _ _ (.rel _ _ ⟨rfl, rfl, eta_expands (.apply "Lam" [] (.lambda none .hole) []) (.bvar 0)⟩)

/-! ## What the law must not relate -/

/-- `Lam (λy. Lam (λx. App x x))`. -/
def selfApplier : Pattern := lam (lam (app (.bvar 0) (.bvar 0)))

/-- `Lam (λy. y)`. -/
def identityLam : Pattern := lam (.bvar 0)

/-- **The certificate tells them apart.** -/
theorem apart : value etaModel selfApplier ≠ value etaModel identityLam := by
  decide +kernel

/-- **`Lam (λx. App x x)` is not the variable `y`**, in any reading of the law. -/
theorem self_application_apart (reading : LanguageReading) :
    ¬ ObjectEquivalent RelationEnv.empty etaCalc reading selfApplier identityLam :=
  not_objectEquivalent_of_value (eta_respected reading) apart

/-! ## A model that breaks η -/

/-- `Lam` read as the identity. -/
def identityModel : FiniteModel Bool := { etaModel with
  operation := fun
    | "Lam", [body] => body
    | "App", [function, argument] => if function then argument else true
    | _, _ => false }

def identityCertificate : Mettapedia.OSLF.Framework.FiniteModels.Certificate Bool :=
  { etaCertificate with model := identityModel }

/-- **The check refuses it.** -/
theorem identity_refused : Certificate.binderEquationsValid identityCertificate etaCalc = false := by
  decide +kernel

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.FreshEquationControls
