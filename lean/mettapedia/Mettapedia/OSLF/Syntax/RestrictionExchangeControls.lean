module

public import Mettapedia.OSLF.Syntax.BinderExchange
public import Mettapedia.OSLF.Syntax.PatternAsBindingSignature
public import Mettapedia.GSLT.LanguageDef.MetaDependencyBoundary
public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec
public import Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance

/-!
# Controls: π's restriction exchange needs its binding declaration

`(νx)(νy) P = (νy)(νx) P`. With its binders' names erased, both sides are the same pattern
`PiNu (λ. PiNu (λ. P))`. Which of the two binders each argument of `P` is, is what the binding declaration
states: on the left `P` receives `#0, #1` and on the right `#1, #0`.

- **Positive.** As a second-order equation, the right side's occurrence of `P` is the left side's renamed by the
  exchange of its two binders (`exchangeRen`), so every instance relates `PiNu (λ. PiNu (λ. b))` to
  `PiNu (λ. PiNu (λ. b'))` with `b'` the exchange of `b`, and at `b = PiOut (#0, #1)` the two sides differ. The core
  reading of the authored rule under its declaration computes the same exchange.
- **Negative.** Under the capture convention, every occurrence receives its capture binders in order, so both
  sides denote one schema: the equation is the identity. The scope-correct applier and the core reading under the
  capture declaration (`captureBindingSpec`) both return the matched term.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RestrictionExchangeControls

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RuleBinding (ContextualValue)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.Binding.PatternPresentation
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance (restrictionExchange)

/-! ## The second-order equation -/

/-- `P`, depending on two binders. -/
abbrev twoBinders : List (MetaArity patSig) := [([PatSrt.pat, PatSrt.pat], PatSrt.pat)]

def bodyMeta : Fin twoBinders.length := ⟨0, by decide⟩

/-- A restriction over a schema. -/
def nuSchema {Γ : Ctx patSig} (body : Term (withMetas patSig twoBinders) (PatSrt.pat :: Γ) PatSrt.pat) :
    Term (withMetas patSig twoBinders) Γ PatSrt.pat :=
  Term.op (S := withMetas patSig twoBinders) (Sum.inl (PatOp.applyOp "PiNu" 1))
    (.cons (Term.op (S := withMetas patSig twoBinders) (Sum.inl (PatOp.lamOp none)) (.cons body .nil)) .nil)

/-- A restriction over a term. -/
def nuTerm {Γ : Ctx patSig} (body : Term patSig (PatSrt.pat :: Γ) PatSrt.pat) : Term patSig Γ PatSrt.pat :=
  Term.op (S := patSig) (PatOp.applyOp "PiNu" 1)
    (.cons (Term.op (S := patSig) (PatOp.lamOp none) (.cons body .nil)) .nil)

/-- The occurrence of `P` receiving its two binders in order. -/
def bodyOccurrence : Term (withMetas patSig twoBinders) [PatSrt.pat, PatSrt.pat] PatSrt.pat := metaVar bodyMeta

/-- `(νx)(νy) P(x, y)`: the left side, `P` receiving its two binders in order. -/
def exchangeLeft : Term (withMetas patSig twoBinders) [] PatSrt.pat :=
  nuSchema (nuSchema bodyOccurrence)

/-- `(νy)(νx) P(x, y)`: the right side, `P` receiving its two binders exchanged. -/
def exchangeRight : Term (withMetas patSig twoBinders) [] PatSrt.pat :=
  nuSchema (nuSchema (rename (exchangeRen (S := withMetas patSig twoBinders) (Γ := []) PatSrt.pat PatSrt.pat)
    bodyOccurrence))

/-- A value of `P`, under its two binders. -/
abbrev Value := (i : Fin twoBinders.length) → Term patSig (twoBinders.get i).1 (twoBinders.get i).2

/-- The value of `P`, read under its two binders. -/
def valueOf (body : Value) : Term patSig [PatSrt.pat, PatSrt.pat] PatSrt.pat := body bodyMeta

theorem instantiate_nuSchema {Γ : Ctx patSig} (body : Value)
    (inner : Term (withMetas patSig twoBinders) (PatSrt.pat :: Γ) PatSrt.pat) :
    instantiate body (nuSchema inner) = nuTerm (instantiate body inner) := rfl

theorem instantiate_bodyOccurrence (body : Value) : instantiate body bodyOccurrence = valueOf body :=
  instantiate_metaVar body bodyMeta

/-- **An instance of the left side** is the value under its two restrictions. -/
theorem instantiate_exchangeLeft (body : Value) :
    instantiate body exchangeLeft = nuTerm (nuTerm (valueOf body)) := by
  rw [exchangeLeft, instantiate_nuSchema, instantiate_nuSchema, instantiate_bodyOccurrence]

/-- **An instance of the right side** is the value with its two binders exchanged, under the restrictions. -/
theorem instantiate_exchangeRight (body : Value) :
    instantiate body exchangeRight =
      nuTerm (nuTerm (rename (exchangeRen (S := patSig) (Γ := []) PatSrt.pat PatSrt.pat) (valueOf body))) := by
  rw [exchangeRight, instantiate_nuSchema, instantiate_nuSchema]
  exact congrArg (fun t => nuTerm (nuTerm t))
    (instantiate_metaVar_arguments body bodyMeta (exchangeRen (S := patSig) (Γ := []) PatSrt.pat PatSrt.pat))

/-- `P = PiOut (#0, #1)`. -/
def outBody : Value := fun i =>
  match i with
  | ⟨0, _⟩ => Term.op (S := patSig) (PatOp.applyOp "PiOut" 2) (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))

/-- **Positive control: the explicit declaration denotes the exchange.** At `P = PiOut (#0, #1)` the right
instance is `PiNu (λ. PiNu (λ. PiOut (#1, #0)))`, not the left instance. -/
theorem exchange_denoted :
    erase (instantiate outBody exchangeLeft) =
        .apply "PiNu" [.lambda none (.apply "PiNu" [.lambda none (.apply "PiOut" [.bvar 0, .bvar 1])])] ∧
      erase (instantiate outBody exchangeRight) =
        .apply "PiNu" [.lambda none (.apply "PiNu" [.lambda none (.apply "PiOut" [.bvar 1, .bvar 0])])] ∧
      instantiate outBody exchangeRight ≠ instantiate outBody exchangeLeft := by
  refine ⟨by rw [instantiate_exchangeLeft]; rfl, by rw [instantiate_exchangeRight]; rfl, fun same => ?_⟩
  have erased := congrArg erase same
  rw [instantiate_exchangeLeft, instantiate_exchangeRight] at erased
  exact absurd erased (by decide)

/-- Exchanging twice is the identity, so the explicit declaration relates each instance of the right side back
to the left side's. -/
theorem exchange_involutive (body : Value) :
    rename (exchangeRen (S := patSig) (Γ := []) PatSrt.pat PatSrt.pat)
        (rename (exchangeRen (S := patSig) (Γ := []) PatSrt.pat PatSrt.pat) (valueOf body)) = valueOf body :=
  rename_exchange_involutive (S := patSig) (Γ := []) PatSrt.pat PatSrt.pat (valueOf body)

/-! ## Under the capture convention -/

/-- **Negative control: under the capture convention the equation is the identity.** With binder names erased the
two sides are one pattern, and every occurrence receives its capture binders in order, so both sides denote the
schema `exchangeLeft`. -/
theorem erased_sides_equal : restrictionExchange.left = restrictionExchange.right := rfl

/-- The source `PiNu (λ. PiNu (λ. PiOut (#0, #1)))`. -/
def exchangeSource : Pattern :=
  .apply "PiNu" [.lambda none (.apply "PiNu" [.lambda none (.apply "PiOut" [.bvar 0, .bvar 1])])]

/-- The source with its two binders exchanged. -/
def exchangedSource : Pattern :=
  .apply "PiNu" [.lambda none (.apply "PiNu" [.lambda none (.apply "PiOut" [.bvar 1, .bvar 0])])]

/-- **The scope-correct applier reads the erased equation as the identity**: it returns the matched term. -/
theorem applier_identity :
    (matchPattern restrictionExchange.left exchangeSource).map
        (fun bindings => applyBindingsScoped restrictionExchange.left bindings 0 restrictionExchange.right) =
      [exchangeSource] := by
  decide +kernel

/-- The forward orientation of the authored equation, with its declaration. -/
def forward : RewriteRule := orientedRule restrictionExchange .forward

/-- The matched assignment: `P` depends on two names, in an empty ambient context. -/
def matchedAssignment : ScopedRuleMatching.Assignment :=
  [("P", ⟨[.base "Name", .base "Name"], 0, .apply "PiOut" [.bvar 0, .bvar 1]⟩)]

/-- **The core reading under the authored declaration computes the exchange.** -/
theorem declared_reading_exchanges :
    ∃ spec, forward.bindings = some spec ∧
      ScopedRuleMatching.matchRuleAt forward spec 0 exchangeSource = [matchedAssignment] ∧
      ScopedRuleMatching.reduct? forward spec 0 matchedAssignment = some exchangedSource :=
  ⟨_, rfl, by decide +kernel, by decide +kernel⟩

/-- **The core reading under the capture declaration is the identity**, as the applier is. -/
theorem capture_reading_identity :
    ScopedRuleMatching.reduct? forward
        (CaptureBindingSpec.captureBindingSpec forward fun _ => [.base "Name", .base "Name"]) 0 matchedAssignment =
      some exchangeSource := by
  decide +kernel

#print axioms exchange_denoted
#print axioms exchange_involutive
#print axioms erased_sides_equal
#print axioms applier_identity
#print axioms declared_reading_exchanges
#print axioms capture_reading_identity

end Mettapedia.OSLF.Binding.RestrictionExchangeControls
