import Mettapedia.OSLF.Syntax.RestrictionExchangeControls
import Mettapedia.OSLF.MeTTaIL.ReferenceStepExecution
import Mettapedia.OSLF.MeTTaIL.EngineCoded.DeclaredInstantiation
import Mettapedia.GSLT.Compilation.Uniform.EquationRules

/-!
# Controls: the reference step reads binding declarations

π's restriction exchange `(νx)(νy) P = (νy)(νx) P`, oriented as a rewrite, is one pattern on both sides once its
binder names are erased; its binding declaration gives `P` the arguments `#0, #1` on the left and `#1, #0` on the
right.

- **Positive.** The reference step of the declared rule is the exchange: from `PiNu (λ. PiNu (λ. PiOut (#0, #1)))` it
  steps to `PiNu (λ. PiNu (λ. PiOut (#1, #0)))`, and to nothing else.
- **Negative.** The same rule without its declaration is read by the capture convention: its step is the identity.
- **Agreement.** Declaring the capture convention (`CaptureBindingSpec.captureBindingSpec`) keeps the meaning of the
  undeclared rule (`ReferenceStep.ruleReduct?_captureBindingSpec`); a declaration that reads as capture is decided
  (`ReferenceStep.readsByCapture`), and its reduct is the scope-correct applier's
  (`ReferenceStep.ruleReduct?_of_readsByCapture`).
- **Compiler.** The uniform compiler reads metavariables by the capture convention, so it refuses the declared
  exchange by name (`declaredBinding`) and compiles a rule whose declaration reads as capture.
-/

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.DeclaredReductControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding.RestrictionExchangeControls (forward exchangeSource exchangedSource)

/-- The captured value of `P`: `PiOut (#0, #1)` under its two binders. -/
def outValue : Pattern := .apply "PiOut" [.bvar 0, .bvar 1]

/-- The exchange, oriented as a rewrite with its binding declaration. -/
def exchangeLanguage : LanguageDef := { LanguageDef.empty "restriction-exchange" with rewrites := [forward] }

/-- The same rewrite without a declaration. -/
def captureRule : RewriteRule := { forward with bindings := none }

def captureLanguage : LanguageDef := { LanguageDef.empty "restriction-capture" with rewrites := [captureRule] }

/-! ## The declared exchange -/

/-- **The declared reduct is the exchange.** -/
theorem declared_reduct_exchanges :
    ReferenceStep.ruleReduct? forward [("P", outValue)] = some exchangedSource := by
  decide +kernel

/-- **Positive control: the reference step exchanges the binders**, and has no other result. -/
theorem reference_step_exchanges (target : Pattern) :
    ReferenceStep.Step Engine.RelationEnv.empty exchangeLanguage exchangeSource target ↔
      target = exchangedSource := by
  rw [ReferenceStep.step_iff_mem_of_enough (fuel := 1) (by decide +kernel)]
  have listed : (ReferenceStep.stepsAt Engine.RelationEnv.empty exchangeLanguage 1 exchangeSource).map (·.2) =
      [exchangedSource] := by
    decide +kernel
  rw [listed, List.mem_singleton]

/-! ## Under the capture convention -/

/-- **Negative control: without its declaration the rewrite is the identity**, its step returning the matched term. -/
theorem capture_step_identity (target : Pattern) :
    ReferenceStep.Step Engine.RelationEnv.empty captureLanguage exchangeSource target ↔ target = exchangeSource := by
  rw [ReferenceStep.step_iff_mem_of_enough (fuel := 1) (by decide +kernel)]
  have listed : (ReferenceStep.stepsAt Engine.RelationEnv.empty captureLanguage 1 exchangeSource).map (·.2) =
      [exchangeSource] := by
    decide +kernel
  rw [listed, List.mem_singleton]

theorem exchanged_ne_source : exchangedSource ≠ exchangeSource := by decide

/-- The undeclared rule reads by the capture convention; the exchange declaration does not. -/
theorem capture_reads_by_capture : ReferenceStep.readsByCapture captureRule = true := rfl

theorem exchange_not_by_capture : ReferenceStep.readsByCapture forward = false := by decide +kernel

/-! ## The capture convention as a declaration -/

/-- The sorts of the binders `P` depends on. -/
def bodySorts : String → List TypeExpr := fun _ => [.base "Name", .base "Name"]

/-- The rule with the capture convention declared. -/
def captureDeclared : RewriteRule :=
  { captureRule with bindings := some (CaptureBindingSpec.captureBindingSpec captureRule bodySorts) }

/-- Every occurrence of the right side is at its metavariable's capture, as the agreement requires. -/
theorem capture_occurrences_read :
    ∀ entry ∈
        CaptureBindingSpec.spineOccurrences (fun name => (bodySorts name).length) .right [] 0 captureRule.right,
      entry.occurrence.name ∈ captureRule.typeContext.map Prod.fst ∧
        Match.captureDepth entry.occurrence.name 0 (ReferenceStep.captureSites captureRule) =
          some (bodySorts entry.occurrence.name).length ∧
        (bodySorts entry.occurrence.name).length ≤ entry.depth := by
  decide +kernel

/-- **Agreement instance**: declaring the capture convention keeps the undeclared rule's reduct at every binding. -/
theorem capture_declaration_agrees (bindings : Match.Bindings) :
    ReferenceStep.ruleReduct? captureDeclared bindings = ReferenceStep.ruleReduct? captureRule bindings :=
  ReferenceStep.ruleReduct?_captureBindingSpec rfl (by decide +kernel)
    fun entry member _ => capture_occurrences_read entry member

/-- The capture declaration is not the exchange declaration. -/
theorem capture_declaration_ne_exchange : captureDeclared.bindings ≠ forward.bindings := by decide +kernel

/-- The capture declaration reads as capture, so its reduct is the scope-correct applier's. -/
theorem capture_declared_reads_by_capture : ReferenceStep.readsByCapture captureDeclared = true := by
  decide +kernel

theorem capture_declared_reduct :
    ReferenceStep.ruleReduct? captureDeclared [("P", outValue)] = some exchangeSource := by
  rw [ReferenceStep.ruleReduct?_of_readsByCapture capture_declared_reads_by_capture]
  decide +kernel

/-! ## The compiler -/

open Mettapedia.GSLT.Compilation.Uniform.DemandRules in
/-- **The compiler refuses the declared exchange by name**: its clauses read metavariables by the capture
convention. -/
theorem compiler_refuses_exchange : ruleClause forward = .error (.declaredBinding "RestrictionExchange") :=
  Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.eq_error_of_refusalOf (by decide +kernel)

open Mettapedia.GSLT.Compilation.Uniform.DemandRules in
/-- The rule with the capture convention declared is compiled. -/
theorem compiler_reads_capture_declaration : (ruleClause captureDeclared).isOk = true := by
  decide +kernel

/-! ## Coded computability -/

/-- The declared reduct is computable on codes, as a function of the bindings. -/
theorem exchange_reduct_computable : Mettapedia.Computability.CodeComputable (ReferenceStep.ruleReduct? forward) :=
  EngineCoded.ruleReduct?_computable forward

#print axioms declared_reduct_exchanges
#print axioms reference_step_exchanges
#print axioms capture_step_identity
#print axioms exchanged_ne_source
#print axioms capture_reads_by_capture
#print axioms exchange_not_by_capture
#print axioms capture_occurrences_read
#print axioms capture_declaration_agrees
#print axioms capture_declaration_ne_exchange
#print axioms capture_declared_reads_by_capture
#print axioms capture_declared_reduct
#print axioms compiler_refuses_exchange
#print axioms compiler_reads_capture_declaration
#print axioms exchange_reduct_computable

end Mettapedia.OSLF.MeTTaIL.DeclaredReductControls
