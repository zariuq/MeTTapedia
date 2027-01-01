module

public import Mettapedia.OSLF.Syntax.RestrictionExchangeControls
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepExecution
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.DeclaredInstantiation
public import Mettapedia.GSLT.Compilation.Uniform.EquationRules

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
- **The ambient context.** A value of `P` may use a variable of the context around the redex: `PiOut (#0, #2)` under
  its two capture binders reaches one ambient binder, its support (`DeclaredInstantiation.support`). The reduct
  exchanges the two local binders and keeps the ambient variable; every ambient context that contains the support gives
  that reduct, and a smaller one gives none.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.DeclaredReductControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding.RestrictionExchangeControls (forward exchangeSource exchangedSource)

/-- The captured value of `P`: `PiOut (#0, #1)` under its two binders. -/
def outValue : Pattern := .apply "PiOut" [.bvar 0, .bvar 1]

/-- The exchange, oriented as a rewrite with its binding declaration. -/
def exchangeLanguage : LanguageDef.Source := { LanguageDef.Source.empty "restriction-exchange" with rewrites := [forward] }

/-- The same rewrite without a declaration. -/
def captureRule : RewriteRule := { forward with bindings := none }

def captureLanguage : LanguageDef.Source := { LanguageDef.Source.empty "restriction-capture" with rewrites := [captureRule] }

/-! ## The declared exchange -/

/-- **The declared reduct is the exchange.** -/
theorem declared_reduct_exchanges :
    ReferenceStep.ruleReduct? forward [("P", outValue)] = some exchangedSource := by
  decide +kernel

/-- A premise-free singleton presentation with a unique schematic
match computes exactly the reduct of that match. -/
theorem unique_step {l : LanguageDef.Source} {r : RewriteRule} {s t : Pattern}
    {bs : Match.Bindings} (only : l.rewrites = [r]) (empty : r.premises = [])
    (one : ReferenceStep.Inputs.schematic.matchLeft r s = [bs])
    (result : ReferenceStep.ruleReduct? r bs .schematic = some t) (u : Pattern) :
    ReferenceStep.Step Engine.RelationEnv.empty l s u ↔ u = t := by
  constructor
  · rintro ⟨w,ok⟩
    cases ok with
    | @rule _ _ i applied initial final witnesses found matched ps out =>
      have mem : applied ∈ l.rewrites := List.mem_of_getElem? found
      rw [only,List.mem_singleton] at mem
      subst applied
      rw [one,List.mem_singleton] at matched
      subst initial
      rw [empty] at ps
      cases ps
      exact Option.some.inj (out.symm.trans result)
  · rintro rfl
    refine ⟨.rule 0 bs [], .rule (rule := r) ?_ ?_ ?_ result⟩
    · rw [only]; rfl
    · rw [one]; exact List.mem_singleton_self _
    · rw [empty]; exact .nil bs

/-- **Positive control: the reference step exchanges the binders**, and has no other result. -/
theorem reference_step_exchanges (target : Pattern) :
    ReferenceStep.Step Engine.RelationEnv.empty exchangeLanguage exchangeSource target ↔
      target = exchangedSource := by
  apply unique_step (r := forward) (bs := [("P",outValue)]) rfl rfl _ _ target <;> decide +kernel

/-! ## Under the capture convention -/

/-- **Negative control: without its declaration the rewrite is the identity**, its step returning the matched term. -/
theorem capture_step_identity (target : Pattern) :
    ReferenceStep.Step Engine.RelationEnv.empty captureLanguage exchangeSource target ↔ target = exchangeSource := by
  apply unique_step (r := captureRule) (bs := [("P",outValue)]) rfl rfl _ _ target <;> decide +kernel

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
  ReferenceStep.ruleReduct?_captureBindingSpec rfl (by decide +kernel) capture_occurrences_read

/-- The capture declaration is not the exchange declaration. -/
theorem capture_declaration_ne_exchange : captureDeclared.bindings ≠ forward.bindings := by decide +kernel

/-- The capture declaration reads as capture, so its reduct is the scope-correct applier's. -/
theorem capture_declared_reads_by_capture : ReferenceStep.readsByCapture captureDeclared = true := by
  decide +kernel

/-- The matching occurrence of P exchanges its two binders. This direction
then discards P, so constructing its constant result consults no binding.
The declaration still matters when judging the whole rule at both sides. -/
theorem directional_capture_test :
    let backwards := ScopedEquationExecution.orientedRule
      Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance.restrictionExchange .reverse
    let declaration := backwards.bindings.getD ⟨[],[]⟩
    let leftOnly := {declaration with occurrences := declaration.occurrences.filter (·.site == .left)}
    let erases := {backwards with bindings := some leftOnly, right := Pattern.apply "PiNil" []}
    ReferenceStep.readsByCapture erases = true ∧ CaptureBindingSpec.isCaptureConvention erases leftOnly = false := by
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

/-! ## The ambient context -/

/-- The captured value of `P` with an ambient variable: `PiOut (#0, #2)` under its two capture binders, `#2` the
variable just outside the redex. -/
def outValueOpen : Pattern := .apply "PiOut" [.bvar 0, .bvar 2]

/-- The exchange with the ambient variable kept: `PiNu (λ. PiNu (λ. PiOut (#1, #2)))`. -/
def exchangedOpen : Pattern :=
  .apply "PiNu" [.lambda none (.apply "PiNu" [.lambda none (.apply "PiOut" [.bvar 1, .bvar 2])])]

/-- **The support of the open value is the one ambient binder it reaches.** -/
theorem open_support :
    DeclaredInstantiation.support (ReferenceStep.captureSites forward) [("P", outValueOpen)] = 1 := by
  decide +kernel

/-- **The reference reduct exchanges the local binders and keeps the ambient variable.** -/
theorem open_reduct_exchanges : ReferenceStep.ruleReduct? forward [("P", outValueOpen)] = some exchangedOpen := by
  decide +kernel

/-- **A larger ambient context gives the same declared reduct**: at five ambient binders it is the reduct at the
support. -/
theorem open_reduct_ambient :
    ∃ spec, forward.bindings = some spec ∧
      DeclaredInstantiation.declaredReduct? forward spec (ReferenceStep.captureSites forward) 5
          [("P", outValueOpen)] =
        DeclaredInstantiation.declaredReduct? forward spec (ReferenceStep.captureSites forward) 1
          [("P", outValueOpen)] :=
  ⟨_, rfl, by decide +kernel⟩

/-- **Negative control: an ambient context smaller than the support gives no declared reduct.** -/
theorem open_reduct_beyond :
    ∃ spec, forward.bindings = some spec ∧
      DeclaredInstantiation.declaredReduct? forward spec (ReferenceStep.captureSites forward) 0
        [("P", outValueOpen)] = none :=
  ⟨_, rfl, by decide +kernel⟩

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
#print axioms open_support
#print axioms open_reduct_exchanges
#print axioms open_reduct_ambient
#print axioms open_reduct_beyond

end Mettapedia.OSLF.MeTTaIL.DeclaredReductControls
