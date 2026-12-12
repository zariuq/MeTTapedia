module

public import Mettapedia.GSLT.LanguageDef.CaptureScope
public import Mettapedia.GSLT.LanguageDef.SortedStepControls
public import Mettapedia.GSLT.LanguageDef.SortedEquationInstance
public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

/-!
# Controls: one capture context

- **The sorted reading.** `L1 (^x. X) ~> L2 (^x. ^y. X)` is typed with `X` in the scope of the input binder, and the
  capture depth of `X` is that scope's length, one. At the empty scope the rule has no typing, since its left side
  captures `X` under one binder.
- **The capture declaration.** Under the binding declaration of the capture convention, the core reads the rule's
  right side as the scope-correct applier does: on `L1 (^x. x)` both give `L2 (^x. ^y. #1)`.
- **Negative.** `L1 (^x. X) ~> Out X` uses `X` under no binder. The core refuses the occurrence, since its capture
  spine names a binder the use does not have, while the applier, which does not lower, emits `Out #0` with `#0`
  naming no binder. The reference reduct refuses it as the core does (`outward_no_reduct`), and lowers a value that
  leaves no binder it uses (`outward_lowers`).
- **Premise targets and quantified parameters.** The target of `X ~> Y`, typed under the one binder its step
  stands under, captures `Y` at its scope's length; and the parameter of `∀ x ∈ xs`, whose scope a premise typing
  makes its collection's, is captured in the body's binding sites at that scope's length, one, where the reference
  reads it.
- **Sites represent capture depths.** A premise-free rule's binding sites and its left side capture alike, so the
  applier and the step depth read them alike.
- **Negative: an equation typing reads no capture.** `L1 (^x. X) = L2 (^x. ^y. X)` is typed at the empty scope,
  where the rule `L1 (^x. X) ~> L2 (^x. ^y. X)` is not: an equation typing reads both sides under weakening, so its
  scope is not the capture context of either side.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CaptureScopeControls

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope EquationTyping)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.SortedRewritingControls (deepenRule binderLanguage deepenScope binderSort
  liftedTarget)
open Mettapedia.GSLT.LanguageDef.CaptureScope
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

/-! ## The sorted reading -/

theorem deepen_typed : RuleTyping binderLanguage deepenRule deepenScope binderSort :=
  ruleTyping_of_check (by decide +kernel)

/-- **The capture depth is the scope's length.** -/
theorem deepen_capture_is_scope_length :
    captureDepth "X" 0 deepenRule.left = some (deepenScope "X").length ∧ (deepenScope "X").length = 1 :=
  ⟨RuleTyping.captureDepth_left_eq deepen_typed (by decide), by decide⟩

/-- **Negative.** A scope of the wrong length types no rule: at the empty scope the capture depth `1` is not `0`. -/
theorem deepen_untyped_at_empty_scope : ¬ RuleTyping binderLanguage deepenRule BinderScope.empty binderSort := by
  intro typed
  have captured := RuleTyping.captureDepth_left_eq typed (name := "X") (by decide)
  simp only [BinderScope.empty_apply, List.length_nil] at captured
  exact absurd captured (by decide)

/-! ## The capture declaration -/

def deepenSorts : String → List TypeExpr := fun name => if name = "X" then [binderSort] else []

/-- The value of `X` matched on `L1 (^x. x)`: its own capture binder. -/
def deepenAssignment : ScopedRuleMatching.Assignment := [("X", ⟨[binderSort], 0, .bvar 0⟩)]

theorem deepen_reads :
    ScopedRuleMatching.reduct? deepenRule (captureBindingSpec deepenRule deepenSorts) 0 deepenAssignment =
      some (applyBindingsScoped deepenRule.left (assignedValues deepenAssignment) 0 deepenRule.right) := by
  refine reduct?_captureBindingSpec (by decide) ?_ ?_ ?_ ?_ <;>
    intro entry inside <;>
    simp only [deepenRule, spineOccurrences, spineOccurrencesList, List.append_nil, List.mem_singleton] at inside <;>
    subst inside
  · decide
  · exact ⟨_, rfl, by decide, rfl, by decide, fun _ none => by cases none⟩
  · decide
  · decide

/-- **The core and the applier agree**, on `L1 (^x. x)`, at `L2 (^x. ^y. #1)`. -/
theorem deepen_reads_lifted :
    ScopedRuleMatching.reduct? deepenRule (captureBindingSpec deepenRule deepenSorts) 0 deepenAssignment =
      some liftedTarget := by
  rw [deepen_reads]
  decide

/-! ## Negative: a metavariable outside its capture -/

/-- `L1 (^x. X) ~> Out X`. -/
def outwardRule : RewriteRule where
  name := "Outward"
  typeContext := [("X", binderSort)]
  premises := []
  left := .apply "L1" [.lambda none (.fvar "X")]
  right := .apply "Out" [.fvar "X"]

/-- **The core refuses the occurrence**: its capture spine names a binder the use does not have. -/
theorem outward_refused :
    ScopedRuleMatching.reduct? outwardRule (captureBindingSpec outwardRule deepenSorts) 0 deepenAssignment =
      none := by
  decide +kernel

/-- **The applier does not lower**: it emits an index that names no binder. -/
theorem outward_escapes :
    applyBindingsScoped outwardRule.left (assignedValues deepenAssignment) 0 outwardRule.right =
      .apply "Out" [.bvar 0] ∧ (Pattern.apply "Out" [.bvar 0]).isWellScopedAt 0 = false := by
  decide

/-- **The reference reduct refuses it too**: the value names the binder it would leave, so there is no reduct. -/
theorem outward_no_reduct :
    ReferenceStep.ruleReduct? outwardRule (assignedValues deepenAssignment) = none := by
  decide +kernel

/-- **A value that leaves no binder it uses is lowered past the binder**: `L1 (^x. c)` gives `Out c`, and a value
naming an enclosing binder still names it outside `^x`. -/
theorem outward_lowers :
    ReferenceStep.ruleReduct? outwardRule [("X", .apply "c" [])] = some (.apply "Out" [.apply "c" []]) ∧
      ReferenceStep.ruleReduct? outwardRule [("X", .bvar 1)] = some (.apply "Out" [.bvar 0]) := by
  decide +kernel

/-! ## Premise targets and quantified parameters -/

/-- The scope of `X ~> Y` under one binder: both metavariables under it. -/
def stepScope : BinderScope := fun name => if name = "X" ∨ name = "Y" then [binderSort] else []

/-- `X ~> Y`, under the binder the left side captures `X` under. -/
theorem bodyStepTyping :
    StepPremiseTyping binderLanguage stepScope [("X", binderSort), ("Y", binderSort)] [binderSort] binderSort
      (.fvar "X") (.fvar "Y") where
  sourceTyped := checkScopedHasType_sound (by decide +kernel)
  sourceCanonical := by decide
  targetTyped := checkScopedHasType_sound (by decide +kernel)

/-- **The step's target captures `Y` at its scope's length, one**, read under the step's binder as the reference
reads a premise target. -/
theorem target_captured_at_scope_length :
    captureDepth "Y" 0 (.multiLambda 1 [] (.fvar "Y")) = some (stepScope "Y").length := by
  have captured : captureDepth "Y" 0 (.multiLambda [binderSort].length [] (.fvar "Y")) = some 1 := by decide
  rw [StepPremiseTyping.captureDepth_target bodyStepTyping captured]
  exact captured

/-- The scope of `∀ x ∈ xs`: both under one binder. -/
def quantifiedScope : BinderScope := fun name => if name = "xs" ∨ name = "x" then [binderSort] else []

/-- `∀ x ∈ xs, z # x`. -/
def quantifiedPremise : Premise := .forAll "xs" "x" (.freshness ⟨"z", .fvar "x"⟩)

/-- `L1 (^x. {...xs})`: the collection under one binder. -/
def bagUnderBinder : Pattern := .apply "L1" [.lambda none (.collection .hashBag [] (some "xs"))]

theorem quantified_typed :
    PremiseTyping binderLanguage [] quantifiedScope [("xs", .collection .hashBag binderSort)] [] quantifiedPremise :=
  premiseTyping_of_check (type := binderSort) (by decide +kernel)

/-- **The parameter is captured where the reference reads it**: in the body's binding sites, at its scope's length,
one, the depth of its collection. -/
theorem parameter_at_scope_length :
    captureDepth "x" 0
        (ReferenceStep.bodySites (ReferenceStep.captureSitesOf bagUnderBinder [quantifiedPremise]) "xs" "x") =
      some (quantifiedScope "x").length :=
  PremiseTyping.captureDepth_parameter quantified_typed (by decide)

/-! ## Sites represent capture depths -/

theorem deepen_sites_alike : CaptureAlike (ReferenceStep.captureSites deepenRule) deepenRule.left :=
  captureSitesOf_nil_alike deepenRule.left

/-- **The applier reads the sites as it reads the left side.** -/
theorem deepen_applier_alike :
    applyBindingsScoped (ReferenceStep.captureSites deepenRule) [("X", .bvar 0)] 0 deepenRule.right =
      applyBindingsScoped deepenRule.left [("X", .bvar 0)] 0 deepenRule.right :=
  applyBindingsScoped_congr deepen_sites_alike _ 0 _

/-! ## Negative: an equation typing reads no capture -/

/-- `L1 (^x. X) = L2 (^x. ^y. X)`. -/
def deepenEquation : Equation where
  name := "Deepen"
  typeContext := [("X", binderSort)]
  premises := []
  left := deepenRule.left
  right := deepenRule.right

/-- **The equation is typed at the empty scope**, where its left side captures `X` under one binder and its rule
has no typing (`deepen_untyped_at_empty_scope`). -/
theorem deepenEquation_typed_at_empty_scope :
    EquationTyping binderLanguage deepenEquation BinderScope.empty binderSort where
  left := checkScopedHasType_sound (by decide +kernel)
  right := checkScopedHasType_sound (by decide +kernel)
  leftCanonical := by decide
  rightCanonical := by decide

#print axioms deepen_capture_is_scope_length
#print axioms deepenEquation_typed_at_empty_scope
#print axioms target_captured_at_scope_length
#print axioms parameter_at_scope_length
#print axioms deepen_applier_alike
#print axioms deepen_untyped_at_empty_scope
#print axioms deepen_reads
#print axioms deepen_reads_lifted
#print axioms outward_refused
#print axioms outward_escapes

end Mettapedia.GSLT.LanguageDef.CaptureScopeControls
