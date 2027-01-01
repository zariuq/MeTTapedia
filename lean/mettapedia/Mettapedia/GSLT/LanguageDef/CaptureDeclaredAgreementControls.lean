module

public import Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement
public import Mettapedia.GSLT.LanguageDef.CaptureScopeControls
public import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck

/-!
# Controls: the capture convention and its binding declaration agree

`L1 (^x. X) = L2 (^x. ^y. X)`: `X` is captured under one binder of sort `T`, the scope `X ↦ [T]`, and used under
two.

- **Positive: typing.** The forward orientation is typed by the capture convention at that scope, so it is typed
  against its capture declaration (`declaredTyping_captureBindingSpec`), as the checker of declared typings confirms,
  and that typing gives the typing by the capture convention back.
- **Positive: instances.** The instance `L1 (^x. #0) = L2 (^x. ^y. #1)` read by the capture convention is an instance
  of a language whose one equation declares its capture convention at that scope; that equation is not read by the
  ordinary matcher, so the instance is read under the declaration. Conversely, the instance read under the
  declaration is an instance of a language holding the equation without its declaration.
- **Negative: the declaration addresses the equation's own sides.** Storing the capture declaration of the reverse
  orientation on the equation loses the instance: the forward orientation then gives the binding occurrence of `X` no
  arguments, and the reverse orientation's matched side does not match.
- **Negative: the declaration fixes the scope.** The equation declaring its capture convention at the empty scope has
  no instance from `L1 (^x. #0)`: its binding occurrence of `X` names no capture binder, while the matched side
  captures `X` under one.
- **Negative: the side conditions.** Each of three rules is typed by the capture convention and not against its
  capture declaration: one whose produced side holds an explicit substitution, one declaring its metavariable twice,
  and one declaring a metavariable its matched side does not hold.
- **Negative: every occurrence of the matched side is typed.** In `L(^x. ^y. P(X[x, y], X[y, x]))` with
  `X : [T, U] → V`, the matched side is typed in its capture context, the produced side against the declaration, and
  the binding occurrence of `X` names `x : T` and `y : U`; the second occurrence gives the dependency of sort `T` the
  binder `y : U`, so the rule has no typing against its declaration.
- **Positive: an occurrence may repeat a binder.** In `K(^x. ^y. P(X[x, y], X[y, y]))` with `X : [T, T] → V`, the
  second occurrence gives `y` to both dependencies, and the rule is typed against its declaration.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreementControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RuleBinding (dependencies? arguments?)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureBindingSpec)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (firstOccurrence?)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ruleReduct?)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedEquationInstanceAt readsRaw)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck (checkDeclaredTyping declaredTyping_of_check
  checkDeclaredHasType bindingCheck checkLeftOccurrences checkLeftOccurrences_iff)
open Mettapedia.GSLT.LanguageDef.SortedRewritingControls (base binderLanguage binderSort deepenScope identitySource
  liftedTarget deepenBindings)
open Mettapedia.GSLT.LanguageDef.CaptureScopeControls (deepenEquation)
open Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement

/-- The forward orientation of the equation, read as a rule. -/
abbrev forwardRule : RewriteRule := orientedRule deepenEquation .forward

/-! ## Positive: typing -/

/-- **The forward orientation is typed against its capture declaration**, from its typing by the capture
convention. -/
theorem forward_declared_typed :
    DeclaredTyping binderLanguage { forwardRule with bindings := some (captureBindingSpec forwardRule deepenScope) }
      (captureBindingSpec forwardRule deepenScope) deepenScope binderSort :=
  declaredTyping_captureBindingSpec (ruleTyping_of_check (by decide +kernel)) (by decide) (by decide +kernel)
    (by decide)

/-- The checker of declared typings accepts the same typing. -/
theorem forward_declared_checked :
    checkDeclaredTyping binderLanguage
      { forwardRule with bindings := some (captureBindingSpec forwardRule deepenScope) }
      (captureBindingSpec forwardRule deepenScope) deepenScope binderSort = true := by
  decide +kernel

/-- **The typing against the capture declaration gives back the typing by the capture convention.** -/
theorem forward_typed_back : RuleTyping binderLanguage forwardRule deepenScope binderSort :=
  ruleTyping_of_declaredTyping_captureBindingSpec forward_declared_typed (by decide)

/-! ## Positive: instances -/

/-- A language whose one equation declares its capture convention at the scope `X ↦ [T]`. -/
def declaredLanguage : LanguageDef.Source :=
  { binderLanguage with equations := [captureDeclared deepenEquation deepenScope] }

/-- A language holding the equation without its declaration. -/
def undeclaredLanguage : LanguageDef.Source := { binderLanguage with equations := [deepenEquation] }

/-- The declared equation is not read by the ordinary matcher, so its instances are read under the declaration. -/
theorem captureDeclared_not_raw : readsRaw (captureDeclared deepenEquation deepenScope) = false := by
  decide

/-- **Positive control: an instance read by the capture convention is an instance under the capture
declaration.** -/
theorem capture_instance_declared :
    SortedEquationInstanceAt base declaredLanguage [] binderSort 0 identitySource liftedTarget :=
  sortedEquationInstanceAt_captureDeclared (orientation := .forward) (scope := deepenScope)
    (sorts := deepenScope) (initialBindings := deepenBindings) (finalBindings := deepenBindings)
    (List.mem_singleton.mpr rfl) (fun _ _ => rfl) rfl (by decide) (by decide)
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel) (.nil _)
    (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)

/-- **Positive control: an instance read under the capture declaration is an instance by the capture
convention.** -/
theorem declared_instance_captured :
    SortedEquationInstanceAt base undeclaredLanguage [] binderSort 0 identitySource liftedTarget :=
  sortedEquationInstanceAt_of_captureDeclared (orientation := .forward) (scope := deepenScope)
    (sorts := deepenScope) (bindings := deepenBindings) (List.mem_singleton.mpr rfl) rfl rfl rfl
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel)
    (declaredTyping_of_check (by decide +kernel))
    (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)

/-! ## Negative: declarations that lose the instance -/

/-- **An instance of a language whose one equation is not read by the ordinary matcher is read under the equation's
declaration**, through one of its orientations. -/
theorem declared_of_single {evaluator : BasePremiseEvaluator} {language : LanguageDef.Source} {bound : List TypeExpr}
    {type : TypeExpr} {fuel : Nat} {source target : Pattern} {equation : Equation}
    (single : language.equations = [equation]) (notRaw : readsRaw equation = false)
    (instance' : SortedEquationInstanceAt evaluator language bound type fuel source target) :
    ∃ orientation spec scope bindings, (orientedRule equation orientation).bindings = some spec ∧
      bindings ∈ Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule (orientedRule equation orientation) source ∧
      DeclaredTyping language (orientedRule equation orientation) spec scope type ∧
      ruleReduct? (orientedRule equation orientation) bindings = some target := by
  cases instance' with
  | oriented member raw =>
      have inside : _ ∈ language.equations := member
      rw [single, List.mem_singleton] at inside
      subst inside
      rw [notRaw] at raw
      cases raw
  | declared member _ _ declared _ matched typed _ _ reduct =>
      have inside : _ ∈ language.equations := member
      rw [single, List.mem_singleton] at inside
      subst inside
      exact ⟨_, _, _, _, declared, matched, typed, reduct⟩

/-- The equation storing the capture declaration of its reverse orientation, whose sides it addresses exchanged. -/
def reverseReadDeclared : Equation :=
  { deepenEquation with bindings := some (captureBindingSpec (orientedRule deepenEquation .reverse) deepenScope) }

def reverseReadLanguage : LanguageDef.Source := { binderLanguage with equations := [reverseReadDeclared] }

/-- The reverse orientation's matched side `L2 (^x. ^y. X)` does not match `L1 (^x. #0)`. -/
theorem reverse_side_unmatched (equation : Equation) (right : equation.right = deepenEquation.right) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule (orientedRule equation .reverse) identitySource = [] := by
  unfold Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule
  simp only [orientedRule, right]
  generalize Mettapedia.OSLF.MeTTaIL.ReferenceStep.ruleReading _ = reading
  rfl

/-- **Negative control: a declaration addressing the sides exchanged loses the instance.** -/
theorem reverse_read_loses_instance (evaluator : BasePremiseEvaluator) (fuel : Nat) :
    ¬ SortedEquationInstanceAt evaluator reverseReadLanguage [] binderSort fuel identitySource liftedTarget := by
  intro instance'
  obtain ⟨orientation, spec, scope, bindings, declared, matched, typed, -⟩ :=
    declared_of_single rfl (by decide) instance'
  cases orientation with
  | forward =>
      cases declared
      obtain ⟨_, _, _, given, _, _⟩ := (typed.binding "X" [0, 0] (by decide)).spine
      have missing : arguments? (orientedRule reverseReadDeclared .forward)
          (captureBindingSpec (orientedRule deepenEquation .reverse) deepenScope) "X" .left [0, 0] = none := by
        decide +kernel
      rw [missing] at given
      cases given
  | reverse =>
      rw [reverse_side_unmatched reverseReadDeclared rfl] at matched
      cases matched

/-- A language whose one equation declares its capture convention at the empty scope. -/
def emptyScopeLanguage : LanguageDef.Source :=
  { binderLanguage with equations := [captureDeclared deepenEquation BinderScope.empty] }

/-- **Negative control: a declaration at another scope loses the instance**, the declaration fixing the binders its
metavariables depend on. -/
theorem empty_scope_loses_instance (evaluator : BasePremiseEvaluator) (fuel : Nat) :
    ¬ SortedEquationInstanceAt evaluator emptyScopeLanguage [] binderSort fuel identitySource liftedTarget := by
  intro instance'
  obtain ⟨orientation, spec, scope, bindings, declared, matched, typed, -⟩ :=
    declared_of_single rfl (by decide) instance'
  cases orientation with
  | forward =>
      cases declared
      have bindingTyped := typed.binding "X" [0, 0] (by decide)
      obtain ⟨_, binding, _, given, permutation, _⟩ := bindingTyped.spine
      have empty : arguments? (orientedRule (captureDeclared deepenEquation BinderScope.empty) .forward)
          (captureBindingSpec (orientedRule deepenEquation .forward) BinderScope.empty) "X" .left [0, 0] =
            some [] := by
        decide +kernel
      rw [empty, Option.some.injEq] at given
      have noBinding : binding = [] := List.map_eq_nil_iff.mp given.symm
      have captured := bindingTyped.captured
      rw [show captureDepth "X" 0 (orientedRule (captureDeclared deepenEquation BinderScope.empty) .forward).left =
        some 1 by decide, Option.some.injEq] at captured
      have lengths := permutation.length_eq
      rw [noBinding, List.length_range, ← captured] at lengths
      cases lengths
  | reverse =>
      rw [reverse_side_unmatched (captureDeclared deepenEquation BinderScope.empty) rfl] at matched
      cases matched

/-! ## Negative: the side conditions of the typing agreement -/

/-- `L1 (^x. X) ~> (#0)[c]`: the produced side holds an explicit substitution. -/
def substitutedRule : RewriteRule where
  name := "SubstitutedRight"
  typeContext := [("X", binderSort)]
  premises := []
  left := .apply "L1" [.lambda none (.fvar "X")]
  right := .subst (.bvar 0) (.apply "c" [])

theorem substitutedRule_typed : RuleTyping binderLanguage substitutedRule deepenScope binderSort :=
  ruleTyping_of_check (by decide +kernel)

/-- **An explicit substitution on the produced side has no typing against a declaration.** -/
theorem substitutedRule_not_declared :
    ¬ DeclaredTyping binderLanguage
      { substitutedRule with bindings := some (captureBindingSpec substitutedRule deepenScope) }
      (captureBindingSpec substitutedRule deepenScope) deepenScope binderSort := by
  intro typed
  have right : DeclaredHasType binderLanguage
      { substitutedRule with bindings := some (captureBindingSpec substitutedRule deepenScope) }
      (captureBindingSpec substitutedRule deepenScope) [] [] (.subst (.bvar 0) (.apply "c" [])) binderSort :=
    typed.right
  cases right

/-- `L1 (^x. X) ~> L1 (^x. X)`, declaring `X` twice. -/
def twiceDeclaredRule : RewriteRule where
  name := "TwiceDeclared"
  typeContext := [("X", binderSort), ("X", binderSort)]
  premises := []
  left := .apply "L1" [.lambda none (.fvar "X")]
  right := .apply "L1" [.lambda none (.fvar "X")]

theorem twiceDeclaredRule_typed : RuleTyping binderLanguage twiceDeclaredRule deepenScope binderSort :=
  ruleTyping_of_check (by decide +kernel)

/-- **A metavariable declared twice has no dependencies in the capture declaration.** -/
theorem twiceDeclaredRule_not_declared :
    ¬ DeclaredTyping binderLanguage
      { twiceDeclaredRule with bindings := some (captureBindingSpec twiceDeclaredRule deepenScope) }
      (captureBindingSpec twiceDeclaredRule deepenScope) deepenScope binderSort := by
  intro typed
  obtain ⟨_, _, found, _⟩ := (typed.binding "X" [0, 0] (by decide)).spine
  have missing : dependencies? (captureBindingSpec twiceDeclaredRule deepenScope) "X" = none := by decide +kernel
  rw [missing] at found
  cases found

/-- `L1 (^x. X) ~> L1 (^x. X)`, declaring `Y` too. -/
def unusedRule : RewriteRule where
  name := "Unused"
  typeContext := [("X", binderSort), ("Y", binderSort)]
  premises := []
  left := .apply "L1" [.lambda none (.fvar "X")]
  right := .apply "L1" [.lambda none (.fvar "X")]

theorem unusedRule_typed : RuleTyping binderLanguage unusedRule deepenScope binderSort :=
  ruleTyping_of_check (by decide +kernel)

/-- **A metavariable of the instances absent from the matched side has no binding occurrence.** -/
theorem unusedRule_not_declared :
    ¬ DeclaredTyping binderLanguage
      { unusedRule with bindings := some (captureBindingSpec unusedRule deepenScope) }
      (captureBindingSpec unusedRule deepenScope) deepenScope binderSort := by
  intro typed
  obtain ⟨path, found⟩ := typed.bound ("Y", binderSort) (by decide +kernel)
  have occurs : firstOccurrence? "Y" unusedRule.left = some path := found
  have absent : firstOccurrence? "Y" unusedRule.left = none := by decide
  rw [absent] at occurs
  cases occurs

/-! ## Every occurrence of the matched side is typed against the declaration -/

/-- The binder sorts `T` and `U`, and the body sort `V`. -/
def sortT : TypeExpr := .base "T"
def sortU : TypeExpr := .base "U"
def sortV : TypeExpr := .base "V"

/-- `L` binds a `T` and then a `U` over a `V`, `K` binds two `T`s over a `V`, and `P` pairs two `V`s. -/
def occurrenceLanguage : LanguageDef.Source where
  name := "DeclaredOccurrences"
  types := [{ name := "T" }, { name := "U" }, { name := "V" }]
  terms := [
    { label := "L", category := "V", params := [.abstraction "body" (.arrow sortT (.arrow sortU sortV))],
      syntaxPattern := [.terminal "L", .nonTerminal "body"] },
    { label := "K", category := "V", params := [.abstraction "body" (.arrow sortT (.arrow sortT sortV))],
      syntaxPattern := [.terminal "K", .nonTerminal "body"] },
    { label := "P", category := "V", params := [.simple "a" sortV, .simple "b" sortV],
      syntaxPattern := [.terminal "P", .nonTerminal "a", .nonTerminal "b"] }]
  equations := []
  rewrites := []

/-- An occurrence of `X` with its arguments. -/
def occurrenceRow (site : RulePatternSite) (path : List Nat) (arguments : List Pattern) : MetavariableOccurrence :=
  { name := "X", site, path, arguments }

/-- `X : [T, U] → V`, given `x` and `y` in order at its binding occurrence, exchanged at its second occurrence, and in
order on the produced side. -/
def crossedSpec : RuleBindingSpec :=
  { dependencies := [("X", [sortT, sortU])]
    occurrences := [occurrenceRow .left [0, 0, 0, 0] [.bvar 1, .bvar 0],
      occurrenceRow .left [0, 0, 0, 1] [.bvar 0, .bvar 1], occurrenceRow .right [0, 0, 0] [.bvar 1, .bvar 0]] }

/-- `L(^x. ^y. P(X[x, y], X[y, x])) ~> L(^x. ^y. X[x, y])` under `crossedSpec`. -/
def crossedRule : RewriteRule where
  name := "Crossed"
  typeContext := [("X", sortV)]
  premises := []
  left := .apply "L" [.lambda none (.lambda none (.apply "P" [.fvar "X", .fvar "X"]))]
  right := .apply "L" [.lambda none (.lambda none (.fvar "X"))]
  bindings := some crossedSpec

/-- `X` is captured under `x : T` and `y : U`, the innermost binder first. -/
def crossedScope : BinderScope := fun name => if name = "X" then [sortU, sortT] else []

/-- The matched side is typed in its capture context, the produced side against the declaration, and the binding
occurrence of `X` names `x : T` and `y : U` as its dependencies. -/
theorem crossed_parts_checked :
    checkScopedHasType occurrenceLanguage (captureContext crossedScope (instanceContext crossedRule)) []
        crossedRule.left sortV = true ∧
      checkDeclaredHasType occurrenceLanguage crossedRule crossedSpec [] [] crossedRule.right sortV = true ∧
      bindingCheck crossedRule crossedSpec crossedScope "X" [0, 0, 0, 0] = true := by
  decide +kernel

/-- The second occurrence of `X` gives its dependency of sort `T` the binder `y : U`. -/
theorem crossed_occurrences_refused : checkLeftOccurrences crossedRule crossedSpec crossedScope = false := by
  decide +kernel

/-- **Negative control: an occurrence of the matched side whose arguments are not of its dependencies' sorts leaves
the rule without a typing against its declaration**, though its matched side, its produced side and its binding
occurrence are typed (`crossed_parts_checked`). -/
theorem crossed_not_declared : ¬ DeclaredTyping occurrenceLanguage crossedRule crossedSpec crossedScope sortV := by
  intro typed
  have checked := checkLeftOccurrences_iff.mpr typed.occurrences
  rw [crossed_occurrences_refused] at checked
  cases checked

/-- `X : [T, T] → V`, given `x` and `y` in order at its binding occurrence, `y` twice at its second occurrence, and in
order on the produced side. -/
def repeatedSpec : RuleBindingSpec :=
  { dependencies := [("X", [sortT, sortT])]
    occurrences := [occurrenceRow .left [0, 0, 0, 0] [.bvar 1, .bvar 0],
      occurrenceRow .left [0, 0, 0, 1] [.bvar 0, .bvar 0], occurrenceRow .right [0, 0, 0] [.bvar 1, .bvar 0]] }

/-- `K(^x. ^y. P(X[x, y], X[y, y])) ~> K(^x. ^y. X[x, y])` under `repeatedSpec`. -/
def repeatedRule : RewriteRule where
  name := "Repeated"
  typeContext := [("X", sortV)]
  premises := []
  left := .apply "K" [.lambda none (.lambda none (.apply "P" [.fvar "X", .fvar "X"]))]
  right := .apply "K" [.lambda none (.lambda none (.fvar "X"))]
  bindings := some repeatedSpec

/-- `X` is captured under `x : T` and `y : T`. -/
def repeatedScope : BinderScope := fun name => if name = "X" then [sortT, sortT] else []

/-- **Positive control: an occurrence other than the binding one may give one binder to two dependencies of its
sort.** -/
theorem repeated_declared : DeclaredTyping occurrenceLanguage repeatedRule repeatedSpec repeatedScope sortV :=
  declaredTyping_of_check (by decide +kernel)

#print axioms Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping.exists_spineOccurrence_of_occurrenceAt?
#print axioms Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck.checkLeftOccurrences_iff
#print axioms Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck.checkLeftOccurrences_congr
#print axioms Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck.declaredTyping_of_check
#print axioms Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck.checkDeclaredTyping_of_declaredTyping
#print axioms Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement.declaredTyping_captureBindingSpec
#print axioms Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement.ruleTyping_of_declaredTyping_captureBindingSpec
#print axioms Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement.sortedEquationInstanceAt_captureDeclared
#print axioms Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement.sortedEquationInstanceAt_of_captureDeclared
#print axioms forward_declared_typed
#print axioms forward_declared_checked
#print axioms forward_typed_back
#print axioms capture_instance_declared
#print axioms declared_instance_captured
#print axioms reverse_read_loses_instance
#print axioms empty_scope_loses_instance
#print axioms substitutedRule_not_declared
#print axioms twiceDeclaredRule_not_declared
#print axioms unusedRule_not_declared
#print axioms crossed_parts_checked
#print axioms crossed_occurrences_refused
#print axioms crossed_not_declared
#print axioms repeated_declared

end Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreementControls
