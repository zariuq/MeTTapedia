import Mettapedia.GSLT.LanguageDef.SortedStep
import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-!
# One capture context for every metavariable

A rule's metavariable is bound at one binding occurrence: on the left side, in a premise's target or argument,
or, for a quantified parameter, as an element of its collection. Its **capture context** is the list of binders
enclosing that occurrence. The reference step reads it unsorted, as the number of those binders, from the rule's
binding sites (`ReferenceStep.captureSites`, and inside a quantified body `ReferenceStep.bodySites`); the sorted
theory reads it sorted, as the binder scope of a typing (`BinderScope`, read by `captureContext`).

* **Sites represent the capture context.** The scope-correct applier and the depth of a step premise read the
  binding sites only through their capture depths (`applyBindingsScoped_congr`, `stepDepth_congr`): two site
  patterns with the same capture depths give the same reference step; a rule without premises binds where its
  left side does (`captureSitesOf_nil_alike`). A quantified body's sites capture the
  parameter where its collection is captured and leave every other metavariable as it was
  (`captureDepth_bodySites_parameter`, `captureDepth_bodySites_other`).
* **The sorted reading.** In a schema typed in a capture context, the capture depth of every metavariable is the
  length of its scope (`ScopedHasType.captureDepth_length`). So the capture depth of a rule's left side is the
  length of the scope of any typing of the rule (`RuleTyping.captureDepth_left_eq`); a step premise's target,
  typed under binders as many as the step's depth, captures its metavariables at their scopes' lengths
  (`StepPremiseTyping.captureDepth_target`); and a quantified parameter, whose scope a premise typing makes its
  collection's, is captured at its scope's length (`PremiseTyping.captureDepth_parameter`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CaptureScope

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (bodySites captureSitesOf stepDepth inPlaceDepth)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.SortedRewriting

/-! ## Sites represent the capture context -/

/-- Two site patterns **capture alike** when every metavariable has the same capture depth in both. -/
def CaptureAlike (first second : Pattern) : Prop :=
  ∀ name, captureDepth name 0 first = captureDepth name 0 second

theorem restSplice_congr {first second : Pattern} (alike : CaptureAlike first second) (bindings : Bindings)
    (depth : Nat) (kind : CollType) (rest : Option String) :
    restSplice first bindings depth kind rest = restSplice second bindings depth kind rest := by
  cases rest with
  | none => rfl
  | some name => simp only [restSplice, alike name]

mutual
/-- **The applier reads binding sites only through their capture depths.** -/
theorem applyBindingsScoped_congr {first second : Pattern} (alike : CaptureAlike first second)
    (bindings : Bindings) : ∀ (depth : Nat) (pattern : Pattern),
      applyBindingsScoped first bindings depth pattern = applyBindingsScoped second bindings depth pattern
  | _, .fvar name => by simp only [applyBindingsScoped, alike name]
  | _, .bvar _ => rfl
  | depth, .apply label arguments => by
      simp only [applyBindingsScoped, applyBindingsScopedList_congr alike bindings depth arguments]
  | depth, .lambda name body => by
      simp only [applyBindingsScoped, applyBindingsScoped_congr alike bindings (depth + 1) body]
  | depth, .multiLambda arity names body => by
      simp only [applyBindingsScoped, applyBindingsScoped_congr alike bindings (depth + arity) body]
  | depth, .subst body replacement => by
      simp only [applyBindingsScoped, applyBindingsScoped_congr alike bindings (depth + 1) body,
        applyBindingsScoped_congr alike bindings depth replacement]
  | depth, .collection kind elements rest => by
      simp only [applyBindingsScoped, applyBindingsScopedList_congr alike bindings depth elements,
        restSplice_congr alike bindings depth kind rest]

theorem applyBindingsScopedList_congr {first second : Pattern} (alike : CaptureAlike first second)
    (bindings : Bindings) : ∀ (depth : Nat) (patterns : List Pattern),
      applyBindingsScopedList first bindings depth patterns = applyBindingsScopedList second bindings depth patterns
  | _, [] => rfl
  | depth, pattern :: patterns => by
      simp only [applyBindingsScopedList, applyBindingsScoped_congr alike bindings depth pattern,
        applyBindingsScopedList_congr alike bindings depth patterns]
end

/-- **The depth of a step premise reads binding sites only through their capture depths.** -/
theorem stepDepth_congr {first second : Pattern} (alike : CaptureAlike first second) (premise : Premise) :
    stepDepth first premise = stepDepth second premise := by
  have inPlace : ∀ source : Pattern, inPlaceDepth first source = inPlaceDepth second source := by
    intro source
    cases source <;> simp [inPlaceDepth, alike _]
  cases premise <;> simp [stepDepth, inPlace]

/-- **A rule without premises binds where its left side does.** -/
theorem captureSitesOf_nil_alike (matched : Pattern) :
    CaptureAlike (captureSitesOf matched []) matched := by
  intro name
  simp only [captureSitesOf, List.foldl_nil, captureDepth, captureDepthList]
  cases captureDepth name 0 matched <;> rfl

/-- **A quantified parameter is captured where its collection is.** -/
theorem captureDepth_bodySites_parameter (sites : Pattern) (collection parameter : String) :
    captureDepth parameter 0 (bodySites sites collection parameter) =
      some ((captureDepth collection 0 sites).getD 0) := by
  simp [bodySites, captureDepth, captureDepthList]

/-- **Every other metavariable keeps its capture depth in a quantified body.** -/
theorem captureDepth_bodySites_other (sites : Pattern) (collection parameter : String) {name : String}
    (other : name ≠ parameter) :
    captureDepth name 0 (bodySites sites collection parameter) = captureDepth name 0 sites := by
  have differ : (parameter == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm other)
  simp only [bodySites, captureDepth, captureDepthList, differ, Bool.false_eq_true, ↓reduceIte]
  cases captureDepth name 0 sites <;> rfl

/-! ## The sorted reading -/

section Sorted

variable {language : LanguageDef} {scope : BinderScope} {typeContext : List (String × TypeExpr)}

theorem captureDepth_fvar_length {bound : List TypeExpr} {variable' name : String} {type : TypeExpr} {depth : Nat}
    (lookup : captureContext scope typeContext bound variable' = some type)
    (captured : captureDepth name bound.length (.fvar variable') = some depth) : (scope name).length = depth := by
  simp only [captureDepth] at captured
  split at captured
  · rename_i same
    cases captured
    rw [← (beq_iff_eq.mp same), ← (captureContext_eq_some lookup).1]
  · cases captured

theorem captureDepth_rest_length {bound : List TypeExpr} {kind : CollType} {elementType : TypeExpr}
    {restName name : String}
    (typed : ScopedRestHasType (captureContext scope typeContext) bound kind elementType (some restName))
    (same : restName = name) : (scope name).length = bound.length := by
  rw [← same, ← (captureContext_eq_some typed).1]

mutual
/-- **In a schema typed in a capture context, a metavariable's capture depth is the length of its scope.** -/
theorem ScopedHasType.captureDepth_length :
    ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
      ScopedHasType language (captureContext scope typeContext) bound pattern type →
      ∀ {name : String} {depth : Nat}, captureDepth name bound.length pattern = some depth →
        (scope name).length = depth
  | _, _, _, .bvar _, _, _, captured => by simp [captureDepth] at captured
  | _, _, _, .fvar lookup, _, _, captured => captureDepth_fvar_length lookup captured
  | _, _, _, .constructor _ _ arguments, _, _, captured =>
      ScopedArgumentsHaveTypes.captureDepth_length arguments (by simpa only [captureDepth] using captured)
  | _, _, _, .lambda body, _, _, captured =>
      ScopedHasType.captureDepth_length body (by simpa only [captureDepth, List.length_cons] using captured)
  | bound, _, _, @ScopedHasType.multiLambda _ _ _ arity _ _ _ _ body, _, _, captured =>
      ScopedHasType.captureDepth_length body (by
        simpa only [captureDepth, List.length_append, List.length_replicate, Nat.add_comm] using captured)
  | _, _, _, .subst body replacement, name, depth, captured => by
      simp only [captureDepth] at captured
      split at captured
      · rename_i found
        cases captured
        exact ScopedHasType.captureDepth_length body (by simpa only [List.length_cons] using found)
      · exact ScopedHasType.captureDepth_length replacement captured
  | _, _, _, @ScopedHasType.collection _ _ _ _ _ restName _ elements rest, name, depth, captured => by
      simp only [captureDepth] at captured
      split at captured
      · rename_i found
        cases captured
        exact ScopedElementsHaveType.captureDepth_length elements found
      · cases restName with
        | none => cases captured
        | some restVar =>
            simp only at captured
            split at captured
            · rename_i same
              cases captured
              exact captureDepth_rest_length rest (beq_iff_eq.mp same)
            · cases captured
  | _, _, _, @ScopedHasType.collectionConstructor _ _ _ _ _ _ _ restName _ _ _ elements rest, name, depth,
      captured => by
      simp only [captureDepth] at captured
      split at captured
      · rename_i found
        cases captured
        exact ScopedElementsHaveType.captureDepth_length elements found
      · cases restName with
        | none => cases captured
        | some restVar =>
            simp only at captured
            split at captured
            · rename_i same
              cases captured
              exact captureDepth_rest_length rest (beq_iff_eq.mp same)
            · cases captured

theorem ScopedArgumentsHaveTypes.captureDepth_length :
    ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
      ScopedArgumentsHaveTypes language (captureContext scope typeContext) bound arguments parameters →
      ∀ {name : String} {depth : Nat}, captureDepthList name bound.length arguments = some depth →
        (scope name).length = depth
  | _, _, _, .nil, _, _, captured => by simp [captureDepthList] at captured
  | _, _, _, .cons _ _ argument rest, name, depth, captured => by
      simp only [captureDepthList] at captured
      split at captured
      · rename_i found
        cases captured
        exact ScopedHasType.captureDepth_length argument found
      · exact ScopedArgumentsHaveTypes.captureDepth_length rest captured

theorem ScopedElementsHaveType.captureDepth_length :
    ∀ {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr},
      ScopedElementsHaveType language (captureContext scope typeContext) bound elements elementType →
      ∀ {name : String} {depth : Nat}, captureDepthList name bound.length elements = some depth →
        (scope name).length = depth
  | _, _, _, .nil _ _, _, _, captured => by simp [captureDepthList] at captured
  | _, _, _, .cons element rest, name, depth, captured => by
      simp only [captureDepthList] at captured
      split at captured
      · rename_i found
        cases captured
        exact ScopedHasType.captureDepth_length element found
      · exact ScopedElementsHaveType.captureDepth_length rest captured
end

/-- **The capture depth of a typed rule's left side is the length of the typing's scope**, at every metavariable
the left side binds. -/
theorem RuleTyping.captureDepth_left_eq {rule : RewriteRule} {type : TypeExpr}
    (typed : RuleTyping language rule scope type) {name : String}
    (occurs : (captureDepth name 0 rule.left).isSome) :
    captureDepth name 0 rule.left = some (scope name).length := by
  obtain ⟨depth, captured⟩ := Option.isSome_iff_exists.mp occurs
  rw [captured, ScopedHasType.captureDepth_length typed.left (by simpa only [List.length_nil] using captured)]

/-- **A step premise's target captures its metavariables at their scopes' lengths**, read under binders as
many as the depth of the step. -/
theorem StepPremiseTyping.captureDepth_target {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (typed : StepPremiseTyping language scope typeContext bound type source target) {name : String}
    {depth : Nat} (captured : captureDepth name 0 (.multiLambda bound.length [] target) = some depth) :
    (scope name).length = depth :=
  ScopedHasType.captureDepth_length typed.targetTyped (by simpa only [captureDepth, Nat.zero_add] using captured)

/-- **A quantified parameter is captured at the length of its scope**, which a premise typing makes its
collection's, when its collection is. -/
theorem PremiseTyping.captureDepth_parameter {signatures : List LogicRelationDecl} {bound : List TypeExpr}
    {collection parameter : String} {body : Premise}
    (typed : PremiseTyping language signatures scope typeContext bound (.forAll collection parameter body))
    {sites : Pattern} (collectionCaptured : captureDepth collection 0 sites = some (scope collection).length) :
    captureDepth parameter 0 (bodySites sites collection parameter) = some (scope parameter).length := by
  cases typed with
  | forAll _ sameScope _ => rw [captureDepth_bodySites_parameter, collectionCaptured, sameScope]; rfl

end Sorted

end Mettapedia.GSLT.LanguageDef.CaptureScope
