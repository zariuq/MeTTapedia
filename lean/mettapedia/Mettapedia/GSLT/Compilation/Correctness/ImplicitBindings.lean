module

public import Mettapedia.GSLT.Compilation.Correctness.SourceBinderClass

/-!
# Making implicit capture declarations explicit

A rule can omit a binding declaration when it uses capture by position.
Infer a declaration from the parameter sorts surrounding each first
occurrence. For an explicit declaration there is nothing to infer.

The test compares the two readings of occurrences on *both* sides.
When they agree, even witnesses of nested premises replay unchanged in
either direction. The result is independent of whether the language
passes the additional typing test used to compile calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoreRewrites

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.BindingSyntax
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification (CanonicalObject)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm)
open ScopedStepInference (claim)

variable {language : LanguageDef} {r : RewriteRule}

open CaptureBindingSpec (captureBindingSpec spineOccurrences SpineOccurrence)

/-- A premise result lives at the telescope opened to produce it. Inputs
retain their original scope if they also occur in a premise target. -/
def inferredDeclaration (language : LanguageDef) (r : RewriteRule) (sort : TypeExpr) : RuleBindingSpec :=
  let inputs := inputScope language r sort
  let scopes := fun name =>
    if r.left.freeFvarNames.contains name then inputs name
    else (r.premises.findSome? fun p =>
      match p with
      | .scopedStep ⟨bs, _, _, .fvar y⟩ => if y == name then some bs else none
      | _ => none).getD []
  let sides := captureBindingSpec r scopes
  let capture := fun name => (scopes name).length
  let endpoints := r.premises.zipIdx.flatMap fun (p, i) =>
    match p with
    | .scopedStep step =>
      spineOccurrences capture (.premise i 0 0) [] step.binders.length step.source ++
      spineOccurrences capture (.premise i 0 1) [] step.binders.length step.target
    | _ => []
  -- The empty argument list is implicit for a variable without dependencies.
  let occurrences := (sides.occurrences ++ endpoints.map SpineOccurrence.occurrence).filter
    fun occurrence => !occurrence.arguments.isEmpty
  { sides with occurrences }

/-- The matched constructor selects a result sort. Read dependencies from
its fields. A rule with its own declaration retains it verbatim. -/
def inferBinding (language : LanguageDef) (r : RewriteRule) : RewriteRule :=
  if r.bindings.isSome then r else
  match r.left with
  | .apply head _ =>
    match redexSorts language head with
    | [sort] => {r with bindings := some (inferredDeclaration language r sort)}
    | _ => r
  | _ => r

def withBindings (language : LanguageDef) : LanguageDef :=
  { language with «rewrites» := language.rewrites.map (inferBinding language) }

/-- Equivalence of the two ways to read a modified rule can be checked
by comparing their spines to capture. An unchanged rule needs no test. -/
def sameCapture (r s : RewriteRule) : Bool :=
  r.bindings == s.bindings ||
    (leftByCapture r && leftByCapture s && readsByCapture r && readsByCapture s)

def captureCompatible (language : LanguageDef) : Bool :=
  language.rewrites.all fun rule => sameCapture rule (inferBinding language rule)

theorem binding_fields (language : LanguageDef) (r : RewriteRule) :
    (inferBinding language r).left = r.left ∧
    (inferBinding language r).right = r.right ∧
    (inferBinding language r).premises = r.premises := by
  unfold inferBinding
  split
  · exact ⟨rfl, rfl, rfl⟩
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem binding_readings (ok : sameCapture r (inferBinding language r) = true) :
    matchRule (inferBinding language r) = matchRule r ∧
    ruleReduct? (inferBinding language r) = ruleReduct? r := by
  obtain ⟨left, right, premises⟩ := binding_fields language r
  have sites : captureSites (inferBinding language r) = captureSites r := by
    simp only [captureSites, left, premises]
  simp only [sameCapture, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at ok
  rcases ok with unchanged | ⟨⟨⟨before, after⟩, outBefore⟩, outAfter⟩
  · exact ⟨matchRule_congr left right premises unchanged.symm, ruleReduct?_congr left right sites unchanged.symm⟩
  · constructor
    · funext source
      rw [matchRule_eq_matchPattern before, matchRule_eq_matchPattern after, left]
    · funext bindings
      rw [ruleReduct?_of_readsByCapture outBefore, ruleReduct?_of_readsByCapture outAfter, sites, right]

/-- At each index the rule reads the same redexes and produces the same
reducts. The whole premise list and its capture sites agree literally. -/
def SameInstructions (l m : LanguageDef) : Prop :=
  ∀ (i : Nat) r, l.rewrites[i]? = some r →
    ∃ s, m.rewrites[i]? = some s ∧ matchRule s = matchRule r ∧
      ruleReduct? s = ruleReduct? r ∧ captureSites s = captureSites r ∧ s.premises = r.premises

theorem same_instructions (ok : captureCompatible language = true) :
    SameInstructions language (withBindings language) ∧ SameInstructions (withBindings language) language := by
  have atRule : ∀ (i : Nat) r, language.rewrites[i]? = some r →
      matchRule (inferBinding language r) = matchRule r ∧ ruleReduct? (inferBinding language r) = ruleReduct? r ∧
      captureSites (inferBinding language r) = captureSites r ∧ (inferBinding language r).premises = r.premises := by
    intro i r found
    obtain ⟨a, b⟩ := binding_readings (List.all_eq_true.mp ok _ (List.mem_of_getElem? found))
    obtain ⟨left, _, premises⟩ := binding_fields language r
    exact ⟨a, b, by simp only [captureSites, left, premises], premises⟩
  constructor
  · intro i r found
    exact ⟨inferBinding language r, by simp only [withBindings, List.getElem?_map, found, Option.map_some],
      atRule i r found⟩
  · intro i s found
    simp only [withBindings, List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨r, read, rfl⟩ := found
    obtain ⟨a, b, c, d⟩ := atRule i r read
    exact ⟨r, read, a.symm, b.symm, c.symm, d.symm⟩

variable {l m : LanguageDef} {env : Engine.RelationEnv}

mutual
theorem transfer_step (same : SameInstructions l m) :
    ∀ (w : Witness) {a b : Pattern}, StepValid env l a w b → StepValid env m a w b
  | .rule _ _ ws, _, _, h => by
    cases h with
    | rule found matched premises reduced =>
      obtain ⟨s, selected, matcher, produces, sites, children⟩ := same _ _ found
      exact .rule selected (by rw [matcher]; exact matched)
        (by rw [sites, children]; exact transfer_premises same ws premises)
        (by rw [produces]; exact reduced)
  | .base _, _, _, h => by cases h
  | .premiseStep .., _, _, h => by cases h
  | .forAll _, _, _, h => by cases h

theorem transfer_premise (same : SameInstructions l m) :
    ∀ (w : Witness) {sites : Pattern} {initial final : Match.Bindings} {p : Premise},
      PremiseValid env l sites initial p w final → PremiseValid env m sites initial p w final
  | .base _, _, _, _, p, h => by
    cases h with
    | base test member =>
      cases p with
      | freshness _ | relationQuery _ _ => exact .base test member
      | _ => cases test
  | .premiseStep child _ _ _, _, _, _, _, h => by
    cases h with
    | step endpoints moved below matched merged =>
      exact .step endpoints moved (transfer_step same child below) matched merged
  | .forAll ws, _, _, _, _, h => by
    cases h with
    | forAll lookup checked => exact .forAll lookup (transfer_elements same ws checked)
  | .rule .., _, _, _, _, h => by cases h

theorem transfer_premises (same : SameInstructions l m) :
    ∀ (ws : List Witness) {sites : Pattern} {initial final : Match.Bindings} {ps : List Premise},
      PremisesValid env l sites initial ps ws final → PremisesValid env m sites initial ps ws final
  | [], _, _, _, _, h => by cases h; exact .nil _
  | w :: ws, _, _, _, _, h => by
    cases h with
    | cons first rest => exact .cons (transfer_premise same w first) (transfer_premises same ws rest)

theorem transfer_elements (same : SameInstructions l m) :
    ∀ (ws : List Witness) {sites : Pattern} {bindings : Match.Bindings} {param : String}
      {body : Premise} {elements : List Pattern},
      ForAllValid env l sites bindings param body elements ws → ForAllValid env m sites bindings param body elements ws
  | [], _, _, _, _, _, h => by cases h; exact .nil
  | w :: ws, _, _, _, _, _, h => by
    cases h with
    | cons first rest => exact .cons (transfer_premise same w first) (transfer_elements same ws rest)
end

theorem checkStep_infer (ok : captureCompatible language = true)
    (env : Engine.RelationEnv) (s : Pattern) (w : Witness) :
    checkStep env (withBindings language) s w = checkStep env language s w := by
  apply Option.ext
  intro t
  rw [checkStep_eq_some_iff, checkStep_eq_some_iff]
  exact ⟨transfer_step (same_instructions ok).2 w, transfer_step (same_instructions ok).1 w⟩

theorem step_infer_iff (ok : captureCompatible language = true)
    (env : Engine.RelationEnv) (s t : Pattern) :
    Step env (withBindings language) s t ↔ Step env language s t := by
  rw [step_iff_exists_check, step_iff_exists_check]
  exact exists_congr fun w => by rw [checkStep_infer ok]

/-- A source check for implicit as well as explicit declarations. -/
def acceptsBindings (language : LanguageDef) : Bool :=
  captureCompatible language && typedBinderLanguage (withBindings language)

theorem transform_adequate_of_inferred_bindings {ty : TypeExpr}
    (env : Engine.RelationEnv) (ok : acceptsBindings language = true)
    {Γ : List TypeExpr} {s : Term (signatureOf (withBindings language)) Γ ty}
    (canonical : CanonicalObject s) (p : Pattern) :
    (∃ t : Term (signatureOf (withBindings language)) Γ ty,
      ((presentation (withBindings language)).firings (label (withBindings language))).calls.leastModel
        (claim (F := objectFrame (signatureOf (withBindings language)))
          (includeTerm (noMetas (signatureOf (withBindings language))) s)
          (includeTerm (noMetas (signatureOf (withBindings language))) t)) () ∧ erase t = p) ↔
      Step env language (erase s) p := by
  simp only [acceptsBindings, Bool.and_eq_true] at ok
  exact (transform_adequate_of_binder_typing ok.2 canonical p).trans (step_infer_iff ok.1 env _ _)

namespace BinderControls

def implicitLanguage : LanguageDef :=
  {binderLanguage with «rewrites» := binderLanguage.rewrites.map fun r => {r with bindings := none}}

theorem implicit_checked : acceptsBindings implicitLanguage = true := by decide +kernel

theorem recovered_declarations : withBindings implicitLanguage = binderLanguage := by
  have rules : (withBindings implicitLanguage).rewrites = binderLanguage.rewrites := by decide +kernel
  exact congrArg (fun rs => {binderLanguage with «rewrites» := rs}) rules

theorem implicit_lam_step (env : Engine.RelationEnv) :
    Step env implicitLanguage lamFPattern lamXPattern := by
  have ok := implicit_checked
  simp only [acceptsBindings, Bool.and_eq_true] at ok
  apply (step_infer_iff ok.1 env _ _).mp
  rw [recovered_declarations]
  exact lamF_reference env

/-- Moving a captured value out of the scope it may need cannot be
justified by positional capture alone. -/
theorem escaping_result_refused :
    let leak := {lamRule with premises := [], right := Pattern.fvar "M", bindings := none}
    sameCapture leak (inferBinding binderLanguage leak) = false := by decide +kernel

end BinderControls

#print axioms BinderControls.implicit_checked
#print axioms BinderControls.recovered_declarations
#print axioms BinderControls.implicit_lam_step
#print axioms BinderControls.escaping_result_refused
#print axioms checkStep_infer
#print axioms transform_adequate_of_inferred_bindings

end Mettapedia.GSLT.Compilation.Correctness.CoreRewrites
