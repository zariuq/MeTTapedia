module

public import Mettapedia.GSLT.Compilation.Correctness.SourceBinderClass
public import Mettapedia.GSLT.Compilation.Correctness.SyntacticCalls
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepInputAgreement

/-!
# Making implicit capture declarations explicit

A rule can omit a binding declaration when it uses capture by position.
Infer a declaration from the parameter sorts surrounding each first
occurrence. For an explicit declaration there is nothing to infer.

The test compares the two readings of occurrences on *both* sides.
When they agree, even witnesses of nested premises replay unchanged in
either direction. The result is independent of whether the language
passes the additional typing test used to compile calls.

The inference comparison in this module uses fixed inputs. The last
section relates it to the public scoped semantics on a region closed
under its recursive requests. It also checks the scope and assignment
conditions needed at each use.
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

variable {language : LanguageDef.Source} {r : RewriteRule}

open CaptureBindingSpec (captureBindingSpec spineOccurrences SpineOccurrence)

/-- A premise result lives at the telescope opened to produce it. Inputs
retain their original scope if they also occur in a premise target. -/
def inferredDeclaration (language : LanguageDef.Source) (r : RewriteRule) (sort : TypeExpr) : RuleBindingSpec :=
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
def inferBinding (language : LanguageDef.Source) (r : RewriteRule) : RewriteRule :=
  if r.bindings.isSome then r else
  match r.left with
  | .apply head _ =>
    match redexSorts language head with
    | [sort] => {r with bindings := some (inferredDeclaration language r sort)}
    | _ => r
  | _ => r

def withBindings (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with «rewrites» := language.rewrites.map (inferBinding language) }

/-- Equivalence of the two ways to read a modified rule can be checked
by comparing their spines to capture. An unchanged rule needs no test. -/
def sameCapture (r s : RewriteRule) : Bool :=
  r.bindings == s.bindings ||
    (leftByCapture r && leftByCapture s && readsByCapture r && readsByCapture s)

def captureCompatible (language : LanguageDef.Source) : Bool :=
  language.rewrites.all fun rule => sameCapture rule (inferBinding language rule)

theorem binding_fields (language : LanguageDef.Source) (r : RewriteRule) :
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
def SameInstructions (l m : LanguageDef.Source) : Prop :=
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

variable {l m : LanguageDef.Source} {env : Engine.RelationEnv}

mutual
theorem transfer_step (same : SameInstructions l m) :
    ∀ (w : Witness) {a b : Pattern}, Fixed.StepValid env l a w b → Fixed.StepValid env m a w b
  | .rule _ _ ws, _, _, h => by
    cases h with
    | @rule _ _ _ _ _ final _ found matched premises reduced =>
      obtain ⟨s, selected, matcher, produces, sites, children⟩ := same _ _ found
      exact .rule (final := final) selected (by rw [Inputs.left_literal,matcher]; exact matched)
        (by simp only [Inputs.start, sites, children]; exact transfer_premises same ws premises)
        ((congrFun produces final).trans reduced)
  | .base _, _, _, h => by cases h
  | .premiseStep .., _, _, h => by cases h
  | .forAll _, _, _, h => by cases h

theorem transfer_premise (same : SameInstructions l m) :
    ∀ (w : Witness) {sites : Pattern} {initial final : Match.Bindings} {p : Premise},
      Fixed.PremiseValid env l sites initial p w final → Fixed.PremiseValid env m sites initial p w final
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
      Fixed.PremisesValid env l sites initial ps ws final → Fixed.PremisesValid env m sites initial ps ws final
  | [], _, _, _, _, h => by cases h; exact .nil _
  | w :: ws, _, _, _, _, h => by
    cases h with
    | cons first rest => exact .cons (transfer_premise same w first) (transfer_premises same ws rest)

theorem transfer_elements (same : SameInstructions l m) :
    ∀ (ws : List Witness) {sites : Pattern} {bindings : Match.Bindings} {param : String}
      {body : Premise} {elements : List Pattern},
      Fixed.ForAllValid env l sites bindings param body elements ws → Fixed.ForAllValid env m sites bindings param body elements ws
  | [], _, _, _, _, _, h => by cases h; exact .nil
  | w :: ws, _, _, _, _, _, h => by
    cases h with
    | cons first rest => exact .cons (transfer_premise same w first) (transfer_elements same ws rest)
end

theorem checkStep_infer (ok : captureCompatible language = true)
    (env : Engine.RelationEnv) (s : Pattern) (w : Witness) :
    Fixed.checkStep env (withBindings language) s w = Fixed.checkStep env language s w := by
  apply Option.ext
  intro t
  rw [Fixed.checkStep_eq_some_iff, Fixed.checkStep_eq_some_iff]
  exact ⟨transfer_step (same_instructions ok).2 w, transfer_step (same_instructions ok).1 w⟩

theorem step_infer_iff (ok : captureCompatible language = true)
    (env : Engine.RelationEnv) (s t : Pattern) :
    Fixed.Step env (withBindings language) s t ↔ Fixed.Step env language s t := by
  rw [Fixed.step_iff_exists_check, Fixed.step_iff_exists_check]
  exact exists_congr fun w => by rw [checkStep_infer ok]

/-- A source check for implicit as well as explicit declarations. -/
def acceptsBindings (language : LanguageDef.Source) : Bool :=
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
      Fixed.Step env language (erase s) p := by
  simp only [acceptsBindings, Bool.and_eq_true] at ok
  exact (transform_adequate_of_binder_typing ok.2 canonical p).trans (step_infer_iff ok.1 env _ _)

namespace BinderControls

def implicitLanguage : LanguageDef.Source :=
  {binderLanguage with «rewrites» := binderLanguage.rewrites.map fun r => {r with bindings := none}}

theorem implicit_checked : acceptsBindings implicitLanguage = true := by decide +kernel

theorem recovered_declarations : withBindings implicitLanguage = binderLanguage := by
  have rules : (withBindings implicitLanguage).rewrites = binderLanguage.rewrites := by decide +kernel
  exact congrArg (fun rs => {binderLanguage with «rewrites» := rs}) rules

theorem implicit_lam_step (env : Engine.RelationEnv) :
    Fixed.Step env implicitLanguage lamFPattern lamXPattern := by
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

namespace Mettapedia.GSLT.Compilation.Correctness.SyntacticCalls

open Mettapedia.OSLF.MeTTaIL Syntax
open ScopedPremiseCorrespondence (answer)

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

open CoreRewrites
open Mettapedia.OSLF.Binding
open Mettapedia.GSLT.LanguageDef.BindingSyntax
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification (CanonicalObject)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm)
open ScopedStepInference (claim)

theorem returns_iff_typed (ok : acceptsBindings lang = true)
    {Γ : List TypeExpr} {ty : TypeExpr}
    {s : Mettapedia.OSLF.Binding.Term (signatureOf (withBindings lang)) Γ ty}
    (canonical : CanonicalObject s) (p : Pattern) :
    (∃ proof, Returns (compile env lang) (.inl (.step (erase s))) (answer (proof, p))) ↔
    (∃ t : Mettapedia.OSLF.Binding.Term (signatureOf (withBindings lang)) Γ ty,
      ((presentation (withBindings lang)).firings (CoreRewrites.label (withBindings lang))).calls.leastModel
        (claim (F := objectFrame (signatureOf (withBindings lang)))
          (includeTerm (noMetas (signatureOf (withBindings lang))) s)
          (includeTerm (noMetas (signatureOf (withBindings lang))) t)) () ∧ erase t = p) :=
  (returns_iff_step env lang (erase s) p).trans
    (transform_adequate_of_inferred_bindings env ok canonical p).symm

#print axioms returns_iff_typed

/-! ## Using the fixed-input implementation at a public request -/

open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.Framework.DerivedModalities

variable {env lang} {Q : Pattern → Prop}
    (forward : Inputs.CompatibleOn Q env lang .literal .schematic)
    (backward : Inputs.CompatibleOn Q env lang .schematic .literal)
include forward backward

/-- At every covered call, the old finite menu at the witness's own
depth accounts for that exact public proof. -/
theorem public_witness {s : Pattern} (inRegion : Q s) (w : Witness) (t : Pattern) :
    StepValid env lang s w t ↔
      answer (w,t) ∈ ScopedPremiseCorrespondence.ToTransform.enumerate
        (ScopedPremiseCorrespondence.ToTransform.translate env lang) w.depth (.inl (.step s)) := by
  rw [← returns_iff_enumerated,returns_iff_checked,← checkStep_eq_some_iff]
  exact (congrArg (fun answer => answer = some t) (Inputs.agree_on forward backward inRegion w)).symm.to_iff

theorem public_returns {s : Pattern} (inRegion : Q s) (t : Pattern) :
    (∃ w, Returns (compile env lang) (.inl (.step s)) (answer (w,t))) ↔
      Step env lang s t := by
  refine exists_congr fun w => ?_
  exact (returns_iff_enumerated env lang s t w).trans (public_witness forward backward inRegion w t).symm

theorem public_typed (ok : acceptsBindings lang = true)
    {Γ : List TypeExpr} {ty : TypeExpr}
    {s : Mettapedia.OSLF.Binding.Term (signatureOf (withBindings lang)) Γ ty}
    (canonical : CanonicalObject s) (inRegion : Q (erase s)) (p : Pattern) :
    Step env lang (erase s) p ↔
    (∃ t : Mettapedia.OSLF.Binding.Term (signatureOf (withBindings lang)) Γ ty,
      ((presentation (withBindings lang)).firings (CoreRewrites.label (withBindings lang))).calls.leastModel
        (claim (F := objectFrame (signatureOf (withBindings lang)))
          (includeTerm (noMetas (signatureOf (withBindings lang))) s)
          (includeTerm (noMetas (signatureOf (withBindings lang))) t)) () ∧ erase t = p) :=
  (public_returns forward backward inRegion p).symm.trans (returns_iff_typed env lang ok canonical p)

/-- The same domain of agreement applies to existential and universal
one-step observations. No totality of the proof search is used. -/
theorem public_modal {s : Pattern} (inRegion : Q s) (φ : Pattern → Prop) :
    (derivedDiamond (span (compile env lang)) φ s ↔ ∃ t, Step env lang s t ∧ φ t) ∧
    (derivedForwardBox (span (compile env lang)) φ s ↔ ∀ t, Step env lang s t → φ t) := by
  have same (t : Pattern) : Fixed.Step env lang s t ↔ Step env lang s t :=
    (returns_iff_step env lang s t).symm.trans (public_returns forward backward inRegion t)
  simp only [diamond,forward_box,same,and_self]

#print axioms public_witness
#print axioms public_typed
#print axioms public_modal

end Mettapedia.GSLT.Compilation.Correctness.SyntacticCalls
