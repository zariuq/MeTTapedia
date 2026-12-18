module

public import Mettapedia.GSLT.Compilation.Correctness.BinderProjection
public import Mettapedia.OSLF.MeTTaIL.GeneralEquationCanonicalBinding

/-!
# Occurrence addresses under binder projection

The site and ordered argument list of a contextual variable determine
the action of the rule. The projection acts inside the arguments too.
It does not infer a new argument list from the anonymous binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open DeclaredInstantiation (firstOccurrence? firstOccurrenceList? bindingArguments?)
open GeneralEquationCanonicalTemplates (normalizeRule occurrenceDeclared_normalizeRule)

mutual
@[simp] theorem capture (x : String) (d : Nat) : ∀ t : Pattern,
    captureDepth x d (eraseBinderMetadata t) = captureDepth x d t
  | .fvar _ | .bvar _ => rfl
  | .apply _ ts => captureList x d ts
  | .lambda _ t => capture x (d+1) t
  | .multiLambda n _ t => capture x (d+n) t
  | .subst b v => by simp only [eraseBinderMetadata,captureDepth,capture x _ b,capture x _ v]
  | .collection _ ts _ => by simp only [eraseBinderMetadata,captureDepth,captureList x d ts]

theorem captureList (x : String) (d : Nat) : ∀ ts,
    captureDepthList x d (Pattern.eraseBinderMetadataList ts) = captureDepthList x d ts
  | [] => rfl
  | t :: ts => by simp only [Pattern.eraseBinderMetadataList,captureDepthList,capture x _ t,captureList x d ts]
end

mutual
@[simp] theorem first (x : String) : ∀ t : Pattern,
    firstOccurrence? x t.eraseBinderMetadata = firstOccurrence? x t
  | .bvar _ | .fvar _ => rfl
  | .apply _ ts => firstList x 0 ts
  | .lambda _ t | .multiLambda _ _ t => by simp only [eraseBinderMetadata,firstOccurrence?,first x t]
  | .subst b v => by simp only [eraseBinderMetadata,firstOccurrence?,first x b,first x v]
  | .collection _ ts _ => by
    simp only [eraseBinderMetadata,firstOccurrence?,firstList x _ ts]
    rw [Pattern.eraseBinderMetadataList_eq_map,List.length_map]

theorem firstList (x : String) (i : Nat) : ∀ ts,
    firstOccurrenceList? x i (Pattern.eraseBinderMetadataList ts) = firstOccurrenceList? x i ts
  | [] => rfl
  | t :: ts => by
    simp only [Pattern.eraseBinderMetadataList,firstOccurrenceList?,first x t,firstList x _ ts]
end

/-- Only notation in the arguments changes. In particular a diagonal
spine, an omitted parameter and an explicit empty spine stay distinct. -/
def useAt (o : MetavariableOccurrence) : MetavariableOccurrence :=
  {o with arguments := o.arguments.map eraseBinderMetadata}

def spec (b : RuleBindingSpec) : RuleBindingSpec :=
  {b with occurrences := b.occurrences.map useAt}

def rule (r : RewriteRule) : RewriteRule :=
  {r.eraseBinderMetadata with bindings := r.bindings.map spec}

theorem premise_eq (p : Premise) :
    p.eraseBinderMetadata = GeneralEquationCanonicalTemplates.normalizePremise p := by
  induction p with
  | forAll _ _ _ ih => rw [Premise.eraseBinderMetadata,GeneralEquationCanonicalTemplates.normalizePremise,ih]
  | _ => rfl

theorem rule_eq (r : RewriteRule) : r.eraseBinderMetadata = normalizeRule r := by
  simp only [RewriteRule.eraseBinderMetadata,normalizeRule,funext premise_eq]

@[simp] theorem declared (r : RewriteRule) (o : MetavariableOccurrence) :
    occurrenceDeclared (rule r) o = occurrenceDeclared r o := by
  rw [← occurrenceDeclared_normalizeRule r o, ← rule_eq]
  have no (s : RewriteRule) (b : Option RuleBindingSpec) :
      occurrenceDeclared {s with bindings := b} o = occurrenceDeclared s o := by
    unfold occurrenceDeclared
    cases o.site <;> rfl
  exact no _ _

theorem arguments (r : RewriteRule) (b : RuleBindingSpec) (x : String)
    (site : RulePatternSite) (path : List Nat) :
    arguments? (rule r) (spec b) x site path =
      (arguments? r b x site path).map (List.map eraseBinderMetadata) := by
  have dep : dependencies? (spec b) x = dependencies? b x := rfl
  simp only [arguments?,dep,declared,Option.bind_eq_bind]
  cases dependencies? b x with
  | none => rfl
  | some ds =>
    simp only [Option.bind_some]
    cases (guard (occurrenceDeclared r ⟨x,site,path,[]⟩ = true) : Option Unit) with
    | none => rfl
    | some u =>
      simp only [Option.bind_some,spec,List.filter_map,Function.comp_def,useAt]
      generalize b.occurrences.filter _ = os
      cases os with
      | nil => simp only [List.map_nil]; split <;> rfl
      | cons o tail =>
        cases tail with
        | nil =>
          have same : occurrenceDeclared r (useAt o) = occurrenceDeclared r o := rfl
          simp only [List.map_cons,List.map_nil,same,
            show (useAt o).arguments.length = o.arguments.length from List.length_map eraseBinderMetadata]
          split <;> rfl
        | cons => rfl

theorem binding (r : RewriteRule) (b : RuleBindingSpec) (d : Nat) (x : String) :
    bindingArguments? (rule r) (spec b) d x =
      (bindingArguments? r b d x).map (List.map eraseBinderMetadata) := by
  have left : (rule r).left = r.left.eraseBinderMetadata := rfl
  simp only [bindingArguments?,left,first]
  cases firstOccurrence? x r.left with
  | none => simp [CaptureBindingSpec.captureSpine,List.map_map,Function.comp_def,eraseBinderMetadata]
  | some p => exact arguments ..

@[simp] theorem implicit (r : RewriteRule) (b : RuleBindingSpec) (x : String) :
    implicitCapture (rule r) (spec b) x = implicitCapture r b x := by
  simp only [implicitCapture,spec,rule,RewriteRule.eraseBinderMetadata,List.any_map,
    Function.comp_def,useAt]

#print axioms arguments
#print axioms binding

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
