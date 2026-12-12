module

public import Mettapedia.GSLT.LanguageDef.DeclaredOccurrences
public import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck
public import Mettapedia.OSLF.MeTTaIL.ReferenceMatching

/-! # When a declared pattern can use the plain left matcher

A metavariable can name all its enclosing binders in any order. If each
occurrence reads it at the binding depth through that same permutation,
recovering and reinstantiating the contextual value returns the encountered
subterm. The right side can still use a different permutation.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Uniform.DirectLeftMatching
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences SpineOccurrence)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (arguments? dependencies? arguments?_length)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bindingArguments?)
open Mettapedia.GSLT.LanguageDef.DeclaredOccurrences (recoverValue?_permutation length_of_perm_range)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck (boundSpine? boundSpine?_eq_some)

def directAt (r : RewriteRule) (spec : RuleBindingSpec) (e : SpineOccurrence) : Bool :=
  let name := e.occurrence.name
  match arguments? r spec name .left e.occurrence.path with
  | none => false
  | some args =>
    match boundSpine? args with
    | none => false
    | some indices =>
      decide (captureDepth name 0 r.left = some e.depth ∧
        bindingArguments? r spec e.depth name = some args ∧ indices.Perm (List.range e.depth))

def admits (r : RewriteRule) : Bool :=
  match r.bindings with
  | none => leftByCapture r
  | some spec => (spineOccurrences (leftCapture r) .left [] 0 r.left).all (directAt r spec)

private theorem read_direct {r : RewriteRule} {spec : RuleBindingSpec} {e : SpineOccurrence}
    (ok : directAt r spec e = true) (value : Pattern) :
    declaredReading r spec e.occurrence.name e.occurrence.path e.depth value = some value := by
  cases supplied : arguments? r spec e.occurrence.name .left e.occurrence.path with
  | none => simp [directAt,supplied] at ok
  | some args =>
    cases spine : boundSpine? args with
    | none => simp [directAt,supplied,spine] at ok
    | some indices =>
      simp only [directAt,supplied,spine,decide_eq_true_eq] at ok
      obtain ⟨depth,binding,perm⟩ := ok
      obtain rfl := boundSpine?_eq_some spine
      obtain ⟨deps,declared,arity⟩ := arguments?_length supplied
      have count : deps.length = e.depth := by simpa [length_of_perm_range perm] using arity.symm
      exact declaredReading_alike_binding declared supplied depth binding
        (recoverValue?_permutation perm count ((Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)))

/-- A direct left matcher agrees on the whole ordered binding list, including
failure and all alternatives, for every source term. -/
theorem matchRule_eq_matchPattern {r : RewriteRule} (ok : admits r = true) (s : Pattern) :
    matchRule r s = matchPattern r.left s := by
  cases declared : r.bindings with
  | none =>
    exact Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule_eq_matchPattern (by simpa [admits,declared] using ok) s
  | some spec =>
    simp only [admits,declared,List.all_eq_true] at ok
    unfold matchRule
    rw [← matchPatternReading_identity [] 0]
    apply matchPatternReading_congr _ (leftCapture r) .left
    intro e mem value
    simpa [ruleReading,declared,identityReading] using read_direct (ok e mem) value

end Mettapedia.GSLT.Compilation.Uniform.DirectLeftMatching
