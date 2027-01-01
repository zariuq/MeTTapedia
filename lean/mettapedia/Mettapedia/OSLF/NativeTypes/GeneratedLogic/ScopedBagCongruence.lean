module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagAtoms
public import Mettapedia.OSLF.MeTTaIL.ScopedCongruence

/-!
# Scoped congruence at the declared binder

Check how the two variables move through the actual premise frame.
When each is read at its binding spine the call transports the open
body unchanged in both directions. The labels of nested steps retain
the original rule indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.BagNormalForm

def scope (name : String) (body : Pattern) := Pattern.apply name [.lambda none body]

def bindingSlot (process name : String) : List TermParam → Bool
  | [.abstractionNamed _ _ (.arrow (.base input) (.base output))] => input == name && output == process
  | _ => false

def binding (language : LanguageDef.Source) (process name label : String) : Bool :=
  language.terms.all fun r => r.label != label || bindingSlot process name r.params

variable {language : LanguageDef.Source} {bag : GrammarRule} {name label : String}
    {bound : List TypeExpr} {s t : Pattern}

theorem slot_shape {ps : List TermParam} (ok : bindingSlot bag.category name ps) :
    ∃ b x, ps = [.abstractionNamed b x (.arrow (.base name) (.base bag.category))] := by
  unfold bindingSlot at ok
  split at ok
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨_,_,rfl⟩
  · contradiction

theorem scope_body (binds : binding language bag.category name label)
    (ok : Good language bag bound (scope label s)) :
    Good language bag (.base name :: bound) s := by
  obtain ⟨r,hr,head,_,_,args⟩ := hasType_apply_inversion ok.typed
  have shape : bindingSlot bag.category name r.params := by
    simpa [head] using List.all_eq_true.mp binds r hr
  obtain ⟨_,_,eq⟩ := slot_shape (bag := bag) shape
  rw [eq] at args
  cases args with
  | cons _ ty typed _ =>
    simp only [parameterType?,Option.some.injEq] at ty
    subst ty
    cases typed with
    | lambda inner =>
      exact ⟨inner,by simpa [scope,Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList]
        using ok.canonical,by simpa [scope,isObjectPattern,isObjectPatternList] using ok.object⟩

theorem scope_replace (binds : binding language bag.category name label)
    (ok : Good language bag bound (scope label t))
    (inner : Good language bag (.base name :: bound) s) :
    Good language bag bound (scope label s) := by
  obtain ⟨r,hr,head,notBare,cat,_⟩ := hasType_apply_inversion ok.typed
  have shape : bindingSlot bag.category name r.params := by
    simpa [head] using List.all_eq_true.mp binds r hr
  obtain ⟨_,_,eq⟩ := slot_shape (bag := bag) shape
  refine ⟨?_,?_,?_⟩
  · unfold scope
    rw [head,cat]
    apply HasType.constructor hr notBare
    rw [eq]
    exact .cons (by trivial) rfl (.lambda inner.typed) .nil
  · simp [scope,Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList,inner.canonical]
  · simp [scope,isObjectPattern,isObjectPatternList,inner.object]

/-- Passing all the arguments of a unary binder in order is identity
on its open terms, even in a nonempty ambient context. -/
def full : Passage → Bool
  | .apply [_] 1 [.bvar 0] 1 [.bvar 0] _ => true
  | _ => false

private theorem on_spine {p : Passage} (ok : full p) (t : Pattern) : p.act t = some t := by
  unfold full at ok
  split at ok
  · rename_i d outer
    exact Passage.at_spine [d] outer t
  · contradiction

private theorem send_spine {p : Passage} (ok : full p) (f : Frame) (bs : Bindings) (t : Pattern) :
    (f.resolveUse bs p).act t = some t := by
  unfold full at ok
  split at ok
  · rename_i d outer
    exact Passage.at_spine [d] _ t
  · contradiction

def transparent (r : RewriteRule) (p : ScopedStepPremise) (x y : String) : Bool :=
  let frame := Inputs.schematic.start r
  let d := Inputs.schematic.level frame (.scopedStep p)
  frame.address.isSome && full (frame.forward 0 x [] d) && full (frame.backward 1 y [] d)

/-- A unary binding rule that delegates the same open body to its premise. -/
structure Delegates (r : RewriteRule) (label x y : String) (p : ScopedStepPremise) : Prop
    extends InPlace r p x y where
  separate : x ≠ y
  lhs : r.left = scope label (.fvar x)
  rhs : r.right = scope label (.fvar y)
  left : leftByCapture r
  reads : readsByCapture r
  coincident : coincidentDepths (captureSites r) (Inputs.schematic.sites r)
  slot : captureDepth y 0 (captureSites r) = some 1

def delegate (r : RewriteRule) (label x y : String) (p : ScopedStepPremise) : Bool :=
  r.premises == [.scopedStep p] && p.source == .fvar x && p.target == .fvar y &&
  transparent r p x y && x != y && r.left == scope label (.fvar x) && r.right == scope label (.fvar y) &&
  leftByCapture r && readsByCapture r && coincidentDepths (captureSites r) (Inputs.schematic.sites r) &&
  captureDepth y 0 (captureSites r) == some 1

namespace Delegates

variable {r : RewriteRule} {p : ScopedStepPremise} {x y : String} {env : RelationEnv}

theorem checked (ok : delegate r label x y p) : Delegates r label x y p := by
  simp only [delegate,transparent,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨single,source⟩,target⟩,⟨⟨addressed,send⟩,back⟩⟩,ne⟩,lhs⟩,rhs⟩,left⟩,reads⟩,depths⟩,slot⟩ := ok
  exact ⟨⟨single,source,target,addressed,fun bs value => send_spine send _ bs value,
    fun value => on_spine back value⟩,ne,lhs,rhs,left,reads,depths,slot⟩

variable (d : Delegates r label x y p)
include d

theorem parse_source {subject : Pattern} {initial : Bindings}
    (clean : subject.hasCanonicalBinderMetadata)
    (hit : initial ∈ Inputs.schematic.matchLeft r subject) :
    ∃ body, subject = scope label body ∧ initial = [(x,body)] := by
  rw [Fixed.left (.inr d.left) clean,matchRule_eq_matchPattern d.left,d.lhs,scope,
    matchPattern_iff_matchRel] at hit
  cases hit with
  | apply args _ =>
    cases args with
    | cons h tail merged =>
      cases h with
      | lambda inner =>
        cases inner
        cases tail
        simp only [Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList,
          Bool.and_eq_true,Option.isNone_iff_eq_none] at clean
        simp only [mergeBindings,List.foldlM_nil] at merged
        cases merged
        obtain ⟨⟨rfl,_⟩,_⟩ := clean
        exact ⟨_,rfl,rfl⟩

theorem result (s t : Pattern) :
    ruleReduct? r [(y,t),(x,s)] .schematic = some (scope label t) := by
  have supplied : boundResult r [(y,t),(x,s)] := by
    rw [boundResult,d.rhs]
    simp [scope,CaptureBindingSpec.spineOccurrences,CaptureBindingSpec.spineOccurrencesList,Bindings.lookup]
  rw [capturedResult d.coincident d.reads supplied,d.rhs]
  simp [scope,applyBindingsScoped,d.slot,Substitution.liftBVars_zero]

omit d in
def above (x y : String) (i : ℕ) (s t : Pattern) (w : Witness) : Witness :=
  .rule i [(x,s)] [.premiseStep w t [(y,t)] [(y,t),(x,s)]]

theorem invert {subject resultTerm : Pattern} {i : ℕ} {initial final : Bindings} {ws : List Witness}
    (clean : subject.hasCanonicalBinderMetadata)
    (hit : initial ∈ Inputs.schematic.matchLeft r subject)
    (premises : PremisesValid env language (Inputs.schematic.start r) initial r.premises ws final)
    (out : ruleReduct? r final .schematic = some resultTerm) :
    ∃ a b w, subject = scope label a ∧ resultTerm = scope label b ∧ StepValid env language a w b ∧
      Witness.rule i initial ws = above x y i a b w := by
  obtain ⟨a,rfl,rfl⟩ := d.parse_source clean hit
  obtain ⟨w,b,child,rfl,rfl⟩ := (d.toInPlace.premises_iff (s := a)
    (by simp) (by simp [d.separate])).mp premises
  rw [d.result] at out
  cases out
  exact ⟨a,b,w,rfl,rfl,child,rfl⟩

theorem lift {i : ℕ} {w : Witness} (found : language.rewrites[i]? = some r)
    (child : StepValid env language s w t) :
    StepValid env language (scope label s) (above x y i s t w) (scope label t) := by
  refine .rule found ?_ ?_ (d.result s t)
  · apply (Fixed.included d.left _).subset
    rw [matchRule_eq_matchPattern d.left,d.lhs,matchPattern_iff_matchRel]
    exact .apply (.cons (.lambda .fvar) .nil rfl) rfl
  · exact (d.toInPlace.premises_iff (by simp) (by simp [d.separate])).mpr ⟨_,_,child,rfl,rfl⟩

omit d in
theorem labels (i : ℕ) (s t s' t' : Pattern) {w w' : Witness}
    (same : ∀ l : StepLabel, l.admits w = l.admits w') :
    ∀ l : StepLabel, l.admits (above x y i s t w) = l.admits (above x y i s' t' w') := by
  intro l
  cases l <;> simp [above,StepLabel.admits,ruleOf,premiseStepsList,premiseSteps,same]

end Delegates
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags
