module

public import Mettapedia.OSLF.MeTTaIL.LinearReading
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
public import Mettapedia.OSLF.MeTTaIL.FixedInputAgreement
public import Mettapedia.OSLF.MeTTaIL.Complete.Predecessors

/-!
# When the first pass computes the declared equality

For an unconditional law that reads both ways by capture, linearity of
each input eliminates every comparison of repeated values. This covers
open subjects with arbitrary binder labels. An equation can use binders
as long as both orientations keep every required dependency in scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match ScopedEquationExecution

/-- Each side can serve as the pattern of an ordinary one-way rewrite. -/
def LinearEquations (l : LanguageDef.Source) : Prop :=
  ∀ e ∈ l.equations, e.premises = [] ∧ ∀ d : Orientation,
    readsOriented e d = true ∧ (orientedRule e d).left.freeFvarNames.Nodup

namespace EquationClosure

theorem ordinary_linear {e : Equation} {d : Orientation}
    (read : readsOriented e d = true) (linear : (orientedRule e d).left.freeFvarNames.Nodup)
    (s : Pattern) :
    ordinary .schematic (orientedRule e d).left s = ordinary .literal (orientedRule e d).left s := by
  let r := {orientedRule e d with bindings := none}
  have plain : leftByCapture r := (readsOriented_parts read).2.1
  have same := MatchedOccurrences.identical (r := r) (s := s) (.inr plain) (.inr linear) .schematic
  rwa [matchRule_eq_matchPattern plain] at same

theorem instance_linear {env : Engine.RelationEnv} {l : LanguageDef.Source} {T U : Theory}
    {e : Equation} (empty : e.premises = []) (d : Orientation)
    (read : readsOriented e d = true) (linear : (orientedRule e d).left.freeFvarNames.Nodup)
    {k : Nat} {s t : Pattern} (ok : Instance .schematic env l T e d k s t) :
    Instance .literal env l U e d k s t := by
  have raw := readsRaw_of_readsOriented read
  unfold Instance at ok ⊢
  simp only [orientedRule_premises, empty, raw, ite_true] at ok ⊢
  obtain ⟨_, bs, hit, _, _, valid, out⟩ := ok
  cases valid
  rw [ordinary_linear read linear] at hit
  exact ⟨read,bs,hit,[],_,.equationalNil _, (plain_output .schematic read bs).symm.trans out⟩

end EquationClosure

/-- Agreement for the least congruence, including all contextual and
structural instances, on subjects with no formation restriction. -/
theorem LinearEquations.iff_onePass {l : LanguageDef.Source} (linear : LinearEquations l)
    {env : Engine.RelationEnv} {s t : Pattern} :
    Equivalent env l s t ↔ OnePass.Equivalent env l s t := by
  have empty : UnconditionalEquations l := fun e m => (linear e m).1
  refine ⟨?_,literal_inclusion env l empty⟩
  unfold Equivalent
  rw [equivalentSetoid_unconditional env l empty]
  change _ → (OnePass.equivalentSetoid env l).r s t
  rw [← first_layer]
  intro related
  refine Relation.EqvGen.mono ?_ _ _ related
  rintro _ _ ⟨c,h | ⟨e,mem,d,k,ok⟩⟩
  · exact .apply c (.inl h)
  · obtain ⟨read,once⟩ := (linear e mem).2 d
    exact .apply c (.inr ⟨e,mem,d,k,EquationClosure.instance_linear (empty e mem) d read once ok⟩)

#print axioms LinearEquations.iff_onePass

end Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-! ## First-order equations, up to binder names

A first-order pattern is built from metavariables, bound indices and constructor applications, with no binder and
no collection. The declared reading of an unconditional law compares the repeated metavariables of a subject up to
the names of its binders (`Frame.agrees`), where the literal reading compares them by syntax. For first-order laws
the two readings differ only by those names: erasing the binder names of a subject turns every declared match into a
literal one (`ordinary_erase`), every declared instance into a literal instance (`instance_erase`), and so the
declared equality of a language whose laws are all first-order is, after erasure, contained in the literal one
(`equivalent_erase`). On subjects that carry no binder names, such as closed first-order terms, the two equalities
agree (`equivalent_iff_onePass_of_canonical`): there the first pass computes the declared equality without the
linearity that `LinearEquations` asks for.

Nonlinear laws are covered: a repeated metavariable compares the erased values, and erasure keeps the first value.

The same facts serve rewrite rules: an undeclared first-order rule matches a subject without binder names exactly as
the literal matcher does (`matchLeft_canonical`), and its reduct is plain instantiation (`moved_firstOrder`), which
commutes with erasure (`applyBindings_erase`). -/

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open ScopedEquationExecution (Orientation orientedRule orientedRule_premises)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance)

/-! ### First-order patterns -/

mutual
/-- **A first-order pattern**: metavariables, bound indices and constructor applications of first-order patterns. -/
def firstOrder : Pattern → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .apply _ arguments => firstOrderList arguments
  | .lambda _ _ => false
  | .multiLambda _ _ _ => false
  | .subst _ _ => false
  | .collection _ _ _ => false
termination_by structural pattern => pattern

def firstOrderList : List Pattern → Bool
  | [] => true
  | pattern :: patterns => firstOrder pattern && firstOrderList patterns
termination_by structural patterns => patterns
end

/-- A constructor application of metavariables and bound indices is first order. -/
example : firstOrder (.apply "Pair" [.fvar "x", .bvar 0, .apply "Zero" []]) = true := by decide
/-- A binder is not. -/
example : firstOrder (.apply "Pair" [.fvar "x", .lambda none (.bvar 0)]) = false := by decide
/-- Nor is a collection. -/
example : firstOrder (.collection .hashBag [.fvar "x"] none) = false := by decide

mutual
theorem binderFree_of_firstOrder : ∀ {pattern : Pattern}, firstOrder pattern = true → binderFree pattern = true
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .apply _ arguments, first => by
    simp only [firstOrder] at first
    simp only [binderFree]
    exact binderFreeList_of_firstOrderList first
  | .lambda _ _, first => by simp [firstOrder] at first
  | .multiLambda _ _ _, first => by simp [firstOrder] at first
  | .subst _ _, first => by simp [firstOrder] at first
  | .collection _ _ _, first => by simp [firstOrder] at first
termination_by structural pattern => pattern

theorem binderFreeList_of_firstOrderList : ∀ {patterns : List Pattern},
    firstOrderList patterns = true → binderFreeList patterns = true
  | [], _ => rfl
  | _ :: _, first => by
    simp only [firstOrderList, Bool.and_eq_true] at first
    simp only [binderFreeList, Bool.and_eq_true]
    exact ⟨binderFree_of_firstOrder first.1, binderFreeList_of_firstOrderList first.2⟩
termination_by structural patterns => patterns
end

/-! ### Erasing binder names -/

/-- Erase the binder names of every value of a binding list. -/
def eraseBindings (bindings : Bindings) : Bindings :=
  bindings.map fun binding => (binding.1, binding.2.eraseBinderMetadata)

theorem find_erase (bindings : Bindings) (name : String) :
    (eraseBindings bindings).find? (·.1 == name) =
      (bindings.find? (·.1 == name)).map fun binding => (binding.1, binding.2.eraseBinderMetadata) := by
  simp only [eraseBindings, List.find?_map]
  rfl

theorem mergeBindingsWith_cons (equivalent : Pattern → Pattern → Bool) (head : Bindings) (name : String)
    (value : Pattern) (tail : Bindings) :
    mergeBindingsWith equivalent head ((name, value) :: tail) =
      (match head.find? (fun binding : String × Pattern => binding.1 == name) with
        | none => some ((name, value) :: head)
        | some (_, existing) => if equivalent existing value then some head else none).bind
        fun merged => mergeBindingsWith equivalent merged tail := rfl

/-- **Merging commutes with erasure**: comparing values up to binder names and erasing afterwards is comparing the
erased values by syntax. -/
theorem merge_erase : ∀ (tail head : Bindings),
    (mergeBindingsWith Frame.agrees head tail).map eraseBindings =
      mergeBindingsWith (· == ·) (eraseBindings head) (eraseBindings tail)
  | [], _ => rfl
  | (name, value) :: tail, head => by
    rw [mergeBindingsWith_cons, show eraseBindings ((name, value) :: tail) =
      (name, value.eraseBinderMetadata) :: eraseBindings tail from rfl, mergeBindingsWith_cons, find_erase]
    cases found : head.find? (·.1 == name) with
    | none =>
      simp only [Option.map_none, Option.bind_some]
      exact merge_erase tail ((name, value) :: head)
    | some entry =>
      obtain ⟨other, existing⟩ := entry
      simp only [Option.map_some]
      cases agree : Frame.agrees existing value with
      | false =>
        have differ : (existing.eraseBinderMetadata == value.eraseBinderMetadata) = false := agree
        simp only [differ, Bool.false_eq_true, ite_false, Option.bind_none, Option.map_none]
      | true =>
        have same : (existing.eraseBinderMetadata == value.eraseBinderMetadata) = true := agree
        simp only [same, ite_true, Option.bind_some]
        exact merge_erase tail head

/-! ### Matching -/

mutual
/-- **Matching a first-order pattern commutes with erasure**, for a reading that reads every value at depth zero
unchanged. -/
theorem matching_erase {reading : OccurrenceReading} (reads : ∀ name path value, reading name path 0 value = some value) :
    ∀ (pattern : Pattern), firstOrder pattern = true → ∀ (path : List Nat) (subject : Pattern),
      (matchPatternReading Frame.agrees reading path 0 pattern subject).map eraseBindings =
        matchPatternReading (· == ·) identityReading path 0 pattern subject.eraseBinderMetadata
  | .fvar name, _, path, subject => by
    simp [matchPatternReading, readBinding, reads, eraseBindings, identityReading]
  | .bvar index, _, path, subject => by
    cases subject <;> simp only [matchPatternReading, Pattern.eraseBinderMetadata, List.map_nil]
    split <;> rfl
  | .apply label patterns, first, path, subject => by
    simp only [firstOrder] at first
    cases subject with
    | apply other terms =>
      simp only [matchPatternReading, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map,
        List.length_map]
      by_cases same : (label == other && patterns.length == terms.length) = true
      · simp only [same, ite_true]
        exact args_erase reads patterns first path 0 terms
      · simp only [same, Bool.false_eq_true, ite_false, List.map_nil]
    | _ => simp [matchPatternReading, Pattern.eraseBinderMetadata]
  | .lambda _ _, first, _, _ => by simp [firstOrder] at first
  | .multiLambda _ _ _, first, _, _ => by simp [firstOrder] at first
  | .subst _ _, first, _, _ => by simp [firstOrder] at first
  | .collection _ _ _, first, _, _ => by simp [firstOrder] at first
termination_by structural pattern => pattern

theorem args_erase {reading : OccurrenceReading} (reads : ∀ name path value, reading name path 0 value = some value) :
    ∀ (patterns : List Pattern), firstOrderList patterns = true →
      ∀ (path : List Nat) (index : Nat) (terms : List Pattern),
        (matchArgsReading Frame.agrees reading path 0 index patterns terms).map eraseBindings =
          matchArgsReading (· == ·) identityReading path 0 index patterns (terms.map Pattern.eraseBinderMetadata)
  | [], _, _, _, [] => rfl
  | [], _, _, _, _ :: _ => rfl
  | _ :: _, _, _, _, [] => rfl
  | pattern :: patterns, first, path, index, term :: terms => by
    simp only [firstOrderList, Bool.and_eq_true] at first
    simp only [matchArgsReading, List.map_cons]
    rw [← matching_erase reads pattern first.1 (path ++ [index]) term,
      ← args_erase reads patterns first.2 path (index + 1) terms]
    simp only [List.map_flatMap, List.flatMap_map, List.map_filterMap, List.filterMap_map, Function.comp_def,
      merge_erase]
termination_by structural patterns => patterns
end

/-- At depth zero, the binding site of a first-order pattern reads every value unchanged. -/
theorem atBinding_firstOrder {pattern : Pattern} (first : firstOrder pattern = true) (name : String)
    (path : List Nat) (value : Pattern) : Inputs.atBinding pattern name path 0 value = some value := by
  have depth : (captureDepth name 0 pattern).getD 0 = 0 := by
    cases found : captureDepth name 0 pattern with
    | none => rfl
    | some k => exact captureDepth_of_binderFree name 0 pattern (binderFree_of_firstOrder first) k found
  simp [Inputs.atBinding, depth, moveBVars, Substitution.liftBVars_zero]

/-- **The declared reading of a first-order pattern is the literal one on erased subjects.** -/
theorem ordinary_erase {pattern : Pattern} (first : firstOrder pattern = true) (subject : Pattern) :
    (EquationClosure.ordinary .schematic pattern subject).map eraseBindings =
      matchPattern pattern subject.eraseBinderMetadata := by
  rw [← matchPatternReading_identity [] 0 pattern]
  exact matching_erase (atBinding_firstOrder first) pattern first [] subject

mutual
/-- **Matching a first-order pattern depends on its reading only at depth zero.** -/
theorem matching_reading {equivalent : Pattern → Pattern → Bool} {first second : OccurrenceReading}
    (agree : ∀ name path value, first name path 0 value = second name path 0 value) :
    ∀ (pattern : Pattern), firstOrder pattern = true → ∀ (path : List Nat) (subject : Pattern),
      matchPatternReading equivalent first path 0 pattern subject =
        matchPatternReading equivalent second path 0 pattern subject
  | .fvar name, _, path, subject => by simp only [matchPatternReading, readBinding, agree]
  | .bvar _, _, _, subject => by cases subject <;> rfl
  | .apply label patterns, firstOrdered, path, subject => by
    simp only [firstOrder] at firstOrdered
    cases subject with
    | apply other terms =>
      simp only [matchPatternReading]
      rw [args_reading agree patterns firstOrdered path 0 terms]
    | _ => rfl
  | .lambda _ _, firstOrdered, _, _ => by simp [firstOrder] at firstOrdered
  | .multiLambda _ _ _, firstOrdered, _, _ => by simp [firstOrder] at firstOrdered
  | .subst _ _, firstOrdered, _, _ => by simp [firstOrder] at firstOrdered
  | .collection _ _ _, firstOrdered, _, _ => by simp [firstOrder] at firstOrdered
termination_by structural pattern => pattern

theorem args_reading {equivalent : Pattern → Pattern → Bool} {first second : OccurrenceReading}
    (agree : ∀ name path value, first name path 0 value = second name path 0 value) :
    ∀ (patterns : List Pattern), firstOrderList patterns = true →
      ∀ (path : List Nat) (index : Nat) (terms : List Pattern),
        matchArgsReading equivalent first path 0 index patterns terms =
          matchArgsReading equivalent second path 0 index patterns terms
  | [], _, _, _, [] => rfl
  | [], _, _, _, _ :: _ => rfl
  | _ :: _, _, _, _, [] => rfl
  | pattern :: patterns, firstOrdered, path, index, term :: terms => by
    simp only [firstOrderList, Bool.and_eq_true] at firstOrdered
    simp only [matchArgsReading]
    rw [matching_reading agree pattern firstOrdered.1 (path ++ [index]) term,
      args_reading agree patterns firstOrdered.2 path (index + 1) terms]
termination_by structural patterns => patterns
end

theorem leftValue_undeclared {rule : RewriteRule} (undeclared : rule.bindings = none) :
    Inputs.schematic.leftValue rule = Inputs.atBinding rule.left := by
  simp [Inputs.leftValue, undeclared]

/-- **The declared match of an undeclared first-order rule is the literal match of the erased subject**, after
erasure. -/
theorem matchLeft_erase {rule : RewriteRule} (undeclared : rule.bindings = none)
    (first : firstOrder rule.left = true) (subject : Pattern) :
    (Inputs.schematic.matchLeft rule subject).map eraseBindings = matchPattern rule.left subject.eraseBinderMetadata := by
  change (matchPatternReading Frame.agrees (Inputs.schematic.leftValue rule) [] 0 rule.left subject).map
    eraseBindings = _
  rw [leftValue_undeclared undeclared, ← matchPatternReading_identity [] 0 rule.left]
  exact matching_erase (atBinding_firstOrder first) rule.left first [] subject

/-- **On a subject without binder names, the declared match of an undeclared first-order rule is the literal
match.** -/
theorem matchLeft_canonical {rule : RewriteRule} (undeclared : rule.bindings = none)
    (first : firstOrder rule.left = true) {subject : Pattern}
    (clean : subject.hasCanonicalBinderMetadata = true) :
    Inputs.schematic.matchLeft rule subject = matchPattern rule.left subject := by
  change matchPatternReading Frame.agrees (Inputs.schematic.leftValue rule) [] 0 rule.left subject = _
  rw [leftValue_undeclared undeclared, (Canonical.matching (Fixed.at_binding rule.left) [] 0 rule.left subject clean).agree,
    matching_reading (second := identityReading) (atBinding_firstOrder first) rule.left first [] subject,
    matchPatternReading_identity]

/-! ### Instantiating -/

mutual
/-- **Instantiating a first-order pattern commutes with erasure.** -/
theorem scoped_erase (sites : Pattern) (bindings : Bindings) : ∀ (pattern : Pattern), firstOrder pattern = true →
    (applyBindingsScoped sites bindings 0 pattern).eraseBinderMetadata =
      applyBindingsScoped sites (eraseBindings bindings) 0 pattern
  | .fvar name, _ => by
    simp only [applyBindingsScoped]
    rw [find_erase]
    cases found : bindings.find? (·.1 == name) with
    | none => rfl
    | some entry =>
      obtain ⟨other, value⟩ := entry
      cases captureDepth name 0 sites <;> simp [Substitution.liftBVars_zero]
  | .bvar _, _ => rfl
  | .apply label patterns, first => by
    simp only [firstOrder] at first
    simp only [applyBindingsScoped, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map]
    rw [scopedList_erase sites bindings patterns first]
  | .lambda _ _, first => by simp [firstOrder] at first
  | .multiLambda _ _ _, first => by simp [firstOrder] at first
  | .subst _ _, first => by simp [firstOrder] at first
  | .collection _ _ _, first => by simp [firstOrder] at first
termination_by structural pattern => pattern

theorem scopedList_erase (sites : Pattern) (bindings : Bindings) : ∀ (patterns : List Pattern),
    firstOrderList patterns = true →
      (applyBindingsScopedList sites bindings 0 patterns).map Pattern.eraseBinderMetadata =
        applyBindingsScopedList sites (eraseBindings bindings) 0 patterns
  | [], _ => rfl
  | pattern :: patterns, first => by
    simp only [firstOrderList, Bool.and_eq_true] at first
    simp only [applyBindingsScopedList, List.map_cons]
    rw [scoped_erase sites bindings pattern first.1, scopedList_erase sites bindings patterns first.2]
termination_by structural patterns => patterns
end

mutual
/-- **Plain instantiation of a first-order pattern commutes with erasure.** -/
theorem applyBindings_erase (bindings : Bindings) : ∀ (pattern : Pattern), firstOrder pattern = true →
    (applyBindings bindings pattern).eraseBinderMetadata = applyBindings (eraseBindings bindings) pattern
  | .fvar name, _ => by
    simp only [applyBindings]
    rw [find_erase]
    cases bindings.find? (·.1 == name) with
    | none => rfl
    | some entry => rfl
  | .bvar _, _ => by simp only [applyBindings, Pattern.eraseBinderMetadata]
  | .apply label patterns, first => by
    simp only [firstOrder] at first
    simp only [applyBindings, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map]
    rw [applyBindingsList_erase bindings patterns first]
  | .lambda _ _, first => by simp [firstOrder] at first
  | .multiLambda _ _ _, first => by simp [firstOrder] at first
  | .subst _ _, first => by simp [firstOrder] at first
  | .collection _ _ _, first => by simp [firstOrder] at first
termination_by structural pattern => pattern

theorem applyBindingsList_erase (bindings : Bindings) : ∀ (patterns : List Pattern),
    firstOrderList patterns = true →
      (patterns.map (applyBindings bindings)).map Pattern.eraseBinderMetadata =
        patterns.map (applyBindings (eraseBindings bindings))
  | [], _ => rfl
  | pattern :: patterns, first => by
    simp only [firstOrderList, Bool.and_eq_true] at first
    simp only [List.map_cons]
    rw [applyBindings_erase bindings pattern first.1, applyBindingsList_erase bindings patterns first.2]
termination_by structural patterns => patterns
end

mutual
/-- **Instantiating a first-order pattern by the capture convention, at sites without binders, is plain
instantiation.** -/
theorem moved_firstOrder {sites : Pattern} (free : binderFree sites = true) (bindings : Bindings) :
    ∀ (pattern : Pattern), firstOrder pattern = true →
      applyBindingsMoved? sites bindings 0 pattern = some (applyBindings bindings pattern)
  | .fvar name, _ => by
    simp only [applyBindingsMoved?, applyBindings]
    cases bindings.find? (·.1 == name) with
    | none => rfl
    | some entry =>
      obtain ⟨_, value⟩ := entry
      cases depth : captureDepth name 0 sites with
      | none => rfl
      | some k =>
        obtain rfl := captureDepth_of_binderFree name 0 sites free k depth
        simp [moveBVars, Substitution.liftBVars_zero]
  | .bvar _, _ => by simp only [applyBindingsMoved?, applyBindings]
  | .apply label patterns, first => by
    simp only [firstOrder] at first
    simp only [applyBindingsMoved?, applyBindings, movedList_firstOrder free bindings patterns first, Option.map_some]
  | .lambda _ _, first => by simp [firstOrder] at first
  | .multiLambda _ _ _, first => by simp [firstOrder] at first
  | .subst _ _, first => by simp [firstOrder] at first
  | .collection _ _ _, first => by simp [firstOrder] at first
termination_by structural pattern => pattern

theorem movedList_firstOrder {sites : Pattern} (free : binderFree sites = true) (bindings : Bindings) :
    ∀ (patterns : List Pattern), firstOrderList patterns = true →
      applyBindingsMovedList? sites bindings 0 patterns = some (patterns.map (applyBindings bindings))
  | [], _ => rfl
  | pattern :: patterns, first => by
    simp only [firstOrderList, Bool.and_eq_true] at first
    simp only [applyBindingsMovedList?, moved_firstOrder free bindings pattern first.1,
      movedList_firstOrder free bindings patterns first.2, Option.bind_some, Option.map_some, List.map_cons]
termination_by structural patterns => patterns
end

/-! ### Instances and the declared equality -/

/-- **A declared instance of an unconditional first-order law, erased, is a literal instance.** -/
theorem instance_erase {env : Engine.RelationEnv} {l : LanguageDef.Source} {T U : EquationClosure.Theory}
    {e : Equation} (empty : e.premises = []) (d : Orientation) (read : readsOriented e d = true)
    (left : firstOrder (orientedRule e d).left = true) (right : firstOrder (orientedRule e d).right = true)
    {k : Nat} {s t : Pattern} (ok : EquationClosure.Instance .schematic env l T e d k s t) :
    EquationClosure.Instance .literal env l U e d k s.eraseBinderMetadata t.eraseBinderMetadata := by
  have raw := readsRaw_of_readsOriented read
  unfold EquationClosure.Instance at ok ⊢
  simp only [orientedRule_premises, empty, raw, ite_true] at ok ⊢
  obtain ⟨_, bs, hit, _, _, valid, out⟩ := ok
  cases valid
  refine ⟨read, eraseBindings bs, ?_, [], _, .equationalNil _, ?_⟩
  · change eraseBindings bs ∈ matchPattern (orientedRule e d).left s.eraseBinderMetadata
    rw [← ordinary_erase left s]
    exact List.mem_map_of_mem hit
  · have computed : some (applyBindingsScoped (captureSitesOf (orientedRule e d).left []) bs 0
        (orientedRule e d).right) = some t := (EquationClosure.plain_output .schematic read bs).symm.trans out
    cases Option.some.inj computed
    change some (applyBindingsScoped (captureSitesOf (orientedRule e d).left []) (eraseBindings bs) 0
      (orientedRule e d).right) = some _
    rw [scoped_erase _ _ _ right]

/-- The equations of a language are unconditional, read both ways by capture, and have first-order sides. -/
def FirstOrderEquations (l : LanguageDef.Source) : Prop :=
  ∀ e ∈ l.equations, e.premises = [] ∧ firstOrder e.left = true ∧ firstOrder e.right = true ∧
    ∀ d : Orientation, readsOriented e d = true

/-- **The declared equality of first-order equations is literal equality of the erased terms.** -/
theorem equivalent_erase {l : LanguageDef.Source} (laws : FirstOrderEquations l)
    (underived : ∀ s t, ¬ DerivedInstance l s t) {env : Engine.RelationEnv} {s t : Pattern}
    (related : Equivalent env l s t) :
    OnePass.Equivalent env l s.eraseBinderMetadata t.eraseBinderMetadata := by
  have empty : UnconditionalEquations l := fun e m => (laws e m).1
  unfold Equivalent at related
  rw [equivalentSetoid_unconditional env l empty] at related
  change Relation.EqvGen (EquationClosure.Edge .schematic env l (EquationClosure.level .schematic env l 0)) s t
    at related
  have literal : (EquationClosure.level .literal env l 1).r s.eraseBinderMetadata t.eraseBinderMetadata := by
    change Relation.EqvGen (EquationClosure.Edge .literal env l (EquationClosure.level .literal env l 0)) _ _
    induction related with
    | rel a b edge =>
      obtain ⟨c, derived | ⟨e, mem, d, k, ok⟩⟩ := edge
      · exact absurd derived (underived _ _)
      · obtain ⟨premises, first, second, reads⟩ := laws e mem
        have left : firstOrder (orientedRule e d).left = true := by cases d <;> assumption
        have right : firstOrder (orientedRule e d).right = true := by cases d <;> assumption
        rw [Complete.Predecessors.fill_erase, Complete.Predecessors.fill_erase]
        exact Relation.EqvGen.rel _ _ (.apply (Complete.Predecessors.eraseContext c)
          (.inr ⟨e, mem, d, k, instance_erase premises d (reads d) left right ok⟩))
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ recurse => exact Relation.EqvGen.symm _ _ recurse
    | trans a b c _ _ first second => exact Relation.EqvGen.trans _ _ _ first second
  rw [first_layer] at literal
  exact literal

/-- **On subjects without binder names the declared and literal equalities of first-order equations agree.** -/
theorem equivalent_iff_onePass_of_canonical {l : LanguageDef.Source} (laws : FirstOrderEquations l)
    (underived : ∀ s t, ¬ DerivedInstance l s t) {env : Engine.RelationEnv} {s t : Pattern}
    (source : s.hasCanonicalBinderMetadata = true) (target : t.hasCanonicalBinderMetadata = true) :
    Equivalent env l s t ↔ OnePass.Equivalent env l s t := by
  refine ⟨fun related => ?_, literal_inclusion env l fun e m => (laws e m).1⟩
  have erased := equivalent_erase laws underived related
  rwa [Pattern.eraseBinderMetadata_eq_self_of_canonical source,
    Pattern.eraseBinderMetadata_eq_self_of_canonical target] at erased

#print axioms merge_erase
#print axioms ordinary_erase
#print axioms instance_erase
#print axioms equivalent_erase
#print axioms equivalent_iff_onePass_of_canonical

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
