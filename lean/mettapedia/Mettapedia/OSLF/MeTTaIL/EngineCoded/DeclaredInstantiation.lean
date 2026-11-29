import Mettapedia.OSLF.MeTTaIL.EngineCoded.RuleApplication
import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-!
# Instantiation under a binding declaration computed on codes

Substituting by a fixed assignment is a map of the bound variables (`substitute_lift_eq_bvarMap`), so it is
computable on codes when the codes of the assignment's images are (`substitute_computable`). The assignments an
occurrence reads, the inverse spine of a binding occurrence (`RuleBinding.recoveryAssignment`) and an occurrence's
arguments (`RuleBinding.occurrenceAssignment`), are such assignments. So reading a value's body at its binding
occurrence, the value at another occurrence, instantiating a fixed pattern under a declaration
(`DeclaredInstantiation.instantiate?`), and the reduct of a fixed rule (`ReferenceStep.ruleReduct?`) are computable
on codes as functions of the bindings (`ruleReduct?_computable`).
-/

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.RuleBinding (recoveryAssignment occurrenceAssignment variableSpine? arguments?)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute lift Assignment substituteList_eq_map lift_lift lift_zero)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation
open CodeComputable CodeComputable'

/-! ## Substituting by a fixed assignment -/

/-- **Substituting under binders is a map of the bound variables**: the leaf under `depth` binders is the lifted
assignment. -/
theorem substitute_lift_eq_bvarMap (assignment : Assignment) (pattern : Pattern) :
    ∀ depth, substitute (lift depth assignment) pattern =
      bvarMap (fun depth index => lift depth assignment index) (· + ·) depth pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar index => intro depth; simp [substitute, bvarMap]
  | hfvar name => intro depth; simp [substitute, bvarMap]
  | happly label arguments recurse =>
      intro depth
      simp only [substitute, bvarMap, substituteList_eq_map, bvarMapList_eq_map, Nat.add_zero, Pattern.apply.injEq,
        true_and]
      exact List.map_congr_left fun argument member => recurse argument member depth
  | hlambda binder body recurse =>
      intro depth
      simp only [substitute, bvarMap, lift_lift, recurse]
  | hmultiLambda arity binders body recurse =>
      intro depth
      simp only [substitute, bvarMap, lift_lift, recurse]
  | hsubst body replacement bodyRecurse replacementRecurse =>
      intro depth
      simp only [substitute, bvarMap, lift_lift, bodyRecurse, replacementRecurse, Nat.add_zero]
  | hcollection kind elements rest recurse =>
      intro depth
      simp only [substitute, bvarMap, substituteList_eq_map, bvarMapList_eq_map, Nat.add_zero,
        Pattern.collection.injEq, true_and, and_true]
      exact List.map_congr_left fun element member => recurse element member depth

theorem patternCode_bvar (index : ℕ) : patternCode (.bvar index) = Nat.pair 0 index := rfl

/-- The code of a lifted assignment's image is computable when the codes of the assignment's images are. -/
theorem liftImage_computable {assignment : Assignment}
    (images : Computable fun index => patternCode (assignment index)) :
    Computable₂ fun depth index : ℕ => patternCode (lift depth assignment index) := by
  have below : Computable fun input : ℕ × ℕ => decide (input.2 < input.1) :=
    (Primrec.nat_lt.decide.to_comp).comp Computable.snd Computable.fst
  have bound : Computable fun input : ℕ × ℕ => Nat.pair 0 input.2 :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0) Computable.snd
  have inner : Computable fun input : ℕ × ℕ => patternCode (assignment (input.2 - input.1)) :=
    Computable.comp (f := fun index => patternCode (assignment index))
      (g := fun input : ℕ × ℕ => input.2 - input.1) images (Primrec.nat_sub.to_comp.comp Computable.snd Computable.fst)
  have lifted :
      Computable fun input : ℕ × ℕ => liftCode 0 input.1 (patternCode (assignment (input.2 - input.1))) :=
    Computable.comp (f := fun triple : ℕ × ℕ × ℕ => liftCode triple.1 triple.2.1 triple.2.2)
      (g := fun input : ℕ × ℕ => (0, input.1, patternCode (assignment (input.2 - input.1)))) liftCode_computable
      (Computable.pair (Computable.const 0) (Computable.pair Computable.fst inner))
  refine (Computable.cond below bound lifted).of_eq fun input => ?_
  beta_reduce
  by_cases inside : input.2 < input.1
  · have image : lift input.1 assignment input.2 = .bvar input.2 := by simp only [lift, if_pos inside]
    rw [image, patternCode_bvar, decide_eq_true inside, cond_true]
  · have image : lift input.1 assignment input.2 =
        Substitution.liftBVars 0 input.1 (assignment (input.2 - input.1)) := by simp only [lift, if_neg inside]
    rw [image, ← liftCode_patternCode, decide_eq_false inside, cond_false]

/-- **Substituting by an assignment is computable on codes** when the codes of its images are. -/
theorem substitute_computable {assignment : Assignment}
    (images : Computable fun index => patternCode (assignment index)) :
    CodeComputable (substitute assignment) := by
  refine ⟨fun n => bvarMapCode (fun depth index => patternCode (lift depth assignment index)) (· + ·) 0 n,
    (bvarMapCode_computable (liftImage_computable images) Primrec.nat_add.to_comp).comp (Computable.const 0)
      Computable.id, fun pattern => ?_⟩
  show bvarMapCode _ _ 0 (patternCode pattern) = patternCode (substitute assignment pattern)
  rw [bvarMapCode_patternCode (fun _ _ => rfl), ← substitute_lift_eq_bvarMap, lift_zero]

/-! ## The assignments an occurrence reads -/

theorem patternCode_getD (patterns : List Pattern) (index : ℕ) (fallback : Pattern) :
    patternCode (patterns.getD index fallback) = (patterns.map patternCode).getD index (patternCode fallback) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases patterns[index]? <;> rfl

/-- The codes of an occurrence's assignment are computable. -/
theorem occurrenceAssignment_images (dependencies depth : ℕ) (arguments : List Pattern) :
    Computable fun index => patternCode (occurrenceAssignment dependencies depth arguments index) := by
  have below : Computable fun index : ℕ => decide (index < dependencies) :=
    (Primrec.nat_lt.decide.to_comp).comp Computable.id (Computable.const dependencies)
  have argument : Computable fun index : ℕ => (arguments.map patternCode).getD index (patternCode (.bvar 0)) :=
    (Primrec.list_getD (patternCode (.bvar 0))).to_comp.comp (Computable.const _) Computable.id
  have ambient : Computable fun index : ℕ => Nat.pair 0 (depth + (index - dependencies)) :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0) (Primrec.nat_add.to_comp.comp (Computable.const depth)
      (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const dependencies)))
  refine (Computable.cond below argument ambient).of_eq fun index => ?_
  by_cases inside : index < dependencies
  · simp only [occurrenceAssignment, if_pos inside, patternCode_getD, decide_eq_true inside, cond_true]
  · simp [occurrenceAssignment, inside, patternCode_bvar]

/-- The codes of a binding occurrence's inverse spine are computable. -/
theorem recoveryAssignment_images (depth dependencies ambient : ℕ) (indices : List ℕ) :
    Computable fun index => patternCode (recoveryAssignment depth dependencies ambient indices index) := by
  have below : Computable fun index : ℕ => decide (index < depth) :=
    (Primrec.nat_lt.decide.to_comp).comp Computable.id (Computable.const depth)
  have position : Computable fun index : ℕ => indices.idxOf index :=
    Primrec.list_idxOf.to_comp.comp Computable.id (Computable.const indices)
  have selected : Computable fun index : ℕ => decide (indices.idxOf index < indices.length) :=
    (Primrec.nat_lt.decide.to_comp).comp position (Computable.const _)
  have named : Computable fun index : ℕ => Nat.pair 0 (indices.idxOf index) :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0) position
  have outside : Computable fun index : ℕ => Nat.pair 0 (dependencies + (index - depth)) :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0) (Primrec.nat_add.to_comp.comp (Computable.const _)
      (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const depth)))
  refine (Computable.cond below (Computable.cond selected named (Computable.const (Nat.pair 0 (dependencies +
    ambient)))) outside).of_eq fun index => ?_
  by_cases inside : index < depth
  · by_cases member : index ∈ indices
    · have found : indices.idxOf index < indices.length := List.idxOf_lt_length_iff.mpr member
      simp [recoveryAssignment, inside, member, found, patternCode_bvar]
    · have missing : ¬ indices.idxOf index < indices.length := fun found =>
        member (List.idxOf_lt_length_iff.mp found)
      simp [recoveryAssignment, inside, member, patternCode_bvar]
  · simp [recoveryAssignment, inside, patternCode_bvar]

/-! ## Values at occurrences -/

/-- **Reading a value's body at its binding occurrence is computable on codes.** -/
theorem bodyAt?_computable (capture : ℕ) (arguments : List Pattern) :
    CodeComputable (bodyAt? capture arguments) := by
  cases spine : variableSpine? capture arguments with
  | none => exact option_none.of_eq fun value => by simp [bodyAt?, spine]
  | some indices =>
      have recovered := substitute_computable (recoveryAssignment_images capture arguments.length 0 indices)
      have forward := substitute_computable (occurrenceAssignment_images arguments.length capture arguments)
      refine (CodeComputable.ite (patternEq.comp (pair (forward.comp recovered) CodeComputable.id))
        (option_some recovered) option_none).of_eq fun value => ?_
      simp [bodyAt?, spine]

/-- **A value at an occurrence is computable on codes.** -/
theorem valueAt?_computable (capture : ℕ) (binding use : List Pattern) (depth : ℕ) :
    CodeComputable (valueAt? capture binding use depth) := by
  by_cases lengths : use.length = binding.length
  · have instance' := substitute_computable (occurrenceAssignment_images binding.length depth use)
    refine (option_casesOn (bodyAt?_computable capture binding) option_none
      (onSome := fun _ body => some (substitute (occurrenceAssignment binding.length depth use) body))
      (option_some (instance'.comp snd))).of_eq fun value => ?_
    simp only [valueAt?, lengths, ↓reduceIte]
    cases bodyAt? capture binding value <;> rfl
  · refine option_none.of_eq fun value => ?_
    simp only [valueAt?, lengths, ↓reduceIte]
    cases bodyAt? capture binding value <;> rfl

/-- **The value of a metavariable at an occurrence is computable on codes.** -/
theorem occurrenceValue?_computable (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern)
    (site : RulePatternSite) (name : String) (path : List ℕ) (depth : ℕ) :
    CodeComputable (occurrenceValue? rule spec sites site name path depth) := by
  cases binding : bindingArguments? rule spec ((Match.captureDepth name 0 sites).getD 0) name with
  | none => exact option_none.of_eq fun value => by simp [occurrenceValue?, binding]
  | some binding' =>
      cases use : arguments? rule spec name site path with
      | none => exact option_none.of_eq fun value => by simp [occurrenceValue?, binding, use]
      | some use' =>
          exact (valueAt?_computable ((Match.captureDepth name 0 sites).getD 0) binding' use' depth).of_eq
            fun value => by
            simp [occurrenceValue?, binding, use]

/-! ## Splicing a rest -/

theorem spliceMembers?_computable (kind : CollType) :
    CodeComputable₂ fun (explicit : List Pattern) (instance' : Pattern) =>
      spliceMembers? kind explicit instance' := by
  refine (casesOn (pattern := fun input : List Pattern × Pattern => input.2)
    (onBVar := fun _ _ => none) (onFVar := fun _ _ => none) (onApply := fun _ _ _ => none)
    (onLambda := fun _ _ _ => none) (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none)
    (onCollection := fun input _ more rest => Option.casesOn (motive := fun _ => Option Pattern) rest
      (some (.collection kind (input.1 ++ more) none)) fun _ => none)
    snd (const none) (const none) (const none) (const none) (const none) (const none)
    (optionString_casesOn (snd.comp (snd.comp snd)) (option_some (collection (const kind)
      (list_append (fst.comp fst) (fst.comp (snd.comp snd))) (const none))) (const none))).of_eq fun input => ?_
  rcases input with ⟨explicit, instance'⟩
  cases instance' with
  | collection actual more rest => cases rest <;> rfl
  | _ => rfl

/-- A splice reads its value through the closed collection it binds the rest to (`restValue`). -/
theorem splice?_eq_restValue (instance? : Pattern → Option Pattern) (kind : CollType) (name : String)
    (explicit : List Pattern) (value : Pattern) :
    splice? instance? kind name explicit value =
      Option.casesOn (motive := fun _ => Option Pattern) (restValue kind name value).2
        ((instance? (.collection kind (restValue kind name value).1 none)).bind (spliceMembers? kind explicit))
        fun _ => some (.collection kind explicit (some name)) := by
  cases value with
  | collection bound residual rest =>
      cases rest with
      | none =>
          by_cases same : bound = kind
          · subst same
            simp [splice?, restValue]
          · simp [splice?, restValue, same]
      | some _ => simp [splice?, restValue]
  | _ => rfl

theorem splice?_computable {instance? : Pattern → Option Pattern} (hInstance : CodeComputable instance?)
    (kind : CollType) (name : String) :
    CodeComputable₂ fun (explicit : List Pattern) (value : Pattern) =>
      splice? instance? kind name explicit value := by
  have read : CodeComputable fun input : List Pattern × Pattern => restValue kind name input.2 :=
    restValue_computable.comp (pair (pair (const kind) (const name)) snd)
  have closed : CodeComputable fun input : List Pattern × Pattern =>
      instance? (.collection kind (restValue kind name input.2).1 none) :=
    hInstance.comp (collection (const kind) (fst.comp read) (const none))
  have members : CodeComputable₂ fun (input : List Pattern × Pattern) (instance' : Pattern) =>
      spliceMembers? kind input.1 instance' :=
    (spliceMembers?_computable kind).comp (pair (fst.comp fst) snd)
  have spliced : CodeComputable fun input : List Pattern × Pattern =>
      (instance? (.collection kind (restValue kind name input.2).1 none)).bind (spliceMembers? kind input.1) :=
    (option_casesOn closed option_none members).of_eq fun input => by
      cases instance? (.collection kind (restValue kind name input.2).1 none) <;> rfl
  have kept : CodeComputable₂ fun (input : List Pattern × Pattern) (_ : String) =>
      some (Pattern.collection kind input.1 (some name)) :=
    option_some (collection (const kind) (fst.comp fst) (const (some name)))
  exact (optionString_casesOn (snd.comp read) spliced kept).of_eq fun input =>
    (splice?_eq_restValue instance? kind name input.1 input.2).symm

/-! ## Instantiating a fixed pattern -/

mutual
/-- **Instantiating a fixed pattern under a declaration is computable on codes**, as a function of the bindings. -/
theorem instantiate?_computable (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern)
    (site : RulePatternSite) : ∀ (path : List ℕ) (depth : ℕ) (pattern : Pattern),
      CodeComputable fun bindings : Bindings => instantiate? rule spec sites bindings site path depth pattern
  | _, _, .bvar index => (const (some (.bvar index))).of_eq fun _ => by simp [instantiate?]
  | path, depth, .fvar name =>
      (option_casesOn (list_find? CodeComputable.id (stringBEq.comp (pair (fst.comp snd) (const name))))
        (const (some (.fvar name)))
        ((occurrenceValue?_computable rule spec sites site name path depth).comp (snd.comp snd))).of_eq
        fun bindings => by
          simp only [instantiate?]
          cases bindings.find? (·.1 == name) with
          | none => rfl
          | some entry => rfl
  | path, depth, .apply label arguments =>
      (option_map (image := fun _ results => Pattern.apply label results)
        (instantiateList?_computable rule spec sites site path depth 0 arguments)
        (apply (const label) snd)).of_eq fun _ => by simp only [instantiate?]
  | path, depth, .lambda binder body =>
      (option_map (image := fun _ result => Pattern.lambda binder result)
        (instantiate?_computable rule spec sites site (path ++ [0]) (depth + 1) body)
        (lambda (const binder) snd)).of_eq fun _ => by simp only [instantiate?]
  | path, depth, .multiLambda arity binders body =>
      (option_map (image := fun _ result => Pattern.multiLambda arity binders result)
        (instantiate?_computable rule spec sites site (path ++ [0]) (depth + arity) body)
        (multiLambda (const arity) (const binders) snd)).of_eq fun _ => by simp only [instantiate?]
  | path, depth, .subst body replacement => by
      have inner : CodeComputable₂ fun (bindings : Bindings) (body' : Pattern) =>
          Option.casesOn (motive := fun _ => Option Pattern)
            (instantiate? rule spec sites bindings site (path ++ [1]) depth replacement) none
            fun replacement' => some (Substitution.instantiateBVar replacement' body') :=
        option_casesOn ((instantiate?_computable rule spec sites site (path ++ [1]) depth replacement).comp fst)
          option_none (option_some (instantiateBVar_computable.comp (pair snd (snd.comp fst))))
      refine (option_casesOn (instantiate?_computable rule spec sites site (path ++ [0]) (depth + 1) body)
        option_none inner).of_eq fun bindings => ?_
      simp only [instantiate?, Option.bind_eq_bind]
      cases instantiate? rule spec sites bindings site (path ++ [0]) (depth + 1) body with
      | none => rfl
      | some body' =>
          dsimp only
          cases instantiate? rule spec sites bindings site (path ++ [1]) depth replacement <;> rfl
  | path, depth, .collection kind elements none =>
      (option_casesOn (instantiateList?_computable rule spec sites site path depth 0 elements) option_none
        (option_some (collection (const kind) snd (const none)))).of_eq fun bindings => by
          simp only [instantiate?, Option.bind_eq_bind]
          cases instantiateList? rule spec sites bindings site path depth 0 elements <;> rfl
  | path, depth, .collection kind elements (some name) => by
      have found : CodeComputable fun input : Bindings × List Pattern => input.1.find? (·.1 == name) :=
        list_find? fst (stringBEq.comp (pair (fst.comp snd) (const name)))
      have spliced : CodeComputable₂ fun (input : Bindings × List Pattern) (entry : String × Pattern) =>
          splice? (occurrenceValue? rule spec sites site name (path ++ [elements.length]) depth) kind name input.2
            entry.2 :=
        (splice?_computable (occurrenceValue?_computable rule spec sites site name (path ++ [elements.length])
          depth) kind name).comp (pair (snd.comp fst) (snd.comp snd))
      have rest : CodeComputable₂ fun (bindings : Bindings) (explicit : List Pattern) =>
          Option.casesOn (motive := fun _ => Option Pattern) (bindings.find? (·.1 == name))
            (some (.collection kind explicit (some name)))
            fun entry => splice? (occurrenceValue? rule spec sites site name (path ++ [elements.length]) depth)
              kind name explicit entry.2 :=
        option_casesOn found (option_some (collection (const kind) snd (const (some name)))) spliced
      refine (option_casesOn (instantiateList?_computable rule spec sites site path depth 0 elements) option_none
        rest).of_eq fun bindings => ?_
      simp only [instantiate?, Option.bind_eq_bind]
      cases instantiateList? rule spec sites bindings site path depth 0 elements with
      | none => rfl
      | some explicit =>
          dsimp only
          cases bindings.find? (·.1 == name) <;> rfl

/-- The ordered companion. -/
theorem instantiateList?_computable (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern)
    (site : RulePatternSite) : ∀ (path : List ℕ) (depth index : ℕ) (patterns : List Pattern),
      CodeComputable fun bindings : Bindings => instantiateList? rule spec sites bindings site path depth index patterns
  | _, _, _, [] => (const (some [])).of_eq fun _ => by simp [instantiateList?]
  | path, depth, index, pattern :: patterns => by
      have inner : CodeComputable₂ fun (bindings : Bindings) (head : Pattern) =>
          Option.casesOn (motive := fun _ => Option (List Pattern))
            (instantiateList? rule spec sites bindings site path depth (index + 1) patterns) none
            fun tail => some (head :: tail) :=
        option_casesOn ((instantiateList?_computable rule spec sites site path depth (index + 1) patterns).comp fst)
          option_none (option_some (list_cons (snd.comp fst) snd))
      refine (option_casesOn (instantiate?_computable rule spec sites site (path ++ [index]) depth pattern)
        option_none inner).of_eq fun bindings => ?_
      simp only [instantiateList?, Option.bind_eq_bind]
      cases instantiate? rule spec sites bindings site (path ++ [index]) depth pattern with
      | none => rfl
      | some head =>
          dsimp only
          cases instantiateList? rule spec sites bindings site path depth (index + 1) patterns <;> rfl
end

/-- **A fixed rule's reduct is computable on codes**, as a function of its final bindings. -/
theorem ruleReduct?_computable (rule : RewriteRule) : CodeComputable (ReferenceStep.ruleReduct? rule) := by
  cases declared : rule.bindings with
  | none =>
      exact (option_some (applyBindingsScoped_computable.comp (pair (pair (const (ReferenceStep.captureSites rule))
        (pair CodeComputable.id (const 0))) (const rule.right)))).of_eq fun bindings => by
          simp [ReferenceStep.ruleReduct?, declared]
  | some spec =>
      exact (instantiate?_computable rule spec (ReferenceStep.captureSites rule) .right [] 0 rule.right).of_eq
        fun bindings => by simp [ReferenceStep.ruleReduct?, declared]

end Mettapedia.OSLF.MeTTaIL.EngineCoded
