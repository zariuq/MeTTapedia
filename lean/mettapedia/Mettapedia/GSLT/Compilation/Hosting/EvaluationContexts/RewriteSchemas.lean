module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.Licence
public import Mettapedia.GSLT.Compilation.RootRewritesOnTheStep
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement
public import Mettapedia.GSLT.Core.LanguageClasses

/-!
# Root rewrites as tree schemas with sorted unknowns

The two sides of a premise-free first-order rewrite become trees: the encoding of the side, with each variable of
the rule an unknown. A variable that is a direct argument at a strict position of the left side's head is
value-sorted; every other variable is unsorted. The languages are those the flat lowering `compile` accepts,
without equations, aligned with the reference step, and with every left side an application (`Admitted`,
decided by `admits`).

* `instantiate_schema`, `captures_schema`, `exists_bindings`: a sorted substitution instantiates a schema to the
  encoding of the rule's instance, and a match against an encoded term binds every variable to an encoded term.
* `live`: a rewrite whose instances are never ready non-value redexes under the declaration has no schema: its
  head is a value constructor, or a strict position is missing, is a bound variable, or is an application of a
  constructor that is not a value constructor.
* `contracts_iff`: **the root contraction of the schemas is the source's**: on the encoding of a term, the
  instances of the live schemas under sorted substitutions are exactly the contractions of ready redexes by the
  language's root step.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile ruleAligned contextualStep_iff_step)
open Mettapedia.GSLT.LanguageClasses (stepModulo_iff_step)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Spec Root)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
open Mettapedia.GSLT.Compilation.PositionedEvaluation (reaction)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (lower? lowerList? compile Origin compile_origins
  exists_schema compile_plain matchCorrect_of_lower)

/-! ## Schemas -/

/-- The unknown of sort `b` that stands for the rule variable `x`. -/
def schemaVar (b : Bool) (x : String) : Tree := unknown b [.leaf (tag x)]

mutual
  /-- **A side of a rewrite as a tree**: the encoding, with each variable an unknown of its sort. -/
  def schema (sort : String → Bool) : Pattern → Tree
    | .fvar x => schemaVar (sort x) x
    | .apply c args => .node (tag c) (schemas sort args)
    | p => tree p

  /-- The schemas of a list of patterns. -/
  def schemas (sort : String → Bool) : List Pattern → List Tree
    | [] => []
    | p :: ps => schema sort p :: schemas sort ps
end

theorem applyBindings_apply (bindings : Bindings) (c : String) (args : List Pattern) :
    applyBindings bindings (.apply c args) = .apply c (args.map (applyBindings bindings)) := by
  simp [applyBindings]

mutual
  /-- **A schema instantiates to the encoding of the instance.** -/
  theorem instantiate_schema (σ : Bool → List Tree → Tree) (sort : String → Bool) (bindings : Bindings) :
      ∀ (pattern : Pattern) term, lower? pattern = some term →
      (∀ x ∈ freeVars pattern, σ (sort x) [.leaf (tag x)] = tree (applyBindings bindings (.fvar x))) →
      instantiate σ (schema sort pattern) = tree (applyBindings bindings pattern)
    | .fvar x, _, _, agree => by
        rw [schema, schemaVar, instantiate_unknown]
        exact agree x (by simp [freeVars])
    | .bvar _, _, _, _ => by simp [schema, applyBindings, instantiate_tree]
    | .apply c arguments, _, lowered, agree => by
        simp only [lower?, Option.map_eq_some_iff] at lowered
        obtain ⟨inner, innerLowered, _⟩ := lowered
        have innerInst := instantiate_schemas σ sort bindings arguments inner innerLowered
          (fun x member => agree x (by simpa [freeVars] using member))
        rw [schema, applyBindings_apply, tree_apply, instantiate_node, ← instantiateList_eq, innerInst]
    | .lambda _ _, _, lowered, _ => by simp [lower?] at lowered
    | .multiLambda _ _ _, _, lowered, _ => by simp [lower?] at lowered
    | .subst _ _, _, lowered, _ => by simp [lower?] at lowered
    | .collection _ _ _, _, lowered, _ => by simp [lower?] at lowered

  theorem instantiate_schemas (σ : Bool → List Tree → Tree) (sort : String → Bool) (bindings : Bindings) :
      ∀ (patterns : List Pattern) term, lowerList? patterns = some term →
      (∀ x ∈ patterns.flatMap freeVars, σ (sort x) [.leaf (tag x)] = tree (applyBindings bindings (.fvar x))) →
      instantiateList σ (schemas sort patterns) = (patterns.map (applyBindings bindings)).map tree
    | [], _, _, _ => by simp [schemas, instantiateList]
    | pattern :: patterns, _, lowered, agree => by
        simp only [lowerList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
        obtain ⟨first, firstLowered, others, othersLowered, _⟩ := lowered
        simp only [List.flatMap_cons, List.mem_append] at agree
        simp [schemas, instantiateList,
          instantiate_schema σ sort bindings pattern first firstLowered (fun x member => agree x (.inl member)),
          instantiate_schemas σ sort bindings patterns others othersLowered (fun x member => agree x (.inr member))]
end

mutual
  /-- **A schema captures source terms only.** Where an instance of a schema is an encoded term, every unknown of
  the schema holds an encoded term. -/
  theorem captures_schema (σ : Bool → List Tree → Tree) (sort : String → Bool) :
      ∀ (pattern : Pattern) term (source : Pattern), lower? pattern = some term →
      instantiate σ (schema sort pattern) = tree source →
      ∀ x ∈ freeVars pattern, ∃ value, σ (sort x) [.leaf (tag x)] = tree value
    | .fvar x, _, source, _, met => by
        intro y member
        simp only [freeVars, List.mem_singleton] at member
        subst member
        rw [schema, schemaVar, instantiate_unknown] at met
        exact ⟨source, met⟩
    | .bvar _, _, _, _, _ => by simp [freeVars]
    | .apply c arguments, _, source, lowered, met => by
        simp only [lower?, Option.map_eq_some_iff] at lowered
        obtain ⟨inner, innerLowered, _⟩ := lowered
        rw [schema, instantiate_node, ← instantiateList_eq] at met
        cases source with
        | apply c' sources =>
            rw [tree_apply, ← trees_eq] at met
            intro x member
            exact captures_schemas σ sort arguments inner sources innerLowered (node_inj met).2 x
              (by simpa [freeVars] using member)
        | bvar _ => simp [tree] at met
        | fvar _ => simp [tree] at met
        | lambda _ _ => simp [tree] at met
        | multiLambda _ _ _ => simp [tree] at met
        | subst _ _ => simp [tree] at met
        | collection _ _ _ => simp [tree] at met
    | .lambda _ _, _, _, lowered, _ => by simp [lower?] at lowered
    | .multiLambda _ _ _, _, _, lowered, _ => by simp [lower?] at lowered
    | .subst _ _, _, _, lowered, _ => by simp [lower?] at lowered
    | .collection _ _ _, _, _, lowered, _ => by simp [lower?] at lowered

  theorem captures_schemas (σ : Bool → List Tree → Tree) (sort : String → Bool) :
      ∀ (patterns : List Pattern) term (sources : List Pattern), lowerList? patterns = some term →
      instantiateList σ (schemas sort patterns) = trees sources →
      ∀ x ∈ patterns.flatMap freeVars, ∃ value, σ (sort x) [.leaf (tag x)] = tree value
    | [], _, _, _, _ => by simp
    | pattern :: patterns, _, sources, lowered, met => by
        simp only [lowerList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
        obtain ⟨first, firstLowered, others, othersLowered, _⟩ := lowered
        cases sources with
        | nil => simp [schemas, instantiateList, trees] at met
        | cons source sources =>
            simp only [schemas, instantiateList, trees, List.cons.injEq] at met
            intro x member
            simp only [List.flatMap_cons, List.mem_append] at member
            rcases member with inFirst | inOthers
            · exact captures_schema σ sort pattern first source firstLowered met.1 x inFirst
            · exact captures_schemas σ sort patterns others sources othersLowered met.2 x inOthers
end

/-- Finitely many captured terms are one list of bindings. -/
theorem exists_bindings (σ : Bool → List Tree → Tree) (sort : String → Bool) : ∀ names : List String,
    (∀ x ∈ names, ∃ value, σ (sort x) [.leaf (tag x)] = tree value) →
    ∃ bindings : Bindings, ∀ x ∈ names, σ (sort x) [.leaf (tag x)] = tree (applyBindings bindings (.fvar x))
  | [], _ => ⟨[], by simp⟩
  | first :: others, captured => by
      obtain ⟨value, valued⟩ := captured first (by simp)
      obtain ⟨bindings, bound⟩ := exists_bindings σ sort others (fun x member => captured x (by simp [member]))
      refine ⟨(first, value) :: bindings, fun x member => ?_⟩
      by_cases same : first = x
      · subst same
        simpa [applyBindings] using valued
      · have later : x ∈ others := (List.mem_cons.mp member).resolve_left (fun equal => same equal.symm)
        simpa [applyBindings, List.find?_cons, same] using bound x later

theorem lower_of_mem : ∀ {patterns : List Pattern} {term}, lowerList? patterns = some term →
    ∀ a ∈ patterns, ∃ t, lower? a = some t
  | [], _, _, _, member => by cases member
  | pattern :: patterns, _, lowered, a, member => by
      simp only [lowerList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
      obtain ⟨first, firstLowered, others, othersLowered, _⟩ := lowered
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨first, firstLowered⟩
      · exact lower_of_mem othersLowered a later

mutual
  /-- Two substitutions that instantiate a schema alike agree on its unknowns. -/
  theorem schema_agree (σ σ' : Bool → List Tree → Tree) (sort : String → Bool) :
      ∀ (pattern : Pattern) term, lower? pattern = some term →
      instantiate σ (schema sort pattern) = instantiate σ' (schema sort pattern) →
      ∀ x ∈ freeVars pattern, σ (sort x) [.leaf (tag x)] = σ' (sort x) [.leaf (tag x)]
    | .fvar x, _, _, same => by
        intro y member
        simp only [freeVars, List.mem_singleton] at member
        subst member
        simpa [schema, schemaVar] using same
    | .bvar _, _, _, _ => by simp [freeVars]
    | .apply c arguments, _, lowered, same => by
        simp only [lower?, Option.map_eq_some_iff] at lowered
        obtain ⟨inner, innerLowered, _⟩ := lowered
        rw [schema, instantiate_node, instantiate_node, ← instantiateList_eq, ← instantiateList_eq] at same
        intro x member
        exact schemas_agree σ σ' sort arguments inner innerLowered (node_inj same).2 x
          (by simpa [freeVars] using member)
    | .lambda _ _, _, lowered, _ => by simp [lower?] at lowered
    | .multiLambda _ _ _, _, lowered, _ => by simp [lower?] at lowered
    | .subst _ _, _, lowered, _ => by simp [lower?] at lowered
    | .collection _ _ _, _, lowered, _ => by simp [lower?] at lowered

  theorem schemas_agree (σ σ' : Bool → List Tree → Tree) (sort : String → Bool) :
      ∀ (patterns : List Pattern) term, lowerList? patterns = some term →
      instantiateList σ (schemas sort patterns) = instantiateList σ' (schemas sort patterns) →
      ∀ x ∈ patterns.flatMap freeVars, σ (sort x) [.leaf (tag x)] = σ' (sort x) [.leaf (tag x)]
    | [], _, _, _ => by simp
    | pattern :: patterns, _, lowered, same => by
        simp only [lowerList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
        obtain ⟨first, firstLowered, others, othersLowered, _⟩ := lowered
        simp only [schemas, instantiateList, List.cons.injEq] at same
        intro x member
        simp only [List.flatMap_cons, List.mem_append] at member
        rcases member with inFirst | inOthers
        · exact schema_agree σ σ' sort pattern first firstLowered same.1 x inFirst
        · exact schemas_agree σ σ' sort patterns others othersLowered same.2 x inOthers
end

mutual
  /-- Substitutions that agree on the unknowns of a schema instantiate it alike. -/
  theorem schema_congr (σ σ' : Bool → List Tree → Tree) (sort : String → Bool) :
      ∀ (pattern : Pattern) term, lower? pattern = some term →
      (∀ x ∈ freeVars pattern, σ (sort x) [.leaf (tag x)] = σ' (sort x) [.leaf (tag x)]) →
      instantiate σ (schema sort pattern) = instantiate σ' (schema sort pattern)
    | .fvar x, _, _, agree => by
        rw [schema, schemaVar, instantiate_unknown, instantiate_unknown]
        exact agree x (by simp [freeVars])
    | .bvar _, _, _, _ => by simp [schema, instantiate_tree]
    | .apply c arguments, _, lowered, agree => by
        simp only [lower?, Option.map_eq_some_iff] at lowered
        obtain ⟨inner, innerLowered, _⟩ := lowered
        rw [schema, instantiate_node, instantiate_node, ← instantiateList_eq, ← instantiateList_eq,
          schemas_congr σ σ' sort arguments inner innerLowered
            (fun x member => agree x (by simpa [freeVars] using member))]
    | .lambda _ _, _, lowered, _ => by simp [lower?] at lowered
    | .multiLambda _ _ _, _, lowered, _ => by simp [lower?] at lowered
    | .subst _ _, _, lowered, _ => by simp [lower?] at lowered
    | .collection _ _ _, _, lowered, _ => by simp [lower?] at lowered

  theorem schemas_congr (σ σ' : Bool → List Tree → Tree) (sort : String → Bool) :
      ∀ (patterns : List Pattern) term, lowerList? patterns = some term →
      (∀ x ∈ patterns.flatMap freeVars, σ (sort x) [.leaf (tag x)] = σ' (sort x) [.leaf (tag x)]) →
      instantiateList σ (schemas sort patterns) = instantiateList σ' (schemas sort patterns)
    | [], _, _, _ => by simp [schemas, instantiateList]
    | pattern :: patterns, _, lowered, agree => by
        simp only [lowerList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
        obtain ⟨first, firstLowered, others, othersLowered, _⟩ := lowered
        simp only [List.flatMap_cons, List.mem_append] at agree
        simp [schemas, instantiateList,
          schema_congr σ σ' sort pattern first firstLowered (fun x member => agree x (.inl member)),
          schemas_congr σ σ' sort patterns others othersLowered (fun x member => agree x (.inr member))]
end

/-- **The contractum is determined by the match**: substitutions that instantiate the left side of a lowered
rewrite alike instantiate its right side alike. -/
theorem schema_determined {rule : RewriteRule} {lowered} (origin : Origin rule lowered) (sort : String → Bool)
    (σ σ' : Bool → List Tree → Tree)
    (same : instantiate σ (schema sort rule.left) = instantiate σ' (schema sort rule.left)) :
    instantiate σ (schema sort rule.right) = instantiate σ' (schema sort rule.right) :=
  schema_congr σ σ' sort _ _ origin.right
    (fun x inRight => schema_agree σ σ' sort _ _ origin.left same x (origin.bound x inRight))

/-! ## Sorts and liveness under a declaration -/

variable (d : Declaration TermView.ofPattern)

/-- The variables of a left side that are direct arguments at strict positions of its head. -/
def strictVariables : Pattern → List String
  | .apply c args => (d.strict c).filterMap fun q =>
      match args[q]? with
      | some (Pattern.fvar x) => some x
      | _ => none
  | _ => []

/-- The sort of a rule variable: value-sorted (`false`) exactly at a strict position of the head. -/
def sortOf (left : Pattern) (x : String) : Bool := !decide (x ∈ strictVariables d left)

/-- **A live left side**: an application of a constructor that is not a value constructor, whose strict
positions each hold a variable or an application of a value constructor. -/
def live : Pattern → Bool
  | .apply c args => !decide (c ∈ d.values) && (d.strict c).all fun q =>
      match args[q]? with
      | some (Pattern.fvar _) => true
      | some (Pattern.apply c' _) => decide (c' ∈ d.values)
      | _ => false
  | _ => false

theorem mem_strictVariables {c : String} {args : List Pattern} {x : String} :
    x ∈ strictVariables d (.apply c args) ↔ ∃ q ∈ d.strict c, args[q]? = some (.fvar x) := by
  simp only [strictVariables, List.mem_filterMap]
  constructor
  · rintro ⟨q, member, found⟩
    refine ⟨q, member, ?_⟩
    cases at' : args[q]? with
    | none => simp [at'] at found
    | some a =>
        rw [at'] at found
        cases a <;> simp_all
  · rintro ⟨q, member, at'⟩
    exact ⟨q, member, by simp [at']⟩

theorem strictVariables_subset {left : Pattern} {x : String} (member : x ∈ strictVariables d left) :
    x ∈ freeVars left := by
  cases left with
  | apply c args =>
      obtain ⟨q, _, found⟩ := (mem_strictVariables d).mp member
      simp only [freeVars, List.mem_flatMap]
      exact ⟨.fvar x, List.mem_of_getElem? found, by simp [freeVars]⟩
  | _ => simp [strictVariables] at member

theorem isValue_apply (c : String) (as : List Pattern) : d.isValue (.apply c as) = decide (c ∈ d.values) :=
  d.isValue_build c as

theorem ready_apply (c : String) (as : List Pattern) :
    d.Ready (.apply c as) ↔ ∀ q ∈ d.strict c, ∃ v, as[q]? = some v ∧ d.isValue v = true := by
  constructor
  · intro ready
    exact ready c as rfl
  · intro settled c' as' viewed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (c, as) = some (c', as') from viewed))
    exact settled

/-- With value-sorted variables holding values, an instance of a live left side is a ready non-value redex. -/
theorem ready_of_sorted {left : Pattern} {c : String} {args : List Pattern} {bindings : Bindings}
    (isApp : left = .apply c args) (alive : live d left = true)
    (values : ∀ x ∈ strictVariables d left, d.isValue (applyBindings bindings (.fvar x)) = true) :
    d.Ready (applyBindings bindings left) ∧ d.isValue (applyBindings bindings left) = false := by
  subst isApp
  rw [applyBindings_apply]
  simp only [live, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true] at alive
  refine ⟨(ready_apply d c _).mpr fun q member => ?_, ?_⟩
  · have shape := alive.2 q member
    rw [List.getElem?_map]
    cases at' : args[q]? with
    | none => simp [at'] at shape
    | some a =>
        rw [at'] at shape
        refine ⟨applyBindings bindings a, rfl, ?_⟩
        cases a
        case fvar x => exact values x ((mem_strictVariables d).mpr ⟨q, member, at'⟩)
        case apply c' as' =>
          rw [applyBindings_apply, isValue_apply]
          simpa using shape
        all_goals simp at shape
  · rw [isValue_apply]
    simpa using alive.1

/-- A ready non-value instance of a lowered left side makes the left side live and its value-sorted variables
values. -/
theorem sorted_of_ready {left : Pattern} {c : String} {args : List Pattern} {bindings : Bindings} {term}
    (isApp : left = .apply c args) (lowered : lower? left = some term)
    (ready : d.Ready (applyBindings bindings left)) (nonValue : d.isValue (applyBindings bindings left) = false) :
    live d left = true ∧
      ∀ x ∈ strictVariables d left, d.isValue (applyBindings bindings (.fvar x)) = true := by
  subst isApp
  rw [applyBindings_apply] at ready nonValue
  rw [isValue_apply] at nonValue
  have settled := (ready_apply d c _).mp ready
  simp only [lower?, Option.map_eq_some_iff] at lowered
  obtain ⟨inner, innerLowered, _⟩ := lowered
  constructor
  · simp only [live, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    refine ⟨nonValue, fun q member => ?_⟩
    obtain ⟨v, at', value⟩ := settled q member
    rw [List.getElem?_map] at at'
    obtain ⟨a, found, rfl⟩ := Option.map_eq_some_iff.mp at'
    rw [found]
    obtain ⟨t, aLowered⟩ := lower_of_mem innerLowered a (List.mem_of_getElem? found)
    cases a with
    | fvar x => rfl
    | apply c' as' =>
        rw [applyBindings_apply, isValue_apply] at value
        simpa using value
    | bvar n => simp [applyBindings, Declaration.isValue] at value
    | lambda _ _ => simp [lower?] at aLowered
    | multiLambda _ _ _ => simp [lower?] at aLowered
    | subst _ _ => simp [lower?] at aLowered
    | collection _ _ _ => simp [lower?] at aLowered
  · intro x member
    obtain ⟨q, strictAt, found⟩ := (mem_strictVariables d).mp member
    obtain ⟨v, at', value⟩ := settled q strictAt
    rw [List.getElem?_map, found] at at'
    obtain rfl : applyBindings bindings (.fvar x) = v := by simpa using at'
    exact value

/-! ## The substitution of a list of bindings -/

/-- The substitution that sends each unknown of a left side to the encoding of its binding. -/
def assign (left : Pattern) (bindings : Bindings) : Bool → List Tree → Tree := fun b n =>
  match n with
  | [.leaf w] =>
      match name w with
      | some x =>
          if x ∈ freeVars left ∧ sortOf d left x = b then tree (applyBindings bindings (.fvar x)) else unknown b n
      | none => unknown b n
  | _ => unknown b n

theorem assign_var {left : Pattern} {bindings : Bindings} {x : String} (member : x ∈ freeVars left) :
    assign d left bindings (sortOf d left x) [.leaf (tag x)] = tree (applyBindings bindings (.fvar x)) := by
  simp [assign, member]

theorem assign_sorted {left : Pattern} {bindings : Bindings}
    (values : ∀ x ∈ strictVariables d left, d.isValue (applyBindings bindings (.fvar x)) = true) :
    Sorted d (assign d left bindings) := by
  intro n
  simp only [assign]
  split
  · split
    · split
      · rename_i x _ holds
        rw [valueLike_tree]
        exact values x (by simpa [sortOf] using holds.2)
      · exact sorted_unknown d _
    · exact sorted_unknown d _
  · exact sorted_unknown d _

/-! ## The class of languages -/

/-- Whether a pattern is an application. -/
def headed : Pattern → Bool
  | .apply _ _ => true
  | _ => false

/-- **The languages hosted by their own rules**: accepted by the flat lowering of root rewrites (premise-free,
first-order, every result variable bound on the left), without equations, aligned with the reference step, and
with every left side an application. -/
structure Admitted (lang : LanguageDef.Source) : Prop where
  compiled : ∃ schemas, compile lang = .ok schemas
  equationFree : lang.isEquationFree = true
  profile : ReferenceProfile lang
  headed : ∀ rule ∈ lang.rewrites, ∃ c args, rule.left = .apply c args

/-- The class as a computation. -/
def admits (lang : LanguageDef.Source) : Bool :=
  (match compile lang with
    | .ok _ => true
    | .error _ => false) &&
    lang.isEquationFree && lang.rewrites.all ruleAligned && lang.rewrites.all (fun rule => headed rule.left)

theorem admitted_iff (lang : LanguageDef.Source) : Admitted lang ↔ admits lang = true := by
  have compiledIff : (∃ schemas, compile lang = .ok schemas) ↔
      (match compile lang with
        | .ok _ => true
        | .error _ => false) = true := by
    cases compile lang <;> simp
  have headedIff : ∀ rule : RewriteRule, (∃ c args, rule.left = .apply c args) ↔ headed rule.left = true := by
    intro rule
    cases rule.left <;> simp [headed]
  constructor
  · rintro ⟨compiled, free, profile, heads⟩
    simp only [admits, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨⟨compiledIff.mp compiled, free⟩, profile⟩, fun rule member => (headedIff rule).mp (heads rule member)⟩
  · intro accepted
    simp only [admits, Bool.and_eq_true, List.all_eq_true] at accepted
    exact ⟨compiledIff.mpr accepted.1.1.1, accepted.1.1.2, accepted.1.2,
      fun rule member => (headedIff rule).mpr (accepted.2 rule member)⟩

instance (lang : LanguageDef.Source) : Decidable (Admitted lang) := decidable_of_iff _ (admitted_iff lang).symm

/-! ## The root contraction of an admitted language -/

/-- **The root contraction of an admitted language is the instances of its rewrites**, at terms that are not
values. -/
theorem root_iff (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang) (r u : Pattern) :
    Root env lang spec r u ↔ spec.declaration.isValue r = false ∧
      ∃ rule ∈ lang.rewrites, ∃ bindings : Bindings,
        applyBindings bindings rule.left = r ∧ applyBindings bindings rule.right = u := by
  obtain ⟨compiledSchemas, compiled⟩ := ok.compiled
  have origins := compile_origins compiled
  have plain := compile_plain compiled
  constructor
  · rintro ⟨nonValue, modulo⟩
    have engine := (contextualStep_iff_step env lang ok.profile).mpr ((stepModulo_iff_step ok.equationFree).mp modulo)
    obtain ⟨rule, member, bindings, sourceIs, targetIs⟩ := sides_of_step plain
      (fun rule member => by
        obtain ⟨_, _, origin⟩ := exists_schema origins member
        exact matchCorrect_of_lower _ _ origin.left) engine
    exact ⟨nonValue, rule, member, bindings, sourceIs.symm, targetIs.symm⟩
  · rintro ⟨nonValue, rule, member, bindings, sourceIs, targetIs⟩
    obtain ⟨_, _, origin⟩ := exists_schema origins member
    have engine := step_of_instance (relEnv := env) plain member (matchCorrect_of_lower _ _ origin.left)
      (matchCorrect_of_lower _ _ origin.right) origin.bound bindings
    have modulo := (stepModulo_iff_step ok.equationFree).mpr ((contextualStep_iff_step env lang ok.profile).mp engine)
    rw [sourceIs, targetIs] at modulo
    exact ⟨nonValue, modulo⟩

/-! ## The root contraction of the schemas -/

/-- **The root contraction the schemas express**: an instance of the two sides of a live rewrite under a sorted
substitution. -/
def Contracts (lang : LanguageDef.Source) (a b : Tree) : Prop :=
  ∃ rule ∈ lang.rewrites, live d rule.left = true ∧ ∃ σ : Sub d,
    instantiate σ.1 (schema (sortOf d rule.left) rule.left) = a ∧
      instantiate σ.1 (schema (sortOf d rule.left) rule.right) = b

/-- **The schemas contract exactly the source's ready redexes.** On the encoding of a term, an instance of a live
schema under a sorted substitution is a contraction of a ready non-value redex by the language's root step, and
conversely; the contractum is the encoding of the source's. -/
theorem contracts_iff (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang) (r : Pattern)
    (b : Tree) :
    Contracts spec.declaration lang (tree r) b ↔ reaction spec.declaration (Root env lang spec) (tree r) b := by
  obtain ⟨compiledSchemas, compiled⟩ := ok.compiled
  have origins := compile_origins compiled
  have plain := compile_plain compiled
  constructor
  · rintro ⟨rule, member, alive, σ, met, made⟩
    obtain ⟨_, _, origin⟩ := exists_schema origins member
    obtain ⟨c, args, isApp⟩ := ok.headed rule member
    obtain ⟨bindings, bound⟩ := exists_bindings σ.1 (sortOf spec.declaration rule.left) (freeVars rule.left)
      (captures_schema σ.1 _ _ _ r origin.left met)
    have left := instantiate_schema σ.1 (sortOf spec.declaration rule.left) bindings _ _ origin.left bound
    have right := instantiate_schema σ.1 (sortOf spec.declaration rule.left) bindings _ _ origin.right
      (fun x inRight => bound x (origin.bound x inRight))
    have sourceIs : applyBindings bindings rule.left = r := tree_injective (left.symm.trans met)
    have engine := step_of_instance (relEnv := env) plain member (matchCorrect_of_lower _ _ origin.left)
      (matchCorrect_of_lower _ _ origin.right) origin.bound bindings
    have modulo := (stepModulo_iff_step ok.equationFree).mpr ((contextualStep_iff_step env lang ok.profile).mp engine)
    have values : ∀ x ∈ strictVariables spec.declaration rule.left,
        spec.declaration.isValue (applyBindings bindings (.fvar x)) = true := by
      intro x strictX
      have bindingIs := bound x (strictVariables_subset spec.declaration strictX)
      have sortIs : sortOf spec.declaration rule.left x = false := by simpa [sortOf] using strictX
      rw [sortIs] at bindingIs
      have sorted := σ.2 [.leaf (tag x)]
      rw [bindingIs, valueLike_tree] at sorted
      exact sorted
    obtain ⟨ready, nonValue⟩ := ready_of_sorted spec.declaration isApp alive values
    rw [sourceIs] at ready nonValue modulo
    exact ⟨r, applyBindings bindings rule.right, rfl, made.symm.trans right, ready, nonValue, modulo⟩
  · rintro ⟨r', u, same, rfl, ready, nonValue, modulo⟩
    obtain rfl := tree_injective same
    have engine := (contextualStep_iff_step env lang ok.profile).mpr ((stepModulo_iff_step ok.equationFree).mp modulo)
    obtain ⟨rule, member, bindings, sourceIs, targetIs⟩ := sides_of_step plain
      (fun rule member => by
        obtain ⟨_, _, origin⟩ := exists_schema origins member
        exact matchCorrect_of_lower _ _ origin.left) engine
    obtain ⟨_, _, origin⟩ := exists_schema origins member
    obtain ⟨c, args, isApp⟩ := ok.headed rule member
    rw [sourceIs] at ready nonValue
    rw [sourceIs, targetIs]
    have facts := sorted_of_ready spec.declaration isApp origin.left ready nonValue
    have leftInst : instantiate (assign spec.declaration rule.left bindings)
        (schema (sortOf spec.declaration rule.left) rule.left) = tree (applyBindings bindings rule.left) :=
      instantiate_schema (assign spec.declaration rule.left bindings) (sortOf spec.declaration rule.left) bindings
        rule.left _ origin.left (fun x inLeft => assign_var spec.declaration inLeft)
    have rightInst : instantiate (assign spec.declaration rule.left bindings)
        (schema (sortOf spec.declaration rule.left) rule.right) = tree (applyBindings bindings rule.right) :=
      instantiate_schema (assign spec.declaration rule.left bindings) (sortOf spec.declaration rule.left) bindings
        rule.right _ origin.right (fun x inRight => assign_var spec.declaration (origin.bound x inRight))
    exact ⟨rule, member, facts.1, ⟨_, assign_sorted spec.declaration facts.2⟩, leftInst, rightInst⟩

#print axioms schema_determined
#print axioms root_iff
#print axioms admitted_iff
#print axioms contracts_iff

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
