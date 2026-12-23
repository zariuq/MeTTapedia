module

public import Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch
public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

/-!
# A rule fires on every instance of its left side

Replace the metavariables of a rule's two sides by *operands*: terms in the context of the binders a metavariable
depends on and of the ambient variables. At each of its occurrences the operand receives the arguments declared
there (`placed`), and a side with operands in place of its metavariables is an instance (`filled`).

* The instance is what the scoped instantiation computes (`instantiateAt?_filled`).
* The scoped matcher finds the operands again in an instance of a side whose metavariables stand under distinct local
  binders (`exists_matches_filled`), with a match that keeps to them.
* So a rule takes every instance of its left side to the instance of its right side at the same operands
  (`exists_match_filled`). The names that the rule gives to the binders of its left side play no part.

The conditions on a rule are decidable (`fires`): declared arguments at every occurrence, distinct local binders at
the left ones, no explicit substitution to undo on the left, no collection rests, and no metavariable that occurs on
the right only.

Controls (`InstanceControls`): a rule whose operand depends on a bound variable and is used at a term built from it,
fired at an arbitrary operand; and a rule whose left occurrence repeats a binder, where the instance does not
determine the operand and the matcher refuses it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substitute_wellScoped substitute_id WellScopedAssignment)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences spineOccurrencesList)

/-! ## Instances -/

/-- The arguments that a rule declares for the occurrence of a metavariable at a path of one of its sides. -/
def written (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) (path : List ℕ)
    (name : String) : List Pattern :=
  (arguments? rule spec name site path).getD []

/-- The number of variables that a metavariable is declared to depend on. -/
def arity (spec : RuleBindingSpec) (name : String) : ℕ := ((dependencies? spec name).getD []).length

/-- The arguments are the binders around the occurrence themselves, in their order. -/
def standing : ℕ → List Pattern → Bool
  | _, [] => true
  | first, .bvar index :: arguments => first == index && standing (first + 1) arguments
  | _, _ => false

/-- An operand at an occurrence below `depth` binders: the variables it depends on become the arguments, and the
others move past the binders. An operand applied to the binders around it stays as it is. -/
def placed (dependencies depth : ℕ) (arguments : List Pattern) (operand : Pattern) : Pattern :=
  if (dependencies == depth && arguments.length == depth && standing 0 arguments) = true then operand
  else substitute (occurrenceAssignment dependencies depth arguments) operand

theorem getD_of_standing : ∀ {arguments : List Pattern} {first index : ℕ}, standing first arguments = true →
    index < arguments.length → arguments.getD index (.bvar 0) = .bvar (first + index)
  | [], _, _, _, inside => by simp at inside
  | .bvar found :: _, first, 0, shape, _ => by
      simp only [standing, Bool.and_eq_true, beq_iff_eq] at shape
      simp [shape.1]
  | .bvar _ :: arguments, first, index + 1, shape, inside => by
      simp only [standing, Bool.and_eq_true] at shape
      rw [List.getD_cons_succ, getD_of_standing shape.2 (by simpa using inside)]
      congr 1
      omega
  | .fvar _ :: _, _, _, shape, _ | .apply _ _ :: _, _, _, shape, _ | .lambda _ _ :: _, _, _, shape, _
  | .multiLambda _ _ _ :: _, _, _, shape, _ | .subst _ _ :: _, _, _, shape, _
  | .collection _ _ _ :: _, _, _, shape, _ => by simp [standing] at shape

/-- An operand at an occurrence is the substitution of the arguments in it. -/
theorem placed_eq (dependencies depth : ℕ) (arguments : List Pattern) (operand : Pattern) :
    placed dependencies depth arguments operand =
      substitute (occurrenceAssignment dependencies depth arguments) operand := by
  unfold placed
  split
  · rename_i shape
    simp only [Bool.and_eq_true, beq_iff_eq] at shape
    obtain ⟨⟨rfl, length⟩, stands⟩ := shape
    rw [show occurrenceAssignment dependencies dependencies arguments = Pattern.bvar from ?_, substitute_id]
    funext index
    simp only [occurrenceAssignment]
    split
    · rw [getD_of_standing stands (by omega), Nat.zero_add]
    · congr 1
      omega
  · rfl

mutual
/-- **An instance of a side**: operands in place of its metavariables, each at the arguments declared for the
occurrence. An explicit substitution is carried out. -/
def filled (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) (operands : String → Pattern) :
    List ℕ → ℕ → Pattern → Pattern
  | path, depth, .fvar name => placed (arity spec name) depth (written rule spec site path name) (operands name)
  | _, _, .bvar index => .bvar index
  | path, depth, .apply label arguments => .apply label (filledList rule spec site operands path depth 0 arguments)
  | path, depth, .lambda name body => .lambda name (filled rule spec site operands (path ++ [0]) (depth + 1) body)
  | path, depth, .multiLambda size names body =>
      .multiLambda size names (filled rule spec site operands (path ++ [0]) (depth + size) body)
  | path, depth, .subst body replacement =>
      instantiateBVar (filled rule spec site operands (path ++ [1]) depth replacement)
        (filled rule spec site operands (path ++ [0]) (depth + 1) body)
  | path, depth, .collection kind elements rest =>
      .collection kind (filledList rule spec site operands path depth 0 elements) rest

/-- The instances of a list of patterns, the `index`-th at child address `index`. -/
def filledList (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) (operands : String → Pattern) :
    List ℕ → ℕ → ℕ → List Pattern → List Pattern
  | _, _, _, [] => []
  | path, depth, index, pattern :: patterns =>
      filled rule spec site operands (path ++ [index]) depth pattern ::
        filledList rule spec site operands path depth (index + 1) patterns
end

/-! ## The scoped instantiation computes the instance -/

variable {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : ℕ} {operands : String → Pattern}

/-- A metavariable's operand as a contextual value. -/
def operandValue (spec : RuleBindingSpec) (ambient : ℕ) (operands : String → Pattern) (name : String) :
    ContextualValue :=
  ⟨(dependencies? spec name).getD [], ambient, operands name⟩

/-- The arguments at an occurrence are declared, and local to it. -/
def supplies (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) (name : String)
    (path : List ℕ) (depth : ℕ) : Bool :=
  ((arguments? rule spec name site path).map fun arguments =>
    arguments.all fun argument => argument.isWellScopedAt depth).getD false

theorem instantiateValue?_operand {site : RulePatternSite} {name : String} {path : List ℕ} {depth : ℕ}
    (declared : supplies rule spec site name path depth = true)
    (fits : (operands name).isWellScopedAt (arity spec name + ambient) = true) :
    ∃ arguments, arguments? rule spec name site path = some arguments ∧
      instantiateValue? (operandValue spec ambient operands name) ambient depth arguments =
        some (placed (arity spec name) depth (written rule spec site path name) (operands name)) := by
  unfold supplies at declared
  cases found : arguments? rule spec name site path with
  | none => simp [found] at declared
  | some arguments =>
    simp only [found, Option.map_some, Option.getD_some] at declared
    obtain ⟨dependencies, known, length⟩ := arguments?_length found
    refine ⟨arguments, rfl, ?_⟩
    have locals : ∀ argument ∈ arguments, argument.isWellScopedAt (depth + ambient) = true := fun argument member =>
      ScopedPattern.isWellScopedAt_mono (List.all_eq_true.mp declared argument member) (by omega)
    simp only [arity, known, Option.getD_some] at fits
    have result : (substitute (occurrenceAssignment dependencies.length depth arguments) (operands name)).isWellScopedAt
        (depth + ambient) = true := by
      refine substitute_wellScoped (source := dependencies.length + ambient) (fun index inside => ?_) fits
      simp only [occurrenceAssignment]
      split
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact locals _ (List.getElem_mem _)
      · simp only [Pattern.isWellScopedAt, decide_eq_true_eq]
        omega
    simp only [placed_eq, written, found, Option.getD_some, arity, known, operandValue]
    unfold instantiateValue?
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, length, fits, Bool.not_true,
      List.all_eq_true.mpr locals, result]

mutual
/-- **The instance is what the scoped instantiation computes**, from any assignment that holds the operands. -/
theorem instantiateAt?_filled {site : RulePatternSite} {assignment : Assignment} :
    ∀ (path : List ℕ) (depth : ℕ) (pattern : Pattern), pattern.restFree = true →
      (∀ entry ∈ spineOccurrences (fun _ => 0) site path depth pattern,
        supplies rule spec site entry.occurrence.name entry.occurrence.path entry.depth = true) →
      (∀ name ∈ pattern.freeFvarNames, (operands name).isWellScopedAt (arity spec name + ambient) = true ∧
        lookup assignment name = some (operandValue spec ambient operands name)) →
      instantiateAt? rule spec ambient site path depth assignment pattern =
        some (filled rule spec site operands path depth pattern)
  | _, _, .bvar _, _, _, _ => rfl
  | path, depth, .fvar name, _, declared, holds => by
      simp only [spineOccurrences, List.mem_singleton, forall_eq] at declared
      simp only [Pattern.freeFvarNames, List.mem_singleton, forall_eq] at holds
      obtain ⟨arguments, found, value⟩ := instantiateValue?_operand declared holds.1
      simp only [instantiateAt?, instantiateWith?, holds.2, found, Option.bind_eq_bind, Option.bind_some, value, filled]
  | path, depth, .apply label arguments, free, declared, holds => by
      have each := instantiateArgsAt?_filled path depth 0 arguments free declared holds
      simp only [instantiateArgsAt?] at each
      simp only [instantiateAt?, instantiateWith?, each, Option.bind_eq_bind, Option.bind_some, filled]
  | path, depth, .lambda _ body, free, declared, holds => by
      have inner := instantiateAt?_filled (path ++ [0]) (depth + 1) body free declared holds
      simp only [instantiateAt?] at inner
      simp only [instantiateAt?, instantiateWith?, inner, Option.bind_eq_bind, Option.bind_some, filled]
  | path, depth, .multiLambda size _ body, free, declared, holds => by
      have inner := instantiateAt?_filled (path ++ [0]) (depth + size) body free declared holds
      simp only [instantiateAt?] at inner
      simp only [instantiateAt?, instantiateWith?, inner, Option.bind_eq_bind, Option.bind_some, filled]
  | path, depth, .subst body replacement, free, declared, holds => by
      simp only [Pattern.restFree, Bool.and_eq_true] at free
      simp only [spineOccurrences, List.mem_append] at declared
      simp only [Pattern.freeFvarNames, List.mem_append] at holds
      have first := instantiateAt?_filled (path ++ [0]) (depth + 1) body free.1
        (fun entry inside => declared entry (.inl inside)) fun name inside => holds name (.inl inside)
      have second := instantiateAt?_filled (path ++ [1]) depth replacement free.2
        (fun entry inside => declared entry (.inr inside)) fun name inside => holds name (.inr inside)
      simp only [instantiateAt?] at first second
      simp only [instantiateAt?, instantiateWith?, first, second, Option.bind_eq_bind, Option.bind_some, filled]
  | path, depth, .collection kind elements none, free, declared, holds => by
      simp only [Pattern.restFree, Option.isNone_none, Bool.true_and] at free
      simp only [spineOccurrences, Option.toList_none, List.map_nil, List.append_nil] at declared
      simp only [Pattern.freeFvarNames, Option.toList_none, List.append_nil] at holds
      have each := instantiateArgsAt?_filled path depth 0 elements free declared holds
      simp only [instantiateArgsAt?] at each
      simp only [instantiateAt?, instantiateWith?, each, Option.bind_eq_bind, Option.bind_some, filled]
  | _, _, .collection _ _ (some _), free, _, _ => by simp [Pattern.restFree] at free

/-- The ordered companion. -/
theorem instantiateArgsAt?_filled {site : RulePatternSite} {assignment : Assignment} :
    ∀ (path : List ℕ) (depth index : ℕ) (patterns : List Pattern), Pattern.restFreeList patterns = true →
      (∀ entry ∈ spineOccurrencesList (fun _ => 0) site path depth index patterns,
        supplies rule spec site entry.occurrence.name entry.occurrence.path entry.depth = true) →
      (∀ name ∈ Pattern.freeFvarNamesList patterns, (operands name).isWellScopedAt (arity spec name + ambient) = true ∧
        lookup assignment name = some (operandValue spec ambient operands name)) →
      instantiateArgsAt? rule spec ambient site path depth assignment index patterns =
        some (filledList rule spec site operands path depth index patterns)
  | _, _, _, [], _, _, _ => rfl
  | path, depth, index, pattern :: patterns, free, declared, holds => by
      simp only [Pattern.restFreeList, Bool.and_eq_true] at free
      simp only [spineOccurrencesList, List.mem_append] at declared
      simp only [Pattern.freeFvarNamesList, List.mem_append] at holds
      have first := instantiateAt?_filled (path ++ [index]) depth pattern free.1
        (fun entry inside => declared entry (.inl inside)) fun name inside => holds name (.inl inside)
      have later := instantiateArgsAt?_filled path depth (index + 1) patterns free.2
        (fun entry inside => declared entry (.inr inside)) fun name inside => holds name (.inr inside)
      simp only [instantiateAt?] at first
      simp only [instantiateArgsAt?] at later
      simp only [instantiateArgsAt?, instantiateArgsWith?, first, later, Option.bind_eq_bind, Option.bind_some,
        filledList]
end

/-! ## The matcher finds the operands -/

/-- An assignment that holds operands only. -/
def Holds (spec : RuleBindingSpec) (ambient : ℕ) (operands : String → Pattern) (assignment : Assignment) : Prop :=
  ∀ name value, lookup assignment name = some value → value = operandValue spec ambient operands name

/-- The arguments at an occurrence are declared, and distinct binders around it. -/
def spined (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) (name : String)
    (path : List ℕ) (depth : ℕ) : Bool :=
  ((arguments? rule spec name site path).bind (variableSpine? depth)).isSome

theorem exists_capture_operand {site : RulePatternSite} {name : String} {path : List ℕ} {depth : ℕ}
    {initial : Assignment} (declared : spined rule spec site name path depth = true)
    (fits : (operands name).isWellScopedAt (arity spec name + ambient) = true)
    (holds : Holds spec ambient operands initial) :
    ∃ final, capture? rule spec ambient depth site path initial name
        (placed (arity spec name) depth (written rule spec site path name) (operands name)) = some final ∧
      Holds spec ambient operands final ∧ (lookup final name).isSome = true := by
  unfold spined at declared
  cases found : arguments? rule spec name site path with
  | none => simp [found] at declared
  | some arguments =>
    simp only [found, Option.bind_some, Option.isSome_iff_exists] at declared
    obtain ⟨indices, spine⟩ := declared
    obtain ⟨dependencies, known, length⟩ := arguments?_length found
    have size : indices.length = dependencies.length := by
      rw [← length, (variableSpine?_arguments spine).1, List.length_map]
    simp only [arity, known, Option.getD_some] at fits
    have recovered := recoverValue?_substitute (ambient := ambient) spine size fits
    have value : operandValue spec ambient operands name = ⟨dependencies, ambient, operands name⟩ := by
      simp only [operandValue, known, Option.getD_some]
    simp only [capture?, known, found, Option.bind_eq_bind, Option.bind_some, written, Option.getD_some, arity,
      placed_eq, recovered]
    unfold assign
    cases stored : lookup initial name with
    | none =>
      refine ⟨_, rfl, fun other held kept => ?_, by simp [lookup]⟩
      by_cases same : name = other
      · subst same
        simp only [lookup, List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at kept
        rw [value, ← kept]
      · exact holds other held (by
          simpa only [lookup, List.find?_cons, show (name == other) = false by simp [same]] using kept)
    | some prior =>
      have prior_ := holds name prior stored
      rw [value] at prior_
      subst prior_
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨initial, rfl, holds, by simp [stored]⟩

mutual
/-- **The matcher finds the operands in an instance** of a side, whatever its binders are called there. -/
theorem exists_matches_filled {site : RulePatternSite} :
    ∀ (path : List ℕ) (depth : ℕ) (pattern : Pattern) (initial : Assignment), pattern.restFree = true →
      noExplicitSubst pattern = true →
      (∀ entry ∈ spineOccurrences (fun _ => 0) site path depth pattern,
        spined rule spec site entry.occurrence.name entry.occurrence.path entry.depth = true) →
      (∀ name ∈ pattern.freeFvarNames, (operands name).isWellScopedAt (arity spec name + ambient) = true) →
      Holds spec ambient operands initial →
      ∃ final, Matches rule spec ambient site path depth initial pattern
          (filled rule spec site operands path depth pattern.eraseBinderMetadata) final ∧
        Holds spec ambient operands final ∧ ∀ name ∈ pattern.freeFvarNames, (lookup final name).isSome = true
  | _, _, .bvar _, initial, _, _, _, _, holds => ⟨initial, .bound, holds, by simp [Pattern.freeFvarNames]⟩
  | path, depth, .fvar name, initial, _, _, declared, fits, holds => by
      simp only [spineOccurrences, List.mem_singleton, forall_eq] at declared
      simp only [Pattern.freeFvarNames, List.mem_singleton, forall_eq] at fits ⊢
      obtain ⟨final, captured, kept, found⟩ := exists_capture_operand declared fits holds
      exact ⟨final, .capture captured, kept, found⟩
  | path, depth, .apply label arguments, initial, free, plain, declared, fits, holds => by
      obtain ⟨final, matched, kept, found⟩ :=
        exists_arguments_filled path depth 0 arguments initial free plain declared fits holds
      exact ⟨final, .constructor matched, kept, found⟩
  | path, depth, .lambda _ body, initial, free, plain, declared, fits, holds => by
      obtain ⟨final, matched, kept, found⟩ :=
        exists_matches_filled (path ++ [0]) (depth + 1) body initial free plain declared fits holds
      exact ⟨final, .binder matched, kept, found⟩
  | path, depth, .multiLambda size _ body, initial, free, plain, declared, fits, holds => by
      obtain ⟨final, matched, kept, found⟩ :=
        exists_matches_filled (path ++ [0]) (depth + size) body initial free plain declared fits holds
      exact ⟨final, .binders matched, kept, found⟩
  | _, _, .subst _ _, _, _, plain, _, _, _ => by simp [noExplicitSubst] at plain
  | path, depth, .collection kind elements none, initial, free, plain, declared, fits, holds => by
      simp only [Pattern.restFree, Option.isNone_none, Bool.true_and] at free
      simp only [spineOccurrences, Option.toList_none, List.map_nil, List.append_nil] at declared
      simp only [Pattern.freeFvarNames, Option.toList_none, List.append_nil] at fits ⊢
      by_cases vector : kind = .vec
      · subst vector
        obtain ⟨final, matched, kept, found⟩ :=
          exists_arguments_filled path depth 0 elements initial free plain declared fits holds
        exact ⟨final, .vector matched, kept, found⟩
      · obtain ⟨final, matched, kept, found⟩ :=
          exists_bag_filled kind path depth 0 elements initial free plain declared fits holds
        exact ⟨final, .bag vector matched, kept, found⟩
  | _, _, .collection _ _ (some _), _, free, _, _, _, _ => by simp [Pattern.restFree] at free

/-- The ordered companion. -/
theorem exists_arguments_filled {site : RulePatternSite} :
    ∀ (path : List ℕ) (depth index : ℕ) (patterns : List Pattern) (initial : Assignment),
      Pattern.restFreeList patterns = true → allNoExplicitSubst patterns = true →
      (∀ entry ∈ spineOccurrencesList (fun _ => 0) site path depth index patterns,
        spined rule spec site entry.occurrence.name entry.occurrence.path entry.depth = true) →
      (∀ name ∈ Pattern.freeFvarNamesList patterns,
        (operands name).isWellScopedAt (arity spec name + ambient) = true) →
      Holds spec ambient operands initial →
      ∃ final, Arguments rule spec ambient site path depth initial index patterns
          (filledList rule spec site operands path depth index (Pattern.eraseBinderMetadataList patterns)) final ∧
        Holds spec ambient operands final ∧
        ∀ name ∈ Pattern.freeFvarNamesList patterns, (lookup final name).isSome = true
  | _, _, _, [], initial, _, _, _, _, holds => ⟨initial, .nil, holds, by simp [Pattern.freeFvarNamesList]⟩
  | path, depth, index, pattern :: patterns, initial, free, plain, declared, fits, holds => by
      simp only [Pattern.restFreeList, Bool.and_eq_true] at free
      simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
      simp only [spineOccurrencesList, List.mem_append] at declared
      simp only [Pattern.freeFvarNamesList, List.mem_append] at fits ⊢
      obtain ⟨middle, first, kept, found⟩ := exists_matches_filled (path ++ [index]) depth pattern initial free.1 plain.1
        (fun entry inside => declared entry (.inl inside)) (fun name inside => fits name (.inl inside)) holds
      obtain ⟨final, later, kept', found'⟩ := exists_arguments_filled path depth (index + 1) patterns middle free.2
        plain.2 (fun entry inside => declared entry (.inr inside)) (fun name inside => fits name (.inr inside)) kept
      refine ⟨final, .cons first later, kept', fun name inside => inside.elim (fun here => ?_) (found' name)⟩
      obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp (found name here)
      exact Option.isSome_iff_exists.mpr ⟨value, later.extends name value stored⟩

/-- The companion for collections without an order, matched in the order in which they are written. -/
theorem exists_bag_filled {site : RulePatternSite} (kind : CollType) :
    ∀ (path : List ℕ) (depth index : ℕ) (patterns : List Pattern) (initial : Assignment),
      Pattern.restFreeList patterns = true → allNoExplicitSubst patterns = true →
      (∀ entry ∈ spineOccurrencesList (fun _ => 0) site path depth index patterns,
        spined rule spec site entry.occurrence.name entry.occurrence.path entry.depth = true) →
      (∀ name ∈ Pattern.freeFvarNamesList patterns,
        (operands name).isWellScopedAt (arity spec name + ambient) = true) →
      Holds spec ambient operands initial →
      ∃ final, Bag rule spec ambient site path depth initial index patterns none kind
          (filledList rule spec site operands path depth index (Pattern.eraseBinderMetadataList patterns)) final ∧
        Holds spec ambient operands final ∧
        ∀ name ∈ Pattern.freeFvarNamesList patterns, (lookup final name).isSome = true
  | _, _, _, [], initial, _, _, _, _, holds => ⟨initial, .nil, holds, by simp [Pattern.freeFvarNamesList]⟩
  | path, depth, index, pattern :: patterns, initial, free, plain, declared, fits, holds => by
      simp only [Pattern.restFreeList, Bool.and_eq_true] at free
      simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
      simp only [spineOccurrencesList, List.mem_append] at declared
      simp only [Pattern.freeFvarNamesList, List.mem_append] at fits ⊢
      obtain ⟨middle, first, kept, found⟩ := exists_matches_filled (path ++ [index]) depth pattern initial free.1 plain.1
        (fun entry inside => declared entry (.inl inside)) (fun name inside => fits name (.inl inside)) holds
      obtain ⟨final, later, kept', found'⟩ := exists_bag_filled kind path depth (index + 1) patterns middle free.2
        plain.2 (fun entry inside => declared entry (.inr inside)) (fun name inside => fits name (.inr inside)) kept
      refine ⟨final, .cons 0 (by simp [filledList, Pattern.eraseBinderMetadataList]) first later, kept',
        fun name inside => inside.elim (fun here => ?_) (found' name)⟩
      obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp (found name here)
      exact Option.isSome_iff_exists.mpr ⟨value, later.extends name value stored⟩
end

/-! ## Rules -/

/-- **A rule that fires on every instance of its left side.** -/
def fires (rule : RewriteRule) (spec : RuleBindingSpec) : Bool :=
  rule.left.restFree && noExplicitSubst rule.left && rule.right.restFree &&
    (rule.right.freeFvarNames.all fun name => decide (name ∈ rule.left.freeFvarNames)) &&
    ((spineOccurrences (fun _ => 0) .left [] 0 rule.left).all fun entry =>
      spined rule spec .left entry.occurrence.name entry.occurrence.path entry.depth) &&
    (spineOccurrences (fun _ => 0) .right [] 0 rule.right).all fun entry =>
      supplies rule spec .right entry.occurrence.name entry.occurrence.path entry.depth

/-- **A rule takes every instance of its left side to the instance of its right side** at the same operands, below any
number of ambient variables. The binders of the instance need not have the names of the rule's. -/
theorem exists_match_filled (shape : fires rule spec = true)
    (fits : ∀ name ∈ rule.left.freeFvarNames, (operands name).isWellScopedAt (arity spec name + ambient) = true) :
    ∃ found ∈ matchRuleAt rule spec ambient (filled rule spec .left operands [] 0 rule.left.eraseBinderMetadata),
      reduct? rule spec ambient found = some (filled rule spec .right operands [] 0 rule.right) := by
  simp only [fires, Bool.and_eq_true] at shape
  obtain ⟨⟨⟨⟨⟨leftFree, plain⟩, rightFree⟩, covered⟩, spines⟩, supplied⟩ := shape
  obtain ⟨found, matched, kept, bound⟩ := exists_matches_filled [] 0 rule.left [] leftFree plain
    (fun entry inside => List.all_eq_true.mp spines entry inside) fits (fun _ _ impossible => by simp [lookup] at impossible)
  refine ⟨found, matchRuleAt_iff.mpr matched, ?_⟩
  refine instantiateAt?_filled [] 0 rule.right rightFree (fun entry inside => List.all_eq_true.mp supplied entry inside)
    fun name inside => ?_
  have here : name ∈ rule.left.freeFvarNames := by simpa using List.all_eq_true.mp covered name inside
  obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp (bound name here)
  exact ⟨fits name here, by rw [stored, kept name value stored]⟩

/-! ## Controls -/

namespace InstanceControls

/-- `ask(λx. b[x])  ~>  keep(λu. λx. b[next(x)])`: the operand is used at a term built from the inner binder. -/
def shift : RewriteRule where
  name := "shift"
  typeContext := [("b", .base "T")]
  premises := []
  left := .apply "ask" [.lambda (some "x") (.fvar "b")]
  right := .apply "keep" [.lambda none (.lambda none (.fvar "b"))]

/-- The arguments of its two occurrences. -/
def shiftArguments : RuleBindingSpec where
  dependencies := [("b", [.base "T"])]
  occurrences := [⟨"b", .left, [0, 0], [.bvar 0]⟩, ⟨"b", .right, [0, 0, 0], [.apply "next" [.bvar 0]]⟩]

/-- **It fires at every operand**, although the binder of the instance has no name. -/
theorem shift_fires {operand : Pattern} {ambient : ℕ} (fits : operand.isWellScopedAt (1 + ambient) = true) :
    ∃ found ∈ matchRuleAt shift shiftArguments ambient (.apply "ask" [.lambda none operand]),
      reduct? shift shiftArguments ambient found =
        some (.apply "keep" [.lambda none (.lambda none
          (substitute (occurrenceAssignment 1 2 [.apply "next" [.bvar 0]]) operand))]) :=
  exists_match_filled (rule := shift) (operands := fun _ => operand) (by decide +kernel) fun name inside => by
    cases List.mem_singleton.mp inside
    exact fits

/-- `ask(λx. λy. b[x, x])  ~>  keep(λx. λy. b[x, x])`: the left side forgets which of its two variables the operand uses. -/
def forgetful : RewriteRule where
  name := "forgetful"
  typeContext := [("b", .base "T")]
  premises := []
  left := .apply "ask" [.lambda none (.lambda none (.fvar "b"))]
  right := .apply "keep" [.lambda none (.lambda none (.fvar "b"))]

/-- The same binder twice, on both sides. -/
def forgetfulArguments : RuleBindingSpec where
  dependencies := [("b", [.base "T", .base "T"])]
  occurrences := [⟨"b", .left, [0, 0, 0], [.bvar 1, .bvar 1]⟩, ⟨"b", .right, [0, 0, 0], [.bvar 1, .bvar 1]⟩]

/-- **Distinct binders are needed.** Two operands have one instance, so the instance does not determine the operand;
the rule is refused by `fires`, and the matcher finds nothing in the instance. -/
theorem forgetful_refused :
    filled forgetful forgetfulArguments .left (fun _ => .apply "pair" [.bvar 0, .bvar 1]) [] 0 forgetful.left =
        filled forgetful forgetfulArguments .left (fun _ => .apply "pair" [.bvar 1, .bvar 0]) [] 0 forgetful.left ∧
      fires forgetful forgetfulArguments = false ∧
      matchRuleAt forgetful forgetfulArguments 0
        (filled forgetful forgetfulArguments .left (fun _ => .apply "pair" [.bvar 0, .bvar 1]) [] 0 forgetful.left) =
          [] := by
  decide +kernel

end InstanceControls

end Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch
