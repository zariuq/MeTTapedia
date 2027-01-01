module

public import Mettapedia.GSLT.LanguageDef.EquationSortInference
public import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
public import Mettapedia.GSLT.LanguageDef.NamedFreeContext
public import Mettapedia.OSLF.MeTTaIL.CanonicalTyping
public import Mettapedia.OSLF.MeTTaIL.EquationalScopedReceipts
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseSemantics
public import Mettapedia.OSLF.MeTTaIL.GeneralRuleJobs
public import Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
public import Mettapedia.OSLF.MeTTaIL.RecursiveCollectionHandoff
public import Mettapedia.OSLF.MeTTaIL.RecursiveCollectionPresentationProofs

/-!
# Collection input formation

A collection schema and its input use the same declaration and element type.
Several declarations can form a bare collection at the same result sort.
Each successful check retains the position of its declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.CollectionInputs

open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSortInference
  (checkScopedElements_complete checkScopedRestHasType_complete)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext
  (contextSorts extend openContext openContext_typed_iff openNames_shape)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff isObjectPatternList_iff)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags
  (Same arrange arrange_mem same_iff eqvGen_reflTransGen hasType_of_chain)
open Mettapedia.OSLF.MeTTaIL.CollectionSelection
open Mettapedia.OSLF.MeTTaIL.EquationalScopedMatching (Comparison Finished)
open Mettapedia.OSLF.MeTTaIL.EquationalScopedReceipts (Event Matches Arguments)
open Mettapedia.OSLF.MeTTaIL.GeneralPremise (MatchingScope MatchingInterpretation)
open Mettapedia.OSLF.MeTTaIL.GeneralScopedMatchMachine (Request TracedMatches)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.OSLF.MeTTaIL.RecursiveCollectionHandoff (matchingInterpretation)
open Mettapedia.OSLF.MeTTaIL.RecursiveCollectionPresentation
  (frontTraceAt presentAt presentAt_complete)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (Assignment literalBodyComparison)
open Mettapedia.OSLF.MeTTaIL.Substitution (allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.Syntax

section Input

variable {language : LanguageDef.Source} {metaContext : MetaContext} {free : FreeTypeContext}
  {ambient localBound : List TypeExpr} {kind : CollType} {type element : TypeExpr}
  {frame : TypingFrame} {schema input : List Pattern} {rest : Option String}

/-- Formation of a schema and its input through the same collection carrier. -/
structure Formed (language : LanguageDef.Source) (metaContext : MetaContext) (free : FreeTypeContext)
    (ambient localBound : List TypeExpr) (kind : CollType) (type : TypeExpr)
    (schema : List Pattern) (rest : Option String) (input : List Pattern)
    (frame : TypingFrame) (element : TypeExpr) : Prop where
  declaration : CollectionCarrier.Declares language.terms kind type frame element
  schemaTyped : ScopedElementsHaveType language metaContext localBound schema element
  restTyped : ScopedRestHasType metaContext localBound kind element rest
  inputTyped : ElementsHaveType language free (localBound ++ ambient) input element

/-- Check the schema, rest and input at the carrier's element type. -/
def checkElements (language : LanguageDef.Source) (metaContext : MetaContext) (free : FreeTypeContext)
    (ambient localBound : List TypeExpr) (kind : CollType) (schema : List Pattern)
    (rest : Option String) (input : List Pattern) (element : TypeExpr) : Bool :=
  checkScopedElements language metaContext localBound schema element &&
    checkScopedRestHasType metaContext localBound kind element rest &&
    checkElementsHaveType language free (localBound ++ ambient) input element

theorem formed_iff (plain : allNoExplicitSubst schema = true) (object : isObjectPatternList input = true) :
    Formed language metaContext free ambient localBound kind type schema rest input frame element ↔
      CollectionCarrier.Declares language.terms kind type frame element ∧
        checkElements language metaContext free ambient localBound kind schema rest input element = true := by
  simp only [checkElements, Bool.and_eq_true]
  constructor
  · intro formed
    exact ⟨formed.declaration,
      ⟨checkScopedElements_complete formed.schemaTyped plain, checkScopedRestHasType_complete formed.restTyped⟩,
      checkElementsHaveType_complete_of_objects formed.inputTyped object⟩
  · rintro ⟨declaration, ⟨schemaChecked, restChecked⟩, inputChecked⟩
    exact ⟨declaration, checkScopedElements_sound_of (fun _ _ => checkScopedHasType_sound) schemaChecked,
      checkScopedRestHasType_sound restChecked, checkElementsHaveType_sound inputChecked⟩

/-- The matching environment and the input context are checked at each
candidate's element type before enumerating matches. -/
def formedDeclarations (language : LanguageDef.Source) (metaContext : MetaContext) (free : FreeTypeContext)
    (ambient localBound : List TypeExpr) (kind : CollType) (type : TypeExpr)
    (schema : List Pattern) (rest : Option String) (input : List Pattern) :
    List (TypingFrame × TypeExpr) :=
  (CollectionCarrier.declarations language.terms kind type).filter fun (_, element) =>
    checkElements language metaContext free ambient localBound kind schema rest input element

/-- At a collection root, the checker accepts exactly the common formations
of the schema and the input. -/
theorem mem_formedDeclarations (plain : allNoExplicitSubst schema = true)
    (object : isObjectPatternList input = true) :
    (frame, element) ∈
        formedDeclarations language metaContext free ambient localBound kind type schema rest input ↔
      Formed language metaContext free ambient localBound kind type schema rest input frame element := by
  rw [formedDeclarations, List.mem_filter, CollectionCarrier.mem_declarations, formed_iff plain object]

/-- Resolve a specified carrier and check both sides at its element type. -/
def formedAt? (language : LanguageDef.Source) (metaContext : MetaContext) (free : FreeTypeContext)
    (ambient localBound : List TypeExpr) (kind : CollType) (type : TypeExpr)
    (schema : List Pattern) (rest : Option String) (input : List Pattern) (frame : TypingFrame) :
    Option TypeExpr :=
  (CollectionCarrier.elementType? language.terms kind type frame).filter
    (checkElements language metaContext free ambient localBound kind schema rest input)

theorem formedAt?_eq_some_iff (plain : allNoExplicitSubst schema = true)
    (object : isObjectPatternList input = true) :
    formedAt? language metaContext free ambient localBound kind type schema rest input frame = some element ↔
      Formed language metaContext free ambient localBound kind type schema rest input frame element := by
  rw [formedAt?, Option.filter_eq_some_iff, CollectionCarrier.elementType?_eq_some_iff, formed_iff plain object]

/-- Read the input's formation back at the result sort of its declaration. -/
theorem Formed.input_hasType
    (formed : Formed language metaContext free ambient localBound kind type schema rest input frame element) :
    HasType language free (localBound ++ ambient) (.collection kind input none) type := by
  cases frame with
  | directCollection actual =>
      obtain ⟨_, rfl⟩ := formed.declaration
      exact .collection formed.inputTyped
  | authoredCollection index =>
      obtain ⟨rule, parameter, entry, rfl, shape⟩ := formed.declaration
      exact .collectionConstructor (List.mem_of_getElem? entry) shape formed.inputTyped
  | application | lambda | multiLambda => exact formed.declaration.elim

/-- Read the schema's formation back through the same declaration. -/
theorem Formed.schema_hasType
    (formed : Formed language metaContext free ambient localBound kind type schema rest input frame element) :
    ScopedHasType language metaContext localBound (.collection kind schema rest) type := by
  cases frame with
  | directCollection actual =>
      obtain ⟨_, rfl⟩ := formed.declaration
      exact .collection formed.schemaTyped formed.restTyped
  | authoredCollection index =>
      obtain ⟨rule, parameter, entry, rfl, shape⟩ := formed.declaration
      exact .collectionConstructor (List.mem_of_getElem? entry) shape formed.schemaTyped formed.restTyped
  | application | lambda | multiLambda => exact formed.declaration.elim

/-- Selecting a member, with either residual allowed for a set, preserves the
element type of the chosen carrier. -/
theorem Formed.selection_hasType {choice : Choice Pattern}
    (formed : Formed language metaContext free ambient localBound kind type schema rest input frame element)
    (selected : choice ∈ choices (kind == .hashSet) input) :
    HasType language free (localBound ++ ambient) choice.value element ∧
      ElementsHaveType language free (localBound ++ ambient) choice.residual element := by
  obtain ⟨found, _, residual⟩ := choice_valid selected
  have typed := elementsHaveType_iff.mp formed.inputTyped
  refine ⟨typed choice.value (List.mem_of_getElem? found), ?_⟩
  rw [residual]
  split
  · exact formed.inputTyped
  · exact elementsHaveType_iff.mpr fun p member => typed p (List.mem_of_mem_eraseIdx member)

/-- Every allocation preserves the element type of the selected declaration. -/
theorem Formed.allocation_hasType {count : Nat} {allocation : Allocation Pattern}
    (formed : Formed language metaContext free ambient localBound kind type schema rest input frame element)
    (allocated : allocation ∈ tracedAllocations (kind == .hashSet) count input) :
    ElementsHaveType language free (localBound ++ ambient) allocation.values element ∧
      ElementsHaveType language free (localBound ++ ambient) allocation.residual element := by
  have ordinary : allocation.erase ∈ (tracedAllocations (kind == .hashSet) count input).map Allocation.erase :=
    List.mem_map.mpr ⟨allocation, allocated, rfl⟩
  rw [tracedAllocations_erase] at ordinary
  change (allocation.values, allocation.residual) ∈ allocations (kind == .hashSet) count input at ordinary
  have contained : ∀ p ∈ allocation.values ++ allocation.residual, p ∈ input := by
    cases set : (kind == .hashSet) with
    | false =>
        rw [set] at ordinary
        exact fun _ member => (bag_allocations_sound ordinary).2.mem_iff.mpr member
    | true =>
        rw [set] at ordinary
        exact fun p member => ((set_allocations_sound ordinary).2 p).mpr member
  have typed := elementsHaveType_iff.mp formed.inputTyped
  exact ⟨elementsHaveType_iff.mpr fun p m => typed p (contained p (List.mem_append_left _ m)),
    elementsHaveType_iff.mpr fun p m => typed p (contained p (List.mem_append_right _ m))⟩

/-- Follow the supplied bag or set decisions at one typed carrier. Indices
refer to the residual in the given input order. -/
def readAllocation? (language : LanguageDef.Source) (metaContext : MetaContext) (free : FreeTypeContext)
    (scope : MatchingScope) (kind : CollType) (schema : List Pattern)
    (rest : Option String) (input : List Pattern) (frame : TypingFrame) (decisions : List Decision) :
    Option (TypeExpr × Allocation Pattern) := do
  if kind ≠ .vec ∧ decisions.length = schema.length then
    let element ← formedAt? language metaContext free scope.ambient scope.localBound
      kind scope.expected schema rest input frame
    let (values, residual) ← replay (kind == .hashSet) input decisions
    pure (element, ⟨values, residual, decisions⟩)
  else none

/-- The typed read admits exactly the supplied allocations of the schema's
arity at the chosen carrier. -/
theorem readAllocation?_eq_some_iff {decisions : List Decision} {allocation : Allocation Pattern}
    (plain : allNoExplicitSubst schema = true) (object : isObjectPatternList input = true) :
    readAllocation? language metaContext free ⟨ambient, localBound, type⟩ kind schema rest input frame decisions =
      some (element, allocation) ↔
      Formed language metaContext free ambient localBound kind type schema rest input frame element ∧
        kind ≠ .vec ∧ allocation.decisions = decisions ∧
        allocation ∈ tracedAllocations (kind == .hashSet) schema.length input := by
  constructor
  · intro read
    unfold readAllocation? at read
    split at read
    · rename_i shape
      obtain ⟨el, checked, next⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨⟨values, residual⟩, replayed, made⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj made
      exact ⟨(formedAt?_eq_some_iff plain object).mp checked, shape.1, rfl,
        by rw [← shape.2]; exact replay_complete replayed⟩
    · cases read
  · rintro ⟨formed, unordered, rfl, allocated⟩
    rw [readAllocation?, ite_eq_left ⟨unordered, tracedAllocations_length allocated⟩,
      (formedAt?_eq_some_iff plain object).mpr formed, tracedAllocations_replay allocated]
    cases allocation
    rfl

/-- The unordered case of scoped matching admits its recorded allocation
through the chosen declaration. The indices are relative to the matcher’s
arranged input, and the scoped argument match uses those selected values. -/
theorem Formed.unorderedMatch_iff {compare : Comparison} {rule : RewriteRule}
    {spec : RuleBindingSpec} {site : RulePatternSite} {path : List Nat}
    {initial final : Assignment} {trace : List Event}
    (formed : Formed language metaContext free ambient localBound kind type schema rest input frame element)
    (plain : allNoExplicitSubst schema = true) (object : isObjectPatternList input = true)
    (unordered : kind ≠ .vec) :
    Matches compare rule spec ambient.length site path localBound.length initial
      (.collection kind schema rest) (.collection kind input none) trace final ↔
      ∃ (allocation : Allocation Pattern) (innerTrace : List Event) (middle : Assignment),
        trace = ⟨path, kind, allocation.decisions⟩ :: innerTrace ∧
        readAllocation? language metaContext free ⟨ambient, localBound, type⟩ kind schema rest
          (arrange kind input) frame allocation.decisions = some (element, allocation) ∧
        Arguments compare rule spec ambient.length site path localBound.length initial
          0 schema allocation.values innerTrace middle ∧
        Finished compare rule spec ambient.length site path localBound.length schema.length
          rest kind middle (arrange kind allocation.residual) final := by
  have arranged : Formed language metaContext free ambient localBound kind type schema rest
      (arrange kind input) frame element :=
    ⟨formed.declaration, formed.schemaTyped, formed.restTyped,
      elementsHaveType_iff.mpr fun p member => elementsHaveType_iff.mp formed.inputTyped p
        ((arrange_mem p).mp member)⟩
  have arrangedObject : isObjectPatternList (arrange kind input) = true :=
    isObjectPatternList_iff.mpr fun p member => isObjectPatternList_iff.mp object p
      ((arrange_mem p).mp member)
  constructor
  · intro matched
    cases matched with
    | unordered _ allocated args finished =>
        refine ⟨_, _, _, rfl, ?_, args, finished⟩
        exact (readAllocation?_eq_some_iff plain arrangedObject).mpr ⟨arranged, unordered, rfl, allocated⟩
    | vector _ | vectorRest _ _ => exact (unordered rfl).elim
  · rintro ⟨allocation, innerTrace, middle, rfl, read, args, finished⟩
    exact .unordered unordered ((readAllocation?_eq_some_iff plain arrangedObject).mp read).2.2.2 args finished

/-- Bag and set equations preserve formation at the chosen declaration.
The direct collection type transports its element type through the equations. -/
theorem Formed.same_input {presented : List Pattern}
    (formed : Formed language metaContext free ambient localBound kind type schema rest input frame element)
    (same : Same (.collection kind input none) (.collection kind presented none)) :
    Formed language metaContext free ambient localBound kind type schema rest presented frame element := by
  have direct : HasType language free (localBound ++ ambient) (.collection kind input none)
      (.collection kind element) := .collection formed.inputTyped
  have transported := hasType_of_chain (eqvGen_reflTransGen ((same_iff _ _).mp same)) direct
  cases transported with
  | collection typed =>
      exact ⟨formed.declaration, formed.schemaTyped, formed.restTyped, typed⟩

/-- Formation at a collection carrier survives opening the ambient binders
at distinct names fresh for the input. -/
theorem formed_open_input_iff (entries : List (String × TypeExpr))
    (distinct : (entries.map Prod.fst).Nodup)
    (fresh : ∀ p ∈ input, ∀ name ∈ entries.map Prod.fst, name ∉ p.freeFvarNames) :
    Formed language metaContext (extend free entries) [] localBound kind type schema rest
        (input.map (openContext localBound.length entries)) frame element ↔
      Formed language metaContext free (contextSorts entries) localBound kind type schema rest
        input frame element := by
  constructor
  · intro opened
    refine ⟨opened.declaration, opened.schemaTyped, opened.restTyped, elementsHaveType_iff.mpr ?_⟩
    intro p member
    have typed := elementsHaveType_iff.mp opened.inputTyped _ (List.mem_map.mpr ⟨p, member, rfl⟩)
    exact (openContext_typed_iff entries distinct (fresh p member)).mp
      (by simpa only [List.append_nil] using typed)
  · intro closed
    refine ⟨closed.declaration, closed.schemaTyped, closed.restTyped, elementsHaveType_iff.mpr ?_⟩
    intro p member
    obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
    simpa only [List.append_nil] using
      (openContext_typed_iff entries distinct (fresh original listed)).mpr
        (elementsHaveType_iff.mp closed.inputTyped original listed)

/-- Opening the input at fresh names transports the selected patterns and
the residual along the same decision sequence. -/
theorem readAllocation_open (entries : List (String × TypeExpr)) (decisions : List Decision)
    (distinct : (entries.map Prod.fst).Nodup)
    (fresh : ∀ p ∈ input, ∀ name ∈ entries.map Prod.fst, name ∉ p.freeFvarNames)
    (plain : allNoExplicitSubst schema = true) (object : isObjectPatternList input = true) :
    let openTerm := openContext localBound.length entries
    readAllocation? language metaContext (extend free entries) ⟨[], localBound, type⟩ kind schema rest
        (input.map openTerm) frame decisions =
      (readAllocation? language metaContext free ⟨contextSorts entries, localBound, type⟩ kind schema rest input
        frame decisions).map fun (element, allocation) =>
          (element, { allocation with
            values := allocation.values.map openTerm, residual := allocation.residual.map openTerm }) := by
  intro openTerm
  have openedObjects : isObjectPatternList (input.map openTerm) = true := by
    apply isObjectPatternList_iff.mpr
    intro p member
    obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
    exact (openNames_shape localBound.length (entries.map Prod.fst) original).1.trans
      (isObjectPatternList_iff.mp object original listed)
  have formation :
      formedAt? language metaContext (extend free entries) [] localBound kind type schema rest
          (input.map openTerm) frame =
        formedAt? language metaContext free (contextSorts entries) localBound kind type schema rest input frame := by
    apply Option.ext
    intro candidate
    rw [formedAt?_eq_some_iff plain openedObjects, formedAt?_eq_some_iff plain object,
      formed_open_input_iff entries distinct fresh]
  by_cases shape : kind ≠ .vec ∧ decisions.length = schema.length
  · simp only [readAllocation?, ite_eq_left shape, formation, replay_map]
    cases formedAt? language metaContext free (contextSorts entries) localBound kind type schema rest input frame with
    | none => rfl
    | some element =>
        cases replay (kind == .hashSet) input decisions with
        | none => rfl
        | some result =>
            cases result
            rfl
  · simp [readAllocation?, shape]

/-- Read the recorded nested selections as an ordinary scoped match on an
equivalent presentation that keeps the same collection declaration. -/
theorem Formed.presentMatch {rule : RewriteRule} {spec : RuleBindingSpec}
    {site : RulePatternSite} {path : List Nat} {initial final : Assignment}
    {trace suffix : List Event}
    (formed : Formed language metaContext free ambient localBound kind type schema rest input frame element)
    (matched : Matches literalBodyComparison rule spec ambient.length site path localBound.length initial
      (.collection kind schema rest) (.collection kind input none) trace final) :
    ∃ presented,
      presentAt path (.collection kind schema rest) (.collection kind input none) (trace ++ suffix) =
        some (.collection kind presented none, suffix) ∧
      Same (.collection kind input none) (.collection kind presented none) ∧
      Formed language metaContext free ambient localBound kind type schema rest presented frame element ∧
      TracedMatches rule spec ambient.length site path localBound.length initial
        (.collection kind schema rest) (.collection kind presented none)
        (frontTraceAt path (.collection kind schema rest)) final := by
  obtain ⟨target, presented, same, matched⟩ := presentAt_complete matched suffix
  obtain ⟨members, rfl⟩ : ∃ members, target = .collection kind members none := by
    cases matched <;> exact ⟨_, rfl⟩
  exact ⟨members, presented, same, formed.same_input same, matched⟩

end Input

/-- A traced unordered collection match at its chosen declaration. The
decision trace is read in the scope of the match and at its recorded path. -/
def UnorderedAt (language : LanguageDef.Source) (metaContext : MetaContext) (free : FreeTypeContext)
    (frame : TypingFrame) (scope : MatchingScope) (request : Request) (trace : List Event) : Prop :=
  request.ambient = scope.ambient.length ∧ request.depth = scope.localBound.length ∧
    ∃ (kind : CollType) (schema : List Pattern) (rest : Option String) (input : List Pattern)
      (decisions : List Decision) (innerTrace : List Event) (allocation : Allocation Pattern) (element : TypeExpr),
      request.schema = .collection kind schema rest ∧ request.target = .collection kind input none ∧
        trace = ⟨request.path, kind, decisions⟩ :: innerTrace ∧
        readAllocation? language metaContext free scope kind schema rest (arrange kind input)
          frame decisions = some (element, allocation)

/-- Check the recorded allocation at the unordered root of a scoped request. -/
def checkUnorderedAt (language : LanguageDef.Source) (metaContext : MetaContext) (free : FreeTypeContext)
    (frame : TypingFrame) (scope : MatchingScope) (request : Request) (trace : List Event) : Bool :=
  request.ambient == scope.ambient.length &&
    request.depth == scope.localBound.length &&
    match request.schema, request.target, trace with
    | .collection kind schema rest, .collection actual input none, event :: _ =>
        kind == actual && event.kind == kind && event.path == request.path &&
          (readAllocation? language metaContext free scope kind schema rest (arrange kind input)
            frame event.decisions).isSome
    | _, _, _ => false

theorem checkUnorderedAt_eq_true_iff {language : LanguageDef.Source} {metaContext : MetaContext}
    {free : FreeTypeContext} {frame : TypingFrame} {scope : MatchingScope}
    {request : Request} {trace : List Event} :
    checkUnorderedAt language metaContext free frame scope request trace = true ↔
      UnorderedAt language metaContext free frame scope request trace := by
  constructor
  · intro checked
    simp only [checkUnorderedAt, Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨⟨ambient, localDepth⟩, checked⟩ := checked
    split at checked
    · rename_i _ kind schema rest actual input event innerTrace schemaEq inputEq
      simp only [Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨⟨⟨kindEq, eventKind⟩, path⟩, checked⟩ := checked
      subst actual
      obtain ⟨⟨element, allocation⟩, read⟩ := Option.isSome_iff_exists.mp checked
      exact ⟨ambient, localDepth, kind, schema, rest, input, event.decisions, innerTrace, allocation,
        element, schemaEq, inputEq, by cases event; simp_all, read⟩
    · cases checked
  · rintro ⟨ambient, localDepth, kind, schema, rest, input, decisions, innerTrace, allocation, element,
      schemaEq, inputEq, traceEq, read⟩
    simp [checkUnorderedAt, ambient, localDepth, schemaEq, inputEq, traceEq, read]

/-- Select the declared carrier for the unordered root of a scoped match.
The existing matcher supplies the argument matches and the assignment. -/
def unorderedInterpretation (compare : Comparison) (language : LanguageDef.Source)
    (metaContext : MetaContext) (free : FreeTypeContext) (frame : TypingFrame) :
    MatchingInterpretation Event where
  InputAt := (matchingInterpretation compare).InputAt
  MatchesAt := fun request trace final scope =>
    match scope with
    | none => (matchingInterpretation compare).Matches request trace final
    | some scope => (matchingInterpretation compare).Matches request trace final ∧
        UnorderedAt language metaContext free frame scope request trace
  extensionAt := by
    intro request trace final scope matched
    cases scope with
    | none => exact (matchingInterpretation compare).extension matched
    | some scope => exact (matchingInterpretation compare).extension matched.1

section CollectionRule

open Mettapedia.OSLF.MeTTaIL

/-- Match the rule's left side at the focus recorded by its job. -/
def rootRequest (job : GeneralRuleJobs.Job) : GeneralScopedMatchMachine.Request :=
  ⟨job.declaration.rule, job.declaration.binding.spec, job.site.focusBound.length,
    .left, [], 0, [], job.declaration.rule.left, job.site.focus⟩

/-- Finish a collection rule at the scope of its chosen site and retain
the declaration alongside the resulting firing evidence. -/
def finishCollectionRule? (dynamic : GeneralPremise.DynamicProvider) (plan : GeneralExecutionAdmission.Plan)
    (bound : List TypeExpr) (type : TypeExpr) (job : GeneralRuleJobs.Job)
    (metaContext : MetaContext) (frame : TypingFrame) (trace : List EquationalScopedReceipts.Event)
    (captured completed : Assignment) (history : List (GeneralPremise.Event EquationalScopedReceipts.Event)) :
    Option (TypingFrame × GeneralRuleJobs.Receipt EquationalScopedReceipts.Event) :=
  let environment := GeneralPlanEnvironment.environmentWith plan dynamic
  if checkUnorderedAt environment.language metaContext environment.free frame
      ⟨job.site.focusBound, [], job.site.focusType⟩ (rootRequest job) trace then
    (GeneralRuleJobs.finishWith? dynamic plan bound type job trace captured completed history).map (frame, ·)
  else none

/-- A completed collection rule carries a match at its actual scoped site,
as well as the shared conclusion and refill evidence. -/
theorem finishCollectionRule_sound {compare : EquationalScopedMatching.Comparison}
    {dynamic : GeneralPremise.DynamicProvider} {plan : GeneralExecutionAdmission.Plan}
    {bound : List TypeExpr} {type : TypeExpr} {source : Pattern} {job : GeneralRuleJobs.Job}
    {metaContext : MetaContext} {frame selected : TypingFrame}
    {trace : List EquationalScopedReceipts.Event} {captured completed : Assignment}
    {history : List (GeneralPremise.Event EquationalScopedReceipts.Event)}
    {receipt : GeneralRuleJobs.Receipt EquationalScopedReceipts.Event}
    (licensed : job.Valid plan bound type source)
    (matched : (matchingInterpretation compare).Matches (rootRequest job) trace captured)
    (premises : GeneralPremise.Interpreted.PremisesHold (matchingInterpretation compare)
      (GeneralPlanEnvironment.environmentWith plan dynamic) job.context
      job.declaration.rule.premises captured completed history)
    (emitted : finishCollectionRule? dynamic plan bound type job metaContext frame trace captured completed history =
      some (selected, receipt)) :
    selected = frame ∧ receipt.ValidInWith (matchingInterpretation compare) dynamic plan bound type source ∧
      let environment := GeneralPlanEnvironment.environmentWith plan dynamic
      (unorderedInterpretation compare environment.language metaContext environment.free selected).MatchesAt
        (rootRequest job) trace captured (some ⟨job.site.focusBound, [], job.site.focusType⟩) := by
  unfold finishCollectionRule? at emitted
  dsimp only at emitted
  split at emitted
  · rename_i compatible
    obtain ⟨finished, made, same⟩ := Option.map_eq_some_iff.mp emitted
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨rfl, GeneralRuleJobs.finishWith_interpreted_sound licensed matched premises made,
      matched, checkUnorderedAt_eq_true_iff.mp compatible⟩
  · cases emitted

/-- Every valid firing admitted at its chosen collection declaration
finishes with that declaration and firing evidence. -/
theorem finishCollectionRule_complete {compare : EquationalScopedMatching.Comparison}
    {dynamic : GeneralPremise.DynamicProvider} {plan : GeneralExecutionAdmission.Plan}
    {bound : List TypeExpr} {type : TypeExpr} {source : Pattern}
    {metaContext : MetaContext} {frame : TypingFrame}
    {receipt : GeneralRuleJobs.Receipt EquationalScopedReceipts.Event}
    (valid : receipt.ValidInWith (matchingInterpretation compare) dynamic plan bound type source)
    (matched : let environment := GeneralPlanEnvironment.environmentWith plan dynamic
      (unorderedInterpretation compare environment.language metaContext environment.free frame).MatchesAt
        (rootRequest receipt.job) receipt.matcherTrace receipt.captured
        (some ⟨receipt.job.site.focusBound, [], receipt.job.site.focusType⟩)) :
    finishCollectionRule? dynamic plan bound type receipt.job metaContext frame receipt.matcherTrace
      receipt.captured receipt.completed receipt.premiseHistory = some (frame, receipt) := by
  have admitted := checkUnorderedAt_eq_true_iff.mpr matched.2
  simp only [finishCollectionRule?, ite_eq_left admitted, GeneralRuleJobs.finishWith_interpreted_complete valid,
    Option.map_some]

end CollectionRule

#print axioms finishCollectionRule_sound
#print axioms finishCollectionRule_complete
#print axioms mem_formedDeclarations
#print axioms Formed.input_hasType
#print axioms Formed.selection_hasType
#print axioms Formed.allocation_hasType
#print axioms readAllocation?_eq_some_iff
#print axioms Formed.unorderedMatch_iff
#print axioms readAllocation_open
#print axioms Formed.presentMatch

end Mettapedia.GSLT.Compilation.Uniform.CollectionInputs
