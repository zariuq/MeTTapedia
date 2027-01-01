module

public import Mettapedia.GSLT.LanguageDef.SchemaSortInference
public import Mettapedia.Data.List.EraseDups

/-!
# The sorts of a language's relations, inferred with those of its variables

A query premise `r(a₀, …, aₙ₋₁)` reads its arguments at the argument sorts of `r` at arity `n`
(`SortedRewriting.relationArgTypes?`). A relation's argument sorts are determined as a variable's are: by the positions
where its arguments are used, across every premise of the language that queries it. A declared signature takes
precedence and is checked against every use (`SchemaSortInference.argumentReading`). This module infers the
signatures of the relations a language's equations and rules query, by the one inference that sorts their variables.

* **Readings under known relation sorts.** The readings of a schema (`SchemaSortInference.premisesReadings`) take the
  known sorts of relation arguments: an argument whose sort is known is read there, and one whose sort is not known at
  each sort its root determines. A reading is consistent when every occurrence stands at the sort its context gives
  its variable (`consistent`); the consistent readings of a schema at its candidate sorts are its partial readings
  (`partialReadings`). A variable used as a query argument and elsewhere fixes the relation's argument sort, and an
  argument's known sort fixes the variables it holds.
* **Evidence.** Under a reading's context, an argument whose relation argument's sort is not known and whose root
  determines exactly one sort gives that sort (`argumentEvidence`, `premiseEvidence`, `schemaEvidence`). A schema
  determines what every one of its partial readings gives (`consensus`).
* **Learning.** Starting from the declared signatures, every round adds what the schemas determine, until every
  queried argument has a sort or a round adds nothing (`learn`). Two sorts for one relation argument are refused (`SortInferenceError.relationIllSorted`).
* **Signatures.** Each relation and arity the schemas query and no signature declares gets the learned sorts of its
  arguments (`learnedSignatures`). An argument that no reading determines is refused as undetermined, and one that two
  readings give different sorts as ambiguous (`argumentSort`). The inferred signatures are the declared ones followed
  by the learned ones (`inferSignatures`); for a language, those of its equations and rules (`inferLanguageSignatures`).

The rules and equations are then read with the inferred signatures, each by `SchemaSortInference.inferRuleTypeContext`
and `SchemaSortInference.inferEquationTypeContext`.

A typing of a list of schemas (`SchemasTyping`) types each at one of its candidates over relation signatures; a
typing of a language (`LanguageTyping`) types its equations and rules with their premises. For a valid grammar whose
bare collection choice is deterministic, and every typing whose signatures keep the declared ones, declared at most
once per relation and arity:

* `learn_sound`: every learned sort is the typing's;
* `inferSignatures_spec`: the inferred signatures declare every queried relation once per arity, and are the declared
  ones and learned ones;
* `inferSignatures_agree`: the inferred signatures are the typing's at every queried relation and arity;
* `inferSignatures_untyped`: schemas refused for a relation argument at two sorts have no typing;
* `inferLanguageSorts_sound`: the inferred signatures and the contexts inferred with them type every rule and
  equation of a typed language, every premise included, at the typing's scope, sort and binders, and agree with the
  typing's contexts on every variable.

All definitions recurse structurally, so they evaluate by `decide` and `rfl` on concrete presentations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.LanguageSortInference

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope EquationTyping)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (candidates Occurrence SortInferenceError RelationArgument
  occurrences)
open Mettapedia.GSLT.LanguageDef.SchemaSortInference

/-! ## Evidence -/

/-- **The sorts known after learning**: those the signatures give, then those learned. -/
def knownSorts (signatures : List LogicRelationDecl) (learned : List (RelationArgument × TypeExpr))
    (argument : RelationArgument) : Option TypeExpr :=
  (signatureSorts signatures argument).or (learned.lookup argument)

/-- **What a query's arguments determine of their relation**, from the one at `index` on, under a context: the sort
of each argument whose relation argument's sort is not known and whose root determines exactly one sort. -/
def argumentEvidence (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr)
    (context : List (String × TypeExpr)) (relation : String) (arity : Nat) :
    Nat → List Pattern → List (RelationArgument × TypeExpr)
  | _, [] => []
  | index, pattern :: patterns =>
      (match relationSorts ⟨relation, arity, index⟩, (rootCandidates language context pattern).eraseDups with
        | none, [sort] => [(⟨relation, arity, index⟩, sort)]
        | _, _ => []) ++ argumentEvidence language relationSorts context relation arity (index + 1) patterns

/-- **What a premise determines of the sorts of relation arguments** under a context: what its query's arguments
determine, and inside a universal premise over a collection the context sorts, what its body does with the parameter
at the element sort. -/
def premiseEvidence (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr) :
    List (String × TypeExpr) → Premise → List (RelationArgument × TypeExpr)
  | context, .relationQuery relation arguments =>
      argumentEvidence language relationSorts context relation arguments.length 0 arguments
  | context, .forAll collection parameter body =>
      match FreeTypeContext.ofList context collection with
      | some (.collection _ element) => premiseEvidence language relationSorts ((parameter, element) :: context) body
      | _ => []
  | _, _ => []

/-- What the premises of a schema determine under the context of a reading. -/
def schemaEvidence (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema)
    (found : List Occurrence) : List (RelationArgument × TypeExpr) :=
  schema.premises.flatMap (premiseEvidence language relationSorts (readingContext schema found))

/-- **A consistent reading**: every occurrence stands at the sort its context gives its variable. -/
def consistent (schema : Schema) (found : List Occurrence) : Bool :=
  found.all fun occurrence =>
    FreeTypeContext.ofList (readingContext schema found) occurrence.name == some occurrence.sort

/-- **The partial readings of a schema** at its candidate sorts: its consistent readings, whose variables need not
all have sorts yet. -/
def partialReadings (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema)
    (sorts : List TypeExpr) : List (List Occurrence) :=
  (sorts.flatMap fun type =>
      premisesReadings language relationSorts schema (pairOccurrences language schema.left schema.right type)
        schema.premises).filterMap fun
    | .ok found => if consistent schema found then some found else none
    | .error _ => none

/-- Use the evidence common to all partial readings. A transition
between different sorts may have no homogeneous reading. Its written
argument types and the roots of its premises still constrain calls. -/
def consensus (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema)
    (sorts : List TypeExpr) : List (RelationArgument × TypeExpr) :=
  match partialReadings language relationSorts schema sorts with
  | [] => schema.premises.flatMap (premiseEvidence language relationSorts schema.typeContext)
  | first :: others => (schemaEvidence language relationSorts schema first).filter fun entry =>
      others.all fun found => decide (entry ∈ schemaEvidence language relationSorts schema found)

/-- Whether a schema queries a relation. -/
def queries (schema : Schema) : Bool :=
  schema.premises.any fun premise => !premise.relationCalls.isEmpty

/-- What a list of schemas, each with its candidate sorts, determines in one round: what each schema that queries a
relation determines; the others determine nothing. -/
def roundEvidence (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr)
    (schemas : List (Schema × List TypeExpr)) : List (RelationArgument × TypeExpr) :=
  (schemas.filter fun entry => queries entry.1).flatMap fun entry =>
    consensus language relationSorts entry.1 entry.2

/-- The first relation argument that evidence gives two sorts, with both. -/
def conflict (evidence : List (RelationArgument × TypeExpr)) : Option (RelationArgument × TypeExpr × TypeExpr) :=
  evidence.findSome? fun entry =>
    (evidence.find? fun other => other.1 == entry.1 && other.2 != entry.2).map fun other =>
      (entry.1, entry.2, other.2)

/-! ## Learning -/

/-- **The relations and arities a list of schemas queries**, each once, in order. -/
def queriedRelations (schemas : List (Schema × List TypeExpr)) : List (String × Nat) :=
  ((schemas.flatMap fun entry => entry.1.premises).flatMap Premise.relationCalls).eraseDups

/-- The arguments of the relations a list of schemas queries. -/
def queriedArguments (schemas : List (Schema × List TypeExpr)) : List RelationArgument :=
  (queriedRelations schemas).flatMap fun call => (List.range call.2).map fun index => ⟨call.1, call.2, index⟩

/-- **Learning the sorts of relation arguments**, at most `fuel` rounds, after the sorts `learned`: each round adds
what the schemas determine under the sorts known so far, until every queried argument has a sort or a round adds
nothing. Two sorts for one relation argument are refused. -/
def learn (language : LanguageDef.Source) (signatures : List LogicRelationDecl) (schemas : List (Schema × List TypeExpr)) :
    Nat → List (RelationArgument × TypeExpr) → Except SortInferenceError (List (RelationArgument × TypeExpr))
  | 0, learned => .ok learned
  | fuel + 1, learned =>
      if (queriedArguments schemas).all fun argument => (knownSorts signatures learned argument).isSome then
        .ok learned
      else
        match roundEvidence language (knownSorts signatures learned) schemas with
        | [] => .ok learned
        | evidence@(_ :: _) =>
            match conflict evidence with
            | some (argument, first, second) => .error (.relationIllSorted argument first second)
            | none => learn language signatures schemas fuel (learned ++ evidence)

/-- The number of relation arguments a list of schemas queries, one per argument of each query: a bound on the
rounds learning adds to. -/
def argumentCount (schemas : List (Schema × List TypeExpr)) : Nat :=
  (((schemas.flatMap fun entry => entry.1.premises).flatMap Premise.relationCalls).map Prod.snd).sum

/-- **A signature's relation and arity.** -/
def signatureKey (signature : LogicRelationDecl) : String × Nat :=
  (signature.name, signature.argTypes.length)

/-- Whether no signature declares a relation at an arity. -/
def undeclared (signatures : List LogicRelationDecl) (call : String × Nat) : Bool :=
  signatures.all fun signature => signatureKey signature != call

/-- **The sort of one relation argument**, once learning has stopped: its known sort; otherwise refused as ambiguous
when two partial readings give it two sorts, and as undetermined when none does. -/
def argumentSort (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr)
    (schemas : List (Schema × List TypeExpr)) (argument : RelationArgument) : Except SortInferenceError TypeExpr :=
  match relationSorts argument with
  | some sort => .ok sort
  | none =>
      match ((schemas.flatMap fun entry => (partialReadings language relationSorts entry.1 entry.2).flatMap
          (schemaEvidence language relationSorts entry.1)).filter fun entry => entry.1 == argument) with
      | (_, first) :: others =>
          match others.find? fun entry => entry.2 != first with
          | some (_, second) => .error (.relationAmbiguous argument first second)
          | none => .error (.relationUndetermined argument)
      | [] => .error (.relationUndetermined argument)

/-- **The signature of a queried relation at an arity**: the sorts of its arguments. -/
def signatureOf (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr)
    (schemas : List (Schema × List TypeExpr)) (call : String × Nat) : Except SortInferenceError LogicRelationDecl :=
  ((List.range call.2).mapM fun index => argumentSort language relationSorts schemas ⟨call.1, call.2, index⟩).map
    fun argTypes => { name := call.1, argTypes }

/-- **The signatures learned**: one for each relation and arity the schemas query and no signature declares. -/
def learnedSignatures (language : LanguageDef.Source) (signatures : List LogicRelationDecl)
    (schemas : List (Schema × List TypeExpr)) (relationSorts : RelationArgument → Option TypeExpr) :
    Except SortInferenceError (List LogicRelationDecl) :=
  ((queriedRelations schemas).filter (undeclared signatures)).mapM (signatureOf language relationSorts schemas)

/-- **The relation signatures of a list of schemas**, each with its candidate sorts: the declared signatures, then
those learned for the relations the schemas query and none declares. -/
def inferSignatures (language : LanguageDef.Source) (signatures : List LogicRelationDecl)
    (schemas : List (Schema × List TypeExpr)) : Except SortInferenceError (List LogicRelationDecl) :=
  match learn language signatures schemas (argumentCount schemas) [] with
  | .error reason => .error reason
  | .ok learned => (learnedSignatures language signatures schemas (knownSorts signatures learned)).map
      (signatures ++ ·)

/-- **The schemas of a language**: its equations at the sorts their sides' roots determine, and its rules at the
sort their left side's root determines. -/
def languageSchemas (language : LanguageDef.Source) : List (Schema × List TypeExpr) :=
  language.equations.map (fun equation => (Schema.ofEquation equation, candidates language equation)) ++
    language.rewrites.map fun rule => (Schema.ofRule rule, ruleCandidates language rule)

/-- **The relation signatures of a language**, inferred from its equations and rules with the sorts of their
variables. -/
def inferLanguageSignatures (language : LanguageDef.Source) (signatures : List LogicRelationDecl) :
    Except SortInferenceError (List LogicRelationDecl) :=
  inferSignatures language signatures (languageSchemas language)

/-! ## Typings -/

/-- **A typing of schemas** over relation signatures: each schema typed at one of its candidate sorts, over a context
that keeps its declarations. -/
def SchemasTyping (language : LanguageDef.Source) (signatures : List LogicRelationDecl)
    (schemas : List (Schema × List TypeExpr)) : Prop :=
  ∀ entry ∈ schemas, ∃ context type, type ∈ entry.2 ∧
    (∀ name ∈ entry.1.variables, ∀ sort,
      FreeTypeContext.ofList entry.1.typeContext name = some sort → FreeTypeContext.ofList context name = some sort) ∧
    SchemaTyping language signatures entry.1 context type

/-- **A typing of a language** over relation signatures: each equation and each rule typed at one of its candidate
sorts, over a context that keeps its declarations, with every premise typed in its scope, a rule's over the variables
of its premises. -/
structure LanguageTyping (language : LanguageDef.Source) (signatures : List LogicRelationDecl) : Prop where
  equations : ∀ equation ∈ language.equations, ∃ context scope type, type ∈ candidates language equation ∧
    (∀ name declared, FreeTypeContext.ofList equation.typeContext name = some declared →
      FreeTypeContext.ofList context name = some declared) ∧
    EquationTyping language { equation with typeContext := context } scope type ∧
    ∀ premise ∈ equation.premises, ∃ binders, PremiseTyping language signatures scope context binders premise
  rules : ∀ rule ∈ language.rewrites, ∃ context scope type, type ∈ ruleCandidates language rule ∧
    (∀ name declared, FreeTypeContext.ofList rule.typeContext name = some declared →
      FreeTypeContext.ofList context name = some declared) ∧
    RuleTyping language { rule with typeContext := context } scope type ∧
    ∀ premise ∈ rule.premises, ∃ binders,
      PremiseTyping language signatures scope (premiseContext { rule with typeContext := context }) binders premise

/-! ## Evidence is the typing's -/

section Evidence

variable {language : LanguageDef.Source} {signatures : List LogicRelationDecl}
  {relationSorts : RelationArgument → Option TypeExpr}

/-- **Typed query arguments determine the typing's sorts**: each sort their evidence gives is the typing's at its
argument. -/
theorem argumentEvidence_sound {metaContext : MetaContext} {context reading : List (String × TypeExpr)}
    (answers : Answers metaContext context) {relation : String} {arity : Nat} :
    ∀ {index : Nat} {patterns : List Pattern} {types : List TypeExpr},
      List.Forall₂ (ScopedHasType language metaContext []) patterns types →
      (∀ name ∈ Pattern.freeFvarNamesList patterns, ∀ sort,
        FreeTypeContext.ofList reading name = some sort → FreeTypeContext.ofList context name = some sort) →
      ∀ entry ∈ argumentEvidence language relationSorts reading relation arity index patterns,
        ∃ offset, entry.1 = ⟨relation, arity, index + offset⟩ ∧ types[offset]? = some entry.2
  | _, [], [], .nil, _ => fun _ member => nomatch member
  | index, pattern :: patterns, type :: types, .cons head tail, agree => by
      intro entry member
      simp only [argumentEvidence, List.mem_append] at member
      rcases member with here | there
      · cases known : relationSorts ⟨relation, arity, index⟩ with
        | some _ => simp [known] at here
        | none =>
            cases computed : (rootCandidates language reading pattern).eraseDups with
            | nil => simp [known, computed] at here
            | cons sort others =>
                cases others with
                | cons _ _ => simp [known, computed] at here
                | nil =>
                    simp only [known, computed, List.mem_singleton] at here
                    subst here
                    have present : rootCandidates language reading pattern ≠ [] := fun empty => by
                      rw [empty] at computed
                      cases computed
                    have member := mem_rootCandidates answers head (rootSorted_of_rootCandidates present)
                      fun name inside => agree name (by
                        simp only [Pattern.freeFvarNamesList, List.mem_append]
                        exact .inl inside)
                    rw [← List.mem_eraseDups, computed, List.mem_singleton] at member
                    exact ⟨0, rfl, by simp [member]⟩
      · obtain ⟨offset, named, typedAt⟩ := argumentEvidence_sound answers tail (fun name inside => agree name (by
          simp only [Pattern.freeFvarNamesList, List.mem_append]
          exact .inr inside)) entry there
        exact ⟨offset + 1, by rw [named, Nat.add_assoc, Nat.add_comm 1 offset], by simpa using typedAt⟩

/-- **A typed premise determines the typing's sorts**, under any context that agrees with the typing's on the
premise's variables. -/
theorem premiseEvidence_sound {scope : BinderScope} :
    ∀ {context : List (String × TypeExpr)} {binders : List TypeExpr} {premise : Premise},
      PremiseTyping language signatures scope context binders premise →
      ∀ {reading : List (String × TypeExpr)},
        (∀ name ∈ premiseTypedVariables premise, ∀ sort,
          FreeTypeContext.ofList reading name = some sort → FreeTypeContext.ofList context name = some sort) →
        ∀ entry ∈ premiseEvidence language relationSorts reading premise,
          signatureSorts signatures entry.1 = some entry.2 := by
  intro context binders premise typed
  induction typed with
  | congruence => intro _ _ entry member; simp [premiseEvidence] at member
  | scopedStep => intro _ _ entry member; simp [premiseEvidence] at member
  | freshness => intro _ _ entry member; simp [premiseEvidence] at member
  | @relationQuery typeContext bound relation arguments argTypes found argumentsTyped =>
      intro reading agree entry member
      obtain ⟨offset, named, typedAt⟩ := argumentEvidence_sound captureContext_sound argumentsTyped agree entry
        (by simpa only [premiseEvidence] using member)
      rw [named]
      simpa [signatureSorts, found] using typedAt
  | @forAll typeContext bound collection parameter body kind elementType declared _ _ bodyHypothesis =>
      intro reading agree entry member
      cases lookup : FreeTypeContext.ofList reading collection with
      | none => simp [premiseEvidence, lookup] at member
      | some sort =>
          have same := agree collection List.mem_cons_self sort lookup
          rw [declared, Option.some.injEq] at same
          subst same
          simp only [premiseEvidence, lookup] at member
          refine bodyHypothesis (fun name inside sort found => ?_) entry member
          by_cases isParameter : parameter = name
          · subst isParameter
            simpa [FreeTypeContext.ofList] using found
          · simp only [FreeTypeContext.ofList, isParameter, ite_false] at found ⊢
            exact agree name (List.mem_cons_of_mem _
              (List.mem_filter.mpr ⟨inside, by simpa using Ne.symm isParameter⟩)) sort found

/-- No common sort for the endpoints is needed to justify a query's
declared argument types. Every typing of its premises agrees. -/
theorem consensus_of_premises {schema : Schema} {sorts : List TypeExpr}
    (empty : partialReadings language relationSorts schema sorts = [])
    {context : List (String × TypeExpr)} {scope : BinderScope}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    (premisesTyped : ∀ premise ∈ schema.premises, ∃ binders,
      PremiseTyping language signatures scope context binders premise) :
    ∀ entry ∈ consensus language relationSorts schema sorts, signatureSorts signatures entry.1 = some entry.2 := by
  intro entry member
  rw [consensus,empty] at member
  obtain ⟨premise,inside,seen⟩ := List.mem_flatMap.mp member
  obtain ⟨_,typed⟩ := premisesTyped premise inside
  exact premiseEvidence_sound typed (fun name occurs => keeps name
    (premiseTypedVariables_subset inside occurs)) entry seen

/-- **A reading that stands at a typing's sorts determines the typing's sorts.** -/
theorem schemaEvidence_sound {schema : Schema} {context : List (String × TypeExpr)} {found : List Occurrence}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    (sorted : Sorted context found) {scope : BinderScope}
    (premisesTyped : ∀ premise ∈ schema.premises, ∃ binders,
      PremiseTyping language signatures scope context binders premise) :
    ∀ entry ∈ schemaEvidence language relationSorts schema found, signatureSorts signatures entry.1 = some entry.2 := by
  intro entry member
  obtain ⟨premise, inPremises, fromPremise⟩ := List.mem_flatMap.mp member
  obtain ⟨binders, premiseTyped⟩ := premisesTyped premise inPremises
  exact premiseEvidence_sound premiseTyped (fun name inside _ lookup =>
    readingContext_sorted keeps sorted (premiseTypedVariables_subset inPremises inside) lookup) entry fromPremise

/-- A reading that stands at a typing's sorts, over a context that keeps the declarations, is consistent. -/
theorem consistent_of_sorted {schema : Schema} {context : List (String × TypeExpr)} {found : List Occurrence}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    (sorted : Sorted context found) (named : ∀ occurrence ∈ found, occurrence.name ∈ schema.variables) :
    consistent schema found = true := by
  refine List.all_eq_true.mpr fun occurrence member => ?_
  obtain ⟨sort, lookup⟩ := Option.isSome_iff_exists.mp
    (readingContext_isSome (named occurrence member) (.inr ⟨occurrence, member, rfl⟩))
  have same := readingContext_sorted keeps sorted (named occurrence member) lookup
  rw [sorted occurrence member, Option.some.injEq] at same
  simp [lookup, same]

/-- **A typing at a candidate is a partial reading.** -/
theorem mem_partialReadings (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (keepsRelations : KeepsRelations relationSorts signatures) {schema : Schema} {sorts : List TypeExpr}
    {context : List (String × TypeExpr)}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    {type : TypeExpr} (candidate : type ∈ sorts) (typed : SchemaTyping language signatures schema context type) :
    ∃ found ∈ partialReadings language relationSorts schema sorts, Sorted context found := by
  obtain ⟨found, read, sorted, named, _⟩ := schemaReading_typed valid choice keepsRelations keeps typed
  refine ⟨found, List.mem_filterMap.mpr ⟨.ok found, List.mem_flatMap.mpr ⟨type, candidate, read⟩, ?_⟩, sorted⟩
  simp [consistent_of_sorted keeps sorted named]

/-- **What a typed schema determines is the typing's.** -/
theorem consensus_sound (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (keepsRelations : KeepsRelations relationSorts signatures) {schema : Schema} {sorts : List TypeExpr}
    {context : List (String × TypeExpr)}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    {type : TypeExpr} (candidate : type ∈ sorts) (typed : SchemaTyping language signatures schema context type) :
    ∀ entry ∈ consensus language relationSorts schema sorts, signatureSorts signatures entry.1 = some entry.2 := by
  obtain ⟨found, read, sorted⟩ := mem_partialReadings valid choice keepsRelations keeps candidate typed
  obtain ⟨scope, premisesTyped⟩ := typed.premises
  intro entry member
  unfold consensus at member
  cases listed : partialReadings language relationSorts schema sorts with
  | nil =>
      rw [listed] at read
      cases read
  | cons first others =>
      rw [listed] at member read
      obtain ⟨inFirst, everywhere⟩ := List.mem_filter.mp member
      refine schemaEvidence_sound (relationSorts := relationSorts) keeps sorted premisesTyped entry ?_
      rcases List.mem_cons.mp read with rfl | later
      · exact inFirst
      · exact of_decide_eq_true (List.all_eq_true.mp everywhere found later)

/-- **What typed schemas determine in a round is the typing's.** -/
theorem roundEvidence_sound (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (keepsRelations : KeepsRelations relationSorts signatures) {schemas : List (Schema × List TypeExpr)}
    (typed : SchemasTyping language signatures schemas) :
    ∀ entry ∈ roundEvidence language relationSorts schemas, signatureSorts signatures entry.1 = some entry.2 := by
  intro entry member
  obtain ⟨schema, inQuerying, fromSchema⟩ := List.mem_flatMap.mp member
  obtain ⟨context, type, candidate, keeps, schemaTyped⟩ := typed schema (List.mem_filter.mp inQuerying).1
  exact consensus_sound valid choice keepsRelations keeps candidate schemaTyped entry fromSchema

#print axioms consensus_of_premises

end Evidence

/-! ## Learning is sound -/

theorem mem_of_lookup {argument : RelationArgument} {sort : TypeExpr} :
    ∀ {entries : List (RelationArgument × TypeExpr)}, entries.lookup argument = some sort → (argument, sort) ∈ entries
  | [], found => by simp [List.lookup] at found
  | (key, value) :: rest, found => by
      by_cases same : argument = key
      · subst same
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at found
        subst found
        exact List.mem_cons_self
      · have skipped : (argument == key) = false := by simpa using same
        simp only [List.lookup, skipped] at found
        exact List.mem_cons_of_mem _ (mem_of_lookup found)

/-- **Known sorts are kept** when the declared ones are and every learned one is the typing's. -/
theorem keepsRelations_knownSorts {signatures typing : List LogicRelationDecl}
    {learned : List (RelationArgument × TypeExpr)}
    (keepsDeclared : KeepsRelations (signatureSorts signatures) typing)
    (learnedSound : ∀ entry ∈ learned, signatureSorts typing entry.1 = some entry.2) :
    KeepsRelations (knownSorts signatures learned) typing := by
  intro argument sort known
  unfold knownSorts at known
  cases declared : signatureSorts signatures argument with
  | some declaredSort =>
      rw [declared] at known
      simp only [Option.some_or, Option.some.injEq] at known
      subst known
      exact keepsDeclared argument declaredSort declared
  | none =>
      rw [declared] at known
      simp only [Option.none_or] at known
      exact learnedSound (argument, sort) (mem_of_lookup known)

/-- What a conflict reports: two sorts the evidence gives one relation argument. -/
theorem conflict_spec {evidence : List (RelationArgument × TypeExpr)} {argument : RelationArgument}
    {first second : TypeExpr} (found : conflict evidence = some (argument, first, second)) :
    (argument, first) ∈ evidence ∧ (argument, second) ∈ evidence ∧ first ≠ second := by
  obtain ⟨entry, member, selected⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨other, otherFound, same⟩ := Option.map_eq_some_iff.mp selected
  have test := List.find?_some otherFound
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at test
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  refine ⟨member, ?_, fun equal => test.2 equal.symm⟩
  have otherMember := List.mem_of_find?_eq_some otherFound
  rw [← test.1]
  exact otherMember

section Learning

variable {language : LanguageDef.Source} {signatures typing : List LogicRelationDecl}
  {schemas : List (Schema × List TypeExpr)}

/-- **Every learned sort is the typing's**, when the declared ones are kept. -/
theorem learn_sound (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (typed : SchemasTyping language typing schemas)
    (keepsDeclared : KeepsRelations (signatureSorts signatures) typing) :
    ∀ {fuel : Nat} {learned result : List (RelationArgument × TypeExpr)},
      (∀ entry ∈ learned, signatureSorts typing entry.1 = some entry.2) →
      learn language signatures schemas fuel learned = .ok result →
      ∀ entry ∈ result, signatureSorts typing entry.1 = some entry.2
  | 0, learned, result, learnedSound, computed => by
      simp only [learn, Except.ok.injEq] at computed
      subst computed
      exact learnedSound
  | fuel + 1, learned, result, learnedSound, computed => by
      have round := roundEvidence_sound valid choice
        (keepsRelations_knownSorts keepsDeclared learnedSound) typed
      simp only [learn] at computed
      split at computed
      · simp only [Except.ok.injEq] at computed
        subst computed
        exact learnedSound
      cases evidence : roundEvidence language (knownSorts signatures learned) schemas with
      | nil =>
          simp only [evidence, Except.ok.injEq] at computed
          subst computed
          exact learnedSound
      | cons head tail =>
          rw [evidence] at round
          simp only [evidence] at computed
          cases conflicted : conflict (head :: tail) with
          | some found => simp [conflicted] at computed
          | none =>
              simp only [conflicted] at computed
              refine learn_sound valid choice typed keepsDeclared (fuel := fuel) (learned := learned ++ head :: tail)
                (fun entry member => ?_) computed
              rcases List.mem_append.mp member with old | new
              · exact learnedSound entry old
              · exact round entry new

/-- **Learning refuses only untypable schemas**: a relation argument given two sorts has no typing's sort. -/
theorem learn_untyped (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (typed : SchemasTyping language typing schemas)
    (keepsDeclared : KeepsRelations (signatureSorts signatures) typing) :
    ∀ {fuel : Nat} {learned : List (RelationArgument × TypeExpr)} {reason : SortInferenceError},
      (∀ entry ∈ learned, signatureSorts typing entry.1 = some entry.2) →
      learn language signatures schemas fuel learned ≠ .error reason
  | 0, _, _, _, computed => by simp [learn] at computed
  | fuel + 1, learned, reason, learnedSound, computed => by
      have round := roundEvidence_sound valid choice
        (keepsRelations_knownSorts keepsDeclared learnedSound) typed
      simp only [learn] at computed
      split at computed
      · cases computed
      cases evidence : roundEvidence language (knownSorts signatures learned) schemas with
      | nil => simp [evidence] at computed
      | cons head tail =>
          rw [evidence] at round
          simp only [evidence] at computed
          cases conflicted : conflict (head :: tail) with
          | some found =>
              obtain ⟨argument, first, second⟩ := found
              obtain ⟨firstMember, secondMember, different⟩ := conflict_spec conflicted
              have firstSound := round _ firstMember
              have secondSound := round _ secondMember
              rw [firstSound, Option.some.injEq] at secondSound
              exact different secondSound
          | none =>
              simp only [conflicted] at computed
              exact learn_untyped valid choice typed keepsDeclared (fuel := fuel) (learned := learned ++ head :: tail)
                (fun entry member => (List.mem_append.mp member).elim (learnedSound entry) (round entry)) computed

end Learning

/-! ## The inferred signatures -/

/-- **A query's typing reads its signatures only at its relation and arity.** -/
theorem premiseTyping_signatures {language : LanguageDef.Source} {first second : List LogicRelationDecl}
    {scope : BinderScope} :
    ∀ {context : List (String × TypeExpr)} {binders : List TypeExpr} {premise : Premise},
      PremiseTyping language first scope context binders premise →
      (∀ call ∈ premise.relationCalls, relationArgTypes? second call.1 call.2 = relationArgTypes? first call.1 call.2) →
      PremiseTyping language second scope context binders premise := by
  intro context binders premise typed
  induction typed with
  | congruence stepTyped => intro _; exact .congruence stepTyped
  | scopedStep stepTyped => intro _; exact .scopedStep stepTyped
  | freshness => intro _; exact .freshness
  | @relationQuery typeContext bound relation arguments argTypes found argumentsTyped =>
      intro agree
      exact .relationQuery (by rw [agree (relation, arguments.length) (by simp [Premise.relationCalls])]; exact found)
        argumentsTyped
  | forAll declared sameScope _ bodyHypothesis =>
      intro agree
      exact .forAll declared sameScope (bodyHypothesis fun call member => agree call (by
        simpa [Premise.relationCalls] using member))

/-- **A typed premise declares every relation it queries.** -/
theorem relationCalls_declared {language : LanguageDef.Source} {signatures : List LogicRelationDecl} {scope : BinderScope} :
    ∀ {context : List (String × TypeExpr)} {binders : List TypeExpr} {premise : Premise},
      PremiseTyping language signatures scope context binders premise →
      ∀ call ∈ premise.relationCalls, ∃ argTypes, relationArgTypes? signatures call.1 call.2 = some argTypes := by
  intro context binders premise typed
  induction typed with
  | congruence => intro _ member; simp [Premise.relationCalls] at member
  | scopedStep => intro _ member; simp [Premise.relationCalls] at member
  | freshness => intro _ member; simp [Premise.relationCalls] at member
  | @relationQuery typeContext bound relation arguments argTypes found =>
      intro call member
      simp only [Premise.relationCalls, List.mem_singleton] at member
      subst member
      exact ⟨argTypes, found⟩
  | forAll _ _ _ bodyHypothesis =>
      intro call member
      exact bodyHypothesis call (by simpa [Premise.relationCalls] using member)

theorem mem_queriedRelations {schemas : List (Schema × List TypeExpr)} {entry : Schema × List TypeExpr}
    (inSchemas : entry ∈ schemas) {premise : Premise} (inPremises : premise ∈ entry.1.premises)
    {call : String × Nat} (called : call ∈ premise.relationCalls) : call ∈ queriedRelations schemas :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨premise, List.mem_flatMap.mpr ⟨entry, inSchemas, inPremises⟩, called⟩)


theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (list : List α), list.eraseDups.Nodup := List.nodup_eraseDups

theorem forall₂_of_mapM {α β ε : Type} {function : α → Except ε β} :
    ∀ {inputs : List α} {outputs : List β}, inputs.mapM function = .ok outputs →
      List.Forall₂ (fun input output => function input = .ok output) inputs outputs
  | [], outputs, computed => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact .nil
  | input :: inputs, outputs, computed => by
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at computed
      cases head : function input with
      | error _ => simp [head] at computed
      | ok output =>
          simp only [head] at computed
          cases tail : inputs.mapM function with
          | error _ => simp [tail] at computed
          | ok rest =>
              simp only [tail, Except.ok.injEq] at computed
              subst computed
              exact .cons head (forall₂_of_mapM tail)

theorem exists_of_mapM_error {α β ε : Type} {function : α → Except ε β} {reason : ε} :
    ∀ {inputs : List α}, inputs.mapM function = .error reason → ∃ input ∈ inputs, function input = .error reason
  | [], computed => by simp [List.mapM_nil, pure, Except.pure] at computed
  | input :: inputs, computed => by
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at computed
      cases head : function input with
      | error failure =>
          simp only [head, Except.error.injEq] at computed
          subst computed
          exact ⟨input, List.mem_cons_self, head⟩
      | ok output =>
          simp only [head] at computed
          cases tail : inputs.mapM function with
          | error failure =>
              simp only [tail, Except.error.injEq] at computed
              subst computed
              obtain ⟨other, member, failed⟩ := exists_of_mapM_error tail
              exact ⟨other, List.mem_cons_of_mem _ member, failed⟩
          | ok rest => simp [tail] at computed

theorem map_eq_of_forall₂ {β γ : Type} {function : β → γ} :
    ∀ {inputs : List γ} {outputs : List β}, List.Forall₂ (fun input output => function output = input) inputs outputs →
      outputs.map function = inputs
  | _, _, .nil => rfl
  | _, _, .cons head tail => by rw [List.map_cons, head, map_eq_of_forall₂ tail]

theorem exists_of_forall₂_right {α β : Type} {relation : α → β → Prop} :
    ∀ {inputs : List α} {outputs : List β}, List.Forall₂ relation inputs outputs →
      ∀ {output : β}, output ∈ outputs → ∃ input ∈ inputs, relation input output
  | _, _, .nil, _, member => nomatch member
  | _, _, .cons head tail, _, member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, List.mem_cons_self, head⟩
      · obtain ⟨input, inside, related⟩ := exists_of_forall₂_right tail later
        exact ⟨input, List.mem_cons_of_mem _ inside, related⟩

/-- A relation's argument sorts at an arity have that many sorts. -/
theorem length_of_relationArgTypes? {signatures : List LogicRelationDecl} {relation : String} {arity : Nat}
    {argTypes : List TypeExpr} (found : relationArgTypes? signatures relation arity = some argTypes) :
    argTypes.length = arity := by
  unfold relationArgTypes? at found
  split at found
  · rename_i signature listed
    simp only [Option.some.injEq] at found
    subst found
    have member : signature ∈ signatures.filter fun signature =>
        signature.name == relation && signature.argTypes.length == arity := by
      rw [listed]
      exact List.mem_singleton_self _
    have hit := (List.mem_filter.mp member).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    exact hit.2
  · cases found

/-- **One signature at a relation and arity is its argument sorts there.** -/
theorem relationArgTypes?_of_mem {signatures : List LogicRelationDecl} (distinct : (signatures.map signatureKey).Nodup)
    {signature : LogicRelationDecl} (member : signature ∈ signatures) :
    relationArgTypes? signatures signature.name signature.argTypes.length = some signature.argTypes := by
  have single : signatures.filter (fun other =>
      other.name == signature.name && other.argTypes.length == signature.argTypes.length) = [signature] := by
    induction signatures with
    | nil => cases member
    | cons first rest inductionHypothesis =>
        simp only [List.map_cons, List.nodup_cons] at distinct
        rcases List.mem_cons.mp member with rfl | later
        · rw [List.filter_cons_of_pos (by simp)]
          congr 1
          refine List.filter_eq_nil_iff.mpr fun other inRest hit => distinct.1 ?_
          simp only [Bool.and_eq_true, beq_iff_eq] at hit
          exact List.mem_map.mpr ⟨other, inRest, by simp [signatureKey, hit.1, hit.2]⟩
        · rw [List.filter_cons_of_neg]
          · exact inductionHypothesis distinct.2 later
          · intro hit
            simp only [Bool.and_eq_true, beq_iff_eq] at hit
            exact distinct.1 (List.mem_map.mpr ⟨signature, later, by simp [signatureKey, hit.1, hit.2]⟩)
  unfold relationArgTypes?
  rw [single]

/-- With no signature at a relation and arity, the relation has no argument sorts there. -/
theorem relationArgTypes?_append_undeclared {signatures added : List LogicRelationDecl} {relation : String}
    {arity : Nat} (absent : ∀ signature ∈ signatures, signatureKey signature ≠ (relation, arity)) :
    relationArgTypes? (signatures ++ added) relation arity = relationArgTypes? added relation arity := by
  unfold relationArgTypes?
  rw [List.filter_append, List.filter_eq_nil_iff.mpr fun signature member hit => absent signature member (by
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    simp [signatureKey, hit.1, hit.2]), List.nil_append]

/-- **What an inferred signature is**: what `signatureOf` computes. -/
theorem signatureOf_spec {language : LanguageDef.Source} {relationSorts : RelationArgument → Option TypeExpr}
    {schemas : List (Schema × List TypeExpr)} {call : String × Nat} {signature : LogicRelationDecl}
    (computed : signatureOf language relationSorts schemas call = .ok signature) :
    signatureKey signature = call ∧
      ∀ index < call.2, relationSorts ⟨call.1, call.2, index⟩ = signature.argTypes[index]? := by
  unfold signatureOf at computed
  cases sorts : (List.range call.2).mapM fun index => argumentSort language relationSorts schemas
      ⟨call.1, call.2, index⟩ with
  | error _ => simp [sorts, Except.map] at computed
  | ok argTypes =>
      simp only [sorts, Except.map, Except.ok.injEq] at computed
      subst computed
      have pointwise := forall₂_of_mapM sorts
      have lengths := pointwise.length_eq
      rw [List.length_range] at lengths
      refine ⟨by simp [signatureKey, ← lengths], fun index bound => ?_⟩
      show relationSorts ⟨call.1, call.2, index⟩ = argTypes[index]?
      have atIndex := pointwise.get (i := index) (by simpa using bound) (by omega)
      simp only [List.get_eq_getElem, List.getElem_range] at atIndex
      unfold argumentSort at atIndex
      split at atIndex
      · rename_i sort known
        simp only [Except.ok.injEq] at atIndex
        rw [known, List.getElem?_eq_getElem (by omega), atIndex]
      · split at atIndex
        · split at atIndex <;> cases atIndex
        · cases atIndex

/-- An argument's sort is refused only as ambiguous or undetermined. -/
theorem argumentSort_error {language : LanguageDef.Source} {relationSorts : RelationArgument → Option TypeExpr}
    {schemas : List (Schema × List TypeExpr)} {argument : RelationArgument} {reason : SortInferenceError}
    (refused : argumentSort language relationSorts schemas argument = .error reason) :
    ∀ other first second, reason ≠ .relationIllSorted other first second := by
  intro other first second same
  subst same
  unfold argumentSort at refused
  split at refused
  · cases refused
  · split at refused
    · split at refused <;> cases refused
    · cases refused

section Signatures

variable {language : LanguageDef.Source} {signatures : List LogicRelationDecl} {schemas : List (Schema × List TypeExpr)}

/-- **What the inferred signatures are**: the declared signatures and the learned ones, one for each queried relation
and arity no signature declares, with the known sorts of its arguments; every queried relation and arity has one
signature among them when the declared signatures have at most one. -/
theorem inferSignatures_spec (distinct : (signatures.map signatureKey).Nodup) {inferred : List LogicRelationDecl}
    (computed : inferSignatures language signatures schemas = .ok inferred) :
    ∃ learned, learn language signatures schemas (argumentCount schemas) [] = .ok learned ∧
      (inferred.map signatureKey).Nodup ∧
      (∀ call ∈ queriedRelations schemas, ∃ signature ∈ inferred, signatureKey signature = call) ∧
      ∀ signature ∈ inferred, signature ∈ signatures ∨
        (undeclared signatures (signatureKey signature) = true ∧
          ∀ index < signature.argTypes.length,
            knownSorts signatures learned ⟨signature.name, signature.argTypes.length, index⟩ =
              signature.argTypes[index]?) := by
  unfold inferSignatures at computed
  cases learned : learn language signatures schemas (argumentCount schemas) [] with
  | error _ => simp [learned] at computed
  | ok learnedSorts =>
      simp only [learned] at computed
      cases signaturesLearned : learnedSignatures language signatures schemas (knownSorts signatures learnedSorts) with
      | error _ => simp [signaturesLearned, Except.map] at computed
      | ok added =>
          simp only [signaturesLearned, Except.map, Except.ok.injEq] at computed
          subst computed
          have pointwise := forall₂_of_mapM signaturesLearned
          have keys : added.map signatureKey = (queriedRelations schemas).filter (undeclared signatures) :=
            map_eq_of_forall₂ (pointwise.imp fun _ _ computed => (signatureOf_spec computed).1)
          refine ⟨learnedSorts, rfl, ?_, fun call member => ?_, fun signature member => ?_⟩
          · rw [List.map_append, keys]
            refine List.nodup_append.mpr ⟨distinct,
              (nodup_eraseDups _).sublist List.filter_sublist, fun key declared call queried same => ?_⟩
            subst same
            obtain ⟨signature, inSignatures, rfl⟩ := List.mem_map.mp declared
            have none := (List.mem_filter.mp queried).2
            unfold undeclared at none
            simpa using List.all_eq_true.mp none signature inSignatures
          · by_cases fresh : undeclared signatures call = true
            · have inKeys : call ∈ added.map signatureKey := by
                rw [keys]
                exact List.mem_filter.mpr ⟨member, fresh⟩
              obtain ⟨signature, inAdded, named⟩ := List.mem_map.mp inKeys
              exact ⟨signature, List.mem_append_right _ inAdded, named⟩
            · unfold undeclared at fresh
              simp only [List.all_eq_true, bne_iff_ne, ne_eq, not_forall, not_not] at fresh
              obtain ⟨signature, inSignatures, named⟩ := fresh
              exact ⟨signature, List.mem_append_left _ inSignatures, named⟩
          · rcases List.mem_append.mp member with declared | inAdded
            · exact .inl declared
            · refine .inr ?_
              obtain ⟨call, inCalls, computedSignature⟩ := exists_of_forall₂_right pointwise inAdded
              obtain ⟨key, sorts⟩ := signatureOf_spec computedSignature
              have fresh := (List.mem_filter.mp inCalls).2
              rw [key]
              refine ⟨fresh, fun index bound => ?_⟩
              have named := key
              simp only [signatureKey, Prod.ext_iff] at named
              rw [named.1, named.2]
              exact sorts index (by rw [← named.2]; exact bound)

/-- **The inferred signatures are the typing's** at every queried relation and arity, when the typing keeps the
declared signatures and those declare each relation and arity at most once. -/
theorem inferSignatures_agree (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    {typing : List LogicRelationDecl} (typed : SchemasTyping language typing schemas)
    (keepsDeclared : KeepsRelations (signatureSorts signatures) typing)
    (distinct : (signatures.map signatureKey).Nodup) {inferred : List LogicRelationDecl}
    (computed : inferSignatures language signatures schemas = .ok inferred) :
    ∀ call ∈ queriedRelations schemas, relationArgTypes? inferred call.1 call.2 = relationArgTypes? typing call.1 call.2 := by
  obtain ⟨learned, learnedComputed, inferredDistinct, declares, origin⟩ := inferSignatures_spec distinct computed
  have learnedSound := learn_sound valid choice typed keepsDeclared (learned := []) (fun _ member => nomatch member)
    learnedComputed
  have known := keepsRelations_knownSorts keepsDeclared learnedSound
  intro call member
  obtain ⟨signature, inInferred, named⟩ := declares call member
  have inferredLookup := relationArgTypes?_of_mem inferredDistinct inInferred
  simp only [signatureKey, Prod.ext_iff] at named
  rw [named.1, named.2] at inferredLookup
  rw [inferredLookup]
  -- the typing declares every queried relation and arity
  obtain ⟨premise, inPremises, called⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp member)
  obtain ⟨entry, inSchemas, premiseMember⟩ := List.mem_flatMap.mp inPremises
  obtain ⟨context, type, _, _, schemaTyped⟩ := typed entry inSchemas
  obtain ⟨scope, premisesTyped⟩ := schemaTyped.premises
  obtain ⟨binders, premiseTyped⟩ := premisesTyped premise premiseMember
  obtain ⟨typingTypes, typingLookup⟩ := relationCalls_declared premiseTyped call called
  rw [typingLookup]
  congr 1
  have typingLength := length_of_relationArgTypes? typingLookup
  refine List.ext_getElem? fun index => ?_
  by_cases inside : index < call.2
  · have kept : ∀ sort, signature.argTypes[index]? = some sort → typingTypes[index]? = some sort := by
      intro sort atIndex
      have learnedOrDeclared : knownSorts signatures learned ⟨call.1, call.2, index⟩ = some sort := by
        rcases origin signature inInferred with declared | ⟨_, sorts⟩
        · have declaredLookup := relationArgTypes?_of_mem distinct declared
          rw [named.1, named.2] at declaredLookup
          simp [knownSorts, signatureSorts, declaredLookup, atIndex]
        · have atSorts := sorts index (by rw [named.2]; exact inside)
          rw [named.1, named.2] at atSorts
          rw [atSorts, atIndex]
      have typingSort := known _ sort learnedOrDeclared
      simpa [signatureSorts, typingLookup] using typingSort
    have signatureLength : signature.argTypes.length = call.2 := named.2
    obtain ⟨sort, atIndex⟩ : ∃ sort, signature.argTypes[index]? = some sort :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [atIndex, kept sort atIndex]
  · have signatureLength : signature.argTypes.length = call.2 := named.2
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **Schemas refused for a relation argument at two sorts have no typing** whose signatures keep the declared ones. -/
theorem inferSignatures_untyped (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    {argument : RelationArgument} {first second : TypeExpr}
    (refused : inferSignatures language signatures schemas = .error (.relationIllSorted argument first second))
    {typing : List LogicRelationDecl} (keepsDeclared : KeepsRelations (signatureSorts signatures) typing) :
    ¬ SchemasTyping language typing schemas := by
  intro typed
  unfold inferSignatures at refused
  cases learned : learn language signatures schemas (argumentCount schemas) [] with
  | error reason =>
      simp only [learned, Except.error.injEq] at refused
      subst refused
      exact learn_untyped valid choice typed keepsDeclared (learned := []) (fun _ member => nomatch member) learned
  | ok learnedSorts =>
      simp only [learned] at refused
      cases signaturesLearned : learnedSignatures language signatures schemas (knownSorts signatures learnedSorts) with
      | ok _ => simp [signaturesLearned, Except.map] at refused
      | error reason =>
          simp only [signaturesLearned, Except.map, Except.error.injEq] at refused
          subst refused
          obtain ⟨call, _, failed⟩ := exists_of_mapM_error signaturesLearned
          unfold signatureOf at failed
          cases sorts : (List.range call.2).mapM fun index => argumentSort language
              (knownSorts signatures learnedSorts) schemas ⟨call.1, call.2, index⟩ with
          | ok _ => simp [sorts, Except.map] at failed
          | error failure =>
              simp only [sorts, Except.map, Except.error.injEq] at failed
              subst failed
              obtain ⟨index, _, failedAt⟩ := exists_of_mapM_error sorts
              exact argumentSort_error failedAt argument first second rfl

end Signatures

/-! ## The inferred signatures type a language -/

section Languages

variable {language : LanguageDef.Source} {signatures typing : List LogicRelationDecl}

/-- **A typing of a language is a typing of its schemas**, when no variable of a rule is a parameter of a universal
premise. -/
theorem schemasTyping_of_languageTyping (typed : LanguageTyping language typing)
    (quantified : ∀ rule ∈ language.rewrites, ∀ name ∈ (Schema.ofRule rule).variables,
      name ∉ rule.premises.flatMap LanguageDef.Source.premiseForAllParams) :
    SchemasTyping language typing (languageSchemas language) := by
  intro entry member
  rcases List.mem_append.mp member with fromEquations | fromRules
  · obtain ⟨equation, inEquations, rfl⟩ := List.mem_map.mp fromEquations
    obtain ⟨context, scope, type, candidate, keeps, equationTyped, premisesTyped⟩ :=
      typed.equations equation inEquations
    exact ⟨context, type, candidate, fun name _ sort lookup => keeps name sort lookup,
      schemaTyping_of_equationTyping equationTyped premisesTyped⟩
  · obtain ⟨rule, inRules, rfl⟩ := List.mem_map.mp fromRules
    obtain ⟨context, scope, type, candidate, keeps, ruleTyped, premisesTyped⟩ := typed.rules rule inRules
    refine ⟨premiseContext { rule with typeContext := context }, type, candidate, fun name inside sort lookup => ?_,
      schemaTyping_of_ruleTyping ruleTyped premisesTyped⟩
    rw [ofList_premiseContext (rule := { rule with typeContext := context }) (quantified rule inRules name inside)]
    exact keeps name sort lookup

/-- **The inferred signatures and the contexts inferred with them type a typed language**: at every queried relation
and arity the inferred signatures are the typing's; every rule and every equation whose positions anchor its
variables and whose context is inferred with them is typed with that context at the typing's scope and sort, every
premise at the typing's binders, and the context agrees with the typing's on every variable. -/
theorem inferLanguageSorts_sound (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (typed : LanguageTyping language typing)
    (quantified : ∀ rule ∈ language.rewrites, ∀ name ∈ (Schema.ofRule rule).variables,
      name ∉ rule.premises.flatMap LanguageDef.Source.premiseForAllParams)
    (keepsDeclared : KeepsRelations (signatureSorts signatures) typing)
    (distinct : (signatures.map signatureKey).Nodup) {inferred : List LogicRelationDecl}
    (computed : inferLanguageSignatures language signatures = .ok inferred) :
    (∀ call ∈ queriedRelations (languageSchemas language),
      relationArgTypes? inferred call.1 call.2 = relationArgTypes? typing call.1 call.2) ∧
    (∀ rule ∈ language.rewrites,
      (∀ name ∈ (Schema.ofRule rule).variables, name ∈ (Schema.ofRule rule).anchored (signatureSorts inferred)) →
      ∀ ruleContext, inferRuleTypeContext language inferred rule = .ok ruleContext →
        ∃ context scope type, type ∈ ruleCandidates language rule ∧
          (∀ name ∈ (Schema.ofRule rule).variables,
            FreeTypeContext.ofList context name = FreeTypeContext.ofList ruleContext name) ∧
          RuleTyping language { rule with typeContext := ruleContext } scope type ∧
          ∀ premise ∈ rule.premises, ∃ binders,
            PremiseTyping language inferred scope (premiseContext { rule with typeContext := ruleContext }) binders
              premise) ∧
    (∀ equation ∈ language.equations,
      (∀ name ∈ (Schema.ofEquation equation).variables,
        name ∈ (Schema.ofEquation equation).anchored (signatureSorts inferred)) →
      ∀ equationContext, inferEquationTypeContext language inferred equation = .ok equationContext →
        ∃ context scope type, type ∈ candidates language equation ∧
          (∀ name ∈ (Schema.ofEquation equation).variables,
            FreeTypeContext.ofList context name = FreeTypeContext.ofList equationContext name) ∧
          EquationTyping language { equation with typeContext := equationContext } scope type ∧
          ∀ premise ∈ equation.premises, ∃ binders,
            PremiseTyping language inferred scope equationContext binders premise) := by
  have agree := inferSignatures_agree valid choice (schemasTyping_of_languageTyping typed quantified) keepsDeclared
    distinct computed
  refine ⟨agree, fun rule inRules covered ruleContext ruleComputed => ?_,
    fun equation inEquations covered equationContext equationComputed => ?_⟩
  · obtain ⟨context, scope, type, candidate, keeps, ruleTyped, premisesTyped⟩ := typed.rules rule inRules
    have transferred : ∀ premise ∈ rule.premises, ∃ binders,
        PremiseTyping language inferred scope (premiseContext { rule with typeContext := context }) binders premise :=
      fun premise member => by
        obtain ⟨binders, premiseTyped⟩ := premisesTyped premise member
        exact ⟨binders, premiseTyping_signatures premiseTyped fun call called =>
          agree call (mem_queriedRelations (List.mem_append_right _ (List.mem_map_of_mem inRules)) member called)⟩
    obtain ⟨inferredTyped, premisesInferred⟩ := inferRuleTypeContext_sound covered (quantified rule inRules) valid
      choice ruleComputed keeps candidate ruleTyped transferred
    refine ⟨context, scope, type, candidate, inferRuleTypeContext_principal covered (quantified rule inRules) valid
      choice ruleComputed keeps candidate ruleTyped transferred, inferredTyped, fun premise member => ?_⟩
    obtain ⟨binders, premiseTyped⟩ := transferred premise member
    exact ⟨binders, premisesInferred premise member binders premiseTyped⟩
  · obtain ⟨context, scope, type, candidate, keeps, equationTyped, premisesTyped⟩ :=
      typed.equations equation inEquations
    have transferred : ∀ premise ∈ equation.premises, ∃ binders,
        PremiseTyping language inferred scope context binders premise :=
      fun premise member => by
        obtain ⟨binders, premiseTyped⟩ := premisesTyped premise member
        exact ⟨binders, premiseTyping_signatures premiseTyped fun call called =>
          agree call (mem_queriedRelations (List.mem_append_left _ (List.mem_map_of_mem inEquations)) member called)⟩
    obtain ⟨agreeing, inferredTyped, premisesInferred⟩ := inferEquationTypeContext_principal valid choice covered
      equationComputed keeps candidate equationTyped transferred
    refine ⟨context, scope, type, candidate, agreeing, inferredTyped, fun premise member => ?_⟩
    obtain ⟨binders, premiseTyped⟩ := transferred premise member
    exact ⟨binders, premisesInferred premise member binders premiseTyped⟩

/-- **A language refused for a relation argument at two sorts has no typing** whose signatures keep the declared
ones, when no variable of a rule is a parameter of a universal premise. -/
theorem inferLanguageSignatures_untyped (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {argument : RelationArgument} {first second : TypeExpr}
    (refused : inferLanguageSignatures language signatures = .error (.relationIllSorted argument first second))
    (keepsDeclared : KeepsRelations (signatureSorts signatures) typing)
    (quantified : ∀ rule ∈ language.rewrites, ∀ name ∈ (Schema.ofRule rule).variables,
      name ∉ rule.premises.flatMap LanguageDef.Source.premiseForAllParams) :
    ¬ LanguageTyping language typing :=
  fun typed => inferSignatures_untyped valid choice refused keepsDeclared
    (schemasTyping_of_languageTyping typed quantified)

end Languages

end Mettapedia.GSLT.LanguageDef.LanguageSortInference

#print axioms Mettapedia.GSLT.LanguageDef.LanguageSortInference.learn_sound
#print axioms Mettapedia.GSLT.LanguageDef.LanguageSortInference.learn_untyped
#print axioms Mettapedia.GSLT.LanguageDef.LanguageSortInference.inferSignatures_spec
#print axioms Mettapedia.GSLT.LanguageDef.LanguageSortInference.inferSignatures_agree
#print axioms Mettapedia.GSLT.LanguageDef.LanguageSortInference.inferSignatures_untyped
#print axioms Mettapedia.GSLT.LanguageDef.LanguageSortInference.inferLanguageSorts_sound
#print axioms Mettapedia.GSLT.LanguageDef.LanguageSortInference.inferLanguageSignatures_untyped
