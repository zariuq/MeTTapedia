module

public import Mettapedia.OSLF.MeTTaIL.DeclaredMatching

/-!
# A scoped match of a declared rule is a reference match

The converse of `matchRuleAt_of_matchRule`. The scoped matcher (`ScopedRuleMatching.matchAtWith`) captures at each
occurrence of a metavariable the contextual value that the occurrence's declared arguments recover from the subterm
met, in an ambient context, and compares the captures of a repeated metavariable. The reference match
(`ReferenceStep.matchRule`) binds each metavariable to the value its occurrences read at its binding occurrence
(`ReferenceStep.declaredReading`), and compares the readings of a repeated metavariable.

* **At an occurrence.** When the binding occurrence of a metavariable receives distinct local binders, one per
  dependency (`BindingRecovers`), an occurrence whose arguments recover a contextual value from the subterm met reads
  the instance of its body at the binding occurrence, whose contextual value it is
  (`declaredReading_of_recoverValue?`).
* **Repeated occurrences.** A contextual value determines the value it is read from: both are the instance of its body
  at the binding occurrence (`contextualValue?_injective`). So occurrences capturing one contextual value read one
  value, and the reference match merges their readings.
* **The match.** From every start, each assignment the scoped matcher reaches is the start updated by a reference
  match (`simulatedBy_matchAtWith`): it keeps the start, holds the contextual value of each binding, and agrees with
  the start elsewhere, under every comparison of repeated bodies accepting only equal ones. Left sides need not be
  linear; both matchers choose bag elements in one order and read a collection's remaining elements at its rest.
* **The binding occurrence.** A scoped match captures at every occurrence (`exists_capture_of_mem_matchAtWith`), its
  binding occurrences included, whose declared arguments therefore recover values
  (`bindingRecovers_of_mem_matchRuleWithAt`).

So every scoped match of a declared rule, from the empty assignment, comes from a reference match: it holds the
contextual value of each binding and assigns nothing else (`matchRule_of_matchRuleAt`). The source need not be
rest-free or fit the ambient context: the scoped matcher refuses a matched collection carrying a rest, and a capture
reaching past the ambient context. With both, the two matchers agree on whether a declared rule matches
(`matchRuleAt_eq_nil_iff`). The declaration read must be the rule's own, and the comparison of repeated bodies must
accept only equal ones (`ConverseControls`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (SpineOccurrence spineOccurrences spineOccurrencesList captureSpine)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (declaredReading)

/-! ## Merging bindings that agree -/

/-- **Bindings agreeing with the left side merge**: when the right bindings bind each name once and every name both
sides bind is bound to equivalent values, the merge exists. -/
theorem mergeBindingsWith_isSome {equivalent : Pattern → Pattern → Bool} :
    ∀ {left right : Bindings}, (right.map Prod.fst).Nodup →
      (∀ name leftValue rightValue, left.lookup name = some leftValue → right.lookup name = some rightValue →
        equivalent leftValue rightValue = true) →
      (mergeBindingsWith equivalent left right).isSome
  | left, [], _, _ => by simp [mergeBindingsWith]
  | left, (key, value) :: right, distinct, agree => by
      simp only [List.map_cons, List.nodup_cons] at distinct
      obtain ⟨fresh, distinct⟩ := distinct
      have laterUnbound : Bindings.lookup right key = none := by
        simp only [Bindings.lookup, Option.map_eq_none_iff, List.find?_eq_none]
        intro entry member same
        exact fresh (List.mem_map.mpr ⟨entry, member, beq_iff_eq.mp same⟩)
      have fromLater : ∀ {name : String} {rightValue : Pattern}, Bindings.lookup right name = some rightValue →
          Bindings.lookup ((key, value) :: right) name = some rightValue := by
        intro name rightValue bound
        rw [bindings_lookup_cons]
        by_cases same : key = name
        · subst same
          rw [laterUnbound] at bound
          cases bound
        · rw [ite_eq_right same]
          exact bound
      simp only [mergeBindingsWith, List.foldlM_cons]
      cases found : left.find? (fun entry => entry.1 == key) with
      | none =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          refine mergeBindingsWith_isSome (left := (key, value) :: left) distinct ?_
          intro name leftValue rightValue leftBound rightBound
          rw [bindings_lookup_cons] at leftBound
          by_cases same : key = name
          · subst same
            rw [laterUnbound] at rightBound
            cases rightBound
          · rw [ite_eq_right same] at leftBound
            exact agree name leftValue rightValue leftBound (fromLater rightBound)
      | some prior =>
          obtain ⟨priorKey, existing⟩ := prior
          have present : left.lookup key = some existing := by simp [Bindings.lookup, found]
          have agrees : equivalent existing value = true :=
            agree key existing value present (by rw [bindings_lookup_cons, ite_eq_left rfl])
          simp only [agrees, ite_true, Option.bind_eq_bind, Option.bind_some]
          exact mergeBindingsWith_isSome (left := left) distinct fun name leftValue rightValue leftBound rightBound =>
            agree name leftValue rightValue leftBound (fromLater rightBound)

/-- **A merge binds each name once** when its left side does: it adds a right binding only for a name not yet
bound. -/
theorem mergeBindingsWith_nodup {equivalent : Pattern → Pattern → Bool} :
    ∀ {left right merged : Bindings}, mergeBindingsWith equivalent left right = some merged →
      (left.map Prod.fst).Nodup → (merged.map Prod.fst).Nodup
  | left, [], merged, mergedEq, distinct => by
      simp only [mergeBindingsWith, List.foldlM_nil, Option.pure_def, Option.some.injEq] at mergedEq
      subst mergedEq
      exact distinct
  | left, (key, value) :: right, merged, mergedEq, distinct => by
      simp only [mergeBindingsWith, List.foldlM_cons] at mergedEq
      cases found : left.find? (fun entry => entry.1 == key) with
      | none =>
          rw [found] at mergedEq
          refine mergeBindingsWith_nodup (left := (key, value) :: left) mergedEq ?_
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun inside => ?_, distinct⟩
          obtain ⟨entry, member, named⟩ := List.mem_map.mp inside
          have := List.find?_eq_none.mp found entry member
          simp [named] at this
      | some prior =>
          rw [found] at mergedEq
          obtain ⟨priorKey, existing⟩ := prior
          by_cases agree : equivalent existing value = true
          · simp only [agree, ite_true, Option.bind_eq_bind, Option.bind_some] at mergedEq
            exact mergeBindingsWith_nodup (left := left) mergedEq distinct
          · simp [agree] at mergedEq

/-! ## A contextual value determines its value -/

/-- **A contextual value determines the value it is read from**: both values are the instance of its body at the
binding occurrence. -/
theorem contextualValue?_injective {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern} {ambient : Nat}
    {name : String} {first second : Pattern} {contextual : ContextualValue}
    (firstRead : contextualValue? rule spec sites ambient name first = some contextual)
    (secondRead : contextualValue? rule spec sites ambient name second = some contextual) : first = second := by
  obtain ⟨dependencies, binding, declared, bound, firstRecovered⟩ := recoverValue?_of_contextualValue? firstRead
  obtain ⟨dependencies', binding', declared', bound', secondRecovered⟩ := recoverValue?_of_contextualValue? secondRead
  rw [declared, Option.some.injEq] at declared'
  rw [bound, Option.some.injEq] at bound'
  subst declared' bound'
  obtain ⟨-, -, -, firstIs⟩ := recoverValue?_instance firstRecovered
  obtain ⟨-, -, -, secondIs⟩ := recoverValue?_instance secondRecovered
  rw [← firstIs, ← secondIs]

/-! ## The binding occurrence -/

/-- A metavariable occurring in some element of a list occurs first somewhere in it. -/
theorem firstOccurrenceList?_isSome {name : String} :
    ∀ {start : Nat} {patterns : List Pattern} {pattern : Pattern}, pattern ∈ patterns →
      (firstOccurrence? name pattern).isSome → (firstOccurrenceList? name start patterns).isSome
  | start, head :: rest, pattern, member, found => by
      simp only [firstOccurrenceList?]
      split
      · rfl
      · rename_i headAbsent
        rcases List.mem_cons.mp member with same | member
        · subst same
          rw [headAbsent] at found
          cases found
        · exact firstOccurrenceList?_isSome member found

/-- **A metavariable occurring at an address has a first occurrence.** -/
theorem firstOccurrence?_isSome_of_occurrenceAt? {name : String} :
    ∀ {path : List Nat} {pattern : Pattern}, occurrenceAt? pattern path = some name →
      (firstOccurrence? name pattern).isSome := by
  intro path
  induction path with
  | nil =>
      intro pattern observed
      cases pattern with
      | fvar other =>
          simp only [occurrenceAt?, Option.some.injEq] at observed
          subst observed
          simp [firstOccurrence?]
      | _ => simp [occurrenceAt?] at observed
  | cons index path recurse =>
      intro pattern observed
      cases pattern with
      | bvar _ => simp [occurrenceAt?] at observed
      | fvar _ => simp [occurrenceAt?] at observed
      | apply _ arguments =>
          simp only [occurrenceAt?, Option.bind_eq_some_iff] at observed
          obtain ⟨argument, found, inner⟩ := observed
          simp only [firstOccurrence?]
          exact firstOccurrenceList?_isSome (List.mem_of_getElem? found) (recurse inner)
      | lambda _ body =>
          cases index with
          | zero =>
              simp only [occurrenceAt?] at observed
              simp [firstOccurrence?, recurse observed]
          | succ _ => simp [occurrenceAt?] at observed
      | multiLambda _ _ body =>
          cases index with
          | zero =>
              simp only [occurrenceAt?] at observed
              simp [firstOccurrence?, recurse observed]
          | succ _ => simp [occurrenceAt?] at observed
      | subst body replacement =>
          rcases index with _ | _ | index
          · simp only [occurrenceAt?] at observed
            have inBody := recurse observed
            simp only [firstOccurrence?]
            split
            · rfl
            · rename_i absent
              rw [absent] at inBody
              cases inBody
          · simp only [Nat.zero_add, occurrenceAt?] at observed
            simp only [firstOccurrence?]
            split
            · rfl
            · simp [recurse observed]
          · simp [occurrenceAt?] at observed
      | collection _ elements rest =>
          simp only [occurrenceAt?] at observed
          simp only [firstOccurrence?]
          split at observed
          · rename_i within
            simp only [Option.bind_eq_some_iff] at observed
            obtain ⟨element, found, inner⟩ := observed
            have listed := firstOccurrenceList?_isSome (start := 0) (List.mem_of_getElem? found) (recurse inner)
            split
            · rfl
            · rename_i absent
              rw [absent] at listed
              cases listed
          · split at observed
            · rename_i atRest
              simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at atRest
              subst observed
              split
              · rfl
              · simp
            · cases observed

/-- **The binding occurrence of a metavariable recovers its values**: where the metavariable occurs on the left side,
its binding occurrence receives declared arguments that are distinct local binders. -/
def BindingRecovers (rule : RewriteRule) (spec : RuleBindingSpec) (name : String) : Prop :=
  ∀ path, firstOccurrence? name rule.left = some path →
    ∃ arguments, arguments? rule spec name .left path = some arguments ∧
      (variableSpine? ((captureDepth name 0 rule.left).getD 0) arguments).isSome

/-- A binding occurrence that recovers receives distinct local binders. -/
theorem BindingRecovers.bindingSpine {rule : RewriteRule} {spec : RuleBindingSpec} {name : String}
    (recovers : BindingRecovers rule spec name) : BindingSpine rule spec name := by
  intro binding bound
  cases found : firstOccurrence? name rule.left with
  | none =>
      simp only [bindingArguments?, found, Option.some.injEq] at bound
      subst bound
      simp [variableSpine?_captureSpine]
  | some path =>
      obtain ⟨arguments, supplied, spine⟩ := recovers path found
      simp only [bindingArguments?, found, supplied, Option.some.injEq] at bound
      subst bound
      exact spine

/-- A declared occurrence of a metavariable is an occurrence of the rule's side. -/
theorem occurrenceAt?_of_arguments? {rule : RewriteRule} {spec : RuleBindingSpec} {name : String} {path : List Nat}
    {arguments : List Pattern} (supplied : arguments? rule spec name .left path = some arguments) :
    occurrenceAt? rule.left path = some name := by
  unfold arguments? at supplied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at supplied
  obtain ⟨_, -, _, checked, -⟩ := supplied
  unfold guard at checked
  split at checked
  · rename_i declaredHere
    simpa [occurrenceDeclared, sitePattern?] using declaredHere
  · cases checked

/-! ## An occurrence reads the value its capture recovers -/

/-- **A scoped capture is the contextual value of what the occurrence reads**: where the binding occurrence of `name`
recovers values, an occurrence whose declared arguments recover the contextual value `value` from the subterm met, in
the ambient context, reads a value whose contextual value is `value`. -/
theorem declaredReading_of_recoverValue? {rule : RewriteRule} {spec : RuleBindingSpec} {ambient depth : Nat}
    {name : String} {path : List Nat} {target : Pattern} {dependencies : List TypeExpr} {arguments : List Pattern}
    {value : ContextualValue} (recovers : BindingRecovers rule spec name)
    (declared : dependencies? spec name = some dependencies)
    (supplied : arguments? rule spec name .left path = some arguments)
    (recovered : recoverValue? dependencies ambient depth arguments target = some value) :
    ∃ read, declaredReading rule spec name path depth target = some read ∧
      contextualValue? rule spec rule.left ambient name read = some value := by
  obtain ⟨first, found⟩ :=
    Option.isSome_iff_exists.mp (firstOccurrence?_isSome_of_occurrenceAt? (occurrenceAt?_of_arguments? supplied))
  obtain ⟨binding, bindingSupplied, spineSome⟩ := recovers first found
  obtain ⟨indices, spine⟩ := Option.isSome_iff_exists.mp spineSome
  have bound : bindingArguments? rule spec ((captureDepth name 0 rule.left).getD 0) name = some binding := by
    simp only [bindingArguments?, found, bindingSupplied]
  obtain ⟨bindingDependencies, bindingDeclared, bindingLength⟩ := arguments?_length bindingSupplied
  rw [declared, Option.some.injEq] at bindingDeclared
  subst bindingDeclared
  have arity : indices.length = dependencies.length := by
    rw [← bindingLength, (variableSpine?_arguments spine).1, List.length_map]
  obtain ⟨valueIs, -, -, -⟩ := recoverValue?_instance recovered
  have targetFits : target.isWellScopedAt (depth + ambient) = true :=
    instantiateValue?_scoped _ _ _ _ _ (recoverValue?_forward _ _ _ _ _ _ recovered)
  have reachLe : target.looseBVarRange - depth ≤ ambient := by
    have := (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mp targetFits
    omega
  have reachFits : target.isWellScopedAt (depth + (target.looseBVarRange - depth)) = true :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  have narrow := recoverValue?_strengthen recovered reachFits
  obtain ⟨-, narrowScoped, -, -⟩ := recoverValue?_instance narrow
  dsimp only at narrowScoped
  generalize captureIs : (captureDepth name 0 rule.left).getD 0 = capture at bound spine
  have atBinding := recoverValue?_substitute (ambient := target.looseBVarRange - depth) spine arity narrowScoped
  have instantiated := recoverValue?_forward _ _ _ _ _ _ atBinding
  refine ⟨ContextSubstitution.substitute (occurrenceAssignment dependencies.length capture binding) value.body, ?_, ?_⟩
  · simp only [declaredReading, declared, supplied, narrow, captureIs, bound, Option.bind_eq_bind, Option.bind_some]
    exact instantiated
  · have readScoped := instantiateValue?_scoped _ _ _ _ _ instantiated
    have readFits : (ContextSubstitution.substitute (occurrenceAssignment dependencies.length capture binding)
        value.body).looseBVarRange - (captureDepth name 0 rule.left).getD 0 ≤ ambient := by
      have := (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mp readScoped
      rw [captureIs]
      omega
    rw [contextualValue?_eq_recoverValue? readFits]
    simp only [declared, captureIs, bound, Option.bind_some]
    rw [recoverValue?_substitute spine arity (ScopedPattern.isWellScopedAt_mono narrowScoped (by omega)), ← valueIs]

/-! ## Scoped steps reproduced by reference bindings -/

/-- An assignment reads a name from its first entry when that entry assigns it, and from the rest otherwise. -/
theorem lookup_cons (key name : String) (value : ContextualValue) (rest : Assignment) :
    lookup ((key, value) :: rest) name = if key = name then some value else lookup rest name := by
  unfold lookup
  by_cases same : key = name <;> simp [same]

/-- **An assignment updated by bindings**: `extended` keeps every value of `assignment`, holds for each name `bindings`
binds the contextual value of its binding, which exists, and agrees with `assignment` on every other name; `bindings`
binds each name once. -/
def Updates (rule : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat) (assignment : Assignment)
    (bindings : Bindings) (extended : Assignment) : Prop :=
  (bindings.map Prod.fst).Nodup ∧
    (∀ name contextual, lookup assignment name = some contextual → lookup extended name = some contextual) ∧
    (∀ name value, bindings.lookup name = some value →
      ∃ contextual, contextualValue? rule spec rule.left ambient name value = some contextual ∧
        lookup extended name = some contextual) ∧
    ∀ name, bindings.lookup name = none → lookup extended name = lookup assignment name

/-- **A scoped matching step reproduced by reference bindings**: every assignment `step` reaches from a start is the
start updated by some bindings among `references`. -/
def SimulatedBy (rule : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat) (references : List Bindings)
    (step : Assignment → List Assignment) : Prop :=
  ∀ assignment, ∀ extended ∈ step assignment, ∃ bindings ∈ references,
    Updates rule spec ambient assignment bindings extended

section ConverseSimulation

variable {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat}

/-- No bindings leave an assignment as it is. -/
theorem Updates.nil (assignment : Assignment) : Updates rule spec ambient assignment [] assignment :=
  ⟨by simp, fun _ _ held => held, fun _ _ bound => by simp [Bindings.lookup] at bound, fun _ _ => rfl⟩

/-- **Updates compose along a merge**: updating by `first` and then by `second` is updating by their merge, which
exists, since a name both bind holds one contextual value, read from one value. -/
theorem Updates.merge {assignment middle extended : Assignment} {first second : Bindings}
    (firstUpdates : Updates rule spec ambient assignment first middle)
    (secondUpdates : Updates rule spec ambient middle second extended) :
    ∃ merged, mergeBindingsWith (· == ·) first second = some merged ∧
      Updates rule spec ambient assignment merged extended := by
  obtain ⟨firstDistinct, firstKeeps, firstReads, firstFrame⟩ := firstUpdates
  obtain ⟨secondDistinct, secondKeeps, secondReads, secondFrame⟩ := secondUpdates
  obtain ⟨merged, mergedEq⟩ := Option.isSome_iff_exists.mp (mergeBindingsWith_isSome (equivalent := (· == ·))
    (left := first) secondDistinct fun name firstValue secondValue firstBound secondBound => by
      obtain ⟨firstContextual, firstRead, firstHeld⟩ := firstReads name firstValue firstBound
      obtain ⟨secondContextual, secondRead, secondHeld⟩ := secondReads name secondValue secondBound
      rw [secondKeeps name firstContextual firstHeld, Option.some.injEq] at secondHeld
      subst secondHeld
      rw [contextualValue?_injective firstRead secondRead]
      exact beq_self_eq_true _)
  have lookups := lookup_of_mergeBindingsWith_eq_some mergedEq
  refine ⟨merged, mergedEq, mergeBindingsWith_nodup mergedEq firstDistinct,
    fun name contextual held => secondKeeps name contextual (firstKeeps name contextual held), ?_, ?_⟩
  · intro name value bound
    rw [lookups] at bound
    cases firstBound : first.lookup name with
    | some firstValue =>
        rw [firstBound, Option.some_or, Option.some.injEq] at bound
        subst bound
        obtain ⟨contextual, read, held⟩ := firstReads name firstValue firstBound
        exact ⟨contextual, read, secondKeeps name contextual held⟩
    | none =>
        rw [firstBound, Option.none_or] at bound
        exact secondReads name value bound
  · intro name unbound
    rw [lookups, Option.or_eq_none_iff] at unbound
    rw [secondFrame name unbound.2, firstFrame name unbound.1]

/-- A step reaching fewer assignments is reproduced by more references. -/
theorem SimulatedBy.mono {references larger : List Bindings} {step smaller : Assignment → List Assignment}
    (simulated : SimulatedBy rule spec ambient references step)
    (within : ∀ bindings ∈ references, bindings ∈ larger)
    (fewer : ∀ assignment, ∀ extended ∈ smaller assignment, extended ∈ step assignment) :
    SimulatedBy rule spec ambient larger smaller := by
  intro assignment extended member
  obtain ⟨bindings, inside, updates⟩ := simulated assignment extended (fewer assignment extended member)
  exact ⟨bindings, within bindings inside, updates⟩

/-- The step keeping its start is reproduced by no bindings. -/
theorem SimulatedBy.keep : SimulatedBy rule spec ambient [[]] fun assignment => [assignment] := by
  intro assignment extended member
  rw [List.mem_singleton] at member
  subst member
  exact ⟨[], List.mem_singleton_self _, Updates.nil _⟩

/-- A step reaching nothing is reproduced by any references. -/
theorem SimulatedBy.empty {references : List Bindings} : SimulatedBy rule spec ambient references fun _ => [] := by
  intro _ _ member
  cases member

/-- **Steps compose along a merge**: running the second step from every result of the first is reproduced by the
merges of the bindings reproducing each. -/
theorem SimulatedBy.seq {firstReferences secondReferences : List Bindings}
    {firstStep secondStep : Assignment → List Assignment}
    (firstSimulated : SimulatedBy rule spec ambient firstReferences firstStep)
    (secondSimulated : SimulatedBy rule spec ambient secondReferences secondStep) :
    SimulatedBy rule spec ambient (firstReferences.flatMap fun first =>
        secondReferences.filterMap fun second => mergeBindingsWith (· == ·) first second)
      fun assignment => (firstStep assignment).flatMap secondStep := by
  intro assignment extended member
  obtain ⟨middle, middleMember, extendedMember⟩ := List.mem_flatMap.mp member
  obtain ⟨first, firstMember, firstUpdates⟩ := firstSimulated assignment middle middleMember
  obtain ⟨second, secondMember, secondUpdates⟩ := secondSimulated middle extended extendedMember
  obtain ⟨merged, mergedEq, updates⟩ := firstUpdates.merge secondUpdates
  exact ⟨merged, List.mem_flatMap.mpr ⟨first, firstMember, List.mem_filterMap.mpr ⟨second, secondMember, mergedEq⟩⟩,
    updates⟩

/-- **An assignment under a comparison accepting only equal bodies** either assigns a new name or keeps its start,
which already holds the same contextual value. -/
theorem assignWith_eq_some {compare : String → Pattern → Pattern → Bool}
    (faithful : ∀ name first second, compare name first second = true → first = second)
    {assignment extended : Assignment} {name : String} {value : ContextualValue}
    (assigned : assignWith compare assignment name value = some extended) :
    (lookup assignment name = none ∧ extended = (name, value) :: assignment) ∨
      (lookup assignment name = some value ∧ extended = assignment) := by
  unfold assignWith at assigned
  cases stored : lookup assignment name with
  | none =>
      rw [stored, Option.some.injEq] at assigned
      exact .inl ⟨rfl, assigned.symm⟩
  | some prior =>
      rw [stored] at assigned
      dsimp only at assigned
      split at assigned
      · rename_i accepted
        simp only [Bool.and_eq_true, beq_iff_eq] at accepted
        obtain ⟨⟨sameDependencies, sameAmbient⟩, sameBody⟩ := accepted
        have samePrior : prior = value := by
          obtain ⟨priorDependencies, priorAmbient, priorBody⟩ := prior
          obtain ⟨valueDependencies, valueAmbient, valueBody⟩ := value
          dsimp only at sameDependencies sameAmbient sameBody
          rw [sameDependencies, sameAmbient, faithful name _ _ sameBody]
        rw [Option.some.injEq] at assigned
        exact .inr ⟨by rw [samePrior], assigned.symm⟩
      · cases assigned

/-- **A capture at an occurrence is reproduced by its reading**, under a comparison of repeated bodies accepting only
equal ones, where the metavariable's binding occurrence recovers values. -/
theorem simulatedBy_captureWith? {compare : String → Pattern → Pattern → Bool}
    (faithful : ∀ name first second, compare name first second = true → first = second) {name : String}
    {path : List Nat} {depth : Nat} {target : Pattern} (recovers : BindingRecovers rule spec name) :
    SimulatedBy rule spec ambient (readBinding (declaredReading rule spec) name path depth target) fun assignment =>
      (captureWith? compare rule spec ambient depth .left path assignment name target).toList := by
  intro assignment extended member
  have captured : captureWith? compare rule spec ambient depth .left path assignment name target = some extended := by
    simpa using member
  simp only [captureWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at captured
  obtain ⟨dependencies, declared, arguments, supplied, value, recovered, assigned⟩ := captured
  obtain ⟨read, reads, contextualRead⟩ := declaredReading_of_recoverValue? recovers declared supplied recovered
  have readOnly : ∀ {other : String} {found : Pattern}, Bindings.lookup [(name, read)] other = some found →
      other = name ∧ found = read := by
    intro other found bound
    obtain ⟨same, rfl⟩ := bindings_lookup_singleton.mp bound
    exact ⟨same.symm, rfl⟩
  have unboundOther : ∀ {other : String}, Bindings.lookup [(name, read)] other = none → name ≠ other := by
    intro other unbound same
    subst same
    rw [bindings_lookup_singleton.mpr ⟨rfl, rfl⟩] at unbound
    cases unbound
  refine ⟨[(name, read)], by simp [readBinding, reads], ?_⟩
  rcases assignWith_eq_some faithful assigned with ⟨fresh, rfl⟩ | ⟨held, rfl⟩
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · intro other contextual stored
      by_cases same : name = other
      · subst same
        rw [fresh] at stored
        cases stored
      · rw [lookup_cons, ite_eq_right same]
        exact stored
    · intro other found bound
      obtain ⟨rfl, rfl⟩ := readOnly bound
      exact ⟨value, contextualRead, by rw [lookup_cons, ite_eq_left rfl]⟩
    · intro other unbound
      rw [lookup_cons, ite_eq_right (unboundOther unbound)]
  · refine ⟨by simp, fun _ _ stored => stored, ?_, fun _ _ => rfl⟩
    intro other found bound
    obtain ⟨rfl, rfl⟩ := readOnly bound
    exact ⟨value, contextualRead, held⟩

/-- A reference match of a row pairs its patterns with as many terms. -/
theorem length_eq_of_mem_matchArgsReading {equivalent : Pattern → Pattern → Bool} {reading : OccurrenceReading}
    {path : List Nat} {depth : Nat} :
    ∀ {index : Nat} {patterns terms : List Pattern} {bindings : Bindings},
      bindings ∈ matchArgsReading equivalent reading path depth index patterns terms → patterns.length = terms.length
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, member => by simp [matchArgsReading] at member
  | _, _ :: _, [], _, member => by simp [matchArgsReading] at member
  | _, _ :: _, _ :: _, _, member => by
      simp only [matchArgsReading, List.mem_flatMap, List.mem_filterMap] at member
      obtain ⟨_, _, _, tailMember, _⟩ := member
      simp [length_eq_of_mem_matchArgsReading tailMember]

/-! ## The scoped match is a reference match -/

mutual
/-- **A scoped match is a reference match**: at child address `path` under `depth` binders, every assignment the
scoped matcher reaches from a start is the start updated by a reference match of a declared rule's pattern, when the
rule's binding occurrences recover values and repeated bodies are compared by a comparison accepting only equal
ones. -/
theorem simulatedBy_matchAtWith {compare : String → Pattern → Pattern → Bool}
    (faithful : ∀ name first second, compare name first second = true → first = second)
    (recovers : ∀ name, BindingRecovers rule spec name) :
    ∀ (pattern term : Pattern) (path : List Nat) (depth : Nat),
      SimulatedBy rule spec ambient (matchPatternReading (· == ·) (declaredReading rule spec) path depth pattern term)
        fun assignment => matchAtWith compare rule spec ambient .left path depth assignment pattern term
  | .fvar name, term, path, depth => by
      simp only [matchPatternReading, matchAtWith]
      exact simulatedBy_captureWith? faithful (recovers name)
  | .bvar expected, term, path, depth => by
      cases term
      case bvar actual =>
        by_cases same : expected = actual
        · subst same
          simp only [matchPatternReading, matchAtWith, beq_self_eq_true, ↓reduceIte]
          exact SimulatedBy.keep
        · have differ : (expected == actual) = false := by simp [same]
          simp only [matchPatternReading, matchAtWith, differ, Bool.false_eq_true, ↓reduceIte]
          exact SimulatedBy.empty
      all_goals
        intro assignment extended member
        simp [matchAtWith] at member
  | .apply label patterns, term, path, depth => by
      cases term
      case apply actualLabel targets =>
        by_cases same : label = actualLabel
        · subst same
          refine (simulatedBy_matchArgsAtWith faithful recovers patterns targets path depth 0).mono ?_ ?_
          · intro bindings inside
            simp [matchPatternReading, length_eq_of_mem_matchArgsReading inside, inside]
          · intro assignment extended member
            simpa [matchAtWith] using member
        · intro assignment extended member
          simp [matchAtWith, same] at member
      all_goals
        intro assignment extended member
        simp [matchAtWith] at member
  | .lambda binder body, term, path, depth => by
      cases term
      case lambda actualBinder targetBody =>
        simp only [matchPatternReading, matchAtWith]
        exact simulatedBy_matchAtWith faithful recovers body targetBody (path ++ [0]) (depth + 1)
      all_goals
        intro assignment extended member
        simp [matchAtWith] at member
  | .multiLambda arity binders body, term, path, depth => by
      cases term
      case multiLambda actualArity actualBinders targetBody =>
        by_cases same : arity = actualArity
        · subst same
          simp only [matchPatternReading, matchAtWith, beq_self_eq_true, ↓reduceIte]
          exact simulatedBy_matchAtWith faithful recovers body targetBody (path ++ [0]) (depth + arity)
        · intro assignment extended member
          simp [matchAtWith, same] at member
      all_goals
        intro assignment extended member
        simp [matchAtWith] at member
  | .subst body replacement, term, path, depth => by
      cases term
      case subst targetBody targetReplacement =>
        simp only [matchPatternReading, matchAtWith]
        exact SimulatedBy.seq (simulatedBy_matchAtWith faithful recovers body targetBody (path ++ [0]) (depth + 1))
          (simulatedBy_matchAtWith faithful recovers replacement targetReplacement (path ++ [1]) depth)
      all_goals
        intro assignment extended member
        simp [matchAtWith] at member
  | .collection kind patterns rest, term, path, depth => by
      cases term
      case collection actualKind targets actualRest =>
        by_cases admitted : kind = actualKind ∧ actualRest = none
        · obtain ⟨rfl, rfl⟩ := admitted
          by_cases vector : kind = .vec
          · subst vector
            cases rest with
            | none =>
                refine (simulatedBy_matchArgsAtWith faithful recovers patterns targets path depth 0).mono ?_ ?_
                · intro bindings inside
                  simpa [matchPatternReading] using inside
                · intro assignment extended member
                  simpa [matchAtWith] using member
            | some name =>
                refine (SimulatedBy.seq
                  (simulatedBy_matchArgsAtWith faithful recovers patterns (targets.take patterns.length) path depth 0)
                  (simulatedBy_captureWith? faithful (recovers name) (path := path ++ [patterns.length])
                    (depth := depth) (target := .collection .vec (targets.drop patterns.length) none))).mono ?_ ?_
                · intro bindings inside
                  obtain ⟨first, firstMember, merged⟩ := List.mem_flatMap.mp inside
                  obtain ⟨second, secondMember, mergedEq⟩ := List.mem_filterMap.mp merged
                  cases reads : declaredReading rule spec name (path ++ [patterns.length]) depth
                      (.collection .vec (targets.drop patterns.length) none) with
                  | none => simp [readBinding, reads] at secondMember
                  | some read =>
                      simp only [readBinding, reads, Option.map_some, Option.toList_some, List.mem_singleton]
                        at secondMember
                      subst secondMember
                      simp only [matchPatternReading, beq_self_eq_true, ↓reduceIte, List.mem_filterMap]
                      exact ⟨first, firstMember, by simp [reads, mergedEq]⟩
                · intro assignment extended member
                  simp only [matchAtWith, beq_self_eq_true, Option.isNone_none, Bool.and_self, ↓reduceIte,
                    List.mem_filterMap, captureRestWith?] at member
                  obtain ⟨found, foundMember, captured⟩ := member
                  exact List.mem_flatMap.mpr ⟨found, foundMember, by simp [captured]⟩
          · refine (simulatedBy_matchBagAtWith faithful recovers patterns rest kind targets path depth 0).mono ?_ ?_
            · intro bindings inside
              cases rest <;> simpa [matchPatternReading, vector] using inside
            · intro assignment extended member
              cases rest <;> simpa [matchAtWith, vector] using member
        · intro assignment extended member
          have rejected : ¬ (kind == actualKind && actualRest.isNone) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]
            exact admitted
          cases rest <;> simp only [matchAtWith, ite_eq_right rejected] at member <;> cases member
      all_goals
        intro assignment extended member
        simp [matchAtWith] at member
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- **A scoped match of a row is a reference match**, the `index`-th pattern at child address `index`. -/
theorem simulatedBy_matchArgsAtWith {compare : String → Pattern → Pattern → Bool}
    (faithful : ∀ name first second, compare name first second = true → first = second)
    (recovers : ∀ name, BindingRecovers rule spec name) :
    ∀ (patterns terms : List Pattern) (path : List Nat) (depth index : Nat),
      SimulatedBy rule spec ambient
        (matchArgsReading (· == ·) (declaredReading rule spec) path depth index patterns terms)
        fun assignment => matchArgsAtWith compare rule spec ambient .left path depth assignment index patterns terms
  | [], [], path, depth, index => by
      simp only [matchArgsReading, matchArgsAtWith]
      exact SimulatedBy.keep
  | [], _ :: _, _, _, _ => by
      intro assignment extended member
      simp [matchArgsAtWith] at member
  | _ :: _, [], _, _, _ => by
      intro assignment extended member
      simp [matchArgsAtWith] at member
  | pattern :: patterns, term :: terms, path, depth, index => by
      simp only [matchArgsReading, matchArgsAtWith]
      exact SimulatedBy.seq (simulatedBy_matchAtWith faithful recovers pattern term (path ++ [index]) depth)
        (simulatedBy_matchArgsAtWith faithful recovers patterns terms path depth (index + 1))
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

/-- **A scoped match of a bag is a reference match**: both matchers choose the elements in one order, and capture the
remaining elements at the rest's child address after the explicit elements. -/
theorem simulatedBy_matchBagAtWith {compare : String → Pattern → Pattern → Bool}
    (faithful : ∀ name first second, compare name first second = true → first = second)
    (recovers : ∀ name, BindingRecovers rule spec name) :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (terms : List Pattern) (path : List Nat)
      (depth index : Nat),
      SimulatedBy rule spec ambient
        (matchBagReading (· == ·) (declaredReading rule spec) path depth index patterns rest kind terms)
        fun assignment =>
          matchBagAtWith compare rule spec ambient .left path depth assignment index patterns rest kind terms
  | [], none, kind, terms, path, depth, index => by
      by_cases empty : terms.isEmpty = true
      · simp only [matchBagReading, matchBagAtWith, ite_eq_left empty]
        exact SimulatedBy.keep
      · intro assignment extended member
        simp only [matchBagAtWith, ite_eq_right empty] at member
        cases member
  | [], some name, kind, terms, path, depth, index => by
      simp only [matchBagReading, matchBagAtWith, captureRestWith?]
      exact simulatedBy_captureWith? faithful (recovers name)
  | pattern :: patterns, rest, kind, terms, path, depth, index => by
      intro assignment extended member
      simp only [matchBagAtWith] at member
      obtain ⟨⟨term, selected⟩, chosen, inner⟩ := List.mem_flatMap.mp member
      obtain ⟨bindings, inside, updates⟩ := SimulatedBy.seq
        (simulatedBy_matchAtWith faithful recovers pattern term (path ++ [index]) depth)
        (simulatedBy_matchBagAtWith faithful recovers patterns rest kind (terms.eraseIdx selected) path depth
          (index + 1)) assignment extended inner
      refine ⟨bindings, ?_, updates⟩
      simp only [matchBagReading]
      exact List.mem_flatMap.mpr ⟨(term, selected), chosen, inside⟩
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

end ConverseSimulation

/-! ## A scoped match captures at every occurrence -/

mutual
/-- **A scoped match captures at every occurrence**: each occurrence of a matched pattern captures, from some start,
a value from some subterm. -/
theorem exists_capture_of_mem_matchAtWith (compare : String → Pattern → Pattern → Bool) (rule : RewriteRule)
    (spec : RuleBindingSpec) (ambient : Nat) (capture : String → Nat) (site : RulePatternSite) :
    ∀ (pattern term : Pattern) (path : List Nat) (depth : Nat) (assignment found : Assignment),
      found ∈ matchAtWith compare rule spec ambient site path depth assignment pattern term →
      ∀ entry ∈ spineOccurrences capture site path depth pattern,
        ∃ start met, (captureWith? compare rule spec ambient entry.depth site entry.occurrence.path start
          entry.occurrence.name met).isSome
  | .fvar name, term, path, depth, assignment, found, matched, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      simp only [matchAtWith] at matched
      exact ⟨assignment, term, Option.isSome_iff_exists.mpr ⟨found, by simpa using matched⟩⟩
  | .bvar _, _, _, _, _, _, _, entry, inside => by simp [spineOccurrences] at inside
  | .apply label patterns, term, path, depth, assignment, found, matched, entry, inside => by
      cases term
      case apply actualLabel targets =>
        simp only [matchAtWith] at matched
        split at matched
        · exact exists_capture_of_mem_matchArgsAtWith compare rule spec ambient capture site patterns targets path
            depth 0 assignment found matched entry (by simpa [spineOccurrences] using inside)
        · cases matched
      all_goals simp [matchAtWith] at matched
  | .lambda _ body, term, path, depth, assignment, found, matched, entry, inside => by
      cases term
      case lambda actualBinder targetBody =>
        simp only [matchAtWith] at matched
        exact exists_capture_of_mem_matchAtWith compare rule spec ambient capture site body targetBody _ _ assignment
          found matched entry (by simpa [spineOccurrences] using inside)
      all_goals simp [matchAtWith] at matched
  | .multiLambda arity _ body, term, path, depth, assignment, found, matched, entry, inside => by
      cases term
      case multiLambda actualArity actualBinders targetBody =>
        simp only [matchAtWith] at matched
        split at matched
        · exact exists_capture_of_mem_matchAtWith compare rule spec ambient capture site body targetBody _ _
            assignment found matched entry (by simpa [spineOccurrences] using inside)
        · cases matched
      all_goals simp [matchAtWith] at matched
  | .subst body replacement, term, path, depth, assignment, found, matched, entry, inside => by
      cases term
      case subst targetBody targetReplacement =>
        simp only [matchAtWith] at matched
        obtain ⟨middle, middleMatched, foundMatched⟩ := List.mem_flatMap.mp matched
        simp only [spineOccurrences, List.mem_append] at inside
        rcases inside with inBody | inReplacement
        · exact exists_capture_of_mem_matchAtWith compare rule spec ambient capture site body targetBody _ _
            assignment middle middleMatched entry inBody
        · exact exists_capture_of_mem_matchAtWith compare rule spec ambient capture site replacement
            targetReplacement _ _ middle found foundMatched entry inReplacement
      all_goals simp [matchAtWith] at matched
  | .collection kind patterns rest, term, path, depth, assignment, found, matched, entry, inside => by
      cases term
      case collection actualKind targets actualRest =>
        simp only [spineOccurrences, List.mem_append] at inside
        cases rest with
        | none =>
            simp only [matchAtWith] at matched
            simp only [Option.toList_none, List.map_nil, List.not_mem_nil, or_false] at inside
            split at matched
            · split at matched
              · exact exists_capture_of_mem_matchArgsAtWith compare rule spec ambient capture site patterns targets
                  path depth 0 assignment found matched entry inside
              · exact exists_capture_of_mem_matchBagAtWith compare rule spec ambient capture site patterns none kind
                  targets path depth 0 assignment found matched entry (by simpa using inside)
            · cases matched
        | some name =>
            simp only [matchAtWith] at matched
            split at matched
            · split at matched
              · obtain ⟨middle, middleMatched, restCaptured⟩ := List.mem_filterMap.mp matched
                rcases inside with inElements | inRest
                · exact exists_capture_of_mem_matchArgsAtWith compare rule spec ambient capture site patterns _ path
                    depth 0 assignment middle middleMatched entry inElements
                · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inRest
                  subst inRest
                  exact ⟨middle, _, Option.isSome_iff_exists.mpr ⟨found, restCaptured⟩⟩
              · exact exists_capture_of_mem_matchBagAtWith compare rule spec ambient capture site patterns (some name)
                  kind targets path depth 0 assignment found matched entry (by simpa using inside)
            · cases matched
      all_goals simp [matchAtWith] at matched
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- A scoped match of a row captures at every occurrence, the `index`-th pattern at child address `index`. -/
theorem exists_capture_of_mem_matchArgsAtWith (compare : String → Pattern → Pattern → Bool) (rule : RewriteRule)
    (spec : RuleBindingSpec) (ambient : Nat) (capture : String → Nat) (site : RulePatternSite) :
    ∀ (patterns terms : List Pattern) (path : List Nat) (depth index : Nat) (assignment found : Assignment),
      found ∈ matchArgsAtWith compare rule spec ambient site path depth assignment index patterns terms →
      ∀ entry ∈ spineOccurrencesList capture site path depth index patterns,
        ∃ start met, (captureWith? compare rule spec ambient entry.depth site entry.occurrence.path start
          entry.occurrence.name met).isSome
  | [], _, _, _, _, _, _, _, entry, inside => by simp [spineOccurrencesList] at inside
  | _ :: _, [], _, _, _, _, _, matched, _, _ => by simp [matchArgsAtWith] at matched
  | pattern :: patterns, term :: terms, path, depth, index, assignment, found, matched, entry, inside => by
      simp only [matchArgsAtWith] at matched
      obtain ⟨middle, middleMatched, foundMatched⟩ := List.mem_flatMap.mp matched
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with here | later
      · exact exists_capture_of_mem_matchAtWith compare rule spec ambient capture site pattern term _ _ assignment
          middle middleMatched entry here
      · exact exists_capture_of_mem_matchArgsAtWith compare rule spec ambient capture site patterns terms path depth
          (index + 1) middle found foundMatched entry later
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

/-- A scoped match of a bag captures at every occurrence, its rest at the child address after its elements. -/
theorem exists_capture_of_mem_matchBagAtWith (compare : String → Pattern → Pattern → Bool) (rule : RewriteRule)
    (spec : RuleBindingSpec) (ambient : Nat) (capture : String → Nat) (site : RulePatternSite) :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (terms : List Pattern) (path : List Nat)
      (depth index : Nat) (assignment found : Assignment),
      found ∈ matchBagAtWith compare rule spec ambient site path depth assignment index patterns rest kind terms →
      ∀ entry ∈ spineOccurrencesList capture site path depth index patterns ++ rest.toList.map fun name =>
          (⟨⟨name, site, path ++ [index + patterns.length], captureSpine (capture name) depth⟩, depth, some kind⟩ :
            SpineOccurrence),
        ∃ start met, (captureWith? compare rule spec ambient entry.depth site entry.occurrence.path start
          entry.occurrence.name met).isSome
  | [], none, _, _, _, _, _, _, _, _, entry, inside => by simp [spineOccurrencesList] at inside
  | [], some name, kind, terms, path, depth, index, assignment, found, matched, entry, inside => by
      simp [spineOccurrencesList] at inside
      subst inside
      simp only [matchBagAtWith, captureRestWith?] at matched
      exact ⟨assignment, _, Option.isSome_iff_exists.mpr ⟨found, by simpa using matched⟩⟩
  | pattern :: patterns, rest, kind, terms, path, depth, index, assignment, found, matched, entry, inside => by
      simp only [matchBagAtWith] at matched
      obtain ⟨⟨term, selected⟩, -, inner⟩ := List.mem_flatMap.mp matched
      obtain ⟨middle, middleMatched, foundMatched⟩ := List.mem_flatMap.mp inner
      simp only [spineOccurrencesList, List.mem_append, List.length_cons,
        show index + (patterns.length + 1) = index + 1 + patterns.length by omega] at inside
      rcases inside with (here | later) | inRest
      · exact exists_capture_of_mem_matchAtWith compare rule spec ambient capture site pattern term _ _ assignment
          middle middleMatched entry here
      · exact exists_capture_of_mem_matchBagAtWith compare rule spec ambient capture site patterns rest kind _ path
          depth (index + 1) middle found foundMatched entry (List.mem_append_left _ later)
      · exact exists_capture_of_mem_matchBagAtWith compare rule spec ambient capture site patterns rest kind _ path
          depth (index + 1) middle found foundMatched entry (List.mem_append_right _ inRest)
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

/-- **A scoped rule match gives each binding occurrence distinct local binders, one per dependency**: it captures at
the binding occurrence, whose declared arguments therefore recover a value. -/
theorem bindingRecovers_of_mem_matchRuleWithAt {compare : String → Pattern → Pattern → Bool} {rule : RewriteRule}
    {spec : RuleBindingSpec} {ambient : Nat} {source : Pattern} {captured : Assignment}
    (matched : captured ∈ matchRuleWithAt compare rule spec ambient source) (name : String) :
    BindingRecovers rule spec name := by
  intro path found
  obtain ⟨entry, inside, named, address, capturedAt⟩ :=
    firstOccurrence?_entry (fun _ => 0) .left name [] 0 rule.left found
  obtain ⟨start, met, captures⟩ := exists_capture_of_mem_matchAtWith compare rule spec ambient (fun _ => 0) .left
    rule.left source [] 0 [] captured matched entry inside
  rw [named, address, List.nil_append] at captures
  obtain ⟨extended, capturedThere⟩ := Option.isSome_iff_exists.mp captures
  simp only [captureWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at capturedThere
  obtain ⟨dependencies, -, arguments, supplied, value, recovered, -⟩ := capturedThere
  obtain ⟨-, -, ⟨indices, spine, -⟩, -⟩ := recoverValue?_instance recovered
  refine ⟨arguments, supplied, ?_⟩
  rw [capturedAt, Option.getD_some, spine]
  rfl

/-! ## The scoped rule match is a reference match -/

/-- **A scoped match of a declared rule is a reference match**, under every comparison of repeated bodies accepting
only equal ones: each assignment the scoped rule matcher reaches holds, for each metavariable some reference match
binds, the contextual value of its binding, and leaves every other name unassigned. -/
theorem matchRule_of_matchRuleWithAt {compare : String → Pattern → Pattern → Bool}
    (faithful : ∀ name first second, compare name first second = true → first = second) {rule : RewriteRule}
    {spec : RuleBindingSpec} {ambient : Nat} {source : Pattern} {captured : Assignment}
    (declared : rule.bindings = some spec) (matched : captured ∈ matchRuleWithAt compare rule spec ambient source) :
    ∃ bindings ∈ ReferenceStep.matchRule rule source,
      ∀ name, lookup captured name = (bindings.lookup name).bind (contextualValue? rule spec rule.left ambient name) := by
  obtain ⟨bindings, member, -, -, reads, frame⟩ := simulatedBy_matchAtWith (ambient := ambient) faithful
    (bindingRecovers_of_mem_matchRuleWithAt matched) rule.left source [] 0 [] captured matched
  refine ⟨bindings, ?_, fun name => ?_⟩
  · rw [ReferenceStep.matchRule, ReferenceStep.ruleReading_of_declared declared]
    exact member
  · cases bound : bindings.lookup name with
    | none =>
        rw [frame name bound]
        rfl
    | some value =>
        obtain ⟨contextual, read, held⟩ := reads name value bound
        rw [held, Option.bind_some, read]

/-- **A scoped match of a declared rule is a reference match**: each assignment the scoped rule matcher reaches holds,
for each metavariable some reference match binds, the contextual value of its binding, and leaves every other name
unassigned. Converse of `matchRuleAt_of_matchRule`. -/
theorem matchRule_of_matchRuleAt {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat} {source : Pattern}
    {captured : Assignment} (declared : rule.bindings = some spec)
    (matched : captured ∈ matchRuleAt rule spec ambient source) :
    ∃ bindings ∈ ReferenceStep.matchRule rule source,
      ∀ name, lookup captured name = (bindings.lookup name).bind (contextualValue? rule spec rule.left ambient name) :=
  matchRule_of_matchRuleWithAt (fun _ _ _ same => by simpa [literalBodyComparison] using same) declared matched

/-- **The scoped rule matcher and the reference match agree on whether a declared rule matches** a source whose
collections carry no rest and that fits the ambient context. -/
theorem matchRuleAt_eq_nil_iff {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat} {source : Pattern}
    (declared : rule.bindings = some spec) (restFree : source.restFree = true)
    (fits : source.isWellScopedAt ambient = true) :
    matchRuleAt rule spec ambient source = [] ↔ ReferenceStep.matchRule rule source = [] := by
  constructor
  · intro scopedEmpty
    rw [List.eq_nil_iff_forall_not_mem]
    intro bindings member
    obtain ⟨captured, capturedMember, -⟩ := matchRuleAt_of_matchRule declared member restFree fits
    rw [scopedEmpty] at capturedMember
    cases capturedMember
  · intro referenceEmpty
    rw [List.eq_nil_iff_forall_not_mem]
    intro captured member
    obtain ⟨bindings, bindingsMember, -⟩ := matchRule_of_matchRuleAt declared member
    rw [referenceEmpty] at bindingsMember
    cases bindingsMember

/-! ## Controls

A scoped match under a binder and a scoped match of a non-linear left side each come from the reference match the
reference matcher computes. A source carrying collection rests inside its captured values, outside the forward
simulation, is matched by both. Each hypothesis is needed: read through a declaration the rule does not carry, or
under a comparison accepting unequal bodies, the scoped matcher reaches an assignment no reference match gives. -/

namespace ConverseControls

open Mettapedia.OSLF.MeTTaIL.ReferenceStep (matchRule)
open SimulationControls (binderRule dependentSpec closedSpec binderSource repeatedSpec repeatedRule twiceSpec
  twiceRule twoBinders pair)

/-- **The scoped capture under a binder comes from the reference match**: the scoped match holds the contextual value
of `h(#0)`, and the reference match it comes from binds `body` to `h(#0)`. -/
theorem binder_recovered :
    ∃ bindings ∈ matchRule (binderRule dependentSpec) binderSource, bindings = [("body", .apply "h" [.bvar 0])] ∧
      ∀ name, lookup [("body", ⟨[.base "T"], 0, .apply "h" [.bvar 0]⟩)] name =
        (bindings.lookup name).bind
          (contextualValue? (binderRule dependentSpec) dependentSpec (binderRule dependentSpec).left 0 name) := by
  have captured : [("body", (⟨[.base "T"], 0, .apply "h" [.bvar 0]⟩ : ContextualValue))] ∈
      matchRuleAt (binderRule dependentSpec) dependentSpec 0 binderSource := by
    rw [← matchRuleWithAt_literal, SimulationControls.binder_captured]
    exact List.mem_singleton_self _
  obtain ⟨bindings, member, agree⟩ := matchRule_of_matchRuleAt rfl captured
  refine ⟨bindings, member, ?_, agree⟩
  rw [SimulationControls.binder_read] at member
  exact List.mem_singleton.mp member

/-- **The scoped match of a non-linear left side comes from the reference match**: both occurrences of `X` capture the
contextual value of `H(#0, #1)`, which the reference match reads at both, in order at the first and exchanged at the
second. -/
theorem twice_recovered :
    ∃ bindings ∈ matchRule twiceRule (.apply "F" [twoBinders (pair 0 1), twoBinders (pair 1 0)]),
      bindings = [("X", pair 0 1)] ∧
      ∀ name, lookup [("X", ⟨[.base "T", .base "T"], 0, pair 0 1⟩)] name =
        (bindings.lookup name).bind (contextualValue? twiceRule twiceSpec twiceRule.left 0 name) := by
  have captured : [("X", (⟨[.base "T", .base "T"], 0, pair 0 1⟩ : ContextualValue))] ∈
      matchRuleAt twiceRule twiceSpec 0 (.apply "F" [twoBinders (pair 0 1), twoBinders (pair 1 0)]) := by
    rw [SimulationControls.twice_captured]
    exact List.mem_singleton_self _
  obtain ⟨bindings, member, agree⟩ := matchRule_of_matchRuleAt rfl captured
  refine ⟨bindings, member, ?_, agree⟩
  rw [SimulationControls.twice_read] at member
  exact List.mem_singleton.mp member

/-- `f(⟨r⟩, ⟨r⟩)`: both arguments are vectors carrying the rest `r`. -/
def restSource : Pattern := .apply "f" [.collection .vec [] (some "r"), .collection .vec [] (some "r")]

/-- **A rest inside a captured value is matched by both**: `restSource` carries rests, so the forward simulation does
not apply, and its scoped match comes from the reference match. -/
theorem rest_captured :
    restSource.restFree = false ∧
      matchRuleAt repeatedRule repeatedSpec 0 restSource = [[("x", ⟨[], 0, .collection .vec [] (some "r")⟩)]] ∧
      matchRule repeatedRule restSource = [[("x", .collection .vec [] (some "r"))]] := by
  decide +kernel

/-- **The declaration read must be the rule's own**: through `dependentSpec`, which `binderRule closedSpec` does not
carry, the scoped matcher captures `h(#0)` under its binder, where the reference match, reading the rule's own
declaration, refuses the source. -/
theorem foreign_declaration_unmatched :
    (binderRule closedSpec).bindings ≠ some dependentSpec ∧
      matchRuleAt (binderRule closedSpec) dependentSpec 0 binderSource =
        [[("body", ⟨[.base "T"], 0, .apply "h" [.bvar 0]⟩)]] ∧
      matchRule (binderRule closedSpec) binderSource = [] := by
  decide +kernel

/-- **The comparison of repeated bodies must accept only equal ones**: accepting every pair, the scoped matcher binds
the repeated `x` on `f(a, b)`, keeping its first capture, where the reference match refuses the two readings. -/
theorem accepting_comparison_unmatched :
    matchRuleWithAt (fun _ _ _ => true) repeatedRule repeatedSpec 0 (.apply "f" [.apply "a" [], .apply "b" []]) =
        [[("x", ⟨[], 0, .apply "a" []⟩)]] ∧
      matchRule repeatedRule (.apply "f" [.apply "a" [], .apply "b" []]) = [] := by
  decide +kernel

end ConverseControls

end Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

#print axioms Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.matchRule_of_matchRuleAt
#print axioms Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.matchRule_of_matchRuleWithAt

