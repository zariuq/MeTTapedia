module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleRows
public import Mettapedia.Languages.CHR.Refinement

/-!
# A CHR rule application is one firing of a rule held by the store

The transition Apply of Constraint Handling Rules chooses distinct constraints for the heads of a
rule, removes some, keeps the others, and hands on the body. Read as a configuration of the step, a
CHR store is a set of occurrences: each constraint under its own identity, each rule of the program
beside them, and each body that waits to run. This file shows that Apply is one firing of the held
rule, and that the converse needs exactly one condition more.

* `applicable_iff_fires`: CHR authorizes a rule application with chosen constraints (heads, guards and
  propagation history) exactly when the held rule's firing that reads the kept constraints, takes the
  removed ones and makes the body is valid and new to the history, **and the kept constraints are
  distinct**.
* `commit_eq_result`: the store and the history after CHR's commit are those after the firing; the
  rules stay, and exactly one body is added.
* `step_fires`: every firing transition of CHR's refined semantics is such a firing.

The condition on the kept constraints cannot be dropped. Reads of the step may share an occurrence,
two heads of a CHR rule may not (`Controls.one_constraint_meets_two_reads`): with one `p(1)`, the
rule `p(X), p(Y) ==> q(X,Y)` has a firing and no application. For takes, and for a read beside a
take, the step asks for distinct occurrences itself (`fires_distinct`).

The store is ground here, so matching is equality with the instantiated head. The guards are asked
of the environment the heads fix, before the body runs, and change nothing.

T. Frühwirth, *Theory and practice of Constraint Handling Rules*, 1998; G. J. Duck, P. J. Stuckey,
M. García de la Banda and C. Holzbaur, *The refined operational semantics of Constraint Handling
Rules*, 2004.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ChrApplication

open Mettapedia.Languages
open Mettapedia.Languages.CHR (Constraint Occurrence Environment Goal Rule Head guardsEval)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled mem_fire)
open GroundAtomEffects (action)

/-! ## A CHR store as a configuration -/

/-- What the store holds: a constraint, a rule of the program, or a body that waits to run. -/
inductive Datum where
  | constraint (constraint : Constraint)
  | rule (rule : Rule)
  | body (environment : Environment) (goals : List Goal)
  deriving DecidableEq

/-- An occurrence: a constraint under its CHR identity, a rule at its place in the program, a body
under a name. -/
inductive Place where
  | constraint (id : Nat)
  | rule (index : Nat)
  | body (name : Nat)
  deriving DecidableEq

theorem constraint_injective : Function.Injective Place.constraint := fun _ _ same => Place.constraint.inj same

/-- What each identity names, given once for all. -/
structure Naming where
  constraintOf : Nat → Constraint
  ruleAt : Nat → Rule
  bodyOf : Nat → Environment × List Goal

def Naming.label (naming : Naming) : Place → Datum
  | .constraint id => .constraint (naming.constraintOf id)
  | .rule index => .rule (naming.ruleAt index)
  | .body name => .body (naming.bodyOf name).1 (naming.bodyOf name).2

/-- The configuration holds exactly the constraints of the store, each under its own identity. -/
structure Holds (naming : Naming) (store : List Occurrence) (before : Configuration Datum Place) : Prop where
  constraints : ∀ id, Place.constraint id ∈ before.present ↔ id ∈ store.map Occurrence.id
  named : ∀ occurrence ∈ store, naming.constraintOf occurrence.id = occurrence.constraint
  known : (action Datum).Models () before.equations

/-! ## A rule under an environment, and the choice of its atoms -/

/-- The rule under an environment that passes its guards: it takes the removed heads, reads the kept
ones, makes the body. -/
def prepare (environment : Environment) (rule : Rule) : Option (RuleInstance Datum) :=
  match rule.kept.mapM (Head.instantiate environment), rule.removed.mapM (Head.instantiate environment),
      guardsEval environment rule.guards with
  | some kept, some removed, .ok true =>
      some ⟨removed.map .constraint, kept.map .constraint, [], [], [.body environment rule.body]⟩
  | _, _, _ => none

def picks (kept removed : List Nat) (name : Nat) : Selection Place :=
  ⟨removed.map .constraint, kept.map .constraint, [.body name]⟩

/-- A key of CHR's propagation history as a key of the standing rule's. -/
def heldKey (key : CHR.Key) : PropagationHistory.Key Place Place :=
  ⟨.rule key.rule, key.heads.map .constraint⟩

theorem heldKey_injective : Function.Injective heldKey := by
  rintro ⟨rule, heads⟩ ⟨rule', heads'⟩ same
  simp only [heldKey, PropagationHistory.Key.mk.injEq, Place.rule.injEq] at same
  obtain ⟨rfl, headsEq⟩ := same
  rw [List.map_injective_iff.mpr constraint_injective headsEq]

/-! ## The two sides -/

/-- **CHR's side**: the chosen constraints match the heads, the instance is new to the propagation
history, and the guards hold. -/
def Applicable (rule : Rule) (index : Nat) (environment : Environment) (kept removed : List Nat)
    (store : List Occurrence) (history : List CHR.Key) : Prop :=
  ∃ selection : CHR.Selection, selection.kept.map Occurrence.id = kept ∧
    selection.removed.map Occurrence.id = removed ∧ selection.Matches rule environment store ∧
    selection.Fresh rule index history ∧ guardsEval environment rule.guards = .ok true

/-- The firing of the rule held at `index` that takes `removed`, reads `kept` and makes the body. -/
def heldFiring (naming : Naming) (index : Nat) (body : RuleInstance Datum) : RuleInstance Datum :=
  StandingRuleRows.rule naming.label (.rule index) body

/-- **The step's side**: the held rule's firing is valid, and new to the standing rule's history. -/
def Fires (naming : Naming) (index : Nat) (environment : Environment) (kept removed : List Nat)
    (name : Nat) (before : Configuration Datum Place) (history : List (PropagationHistory.Key Place Place)) : Prop :=
  ∃ body, prepare environment (naming.ruleAt index) = some body ∧
    (StandingRuleRows.selection (.rule index) (picks kept removed name)).Valid (action Datum) naming.label
      (heldFiring naming index body) before ∧
    StandingRuleRows.Fresh (.rule index) .perSelection (picks kept removed name) history

/-- The environment binds each variable once, and only variables of the rule. -/
def Scoped (environment : Environment) (rule : Rule) : Prop :=
  (environment.map Prod.fst).Nodup ∧ ∀ binding ∈ environment, binding.1 ∈ rule.variables

/-! ## Instances of heads -/

theorem mapM_eq_some_iff {α β : Type*} (f : α → Option β) (items : List α) (results : List β) :
    items.mapM f = some results ↔ List.Forall₂ (fun item result => f item = some result) items results := by
  induction items generalizing results with
  | nil => cases results <;> simp
  | cons item items ih =>
      cases results with
      | nil => cases here : f item <;> cases there : items.mapM f <;> simp [List.mapM_cons, here, there]
      | cons result results =>
          rw [List.forall₂_cons, ← ih]
          cases here : f item <;> cases there : items.mapM f <;> simp [List.mapM_cons, here, there]

theorem prepare_eq_some {environment : Environment} {rule : Rule} {body : RuleInstance Datum}
    (prepared : prepare environment rule = some body) :
    ∃ kept removed, rule.kept.mapM (Head.instantiate environment) = some kept ∧
      rule.removed.mapM (Head.instantiate environment) = some removed ∧
      guardsEval environment rule.guards = .ok true ∧
      body = ⟨removed.map .constraint, kept.map .constraint, [], [], [.body environment rule.body]⟩ := by
  unfold prepare at prepared
  split at prepared
  · rename_i kept removed keptEq removedEq guards
    exact ⟨kept, removed, keptEq, removedEq, guards, (Option.some.inj prepared).symm⟩
  · cases prepared

/-- Patterns that are ground constraints select identities exactly when they are what the identities
name. -/
theorem selected_iff (naming : Naming) (constraints : List Constraint) (ids : List Nat) :
    List.Forall₂ (fun pattern place => pattern = naming.label place)
        (constraints.map Datum.constraint) (ids.map Place.constraint) ↔
      constraints = ids.map naming.constraintOf := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  constructor
  · intro matched
    induction matched with
    | nil => rfl
    | cons here _ rest => rw [List.map_cons, ← rest, Datum.constraint.inj here]
  · rintro rfl
    exact List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ => rfl)

theorem named_map {naming : Naming} {store chosen : List Occurrence}
    (named : ∀ occurrence ∈ store, naming.constraintOf occurrence.id = occurrence.constraint)
    (inside : ∀ occurrence ∈ chosen, occurrence ∈ store) :
    chosen.map Occurrence.constraint = (chosen.map Occurrence.id).map naming.constraintOf := by
  rw [List.map_map]
  exact List.map_congr_left fun occurrence member => (named occurrence (inside occurrence member)).symm

/-! ## The history -/

theorem fresh_iff {rule : Rule} {index : Nat} {selection : CHR.Selection} {history : List CHR.Key}
    (sameLength : rule.removed.length = selection.removed.length) (name : Nat) :
    selection.Fresh rule index history ↔
      StandingRuleRows.Fresh (.rule index) .perSelection
        (picks (selection.kept.map Occurrence.id) (selection.removed.map Occurrence.id) name)
        (history.map heldKey) := by
  have nothing : rule.removed = [] ↔ selection.removed = [] := by
    rw [← List.length_eq_zero_iff, sameLength, List.length_eq_zero_iff]
  have tracked : (StandingRuleRows.event (.rule index) .perSelection
      (picks (selection.kept.map Occurrence.id) (selection.removed.map Occurrence.id) name)).tracked = true ↔
      selection.removed = [] := by
    simp [PropagationHistory.tracked_iff, StandingRuleRows.event, picks]
  unfold CHR.Selection.Fresh StandingRuleRows.Fresh PropagationHistory.Fresh
  rw [tracked, nothing]
  refine forall_congr' fun readOnly => not_congr ?_
  have key : (StandingRuleRows.event (.rule index) .perSelection
      (picks (selection.kept.map Occurrence.id) (selection.removed.map Occurrence.id) name)).key =
      heldKey (selection.key index) := by
    simp [PropagationHistory.Event.key, StandingRuleRows.event, picks, heldKey, CHR.Selection.key,
      CHR.Selection.heads, readOnly]
  rw [key, List.mem_map_of_injective heldKey_injective]

/-! ## Forwards -/

section Correspondence

variable {naming : Naming} {store : List Occurrence} {before : Configuration Datum Place}
  {index name : Nat} {environment : Environment} {kept removed : List Nat}

theorem matches_valid (holds : Holds naming store before) (ruleHeld : .rule index ∈ before.present)
    (free : .body name ∉ before.present) (written : naming.bodyOf name = (environment, (naming.ruleAt index).body))
    {selection : CHR.Selection} (matched : selection.Matches (naming.ruleAt index) environment store)
    (guards : guardsEval environment (naming.ruleAt index).guards = .ok true) :
    ∃ body, prepare environment (naming.ruleAt index) = some body ∧
      (StandingRuleRows.selection (.rule index)
        (picks (selection.kept.map Occurrence.id) (selection.removed.map Occurrence.id) name)).Valid
          (action Datum) naming.label (heldFiring naming index body) before := by
  have keptInside : ∀ occurrence ∈ selection.kept, occurrence ∈ store := fun occurrence member =>
    matched.1.mem_iff.mpr (by simp [member])
  have removedInside : ∀ occurrence ∈ selection.removed, occurrence ∈ store := fun occurrence member =>
    matched.1.mem_iff.mpr (by simp [member])
  have keptInstance := CHR.head_instances matched.2.2.1
  have removedInstance := CHR.head_instances matched.2.2.2.1
  rw [named_map holds.named keptInside] at keptInstance
  rw [named_map holds.named removedInside] at removedInstance
  refine ⟨_, by simp only [prepare, keptInstance, removedInstance, guards]; rfl, ?_⟩
  have distinct : (selection.kept.map Occurrence.id ++ selection.removed.map Occurrence.id).Nodup := by
    simpa only [CHR.Selection.heads, List.map_append] using matched.2.1
  obtain ⟨_, removedDistinct, apart⟩ := List.nodup_append.mp distinct
  refine (StandingRuleRows.valid_iff _ _ _ _ _ _).mpr ⟨ruleHeld, by simp [picks], ?_⟩
  refine ⟨removedDistinct.map constraint_injective, by simp [picks], by simp [picks], by simp [picks],
    by simp [picks, Naming.label, written], ⟨?_, ?_, ?_, ?_, by simp [Selection.commit]⟩, ⟨(), ?_⟩, by simp⟩
  · intro place member
    obtain ⟨id, taken, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    obtain ⟨occurrence, chosen, rfl⟩ := List.mem_map.mp taken
    exact (holds.constraints _).mpr (List.mem_map_of_mem (removedInside occurrence chosen))
  · intro place member
    obtain ⟨id, read, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    obtain ⟨occurrence, chosen, rfl⟩ := List.mem_map.mp read
    exact (holds.constraints _).mpr (List.mem_map_of_mem (keptInside occurrence chosen))
  · refine Finset.disjoint_left.mpr fun place taken read => ?_
    obtain ⟨id, takenId, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp taken)
    obtain ⟨id', readId, same⟩ := List.mem_map.mp (List.mem_toFinset.mp read)
    exact apart id' readId id takenId (Place.constraint.inj same)
  · refine Finset.disjoint_left.mpr fun place made present => free ?_
    simp only [Selection.commit, picks, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_singleton] at made
    exact made ▸ present
  · simp only [Selection.problem, SubstitutionAction.models_append]
    refine ⟨⟨⟨holds.known, ?_⟩, ?_⟩, by simp⟩
    · exact (Selection.models_equations_iff _ _ _ (by simp [picks])).mpr ((selected_iff naming _ _).mpr rfl)
    · exact (Selection.models_equations_iff _ _ _ (by simp [picks])).mpr ((selected_iff naming _ _).mpr rfl)

/-- What the step asks of the chosen identities: the taken ones are distinct, none is also read, and
all are in the store. -/
theorem fires_distinct {body : RuleInstance Datum}
    (valid : (StandingRuleRows.selection (.rule index) (picks kept removed name)).Valid (action Datum)
      naming.label (heldFiring naming index body) before) :
    removed.Nodup ∧ (∀ id ∈ removed, id ∉ kept) ∧
      ∀ id, id ∈ kept ∨ id ∈ removed → Place.constraint id ∈ before.present := by
  obtain ⟨_, _, valid⟩ := (StandingRuleRows.valid_iff _ _ _ _ _ _).mp valid
  refine ⟨valid.take_distinct.of_map _, fun id taken read => ?_, ?_⟩
  · exact Finset.disjoint_left.mp valid.occurrences.apart
      (List.mem_toFinset.mpr (List.mem_map_of_mem taken)) (List.mem_toFinset.mpr (List.mem_map_of_mem read))
  · rintro id (read | taken)
    · exact valid.occurrences.kept_subset (List.mem_toFinset.mpr (List.mem_map_of_mem read))
    · exact valid.occurrences.taken_subset (List.mem_toFinset.mpr (List.mem_map_of_mem taken))

/-! ## Backwards -/

/-- The occurrences that the identities name. -/
def occurrencesOf (naming : Naming) (ids : List Nat) : List Occurrence :=
  ids.map fun id => ⟨id, naming.constraintOf id⟩

theorem occurrencesOf_ids (ids : List Nat) : (occurrencesOf naming ids).map Occurrence.id = ids := by
  simp [occurrencesOf, Function.comp_def]

theorem mem_occurrencesOf (named : ∀ occurrence ∈ store, naming.constraintOf occurrence.id = occurrence.constraint)
    {ids : List Nat} (inside : ∀ id ∈ ids, id ∈ store.map Occurrence.id) (occurrence : Occurrence) :
    occurrence ∈ occurrencesOf naming ids ↔ occurrence ∈ store ∧ occurrence.id ∈ ids := by
  constructor
  · intro member
    obtain ⟨id, chosen, rfl⟩ := List.mem_map.mp member
    obtain ⟨stored, present, rfl⟩ := List.mem_map.mp (inside id chosen)
    refine ⟨?_, chosen⟩
    rw [named stored present]
    exact present
  · rintro ⟨present, chosen⟩
    refine List.mem_map.mpr ⟨occurrence.id, chosen, ?_⟩
    rw [named occurrence present]

theorem instances_named {heads : List Head} {ids : List Nat}
    (instances : heads.mapM (Head.instantiate environment) = some (ids.map naming.constraintOf)) :
    List.Forall₂ (fun head occurrence => head.instantiate environment = some occurrence.constraint) heads
      (occurrencesOf naming ids) := by
  have matched := (mapM_eq_some_iff _ _ _).mp instances
  rw [List.forall₂_map_right_iff] at matched
  exact List.forall₂_map_right_iff.mpr matched

theorem valid_matches (holds : Holds naming store before) (distinctStore : (store.map Occurrence.id).Nodup)
    {body : RuleInstance Datum} (prepared : prepare environment (naming.ruleAt index) = some body)
    (valid : (StandingRuleRows.selection (.rule index) (picks kept removed name)).Valid (action Datum)
      naming.label (heldFiring naming index body) before)
    (distinctKept : kept.Nodup) (inRule : Scoped environment (naming.ruleAt index)) :
    ∃ rest, (⟨occurrencesOf naming kept, occurrencesOf naming removed, rest⟩ : CHR.Selection).Matches
      (naming.ruleAt index) environment store := by
  obtain ⟨distinctRemoved, apart, inside⟩ := fires_distinct valid
  have insideKept : ∀ id ∈ kept, id ∈ store.map Occurrence.id := fun id member =>
    (holds.constraints id).mp (inside id (Or.inl member))
  have insideRemoved : ∀ id ∈ removed, id ∈ store.map Occurrence.id := fun id member =>
    (holds.constraints id).mp (inside id (Or.inr member))
  have distinct : (kept ++ removed).Nodup := List.nodup_append.mpr
    ⟨distinctKept, distinctRemoved, fun id read id' taken same => apart id' taken (same ▸ read)⟩
  obtain ⟨_, _, valid⟩ := (StandingRuleRows.valid_iff _ _ _ _ _ _).mp valid
  obtain ⟨⟨⟩, solved⟩ := valid.consistent
  obtain ⟨_, takes, reads, _⟩ := Selection.models_problem _ valid solved
  obtain ⟨keptConstraints, removedConstraints, keptInstance, removedInstance, _, rfl⟩ := prepare_eq_some prepared
  have keptEq := (selected_iff naming keptConstraints kept).mp reads
  have removedEq := (selected_iff naming removedConstraints removed).mp takes
  subst keptEq removedEq
  refine ⟨store.filter fun occurrence => occurrence.id ∉ kept ++ removed, ?_, ?_, ?_, ?_, inRule⟩
  · have ids : (occurrencesOf naming kept ++ occurrencesOf naming removed).map Occurrence.id = kept ++ removed := by
      rw [List.map_append, occurrencesOf_ids, occurrencesOf_ids]
    refine (List.perm_ext_iff_of_nodup (distinctStore.of_map _) ?_).mpr fun occurrence => ?_
    · refine List.nodup_append.mpr ⟨(ids ▸ distinct : List.Nodup _).of_map _, (distinctStore.of_map _).filter _, ?_⟩
      rintro occurrence chosen other left rfl
      have : occurrence.id ∈ kept ++ removed := ids ▸ List.mem_map_of_mem chosen
      exact (by simpa using (List.mem_filter.mp left).2 : ¬ (occurrence.id ∈ kept ∨ occurrence.id ∈ removed))
        (List.mem_append.mp this)
    · rw [List.mem_append, List.mem_append, mem_occurrencesOf holds.named insideKept,
        mem_occurrencesOf holds.named insideRemoved, List.mem_filter]
      by_cases read : occurrence.id ∈ kept <;> by_cases taken : occurrence.id ∈ removed <;> simp [read, taken]
  · simpa only [CHR.Selection.heads, List.map_append, occurrencesOf_ids] using distinct
  · exact instances_named keptInstance
  · exact instances_named removedInstance

/-- **CHR's Apply is one firing of the held rule**, and a firing is an application exactly when the
kept constraints are distinct. -/
theorem applicable_iff_fires (holds : Holds naming store before) (distinctStore : (store.map Occurrence.id).Nodup)
    (ruleHeld : .rule index ∈ before.present) (free : .body name ∉ before.present)
    (written : naming.bodyOf name = (environment, (naming.ruleAt index).body))
    (inRule : Scoped environment (naming.ruleAt index)) (history : List CHR.Key) :
    Applicable (naming.ruleAt index) index environment kept removed store history ↔
      Fires naming index environment kept removed name before (history.map heldKey) ∧ kept.Nodup := by
  constructor
  · rintro ⟨selection, rfl, rfl, matched, fresh, guards⟩
    obtain ⟨body, prepared, valid⟩ := matches_valid holds ruleHeld free written matched guards
    have distinct := matched.2.1
    rw [CHR.Selection.heads, List.map_append] at distinct
    exact ⟨⟨body, prepared, valid, (fresh_iff matched.2.2.2.1.length_eq name).mp fresh⟩,
      (List.nodup_append.mp distinct).1⟩
  · rintro ⟨⟨body, prepared, valid, fresh⟩, distinctKept⟩
    obtain ⟨rest, matched⟩ := valid_matches holds distinctStore prepared valid distinctKept inRule
    obtain ⟨_, _, _, _, guards, _⟩ := prepare_eq_some prepared
    refine ⟨_, occurrencesOf_ids kept, occurrencesOf_ids removed, matched, ?_, guards⟩
    refine (fresh_iff matched.2.2.2.1.length_eq name).mpr ?_
    simpa only [occurrencesOf_ids] using fresh

/-! ## The state after it -/

/-- **The state after CHR's commit is the state after the firing**: the same constraints and the same
history; every rule stays, and the one new body waits. -/
theorem commit_eq_result (holds : Holds naming store before) (distinctStore : (store.map Occurrence.id).Nodup)
    {selection : CHR.Selection} (matched : selection.Matches (naming.ruleAt index) environment store)
    (state : CHR.State) (active cursor : Nat) (tail : List CHR.Task) {body : RuleInstance Datum}
    (valid : (StandingRuleRows.selection (.rule index)
        (picks (selection.kept.map Occurrence.id) (selection.removed.map Occurrence.id) name)).Valid
          (action Datum) naming.label (heldFiring naming index body) before) :
    let picked := picks (selection.kept.map Occurrence.id) (selection.removed.map Occurrence.id) name
    let after := (StandingRuleRows.selection (.rule index) picked).result naming.label
      (heldFiring naming index body) before
    let committed := CHR.commit state (naming.ruleAt index) index environment selection active cursor tail
    Holds naming committed.store after ∧ (∀ i, .rule i ∈ after.present ↔ .rule i ∈ before.present) ∧
      (∀ n, .body n ∈ after.present ↔ .body n ∈ before.present ∨ n = name) ∧
      StandingRuleRows.record (.rule index) .perSelection picked (state.history.map heldKey) =
        committed.history.map heldKey := by
  intro picked after committed
  have inside : ∀ occurrence ∈ selection.kept ++ selection.rest, occurrence ∈ store := fun occurrence member =>
    matched.1.mem_iff.mpr (by
      rcases List.mem_append.mp member with here | here <;> simp [here])
  have ids := matched.1.map Occurrence.id
  have distinct := ids.nodup_iff.mp distinctStore
  simp only [List.map_append] at ids distinct
  refine ⟨⟨fun id => ?_, fun occurrence member => holds.named occurrence (inside occurrence member), ?_⟩, ?_, ?_, ?_⟩
  · change Place.constraint id ∈ _ ↔ id ∈ (selection.kept ++ selection.rest).map Occurrence.id
    have before_iff := (holds.constraints id).trans ids.mem_iff
    simp only [after, picked, Selection.result, StandingRuleRows.selection, picks, Selection.commit, mem_fire,
      List.mem_toFinset, List.mem_map_of_injective constraint_injective, List.mem_singleton, reduceCtorEq,
      or_false, before_iff, List.map_append, List.mem_append]
    obtain ⟨front, _, across⟩ := List.nodup_append.mp distinct
    obtain ⟨_, _, apart⟩ := List.nodup_append.mp front
    constructor
    · rintro ⟨(read | taken) | rest, untaken⟩
      · exact Or.inl read
      · exact absurd taken untaken
      · exact Or.inr rest
    · rintro (read | rest)
      · exact ⟨Or.inl (Or.inl read), fun taken => apart id read id taken rfl⟩
      · exact ⟨Or.inr rest, fun taken => across id (List.mem_append_right _ taken) id rest rfl⟩
  · obtain ⟨⟨⟩, solved⟩ := valid.consistent
    exact solved
  · intro i
    simp [after, picked, Selection.result, StandingRuleRows.selection, picks, Selection.commit, mem_fire]
  · intro n
    simp [after, picked, Selection.result, StandingRuleRows.selection, picks, Selection.commit, mem_fire]
  · have sameLength := matched.2.2.2.1.length_eq
    change PropagationHistory.record _ _ =
      (if (naming.ruleAt index).removed.isEmpty then _ else _ : List CHR.Key).map heldKey
    by_cases nothing : (naming.ruleAt index).removed = []
    · have none : selection.removed = [] := by
        rw [← List.length_eq_zero_iff, ← sameLength, List.length_eq_zero_iff]
        exact nothing
      simp [PropagationHistory.record, PropagationHistory.Event.tracked, PropagationHistory.Event.key,
        StandingRuleRows.event, picked, picks, nothing, none, heldKey, CHR.Selection.key, CHR.Selection.heads]
    · have some : selection.removed ≠ [] := by
        intro empty
        apply nothing
        rw [← List.length_eq_zero_iff, sameLength, empty]
        rfl
      have : (naming.ruleAt index).removed.isEmpty = false := by simpa using nothing
      simp [PropagationHistory.record, PropagationHistory.Event.tracked, StandingRuleRows.event, picked, picks,
        some, this]

end Correspondence

/-! ## The refined semantics -/

/-- **Every firing transition of CHR's refined semantics is a firing of the held rule**: from a
well-formed state held by a configuration that holds the program, `Step.fire` is a valid firing, new to
the history, whose result holds the next state. -/
theorem step_fires {naming : Naming} {state : CHR.State} {before : Configuration Datum Place}
    (holds : Holds naming state.store before) (formed : state.WellFormed) {index : Nat}
    (ruleHeld : .rule index ∈ before.present) {environment : Environment} {name : Nat}
    (free : .body name ∉ before.present) (written : naming.bodyOf name = (environment, (naming.ruleAt index).body))
    {selection : CHR.Selection} (matched : selection.Matches (naming.ruleAt index) environment state.store)
    (fresh : selection.Fresh (naming.ruleAt index) index state.history)
    (guards : guardsEval environment (naming.ruleAt index).guards = .ok true)
    (active cursor : Nat) (tail : List CHR.Task) :
    let committed := CHR.commit state (naming.ruleAt index) index environment selection active cursor tail
    ∃ after, Step (action Datum) naming.label
        (heldFiring naming index ((prepare environment (naming.ruleAt index)).getD ⟨[], [], [], [], []⟩)) before after ∧
      StandingRuleRows.Fresh (.rule index) .perSelection
        (picks (selection.kept.map Occurrence.id) (selection.removed.map Occurrence.id) name)
        (state.history.map heldKey) ∧
      Holds naming committed.store after := by
  intro committed
  obtain ⟨body, prepared, valid⟩ := matches_valid holds ruleHeld free written matched guards
  rw [prepared, Option.getD_some]
  exact ⟨_, ⟨_, valid, rfl⟩, (fresh_iff matched.2.2.2.1.length_eq name).mp fresh,
    (commit_eq_result holds formed.1 matched state active cursor tail valid).1⟩

/-! ## The condition that the step does not ask -/

namespace Controls

def p (value : Int) : Constraint := ⟨"p", [.integer value]⟩

/-- `p(X), p(Y) ==> q(X, Y)`. -/
def pairs : Rule :=
  ⟨"pairs", [⟨"p", [.var 0]⟩, ⟨"p", [.var 1]⟩], [], [], [.tell ⟨"q", [.var 0, .var 1]⟩]⟩

def both : Environment := [(0, .integer 1), (1, .integer 1)]

def naming : Naming := ⟨fun _ => p 1, fun _ => pairs, fun _ => (both, pairs.body)⟩

/-- The rule beside one constraint `p(1)`. -/
def one : Configuration Datum Place := ⟨[], {.rule 0, .constraint 7}⟩

theorem first_head : Head.instantiate both ⟨"p", [.var 0]⟩ = some (p 1) := by
  simp [Head.instantiate, CHR.Term.instantiate, CHR.lookup, both, p]

theorem second_head : Head.instantiate both ⟨"p", [.var 1]⟩ = some (p 1) := by
  simp [Head.instantiate, CHR.Term.instantiate, CHR.lookup, both, p]

theorem both_scoped : Scoped both pairs := by
  simp [Scoped, both, pairs, Rule.variables, Rule.heads, Head.variables, CHR.Term.variables]

theorem pairs_prepared : prepare both pairs =
    some ⟨[], [.constraint (p 1), .constraint (p 1)], [], [], [.body both pairs.body]⟩ := by
  simp [prepare, pairs, first_head, second_head, guardsEval]

theorem one_holds : Holds naming [⟨7, p 1⟩] one := by
  refine ⟨fun id => ?_, ?_, by simp [one]⟩
  · simp [one]
  · simp [naming]

/-- **One constraint meets both reads of the step and not both heads of the CHR rule.** -/
theorem one_constraint_meets_two_reads :
    Fires naming 0 both [7, 7] [] 0 one [] ∧ ¬ Applicable pairs 0 both [7, 7] [] [⟨7, p 1⟩] [] := by
  constructor
  · refine ⟨_, pairs_prepared, ?_, ?_⟩
    · refine (StandingRuleRows.valid_iff _ _ _ _ _ _).mpr ⟨by simp [one], by simp [picks], ?_⟩
      refine ⟨by simp [picks], by simp [picks], rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨(), ?_⟩, by simp⟩
      · simp [Selection.commit, picks]
      · simp [Selection.commit, picks, one]
      · simp [Selection.commit, picks]
      · simp [Selection.commit, picks, one]
      · simp [Selection.commit]
      · simp [Selection.problem, Selection.equations, picks, one, SubstitutionAction.Solves, action, Naming.label,
          naming]
    · simp [StandingRuleRows.Fresh, PropagationHistory.Fresh]
  · intro applicable
    have fires := (applicable_iff_fires (naming := naming) (index := 0) (name := 0) one_holds (by simp)
      (by simp [one]) (by simp [one]) rfl both_scoped []).mp applicable
    exact absurd fires.2 (by decide)

/-- With two constraints `p(1)` the same rule is applicable, in either order of the two. -/
theorem two_constraints_apply :
    Applicable pairs 0 both [7, 8] [] [⟨7, p 1⟩, ⟨8, p 1⟩] [] ∧
      Applicable pairs 0 both [8, 7] [] [⟨7, p 1⟩, ⟨8, p 1⟩] [] := by
  constructor
  · refine ⟨⟨[⟨7, p 1⟩, ⟨8, p 1⟩], [], []⟩, rfl, rfl, ⟨by simp, by decide, ?_, .nil, both_scoped⟩,
      by simp [CHR.Selection.Fresh], rfl⟩
    exact .cons first_head (.cons second_head .nil)
  · refine ⟨⟨[⟨8, p 1⟩, ⟨7, p 1⟩], [], []⟩, rfl, rfl,
      ⟨by simpa using List.Perm.swap _ _ _, by decide, ?_, .nil, both_scoped⟩, by simp [CHR.Selection.Fresh], rfl⟩
    exact .cons first_head (.cons second_head .nil)

/-- The rule beside two constraints `p(1)`. -/
def two : Configuration Datum Place := ⟨[], {.rule 0, .constraint 7, .constraint 8}⟩

theorem two_holds : Holds naming [⟨7, p 1⟩, ⟨8, p 1⟩] two := by
  refine ⟨fun id => ?_, ?_, by simp [two]⟩
  · simp [two]
  · simp [naming]

/-- That application is a firing of the held rule, and once it has fired neither side allows it again. -/
theorem two_constraints_fire_once :
    Fires naming 0 both [7, 8] [] 0 two [] ∧
      ¬ Applicable pairs 0 both [7, 8] [] [⟨7, p 1⟩, ⟨8, p 1⟩] [⟨0, [7, 8]⟩] ∧
      ¬ Fires naming 0 both [7, 8] [] 0 two [heldKey ⟨0, [7, 8]⟩] ∧
      Applicable pairs 0 both [8, 7] [] [⟨7, p 1⟩, ⟨8, p 1⟩] [⟨0, [7, 8]⟩] := by
  have correspond := fun kept history => applicable_iff_fires (naming := naming) (index := 0) (name := 0)
    (kept := kept) (removed := []) two_holds (by decide) (by simp [two]) (by simp [two]) rfl both_scoped history
  have old : ¬ Applicable pairs 0 both [7, 8] [] [⟨7, p 1⟩, ⟨8, p 1⟩] [⟨0, [7, 8]⟩] := by
    rintro ⟨selection, kept, removed, _, fresh, _⟩
    refine fresh rfl ?_
    simp [CHR.Selection.key, CHR.Selection.heads, kept, removed]
  refine ⟨((correspond [7, 8] []).mp two_constraints_apply.1).1, old,
    fun fires => old ((correspond [7, 8] [⟨0, [7, 8]⟩]).mpr ⟨fires, by decide⟩), ?_⟩
  obtain ⟨selection, kept, removed, matched, _, guards⟩ := two_constraints_apply.2
  refine ⟨selection, kept, removed, matched, fun _ => ?_, guards⟩
  simp [CHR.Selection.key, CHR.Selection.heads, kept, removed]

end Controls

#print axioms applicable_iff_fires
#print axioms commit_eq_result
#print axioms step_fires
#print axioms Controls.one_constraint_meets_two_reads
#print axioms Controls.two_constraints_fire_once

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ChrApplication
