module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Specialize

/-!
# Specializing a known rule at its entered store

Preparation runs the premise-and-test prefix only up to the first ask.
It uses the actual match bindings there. A dynamic ask is not evaluated
to discover later static keys: it remains part of the ordinary region.
The compiled graph is the existing partial evaluation of ask descriptions.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredAsks

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)
open Mettapedia.Machines.ReadOnlySpecialization
open Mettapedia.Machines.Supercompilation (Graph)

variable {F T V B : Type}

def splits : List (Goal F T) → Option (List (Goal F T) × Condition F T × List (Goal F T))
  | [] => none
  | .condition condition :: later => some ([], condition, later)
  | goal :: later => (splits later).map fun (before, condition, after) => (goal :: before, condition, after)

theorem splits_exact {goals before after : List (Goal F T)} {condition : Condition F T}
    (chosen : splits goals = some (before, condition, after)) :
    goals = before ++ .condition condition :: after ∧
    ∀ c : Condition F T, .condition c ∉ before := by
  induction goals generalizing before after condition with
  | nil => cases chosen
  | cons first later ih =>
    cases first with
    | condition ask =>
      cases chosen
      exact ⟨rfl, by simp⟩
    | premise role pattern =>
      obtain ⟨⟨pre, ask, tail⟩, found, equality⟩ := Option.map_eq_some_iff.mp chosen
      cases equality
      obtain ⟨shape, quiet⟩ := ih found
      exact ⟨congrArg (.premise role pattern :: ·) shape, by simp [quiet]⟩
    | determinate test =>
      obtain ⟨⟨pre, ask, tail⟩, found, equality⟩ := Option.map_eq_some_iff.mp chosen
      cases equality
      obtain ⟨shape, quiet⟩ := ih found
      exact ⟨congrArg (.determinate test :: ·) shape, by simp [quiet]⟩

variable [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B)

def roots (known : AskKey F T B → Bool) (rules : List (RuleWithCondition F T))
    (store : Store V) : List (AskKey F T B) :=
  rules.flatMap fun rule =>
    match splits (goals rule) with
    | none => []
    | some (before, condition, _) =>
      ((solve M A store before (PointedMatch.start M)).map
        (fun matched => AskKey.ofCondition condition matched.base.bindings)).filter known

theorem root_from_entry (known : AskKey F T B → Bool) (rules : List (RuleWithCondition F T))
    (store : Store V) {key : AskKey F T B} (selected : key ∈ roots M A known rules store) :
    ∃ rule ∈ rules, ∃ before condition after,
      splits (goals rule) = some (before, condition, after) ∧
        key.condition = condition ∧ known key = true ∧
        ∃ matched ∈ solve M A store before (PointedMatch.start M), key.2 = matched.base.bindings := by
  obtain ⟨rule, member, found⟩ := List.mem_flatMap.mp selected
  cases first : splits (goals rule) with
  | none => simp [first] at found
  | some split =>
    rcases split with ⟨before, condition, after⟩
    rw [first] at found
    obtain ⟨matchedEq, static⟩ := List.mem_filter.mp found
    obtain ⟨matched, reached, rfl⟩ := List.mem_map.mp matchedEq
    exact ⟨rule, member, before, condition, after, first, rfl, static, matched, reached, rfl⟩

omit [DecidableEq V] in
def compileRoots [DecidableEq F] [DecidableEq T] [DecidableEq B]
    (known : AskKey F T B → Bool) (selected : List (AskKey F T B)) : SpecializedAsks M A :=
  ⟨Graph.compile (askDescription M A.table) known (askMemory A) 1 selected.length selected,
    Graph.drive_captures_agree known (askMemory A) 1 selected.length selected [] (by simp)⟩

def compile [DecidableEq F] [DecidableEq T] [DecidableEq B]
    (known : AskKey F T B → Bool) (rules : List (RuleWithCondition F T))
    (store : Store V) : SpecializedAsks M A :=
  compileRoots M A known (roots M A known rules store)

/-- Prepare every ask in the supported prefix of one rule. Each binding
is from the ordinary local solver. An unsupported ask ends preparation
on that branch, even if further asks might be static after it. -/
def knownPrefix (known : AskKey F T B → Bool) (store : Store V) :
    List (Goal F T) → PointedMatch V B → List (AskKey F T B)
  | [], _ => []
  | .condition c :: rest, matched =>
    let key := AskKey.ofCondition c matched.base.bindings
    if known key then key :: ((solve M A store [.condition c] matched).flatMap
      (knownPrefix known store rest))
    else []
  | goal :: rest, matched =>
    (solve M A store [goal] matched).flatMap (knownPrefix known store rest)

theorem stops_at_dynamic (known : AskKey F T B → Bool) (store : Store V)
    (condition : Condition F T) (rest : List (Goal F T)) (matched : PointedMatch V B)
    (dynamic : known (.ofCondition condition matched.base.bindings) = false) :
    knownPrefix M A known store (.condition condition :: rest) matched = [] := by
  simp [knownPrefix, dynamic]

theorem knownPrefix_static (known : AskKey F T B → Bool) (store : Store V)
    (goals : List (Goal F T)) (matched : PointedMatch V B) {key : AskKey F T B}
    (selected : key ∈ knownPrefix M A known store goals matched) : known key = true := by
  induction goals generalizing matched with
  | nil => cases selected
  | cons goal rest ih =>
    cases goal with
    | premise role pattern =>
      obtain ⟨next, _, admitted⟩ := List.mem_flatMap.mp selected
      exact ih next admitted
    | determinate test =>
      obtain ⟨next, _, admitted⟩ := List.mem_flatMap.mp selected
      exact ih next admitted
    | condition c =>
      by_cases ready : known (.ofCondition c matched.base.bindings) = true
      · simp only [knownPrefix, ready, if_true, List.mem_cons] at selected
        rcases selected with rfl | later
        · exact ready
        · obtain ⟨next, _, admitted⟩ := List.mem_flatMap.mp later
          exact ih next admitted
      · simp [knownPrefix, ready] at selected

def compilePrefix [DecidableEq F] [DecidableEq T] [DecidableEq B]
    (known : AskKey F T B → Bool) (rules : List (RuleWithCondition F T))
    (store : Store V) : SpecializedAsks M A :=
  compileRoots M A known (rules.flatMap fun rule =>
    knownPrefix M A known store (goals rule) (PointedMatch.start M))

end Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredAsks
