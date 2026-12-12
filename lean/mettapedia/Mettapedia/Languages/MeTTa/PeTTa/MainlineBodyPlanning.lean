module

public import Mettapedia.Languages.MeTTa.PeTTa.IndependentTypeOutput
public import Mettapedia.Logic.LP.FiniteNameFloor
public import Mettapedia.Logic.LP.TermEquality

/-!
# Source body mode and eta completion in PeTTa clauses

Body holding reads literal declarations for the authored function and
source arity. It is not the call's guard-family lookup. Eta completion, if
applicable, looks at the return shape *after* body preparation, and can
change the compiled input arity without changing the body-mode decision.
Arity coordinates do not count the Prolog result argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineBodyPlanning

open Mettapedia.Logic.LP
open IntrinsicTypeFacts (signature TypeTerm named)
open IndependentTypeOutput (elements)

def literalAtomRange (arity : Nat) (scheme : TypeTerm) : Bool :=
  match elements scheme with
  | some (marker :: fields) =>
      decide (marker = named "->" ∧ fields.length = arity + 1 ∧ fields[arity]? = some (named "Atom"))
  | _ => false

def literalAssignment (head : String) (arity : Nat) (stored : TypeTerm) : Bool :=
  match elements stored with
  | some [tag, name, scheme] => decide (tag = named ":" ∧ name = named head) && literalAtomRange arity scheme
  | _ => false

def AuthorizesHolding (head : String) (arity : Nat) (stored : TypeTerm) : Prop :=
  ∃ scheme fields,
    elements stored = some [named ":", named head, scheme] ∧
    elements scheme = some (named "->" :: fields) ∧
    fields.length = arity + 1 ∧ fields[arity]? = some (named "Atom")

theorem literal_assignment_iff (head : String) (arity : Nat) (stored : TypeTerm) :
    literalAssignment head arity stored = true ↔ AuthorizesHolding head arity stored := by
  constructor
  · intro accepted
    unfold literalAssignment at accepted
    split at accepted
    next tag subject scheme atRow =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
      rcases accepted with ⟨⟨rfl, rfl⟩, range⟩
      unfold literalAtomRange at range
      split at range
      next marker fields atArrow =>
        simp only [decide_eq_true_eq] at range
        rcases range with ⟨rfl, len, atom⟩
        exact ⟨scheme, fields, atRow, atArrow, len, atom⟩
      · cases range
    · cases accepted
  · rintro ⟨scheme, fields, atRow, atArrow, size, range⟩
    simp only [literalAssignment, literalAtomRange, atRow, atArrow, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by trivial, by trivial⟩, by trivial, size, range⟩

inductive Mode where
  | held
  | evaluated
  deriving DecidableEq

def bodyMode (declarations : List TypeTerm) (head : String) (sourceArity : Nat) : Mode :=
  if declarations.any (literalAssignment head sourceArity) then .held else .evaluated

theorem holds_iff (declarations : List TypeTerm) (head : String) (sourceArity : Nat) :
    bodyMode declarations head sourceArity = .held ↔
      ∃ occurrence ∈ declarations, AuthorizesHolding head sourceArity occurrence := by
  simp [bodyMode, List.any_eq_true, literal_assignment_iff]

structure EtaInventory where
  arities : List Nat
  native : Bool
  hasEquations : Bool
  pendingSignature : Bool

def EtaInventory.nativeOnly (inventory : EtaInventory) : Bool :=
  inventory.native && !inventory.hasEquations && !inventory.pendingSignature

def EtaInventory.larger (inventory : EtaInventory) (captured : Nat) : List Nat :=
  inventory.arities.filter fun arity => decide (captured < arity)

/-- Duplicates contribute one distinct arity. A source target must have a
unique larger arity; a native-only target may take the least one of many. -/
def EtaInventory.target? (inventory : EtaInventory) (captured : Nat) : Option Nat :=
  let larger := inventory.larger captured
  match larger.min? with
  | none => none
  | some target => if inventory.nativeOnly || larger.all (· == target) then some target else none

def ChoosesEta (inventory : EtaInventory) (captured target : Nat) : Prop :=
  target ∈ inventory.arities ∧ captured < target ∧
    (∀ other ∈ inventory.arities, captured < other → target ≤ other) ∧
    (inventory.nativeOnly = true ∨ ∀ other ∈ inventory.arities, captured < other → other = target)

theorem eta_target_iff (inventory : EtaInventory) (captured target : Nat) :
    inventory.target? captured = some target ↔ ChoosesEta inventory captured target := by
  have smallest : (inventory.larger captured).min? = some target ↔
      target ∈ inventory.arities ∧ captured < target ∧
      (∀ other ∈ inventory.arities, captured < other → target ≤ other) := by
    simp [EtaInventory.larger, List.min?_eq_some_iff, List.mem_filter, and_assoc]
  have uniqueArity : (inventory.larger captured).all (· == target) = true ↔
      ∀ other ∈ inventory.arities, captured < other → other = target := by
    rw [List.all_eq_true]
    constructor
    · intro all other present bigger
      exact beq_iff_eq.mp (all other (by simp [EtaInventory.larger, present, bigger]))
    · intro only other present
      obtain ⟨member, bigger⟩ := List.mem_filter.mp present
      exact beq_iff_eq.mpr (only other member (of_decide_eq_true bigger))
  constructor
  · intro chosen
    unfold EtaInventory.target? at chosen
    cases m : (inventory.larger captured).min? with
    | none => simp [m] at chosen
    | some first =>
      simp only [m] at chosen
      split at chosen
      next authorized =>
        cases chosen
        obtain ⟨member, larger, lowest⟩ := smallest.mp m
        exact ⟨member, larger, lowest, (Bool.or_eq_true_iff.mp authorized).imp id uniqueArity.mp⟩
      · cases chosen
  · rintro ⟨member, larger, lowest, authorized⟩
    have m := smallest.mpr ⟨member, larger, lowest⟩
    simp only [EtaInventory.target?, m, Bool.or_eq_true_iff.mpr (authorized.imp id uniqueArity.mpr), ite_true]

/-- Separates a private partial visible in the translated return term from
a value that might become a partial only when the body runs. -/
inductive ReturnShape where
  | value (term : TypeTerm)
  | closure (base : String) (bound : List TypeTerm)

def ReturnShape.support : ReturnShape → List TypeTerm
  | .value term => [term]
  | .closure _ bound => bound

structure PreparedBody (Goal : Type) where
  goals : List Goal
  output : ReturnShape
  mentioned : List TypeTerm

structure AuthoredHead (Goal : Type) where
  name : String
  formals : List TypeTerm
  prefixGoals : List Goal
  mentioned : List TypeTerm

inductive ReturnPlan (Resolved : Type) where
  | keep (value : ReturnShape)
  | eta (base : String) (arguments : List TypeTerm) (resultCoordinate : TypeTerm) (resolvedGoal : Resolved)

structure Clause (Goal Resolved : Type) where
  head : AuthoredHead Goal
  mode : Mode
  addedFormals : List TypeTerm
  body : PreparedBody Goal
  exit : ReturnPlan Resolved

def Clause.formals {Goal Resolved : Type} (clause : Clause Goal Resolved) : List TypeTerm :=
  clause.head.formals ++ clause.addedFormals

def freshFormals (first count : Nat) : List TypeTerm :=
  (List.range count).map fun position => .var (first + position)

theorem fresh_formals_above (first count : Nat) (term : TypeTerm) (name : Nat)
    (field : term ∈ freshFormals first count) (appears : name ∈ term.freeVars) : first ≤ name := by
  obtain ⟨position, _, rfl⟩ := List.mem_map.mp field
  obtain rfl := (Term.mem_freeVars_var (σ := signature)).mp appears
  exact Nat.le_add_right _ _

theorem the_result_coordinate_is_not_an_extra_formal (first count : Nat) (term : TypeTerm)
    (field : term ∈ freshFormals first count) : first + count ∉ term.freeVars := by
  obtain ⟨position, present, rfl⟩ := List.mem_map.mp field
  intro shared
  have equal := (Term.mem_freeVars_var (σ := signature)).mp shared
  exact (Nat.ne_of_gt (List.mem_range.mp present)) (Nat.add_left_cancel equal)

def formedSupport {Goal : Type} (head : AuthoredHead Goal) (body : PreparedBody Goal) : List TypeTerm :=
  head.formals ++ head.mentioned ++ body.mentioned ++ body.output.support

def finish {Goal Resolved : Type} (inventory : String → EtaInventory)
    (resolve : String → List TypeTerm → TypeTerm → Resolved)
    (head : AuthoredHead Goal) (mode : Mode) (body : PreparedBody Goal) : Clause Goal Resolved :=
  match body.output with
  | .value _ => ⟨head, mode, [], body, .keep body.output⟩
  | .closure base bound =>
    match (inventory base).target? bound.length with
    | none => ⟨head, mode, [], body, .keep body.output⟩
    | some target =>
      let first := FiniteNameFloor.floor (σ := signature) id (formedSupport head body)
      let fresh := freshFormals first (target - bound.length)
      let arguments := bound ++ fresh
      let output : TypeTerm := .var (first + (target - bound.length))
      ⟨head, mode, fresh, body, .eta base arguments output (resolve base arguments output)⟩

theorem eta_passes_exact_target_arity {Goal Resolved : Type} (inventory : String → EtaInventory)
    (resolve : String → List TypeTerm → TypeTerm → Resolved) (head : AuthoredHead Goal) (mode : Mode) (body : PreparedBody Goal)
    (base : String) (bound : List TypeTerm) (target : Nat) (returned : body.output = .closure base bound)
    (chosen : (inventory base).target? bound.length = some target) :
    let clause := finish inventory resolve head mode body
    clause.mode = mode ∧ clause.formals.length = head.formals.length + (target - bound.length) ∧
      ∃ arguments output, clause.exit = .eta base arguments output (resolve base arguments output) ∧
        arguments = bound ++ clause.addedFormals ∧ arguments.length = target := by
  have strict := ((eta_target_iff _ _ _).mp chosen).2.1
  simp only [finish, returned, chosen, Clause.formals, freshFormals, List.length_append, List.length_map, List.length_range, true_and]
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [List.length_append, List.length_map, List.length_range]
  omega

def compile {Goal Resolved Stop : Type} (declarations : List TypeTerm) (inventory : String → EtaInventory)
    (resolve : String → List TypeTerm → TypeTerm → Resolved) (head : AuthoredHead Goal) (held : ReturnShape)
    (prepare : Unit → Except Stop (Option (PreparedBody Goal))) : Except Stop (Option (Clause Goal Resolved)) :=
  match bodyMode declarations head.name head.formals.length with
  | .held => .ok (some (finish inventory resolve head .held ⟨[], held, []⟩))
  | .evaluated => (prepare ()).map fun formed => formed.map (finish inventory resolve head .evaluated)

theorem holding_does_not_enter_body_translation {Goal Resolved Stop : Type} (declarations : List TypeTerm)
    (inventory : String → EtaInventory) (resolve : String → List TypeTerm → TypeTerm → Resolved) (head : AuthoredHead Goal)
    (held : ReturnShape) (prepare another : Unit → Except Stop (Option (PreparedBody Goal)))
    (decision : bodyMode declarations head.name head.formals.length = .held) :
    compile declarations inventory resolve head held prepare = compile declarations inventory resolve head held another := by
  simp [compile, decision]

end Mettapedia.Languages.MeTTa.PeTTa.MainlineBodyPlanning
