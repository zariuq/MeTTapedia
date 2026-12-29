module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Basic

/-!
# Committed answers chosen by disjoint input classes

The class of an input is fixed through a clause's opening tests.
A reached test may link a procedure in the calling module. A failing
test leaves its link in place. A later test that was not reached does
nothing. A clause with an unknown action prevents prediction only
where its prefix can succeed.

The result is for a fresh unwatched output. The general continuation
takes over when no prediction is available, starting from the original
links. An output that wakes on a tentative binding is observable even
when that binding is subsequently undone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuardedClassAnswers

variable {C K V X : Type} [DecidableEq K]

structure Guard (C K : Type) where
  accepts : C → Bool
  links : Finset K

inductive End (V : Type) where
  | commit (value : V)
  | opaqueCase

structure Arm (C K V : Type) where
  guards : List (Guard C K)
  last : End V

/-- Left-to-right execution passes the updated set to the next test. -/
def check (c : C) : List (Guard C K) → Finset K → Bool × Finset K
  | [], s => (true, s)
  | g :: gs, s =>
    let next := s ∪ g.links
    if g.accepts c then check c gs next else (false, next)

/-- The table stores the set to install without consulting caller state. -/
def prefixResult (c : C) : List (Guard C K) → Bool × Finset K
  | [] => (true, ∅)
  | g :: gs =>
    if g.accepts c then
      let tail := prefixResult c gs
      (tail.1, g.links ∪ tail.2)
    else (false, g.links)

theorem read_guards (c : C) (gs : List (Guard C K)) (s : Finset K) :
    check c gs s = ((prefixResult c gs).1, s ∪ (prefixResult c gs).2) := by
  induction gs generalizing s with
  | nil => simp [check, prefixResult]
  | cons g gs ih =>
    cases h : g.accepts c <;> simp [check, prefixResult, h, ih, Finset.union_assoc]

abbrev Outcome (K V : Type) := List V × Finset K

/-- Unclassified code can have any outcome, including further answers
or effects after it fails. Its input and current links are observable. -/
def source (classOf : X → C) (opaqueRun : X → List (Arm C K V) → Finset K → Outcome K V)
    (x : X) : List (Arm C K V) → Finset K → Outcome K V
  | [], s => ([], s)
  | arm :: later, s =>
    let (b, next) := check (classOf x) arm.guards s
    if b then
      match arm.last with
      | .commit v => ([v], next)
      | .opaqueCase => opaqueRun x (arm :: later) next
    else source classOf opaqueRun x later next

def predict (c : C) : List (Arm C K V) → Option (V × Finset K)
  | [] => none
  | arm :: later =>
    let (b, links) := prefixResult c arm.guards
    if b then
      match arm.last with
      | .commit v => some (v, links)
      | .opaqueCase => none
    else (predict c later).map (fun r => (r.1, links ∪ r.2))

theorem hit (classOf : X → C) (opaqueRun : X → List (Arm C K V) → Finset K → Outcome K V)
    (x : X) (arms : List (Arm C K V)) {v : V} {links : Finset K}
    (found : predict (classOf x) arms = some (v, links)) (s : Finset K) :
    source classOf opaqueRun x arms s = ([v], s ∪ links) := by
  induction arms generalizing links s with
  | nil => cases found
  | cons arm later ih =>
    rw [source, read_guards]
    rw [predict] at found
    obtain ⟨b, effects, eq⟩ : ∃ b effects, prefixResult (classOf x) arm.guards = (b, effects) :=
      ⟨_, _, rfl⟩
    rw [eq] at found ⊢
    cases b with
    | true =>
      cases h : arm.last <;> simp [h] at found ⊢
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨rfl, rfl⟩
    | false =>
      cases next : predict (classOf x) later with
      | none => simp [next] at found
      | some r =>
        obtain ⟨value, saved⟩ := r
        simp [next] at found
        obtain ⟨rfl, rfl⟩ := found
        simp [ih next, Finset.union_assoc]

def dispatch (classOf : X → C) (opaqueRun : X → List (Arm C K V) → Finset K → Outcome K V)
    (x : X) (arms : List (Arm C K V)) (s : Finset K) : Outcome K V :=
  match predict (classOf x) arms with
  | some (v, links) => ([v], s ∪ links)
  | none => source classOf opaqueRun x arms s

theorem dispatch_exact (classOf : X → C) (opaqueRun : X → List (Arm C K V) → Finset K → Outcome K V)
    (x : X) (arms : List (Arm C K V)) (s : Finset K) :
    dispatch classOf opaqueRun x arms s = source classOf opaqueRun x arms s := by
  unfold dispatch
  cases h : predict (classOf x) arms with
  | none => rfl
  | some pair =>
    obtain ⟨v, links⟩ := pair
    exact (hit classOf opaqueRun x arms h s).symm

/-- Any two inputs sharing an answered class have the same outcome
for every initial link set, even if the opaque continuations differ. -/
theorem cover (classOf : X → C) (f g : X → List (Arm C K V) → Finset K → Outcome K V)
    (x y : X) (arms : List (Arm C K V)) {v : V} {links : Finset K}
    (found : predict (classOf x) arms = some (v, links)) (same : classOf x = classOf y)
    (s : Finset K) : source classOf f x arms s = source classOf g y arms s := by
  rw [hit classOf f x arms found, hit classOf g y arms (same ▸ found)]

def first : Arm Bool Nat Nat := ⟨[⟨id, {1}⟩], .commit 7⟩
def second : Arm Bool Nat Nat := ⟨[⟨fun _ => true, {2}⟩], .commit 9⟩
def impure : Arm Bool Nat Nat := ⟨[⟨id, {3}⟩], .opaqueCase⟩

theorem early_cut : predict true [first, second] = some (7, {1}) := by decide
theorem failed_guard_links : predict false [first, second] = some (9, {1,2}) := by decide
theorem unvisited_guard :
    prefixResult false (first.guards ++ second.guards) = (false, {1}) := by decide
theorem uncertain_prior :
    predict true [impure, second] = none ∧ predict false [impure, second] = some (9, {3,2}) := by
  decide

/-- A hook on the output runs before a clause's guards. Recording
only the committed value loses the wake from a failed first clause. -/
def wakes (c : C) : List (Arm C K V) → List V
  | [] => []
  | a :: as =>
    match a.last with
    | .opaqueCase => []
    | .commit x => x :: (if (prefixResult c a.guards).1 then [] else wakes c as)

theorem wake_changes_trace :
    wakes false [first, second] = [7,9] ∧ predict false [first, second] = some (9, {1,2}) := by
  decide

end Mettapedia.Machines.GuardedClassAnswers
