module

public import Mettapedia.Machines.CollectionDemand

/-! # Effect-free preparation for counting a collected match

An argument of a singleton equation and the expression that supplies the
matching space are both producers. Substituting either one's syntax can
lose an effect or change the number of invocations. The preparation below
inspects only ready operands and a direct receiver. Decline runs the
original producer once. The result accounts for the ordered observations
and the state after all alternatives, including branches with no answer.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Machines.Specialization.CountPreflight

open CollectionDemand

/-- The state may include an effect log. Each pending producer runs once
when reached. Its alternatives are independent continuation entries. -/
inductive Input (W A : Type) where
  | ready (value : A)
  | pending (run : W → W × List A)

variable {W A R B : Type}

def ready : Input W A → Option A
  | .ready x => some x
  | .pending _ => none

def eval : Input W A → W → W × List A
  | .ready x, w => (w,[x])
  | .pending f, w => f w

def visit (k : A → W → W × List B) : List A → W → W × List B
  | [], w => (w,[])
  | x :: xs, w =>
    let first := k x w
    let rest := visit k xs first.1
    (rest.1, first.2 ++ rest.2)

def enter (x : Input W A) (k : A → W → W × List B) (w : W) : W × List B :=
  let step := eval x w
  visit k step.2 step.1

theorem enter_ready (x : A) (k : A → W → W × List B) (w : W) :
    enter (.ready x) k w = k x w := by simp [enter, eval, visit]

/-- Every argument is demanded, even if the body ignores its value. -/
def applyArgs : List (Input W A) → (List A → W → W × List B) → W → W × List B
  | [], k, w => k [] w
  | x :: xs, k, w =>
    enter x (fun a => applyArgs xs (fun rest => k (a :: rest))) w

theorem ready_arguments (xs : List (Input W A)) (values : List A)
    (ok : xs.mapM ready = some values) (k : List A → W → W × List B) (w : W) :
    applyArgs xs k w = k values w := by
  induction xs generalizing values k with
  | nil => simp at ok; subst values; rfl
  | cons x xs ih =>
    cases x with
    | pending => simp [List.mapM_cons, ready] at ok
    | ready a =>
      cases h : xs.mapM ready with
      | none => simp [List.mapM_cons, ready, h] at ok
      | some args =>
        simp [List.mapM_cons, ready, h] at ok
        subst values
        rw [applyArgs, enter_ready]
        exact ih args h (fun rest => k (a :: rest))

/-- A direct count traverses the matched occurrences without constructing
the answer list. A pending row prevents publication of the prefix. -/
def units : List (Input W B) → Option Nat
  | [] => some 0
  | .ready _ :: tail => (units tail).map Nat.succ
  | .pending _ :: _ => none

theorem units_exact (rows : List (Input W B)) (n : Nat) (ok : units rows = some n)
    (w : W) : ∃ answers, visit eval rows w = (w,answers) ∧ answers.length = n := by
  induction rows generalizing n with
  | nil => exact ⟨[], rfl, by simpa [units] using ok⟩
  | cons x xs ih =>
    cases x with
    | pending => cases ok
    | ready a =>
      obtain ⟨m, rest, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨ys, e, size⟩ := ih m rest
      exact ⟨a :: ys, by simp [visit, eval, e], by simp [size]⟩

variable (args : List (Input W A)) (receiver : List A → Input W R)
  (rows : List A → R → List (Input W B)) (visible : Bool) (body : Consumer)

def ordinary (w : W) : W × List (Observation B) :=
  applyArgs args (fun vs => enter (receiver vs) (fun r world =>
    let result := visit eval (rows vs r) world
    (result.1, [source result.2 (observe visible body)]))) w

/-- A request for preparation has no world argument. In particular it
cannot invoke a pending receiver to see which space would be returned. -/
def prepare : Option Nat := do
  guard (CollectionDemand.admit visible body)
  let vs ← args.mapM ready
  let r ← ready (receiver vs)
  units (rows vs r)

def execute (w : W) : W × List (Observation B) :=
  match prepare args receiver rows visible body with
  | some n => (w,[target (.counted n) (observe visible body)])
  | none => ordinary args receiver rows visible body w

theorem exact_execution (w : W) :
    execute args receiver rows visible body w = ordinary args receiver rows visible body w := by
  unfold execute
  split
  · rename_i n prepared
    simp [prepare, Option.bind_eq_some_iff, guard] at prepared
    obtain ⟨admitted, vs, known, r, direct, counted⟩ := prepared
    unfold ordinary
    rw [ready_arguments args vs known]
    cases e : receiver vs with
    | pending => simp [e, ready] at direct
    | ready space =>
      simp [e, ready] at direct
      subst r
      obtain ⟨ys, h, size⟩ := units_exact _ _ counted w
      rw [enter_ready]
      simp only [h, ← size, admitted_preserves_readout ys visible body admitted]
  · rfl

namespace Controls

def receiverOnce : Input Nat Nat := .pending (fun w => (w+1,[5]))

def rowsOf (vs : List Nat) (r : Nat) : List (Input Nat Nat) :=
  [.ready (r + vs.length), .ready r]

/-- Counting a fixed call can discard two equal answers only after
observing that the consumer reads their cardinality. -/
theorem fixed_control :
    prepare [] (fun _ => .ready 5) rowsOf false .count = some 2 ∧
    prepare [] (fun _ => .ready 5) rowsOf true .count = none ∧
    prepare [] (fun _ => .ready 5) rowsOf false .collection = none := by
  decide +kernel

/-- Running the receiver to decide whether to optimize and then falling
back duplicates the effect even though the count does not change. -/
theorem receiver_control :
    let run := execute [] (fun _ => receiverOnce) rowsOf false .count
    prepare [] (fun _ => receiverOnce) rowsOf false .count = none ∧
    run 0 = (1,[.natural 2]) ∧ run (eval receiverOnce 0).1 = (2,[.natural 2]) := by
  exact ⟨rfl, rfl, rfl⟩

theorem ignored_control :
    let run := fun (arg : Input Nat Nat) =>
      execute [arg] (fun _ => .ready 5) rowsOf false .count 0
    run (.pending (fun w => (w+1,[]))) = (1,[]) ∧
    run (.pending (fun w => (w,[7,7]))) = (0,[.natural 2, .natural 2]) ∧
    run (.ready 7) = (0,[.natural 2]) := by
  exact ⟨rfl, rfl, rfl⟩

end Controls

end Mettapedia.Machines.Specialization.CountPreflight
