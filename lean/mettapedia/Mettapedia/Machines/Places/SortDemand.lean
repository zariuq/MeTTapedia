module

public import Mettapedia.Machines.Places.SortMemo
public import Mettapedia.Machines.Places.DirectOpening
public import Mettapedia.Machines.LiveImageRegions

/-!
# Calls introduced by opening a telescope

A template can contain no calls while one of its supplied arguments
is a redex. Exactly the supplied slots that the body reads matter for
the call test. A shift changes indices and never introduces a call.
This analysis is independent of the language's application evaluator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees

variable {N State : Type}

mutual
  theorem lift_calls (k d : Nat) : ∀ t : Tree N, hasCall (Term.lift k d t) = hasCall t
    | .idx i => by rw [Term.lift]; split <;> rfl
    | .node h xs => by rw [Term.lift, hasCall, hasCall, lift_row k d xs]
  theorem lift_row (k d : Nat) : ∀ xs : Row N, calls (Term.Fields.lift k d xs) = calls xs
    | .nil => rfl
    | .cons n x xs => by rw [Term.Fields.lift, calls, calls, lift_calls (k+n) d x, lift_row k d xs]
end

open Plans in
mutual
  theorem planned (σ : Nat → Tree N) : ∀ p : Plan (Head N),
      hasCall (Plans.run σ p) = false ↔ hasCall (Plans.run Term.idx p) = false ∧
        ∀ i ∈ requests p, hasCall (σ i) = false
    | .keep _ => by simp [Plans.run, requests]
    | .argument i d => by simp [Plans.run, requests, lift_calls, hasCall]
    | .rebuild h ps => by
      simp only [Plans.run, hasCall, Bool.or_eq_false_iff, requests, planned_parts σ ps, and_assoc]
  theorem planned_parts (σ : Nat → Tree N) : ∀ ps : Parts (Head N),
      calls (runFields σ ps) = false ↔ calls (runFields Term.idx ps) = false ∧
        ∀ i ∈ fieldRequests ps, hasCall (σ i) = false
    | .nil => by simp [runFields, fieldRequests, calls]
    | .cons n p ps => by
      simp only [runFields, calls, Bool.or_eq_false_iff, fieldRequests, List.forall_mem_append,
        planned σ p, planned_parts σ ps]
      exact and_and_and_comm
end

def quiet (args : List (Tree N)) (d : Nat) (t : Tree N) :=
  !hasCall t && (Plans.requests (Plans.prepare d t)).all fun i => !hasCall (slots args i)

theorem quiet_iff (args : List (Tree N)) (d : Nat) (t : Tree N) :
    quiet args d t = true ↔ hasCall (fill args d t) = false := by
  have invariant : Plans.run Term.idx (Plans.prepare d t) = t := by
    have ids : slots ([] : List (Tree N)) = Term.idx := by funext i; simp [slots]
    rw [← ids, Plans.correct]
    exact Images.unchanged ⟨.apply [], d, t⟩ (by simp [Images.fixed])
  rw [fill, ← Plans.correct, planned, invariant]
  simp [quiet, List.all_eq_true]

theorem uniform_iff (args : List (Tree N)) (d : Nat) (t : Tree N) (s : State) :
    quiet args d t = true ↔
      ∀ call : Apply N State, compute call 0 s (fill args d t) = some (form (fill args d t), s) := by
  rw [quiet_iff, reuse_iff, and_iff_left rfl]

/-- Every used member of the argument row is call-free. Additional
conditions about the representation of an argument are unnecessary. -/
theorem ready (args : List (Tree N)) (d : Nat) (t : Tree N) (pureBody : hasCall t = false)
    (used : ∀ i ∈ Plans.keys args.length (Plans.prepare d t), hasCall (slots args i) = false) :
    quiet args d t = true := by
  simp only [quiet, pureBody, Bool.not_false, Bool.true_and, List.all_eq_true, Bool.not_eq_true']
  intro i hit
  by_cases inside : i < args.length
  · exact used i (List.mem_filter.mpr ⟨hit, decide_eq_true inside⟩)
  · simp [slots, List.getElem?_eq_none (Nat.le_of_not_gt inside), hasCall]

namespace Controls

def closedCall : Tree Nat := .node .apply (.cons 0 (.node (.family 0) (.cons 1 (.idx 0) .nil))
  (.cons 0 plain .nil))

theorem closed_is_not_inert :
    Term.supportedAt 0 closedCall = true ∧ hasCall (atIndex (.idx 0)) = false ∧
    quiet [closedCall] 0 (atIndex (.idx 0)) = false ∧
    quiet [plain, closedCall] 0 (atIndex (.idx 0)) = true := by decide +kernel

theorem call_requires_work :
    let consume : Apply Nat Nat := fun _ _ budget =>
      if budget = 0 then none else some (plain, budget - 1)
    compute consume 0 0 (fill [closedCall] 0 (atIndex (.idx 0))) = none ∧
    compute consume 0 1 (fill [closedCall] 0 (atIndex (.idx 0))) = some (atIndex plain, 0) := by
  exact ⟨rfl, rfl⟩

end Controls

end Mettapedia.Machines.SortSpelling
