module

/-!
# A finite run of an observation-driven intention

The action type belongs to the owner. In the Plan theory it is an index
into a local table. A branch gets one observation and a loop may request
its own action again. We normalize asking for a decision to a stop with
reason `choice`, even at the exact end of an allowance.

Here one observation stands for one granted, settled request. A list is
the available prefix of observations. A refusal before issue spends no
credit. The bound assumes that observations arrive and makes no progress
claim about an external process that never answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Intention

inductive Reason | choice | done | lost | interrupted deriving DecidableEq
inductive Evidence | holds | breaks | stop (why : Reason) deriving DecidableEq

inductive Plan (α : Type) where
  | stop (why : Reason)
  | trial (action : α) (yes no : Plan α)
  | repeatWhile (action : α) (no : Plan α)
  deriving DecidableEq

namespace Plan

variable {α : Type}

def request : Plan α → Option α
  | .stop _ => none
  | .trial a .. | .repeatWhile a _ => some a

def after : Plan α → Evidence → Plan α
  | .stop r, _ => .stop r
  | _, .stop r => .stop r
  | .trial _ p _, .holds => p
  | .repeatWhile a q, .holds => .repeatWhile a q
  | .trial _ _ q, .breaks | .repeatWhile _ q, .breaks => q

/-- A trace with its residual plan. An active residual may be offered
more credit. A terminal residual cannot issue further requests. -/
def play (p : Plan α) : List Evidence → List (α × Evidence) × Plan α
  | [] => ([], p)
  | e :: es =>
    match p.request with
    | none => ([], p)
    | some a =>
      let (xs, q) := (p.after e).play es
      ((a, e) :: xs, q)

@[simp] theorem stopped (r : Reason) (es : List Evidence) :
    (stop r : Plan α).play es = ([], stop r) := by
  cases es <;> rfl

theorem handoff {p : Plan α} {a : α} (ha : p.request = some a)
    (why : Reason) (es : List Evidence) :
    p.play (.stop why :: es) = ([(a, .stop why)], stop why) := by
  cases p <;> simp [request] at ha
  all_goals subst a; simp [play, request, after]

/-- Every step either uses its available prefix or reaches a boundary.
In particular, an unbounded loop cannot overdraw a finite grant. -/
theorem budget (p : Plan α) (es : List Evidence) :
    (p.play es).1.length ≤ es.length ∧
    ((p.play es).2.request ≠ none → (p.play es).1.length = es.length) := by
  induction es generalizing p with
  | nil => simp [play]
  | cons e es ih =>
    cases h : p.request with
    | none => simp [play, h]
    | some a => simpa [play, h] using ih (p.after e)

/-- Splitting a grant at any point and resuming its residual preserves
the exact sequence of action and observation pairs, including duplicates. -/
theorem append (p : Plan α) (xs ys : List Evidence) :
    p.play (xs ++ ys) =
      let first := p.play xs
      let second := first.2.play ys
      (first.1 ++ second.1, second.2) := by
  induction xs generalizing p with
  | nil => simp [play]
  | cons e es ih =>
    cases h : p.request with
    | none => cases p <;> simp_all [request]
    | some a => simp [play, h, ih]

#print axioms handoff
#print axioms budget
#print axioms append

end Plan
end Mettapedia.Machines.Intention
