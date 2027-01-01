module

public import Mettapedia.Languages.MeTTa.HE.ReturnMarking
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# A single delivery action for all the alternatives of a call

The join is the least summary in the return domain. Delivery makes
a different observation. It can apply one root mark, complete all
expression marks, or leave the answer as delivered. Collected fields
can need different actions, and the general evaluator retains them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns

instance : Fintype Flag where
  elems := {.scalar, .variableValue, .emptyTuple}
  complete x := by cases x <;> simp

instance : Fintype Mark where
  elems := {.absent, .exact, .completed, .literal, .raw, .collected, .stuck}
  complete x := by cases x <;> simp

def alternatives : Info ≃ Option ((Flag → Bool) × Mark) where
  toFun
    | .unknown => none
    | .cases f m => some (f, m)
  invFun
    | none => .unknown
    | some (f, m) => .cases f m
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl

instance : Fintype Info := Fintype.ofEquiv _ alternatives.symm

theorem states : Fintype.card Info = 57 := by
  rw [Fintype.card_congr alternatives, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool]
  have flags : Fintype.card Flag = 3 := by decide +kernel
  have marks : Fintype.card Mark = 7 := by decide +kernel
  rw [flags, marks]
  rfl

/-- Union of two marking requirements followed by elimination of a
redundant exact marking. Distinct residual markings conflict. -/
def reconcile : Mark → Mark → Option Mark
  | .absent, m | m, .absent => some m
  | .completed, .exact | .exact, .completed => some .completed
  | .literal, .exact | .exact, .literal => some .literal
  | m, n => if m == n then some m else none

theorem reconcile_exact (p q : Mark) : reconcile p q = p.merge q := by
  cases p <;> cases q <;> decide

inductive Post where
  | keep
  | complete
  | root
  deriving DecidableEq

/-- A variable may still receive a value. Certain profiles also
require their own later delivery. -/
def deliver (compat : Bool) : Info → Option Post
  | .unknown => none
  | .cases f m =>
    match m with
    | .absent | .raw => some .keep
    | .collected => none
    | _ =>
      if f .variableValue || compat then none else
      match m with
      | .completed => some .complete
      | .stuck => some .root
      | _ => some .keep

/-- The levels of an expression that still require marking. -/
inductive Need where
  | empty
  | already
  | root
  | tree
  | individual
  deriving DecidableEq

def need : Mark → Need
  | .absent | .raw | .literal => .empty
  | .exact => .already
  | .stuck => .root
  | .completed => .tree
  | .collected => .individual

def Post.meets : Post → Need → Bool
  | .keep, .empty | .keep, .already => true
  | .complete, .tree | .complete, .already => true
  | .root, .root => true
  | _, _ => false

/-- Each represented expression receives suitable marks, including
an exact tuple which was absorbed into another marking class. -/
theorem meets_each (compat : Bool) {summary : Info} {post : Post}
    (decision : deliver compat summary = some post)
    {m : Mark} (present : Info.marked m ≤ summary) (expr : m ≠ .absent) :
    post.meets (need m) := by
  cases summary with
  | unknown => contradiction
  | cases flags tag =>
    have fits : m.fits tag := present.2
    cases tag <;> cases m <;> simp [Mark.fits] at expr fits
    all_goals
      simp only [deliver] at decision
      try split_ifs at decision
    all_goals cases decision
    all_goals rfl

theorem variable_kept (compat : Bool) {summary : Info} {post : Post}
    (decision : deliver compat summary = some post)
    (openValue : Info.flag .variableValue ≤ summary) : post = .keep := by
  cases summary with
  | unknown => contradiction
  | cases flags tag =>
    have active : flags .variableValue = true :=
      Bool.eq_true_of_true_le (openValue.1 Flag.variableValue)
    cases tag <;> simp [deliver, active] at decision <;> exact decision.symm

theorem branch (compat : Bool) (paths : List Info) {post : Post}
    (decision : deliver compat (Info.summarize paths) = some post)
    {path : Info} (used : path ∈ paths) {m : Mark}
    (expr : m ≠ .absent) (possibility : Info.marked m ≤ path) :
    post.meets (need m) :=
  meets_each compat decision (possibility.trans ((Info.least paths _).mp le_rfl _ used)) expr

theorem split_delivery :
    deliver false (Info.marked .completed ⊔ Info.marked .exact) = some .complete ∧
    deliver false (Info.marked .literal ⊔ Info.marked .exact) = some .keep ∧
    deliver false (Info.marked .literal ⊔ Info.marked .completed) = none ∧
    deliver false (Info.marked .collected) = none ∧
    deliver true (Info.marked .literal) = none ∧
    deliver false (Info.flag .variableValue ⊔ Info.marked .exact) = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Mettapedia.Languages.MeTTa.HE.Returns
