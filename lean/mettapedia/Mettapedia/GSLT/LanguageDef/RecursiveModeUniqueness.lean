module

public import Mathlib.Data.List.Basic

/-!
# Uniqueness of a recursively guarded mode

Two competing rule instances can be excluded by conflicting results of an
admitted premise at the same input. This certificate refers to a family of
modes, including recursive ones. A premise in a finite firing has smaller
height than the firing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RecursiveModeUniqueness

structure Instance (Call Result : Type) where
  occurrence : Nat
  input : Call
  premises : List (Call × Result)
  result : Result
  deriving DecidableEq

variable {Call Result : Type}

inductive Fires (program : Instance Call Result → Prop) :
    Nat → Instance Call Result → Prop where
  | apply {height : Nat} {rule : Instance Call Result}
      (written : program rule)
      (chosen : Call × Result → Instance Call Result)
      (agrees : ∀ call ∈ rule.premises,
        (chosen call).input = call.1 ∧ (chosen call).result = call.2)
      (replies : ∀ call ∈ rule.premises, Fires program height (chosen call)) :
      Fires program (height + 1) rule

/-- Local alternatives either select the same authored instance or demand
different replies to one admitted premise. A pair of identical rule bodies
with different occurrence identities must also pass this check. -/
def Conflicts (admitted : Call → Prop) (left right : Instance Call Result) : Prop :=
  ∃ (call : Call) (first second : Result),
    admitted call ∧ (call, first) ∈ left.premises ∧ (call, second) ∈ right.premises ∧
      first ≠ second

def Certified (program : Instance Call Result → Prop) (admitted : Call → Prop) : Prop :=
  ∀ left right, program left → program right → admitted left.input →
    left.input = right.input → left = right ∨ Conflicts admitted left right

theorem unique_instance {program : Instance Call Result → Prop} {admitted : Call → Prop}
    (check : Certified program admitted) {height otherHeight : Nat}
    {left right : Instance Call Result}
    (first : Fires program height left) (second : Fires program otherHeight right)
    (active : admitted left.input) (same : left.input = right.input) : left = right := by
  induction height generalizing left otherHeight right with
  | zero => cases first
  | succ height ih =>
    cases first with
    | apply leftWritten leftPick leftAgrees leftReplies =>
      cases second with
      | apply rightWritten rightPick rightAgrees rightReplies =>
        rcases check left right leftWritten rightWritten active same with equal | conflict
        · exact equal
        · obtain ⟨call, a, b, allowed, asksA, asksB, disagree⟩ := conflict
          obtain ⟨leftInput, leftResult⟩ := leftAgrees _ asksA
          obtain ⟨rightInput, rightResult⟩ := rightAgrees _ asksB
          have eq := ih (leftReplies _ asksA) (rightReplies _ asksB)
            (by simpa only [leftInput] using allowed)
            (leftInput.trans rightInput.symm)
          exact (disagree (leftResult.symm.trans ((congrArg Instance.result eq).trans rightResult))).elim

private def zero : Instance Nat Bool := ⟨0, 0, [], false⟩

private def next (n : Nat) (previous : Bool) : Instance Nat Bool :=
  ⟨if previous then 1 else 2, n + 1, [(n, previous)], !previous⟩

private def parity (rule : Instance Nat Bool) : Prop :=
  rule = zero ∨ ∃ n previous, rule = next n previous

private theorem parity_certified : Certified parity (fun _ => True) := by
  intro left right leftRule rightRule _ same
  rcases leftRule with rfl | ⟨n, x, rfl⟩ <;> rcases rightRule with rfl | ⟨m, y, rfl⟩
  · exact Or.inl rfl
  · simp [zero, next] at same
  · simp [zero, next] at same
  · have index : n = m := Nat.succ.inj same
    subst m
    by_cases replies : x = y
    · subst y
      exact Or.inl rfl
    · exact Or.inr ⟨n, x, y, trivial, by simp [next], by simp [next], replies⟩

example : Fires parity 2 (next 0 false) := by
  refine Fires.apply (Or.inr ⟨0, false, rfl⟩) (fun _ => zero) ?_ ?_
  · intro p present
    have : p = (0, false) := by simpa [next] using present
    subst p
    exact ⟨rfl, rfl⟩
  · intro _ _
    exact Fires.apply (Or.inl rfl) (fun _ => zero) (by simp [zero]) (by simp [zero])

example {height : Nat} {rule : Instance Nat Bool}
    (first : Fires parity height rule) (input : rule.input = 0) : rule = zero :=
  unique_instance parity_certified first
    (Fires.apply (height := 0) (Or.inl rfl) (fun _ => zero) (by simp [zero]) (by simp [zero]))
    trivial input

private def duplicate : Instance Nat Bool := { zero with occurrence := 3 }

example : ¬ Certified (fun (rule : Instance Nat Bool) => rule = zero ∨ rule = duplicate)
    (fun _ => True) := by
  intro check
  rcases check zero duplicate (Or.inl rfl) (Or.inr rfl) trivial rfl with same | conflict
  · cases same
  · obtain ⟨call, a, _, _, impossible, _, _⟩ := conflict
    simp [zero] at impossible

end Mettapedia.GSLT.LanguageDef.RecursiveModeUniqueness
