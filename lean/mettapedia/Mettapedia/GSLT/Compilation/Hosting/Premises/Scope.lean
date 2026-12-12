module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.OrderedReplies
public import Mathlib.Order.MinMax

/-!
# Lexical scope and retained replies

Binder demand measures the surrounding binders required by the operands.
The reply filter keeps the original owner when reading a saved prefix.
A failed check reports its error before publishing any result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.Scope

open Tabling

def maximum (bounds : List Nat) : Nat := bounds.foldr max 0

theorem maximum_le (bounds : List Nat) (depth : Nat) :
    maximum bounds ≤ depth ↔ ∀ bound ∈ bounds, bound ≤ depth := by
  induction bounds with
  | nil => simp [maximum]
  | cons first later ih => simp [maximum, max_le_iff, ← ih]

theorem foldl_maximum (seed : Nat) (bounds : List Nat) :
    bounds.foldl max seed = max seed (maximum bounds) := by
  induction bounds generalizing seed with
  | nil => simp [maximum]
  | cons first later ih => simp [maximum, ih, max_assoc]

theorem maximum_sub_le (bounds : List Nat) (introduced depth : Nat) :
    maximum bounds - introduced ≤ depth ↔ ∀ bound ∈ bounds, bound ≤ depth + introduced := by
  rw [← maximum_le]
  omega

/-- A successful check decides whether a reply can leave the scope.
An error explains why no decision was obtained. -/
abbrev EscapeCheck (Error Owner Reply : Type*) := Owner → Reply → Except Error Bool

variable {Error Owner Reply : Type*}

def guardedReplies (check : EscapeCheck Error Owner Reply) (owner : Owner) : List Reply → Except Error (List Reply)
  | [] => .ok []
  | reply :: replies =>
    match check owner reply with
    | .error reason => .error reason
    | .ok allowed => (guardedReplies check owner replies).map fun later =>
      if allowed then reply :: later else later

theorem guardedReplies_append (check : EscapeCheck Error Owner Reply) (owner : Owner) (left right : List Reply) :
    guardedReplies check owner (left ++ right) = do
      let a ← guardedReplies check owner left
      let b ← guardedReplies check owner right
      return a ++ b := by
  induction left with
  | nil =>
    rw [List.nil_append, guardedReplies]
    cases guardedReplies check owner right <;> rfl
  | cons reply replies ih =>
    rw [List.cons_append, guardedReplies, guardedReplies, ih]
    cases check owner reply with
    | error reason => rfl
    | ok allowed =>
      cases allowed <;> cases guardedReplies check owner replies <;>
        cases guardedReplies check owner right <;> rfl

theorem guardedReplies_retained {before after : EscapeCheck Error Owner Reply} {owner : Owner}
    {inputs outputs : List Reply}
    (retained : ∀ reply ∈ inputs, ∀ allowed, before owner reply = .ok allowed →
      after owner reply = .ok allowed)
    (checked : guardedReplies before owner inputs = .ok outputs) :
    guardedReplies after owner inputs = .ok outputs := by
  induction inputs generalizing outputs with
  | nil => exact checked
  | cons reply inputs ih =>
    cases verdict : before owner reply with
    | error reason => simp [guardedReplies, verdict] at checked
    | ok allowed =>
      have same := retained reply (by simp) allowed verdict
      cases rest : guardedReplies before owner inputs with
      | error reason => simp [guardedReplies, verdict, rest, Except.map] at checked
      | ok later =>
        have checkedRest := ih (fun result present decision => retained result (by simp [present]) decision) rest
        rw [guardedReplies, verdict, rest] at checked
        rwa [guardedReplies, same, checkedRest]

/-- Splitting a guarded reply read preserves the certified ordered reply
sequence. Growth may add replies for a subsequent wake. -/
theorem resume_guardedReplies {before after : EscapeCheck Error Owner Reply}
    (owner : Owner) (cursor : ReplyCursor.Cursor) (captured added : List Reply) (first more : Nat)
    (available : cursor.ceiling ≤ captured.length)
    (retained : ∀ reply ∈ captured, ∀ allowed, before owner reply = .ok allowed →
      after owner reply = .ok allowed)
    {outputs : List Reply}
    (checked : guardedReplies before owner (ReplyCursor.advance cursor captured (first + more)).2 =
      .ok outputs) :
    let part := ReplyCursor.advance cursor captured first
    let rest := ReplyCursor.advance part.1 (captured ++ added) more
    ∃ initial later, guardedReplies before owner part.2 = .ok initial ∧
      guardedReplies after owner rest.2 = .ok later ∧ outputs = initial ++ later := by
  dsimp only
  rw [ReplyCursor.advance_split, guardedReplies_append] at checked
  cases checkedFirst : guardedReplies before owner (ReplyCursor.advance cursor captured first).2 with
  | error reason => simp only [checkedFirst, bind, Except.bind, reduceCtorEq] at checked
  | ok initial =>
    cases checkedRest : guardedReplies before owner
        (ReplyCursor.advance (ReplyCursor.advance cursor captured first).1 captured more).2 with
    | error reason => simp only [checkedFirst, checkedRest, bind, Except.bind, reduceCtorEq] at checked
    | ok later =>
      refine ⟨initial, later, rfl, ?_, ?_⟩
      · have fits : (ReplyCursor.advance cursor captured first).1.ceiling ≤ captured.length := available
        rw [ReplyCursor.advance_append _ _ _ _ fits]
        apply guardedReplies_retained _ checkedRest
        intro reply appears allowed earlier
        exact retained reply (List.mem_of_mem_drop (List.mem_of_mem_take appears)) allowed earlier
      · rw [checkedFirst, checkedRest] at checked
        exact (Except.ok.inj checked).symm

private inductive CheckFailure where
  | invalid
  | exhausted
  deriving DecidableEq

private def checkReply (owner reply : Nat) : Except CheckFailure Bool :=
  if reply == 0 then .error .invalid else if reply == 1 then .error .exhausted else .ok (owner != reply)

example : guardedReplies checkReply 42 [41, 42, 41] = .ok [41, 41] := rfl

example : guardedReplies checkReply 7 [41, 42] = .ok [41, 42] := rfl

example : guardedReplies checkReply 42 [42] = .ok [] ∧
    guardedReplies checkReply 42 [0] = .error .invalid ∧
    guardedReplies checkReply 42 [1] = .error .exhausted := ⟨rfl, rfl, rfl⟩

end Mettapedia.GSLT.Compilation.Hosting.Premises.Scope
