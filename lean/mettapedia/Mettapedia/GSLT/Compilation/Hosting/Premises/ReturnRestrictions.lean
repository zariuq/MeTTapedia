module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

/-!
# Restricting the available clauses in a replay

A restriction can delete alternatives at a call. All other observations
are unchanged. With the same already established results, a particular
run is preserved exactly when its entered alternatives survive. Requests,
values and accumulated work are preserved as well.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

open CallReturn

universe u
variable {Request Value Test RuleId Ticket : Type u}
  {P Q : Program Request Value Test RuleId}

def Move.entry? : Move Request Value Ticket → Option Ticket
  | .enter t => some t
  | _ => none

structure Restriction (base : Reader P Ticket) (part : Reader Q Ticket)
    (keep : Ticket → Bool) : Prop where
  clauses : ∀ q t, part.clause q t = if keep t then base.clause q t else none
  tests : part.test = base.test
  requests : part.sameRequest = base.sameRequest

variable [DecidableEq Request] [DecidableEq Value]
  {base : Reader P Ticket} {part : Reader Q Ticket} {keep : Ticket → Bool}

theorem Restriction.next (h : Restriction base part keep)
    (table : Results Request Value) (s : State Request Value Test)
    (m : Move Request Value Ticket) :
    step part table s m = if m.entry?.all keep then step base table s m else none := by
  obtain ⟨focus,stack⟩ := s
  cases focus with
  | call q =>
    cases m with
    | enter t => cases hit : keep t <;> simp [step,Move.entry?,h.clauses,hit]
    | _ => simp [step,Move.entry?,h.requests]
  | returned v => cases stack <;> cases m <;> simp [step,Move.entry?] <;> exact (ite_self _).symm
  | run body => cases body <;> cases m <;> simp [step,Move.entry?,h.tests,h.requests] <;> exact (ite_self _).symm

theorem Restriction.run (h : Restriction base part keep)
    (table : Results Request Value) (charge : Work Request Value Test Ticket)
    (moves : List (Move Request Value Ticket)) (s : State Request Value Test) :
    replay part table charge moves s =
      if (moves.filterMap Move.entry?).all keep then replay base table charge moves s else none := by
  induction moves generalizing s with
  | nil => rfl
  | cons m ms ih =>
    have pass : ((m :: ms).filterMap Move.entry?).all keep =
        (m.entry?.all keep && (ms.filterMap Move.entry?).all keep) := by
      cases m <;> rfl
    rw [pass,replay,replay,h.next]
    cases first : m.entry?.all keep with
    | false => rfl
    | true =>
      cases step base table s m with
      | none => simp
      | some state =>
        simp only [↓reduceIte,Bool.true_and,Option.bind_eq_bind,Option.bind_some,ih]
        cases (ms.filterMap Move.entry?).all keep <;> rfl

#print axioms Restriction.run

end Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay
