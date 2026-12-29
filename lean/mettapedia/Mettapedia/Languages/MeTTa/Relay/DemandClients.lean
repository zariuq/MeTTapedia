module

public import Mettapedia.Languages.MeTTa.Relay.RetainedAnswers

/-!
# An operand policy is not a type annotation

A client may finish, branch or demand an operand and continue as a
function of its value. Compile a policy into the ordinary request language.
The ambient question signature and all the operand's effects are preserved.
The difference between evaluating before use, at first use, and on every
use is visible even to a pure observer counting successful occurrences.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.DemandClients

open Handler RetainedAnswers AllResults

variable {Q A X : Type} {R : Q → Type}

inductive Client (X A : Type) where
  | give : A → Client X A
  | either : Client X A → Client X A → Client X A
  | demand : (X → Client X A) → Client X A

def supplied (x : X) : Client X A → Program Q R A
  | .give a => .ret a
  | .either l r => .choose (supplied x l) (supplied x r)
  | .demand k => supplied x (k x)

def byName (p : Program Q R X) : Client X A → Program Q R A
  | .give a => .ret a
  | .either l r => .choose (byName p l) (byName p r)
  | .demand k => continueWith (fun x => byName p (k x)) p

def byNeed (p : Program Q R X) : Client X A → Program Q R A
  | .give a => .ret a
  | .either l r => .choose (byNeed p l) (byNeed p r)
  | .demand k => continueWith (fun x => supplied x (k x)) p

def eager (p : Program Q R X) (c : Client X A) : Program Q R A :=
  continueWith (fun x => supplied x c) p

/-- Name ceases to resample once the operand has been reduced to a value. -/
theorem name_on_value (x : X) (c : Client X A) :
    byName (.ret x : Program Q R X) c = supplied x c := by
  induction c with
  | give => rfl
  | either _ _ l r => exact congrArg₂ Program.choose l r
  | demand k ih => exact ih x

theorem need_on_value (x : X) (c : Client X A) :
    byNeed (.ret x : Program Q R X) c = supplied x c := by
  induction c with
  | give | demand => rfl
  | either _ _ l r => exact congrArg₂ Program.choose l r

/-- A waiting producer keeps the client under its reply binder. When a
reply arrives it is the producer's result, not the reply, that is shared. -/
theorem need_under_reply (q : Q) (p : R q → Program Q R X) (k : X → Client X A) :
    byNeed (.ask q p) (.demand k) = .ask q (fun r => byNeed (p r) (.demand k)) := rfl

theorem demand_then_refine (p : Program Q R X) (k : X → Client X A)
    {old more : Known R} (h : Preserves old more p) :
    run more (byNeed p (.demand k)) =
      ((run old p).bind (wake more)).bind (sequence more fun x => supplied x (k x)) := by
  rw [byNeed, run_continue, resume _ h]

def twice (X : Type) : Client X (X × X) :=
  .demand fun x => .demand fun y => .give (x,y)

def toss (Q : Type) (R : Q → Type) : Program Q R Bool := .choose (.ret true) (.ret false)

theorem correlated (known : Known R) :
    ready (run known (byNeed (toss Q R) (twice Bool))) =
      {(true,true), (false,false)} := by
  simp [ready, run, byNeed, supplied, continueWith, toss, twice]

theorem resampled (known : Known R) :
    ready (run known (byName (toss Q R) (twice Bool))) =
      {(true,true), (true,false), (false,true), (false,false)} := by
  simp [ready, run, byName, continueWith, toss, twice]
  exact Multiset.cons_swap _ _ _

theorem ignored (known : Known R) (a : A) :
    ready (run known (byNeed (toss Q R) (.give a))) = {a} ∧
      ready (run known (eager (toss Q R) (.give a))) = {a,a} := by
  simp [ready, run, byNeed, eager, supplied, continueWith, toss]

end Mettapedia.Languages.MeTTa.Relay.DemandClients
