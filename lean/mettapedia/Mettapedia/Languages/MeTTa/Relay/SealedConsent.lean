module

public import Mettapedia.Languages.MeTTa.Relay.Consent

/-!
# Consent after distribution of addressed invitations

The roster is fixed for one proposal. Public envelopes and the
coordinator's read view may be shared freely. A transition uses a
private key held by the actor and a matching participant, plan and
decision. The receipt is bound to the exact proposal, not to the result
of an order-insensitive welfare comparison.

This is a model of key possession. The assignment of addresses and
custody of private keys are parameters, not conclusions about identity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.SealedConsent

open Consent Mettapedia.Machines.VersionedValidation.DeferredStep

inductive Decision where
  | yes | no | withdraw
  deriving DecidableEq

variable {P A K : Type} {C : P → Type}

structure Roster (P A K : Type) where
  address : P → K
  distinct : Function.Injective address
  holds : A → K → Prop

structure Attempt (P A K : Type) where
  actor : A
  participant : P
  key : K
  plan : ℕ
  envelope : Decision
  intended : Decision

def advance : Reply → Decision → Option Reply
  | .invited, .yes => some .agrees
  | .invited, .no | .agrees, .withdraw => some .declines
  | _, _ => none

def Authorized (roster : Roster P A K) (plan : ℕ) (cmd : Attempt P A K) : Prop :=
  roster.holds cmd.actor cmd.key ∧ cmd.key = roster.address cmd.participant ∧
  cmd.plan = plan ∧ cmd.envelope = cmd.intended

variable [DecidableEq P]

/-- A trace of successful reply events after sealing. Rejected calls
leave the voting state unchanged and can be dropped from this trace. -/
inductive Replies (r : Roster P A K) (plan : ℕ) (before : Scene C) :
    List (Attempt P A K) → Session C → Prop where
  | start : Replies r plan before [] ⟨before, fun _ => .invited, true⟩
  | record {prior s} (cmd : Attempt P A K) (new : Reply) :
      Replies r plan before prior s →
      Authorized r plan cmd →
      advance (s.reply cmd.participant) cmd.intended = some new →
      Replies r plan before (cmd :: prior)
        {s with reply := Function.update s.reply cmd.participant new}

variable {r : Roster P A K} {plan : ℕ} {before : Scene C}
         {log : List (Attempt P A K)} {s : Session C}

/-- A positive answer has an actual supporting event, not merely a
symbol in the final store. The trace is in reverse chronological order. -/
theorem origin (run : Replies r plan before log s) (p : P)
    (yes : s.reply p = .agrees) :
    ∃ cmd ∈ log, cmd.participant = p ∧ r.holds cmd.actor (r.address p) ∧
      cmd.plan = plan ∧ cmd.envelope = .yes ∧ cmd.intended = .yes := by
  induction run with
  | start => contradiction
  | @record prior t cmd new _ auth voted ih =>
    change Function.update t.reply cmd.participant new p = _ at yes
    by_cases self : p = cmd.participant
    · subst p
      rw [Function.update_self] at yes
      subst new
      have positive : cmd.intended = .yes := by
        cases e : cmd.intended <;> cases f : t.reply cmd.participant <;>
          simp_all only [advance, Option.some.injEq, reduceCtorEq]
      obtain ⟨held,key,matchPlan,same⟩ := auth
      exact ⟨cmd,List.mem_cons_self,rfl,key ▸ held,matchPlan,same.trans positive,positive⟩
    · rw [Function.update_of_ne self] at yes
      obtain ⟨x,occurred,history⟩ := ih yes
      exact ⟨x,List.mem_cons_of_mem _ occurred,history⟩

theorem never_invited_after (run : Replies r plan before log s)
    {cmd : Attempt P A K} (seen : cmd ∈ log) {p : P} (for_p : cmd.participant = p) :
    s.reply p ≠ .invited := by
  induction run with
  | start => contradiction
  | @record prior t c new _ _ voted ih =>
    change Function.update t.reply c.participant new p ≠ _
    by_cases self : p = c.participant
    · rw [self, Function.update_self]
      intro h
      subst new
      cases e : t.reply c.participant <;> cases f : c.intended <;>
        simp [e,f,advance] at voted
    · rw [Function.update_of_ne self]
      rcases List.mem_cons.mp seen with rfl | earlier
      · exact False.elim (self for_p.symm)
      · exact ih earlier

theorem not_withdrawn (run : Replies r plan before log s) (p : P)
    (yes : s.reply p = .agrees) {cmd : Attempt P A K}
    (seen : cmd ∈ log) (for_p : cmd.participant = p) :
    cmd.intended ≠ .withdraw := by
  induction run with
  | start => contradiction
  | @record prior t c new trace _ voted ih =>
    change Function.update t.reply c.participant new p = _ at yes
    by_cases self : p = c.participant
    · rw [self, Function.update_self] at yes
      subst new
      rcases List.mem_cons.mp seen with rfl | earlier
      · intro w
        rw [w] at voted
        cases e : t.reply cmd.participant <;> simp [e,advance] at voted
      · have : t.reply c.participant = .invited := by
          cases e : t.reply c.participant <;> cases f : c.intended <;>
            simp_all only [advance, Option.some.injEq, reduceCtorEq]
        exact False.elim (never_invited_after trace earlier (for_p.trans self) this)
    · rw [Function.update_of_ne self] at yes
      rcases List.mem_cons.mp seen with rfl | earlier
      · exact False.elim (self for_p.symm)
      · exact ih yes earlier

/-- At the actual publication cut each participant has an accountable
approval. The owner of a plan need not be the actor on any reply. -/
theorem committed [Fintype P] [∀ p, DecidableEq (C p)]
    (plans : ℕ → Scene C) {u v w : State (Session C)} {g k owner : ℕ}
    {ticket : Offer (Session C) (P → Reply)} {seen : P → Reply}
    (issue : prepare (publishPlan (plans plan)) u g k = some ticket) (later : Later u v)
    (history : Replies r plan before log v.data)
    (done : publish v owner ticket = some (seen, w)) (p : P) :
    (∃ cmd ∈ log, cmd.participant = p ∧ r.holds cmd.actor (r.address p) ∧
      cmd.plan = plan ∧ cmd.envelope = .yes ∧ cmd.intended = .yes) ∧
    (∀ cmd ∈ log, cmd.participant = p → cmd.intended ≠ .withdraw) := by
  have certified := (at_publish issue later done).1
  have yes := (participated _ _).mp certified.some.recipientCentered.1 p
  exact ⟨origin history p yes, fun _ mem who => not_withdrawn history p yes mem who⟩

namespace Examples

def roster : Roster Bool (Option Bool) Bool :=
  ⟨id, Function.injective_id, fun actor key => actor = some key⟩

def vote (p : Bool) : Attempt Bool (Option Bool) Bool :=
  ⟨some p,p,p,37,.yes,.yes⟩

theorem two_participants :
    Replies roster 37 Controls.before [vote true,vote false] Controls.start := by
  have first := Replies.record (vote false) .agrees
    (Replies.start (C := Controls.Options) (r := roster) (plan := 37) (before := Controls.before))
    ⟨rfl,rfl,rfl,rfl⟩ rfl
  have second := Replies.record (vote true) .agrees first ⟨rfl,rfl,rfl,rfl⟩ (by decide)
  have both : Function.update (Function.update (fun _ : Bool => Reply.invited) false .agrees)
      true .agrees = fun _ => .agrees := by funext x; cases x <;> decide
  simpa only [vote, both, Controls.start] using second

theorem organizer_cannot_reply (p : Bool) :
    ¬ Authorized roster 37 {vote p with actor := none} := by
  simp [Authorized, vote, roster]

theorem substituted_message (p : Bool) :
    ¬ Authorized roster 37 {vote p with intended := .no} ∧
    ¬ Authorized roster 38 (vote p) ∧
    ¬ Authorized roster 37 {vote p with key := !p} := by
  cases p <;> simp [Authorized, vote, roster]

end Examples

end Mettapedia.Languages.MeTTa.Relay.SealedConsent
