module

public import Mettapedia.Machines.NativeCallReturn

/-!
# Accepting a native loan preserves the ordered suffix

Pulling from an entered producer advances its physical cursor, but does not yet
consume the returned occurrence. The pending cell is part of the unaccepted
suffix. An accepted occurrence disappears exactly once; a declined one does
not move the cursor or change anybody's ordinal. No packet is interpreted by
these operations.

The producer's terminal claim is a different observation from an owner's
decision to close. The latter requires a final offer and acceptance-time
authority. This checks custody of typed returns, not admissibility of a producer
or a permission to resume after invalidation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.NativeCallAcceptance

open NativeCallReturn

universe u v w x
variable {Value : Type u} {Fault : Type v} {Delay : Type w} {Context : Type x}

structure Owner (Value : Type u) (Fault : Type v) (Delay : Type w) (Context : Type x) where
  cursor : Cursor Value Fault Delay Context
  pending : Option (Returned Value Fault Delay Context)
  issued : Nat
  accepted : Nat

def remaining (owner : Owner Value Fault Delay Context) :
    List (Returned Value Fault Delay Context) × Stop :=
  let rest := residual owner.cursor
  (owner.pending.toList ++ rest.1, rest.2)

/-- On every lawful state, the two counters may differ only by a pending
return. They count return occurrences, not calls, probes or terminal reads. -/
def Balanced (owner : Owner Value Fault Delay Context) : Prop :=
  owner.issued = owner.accepted + owner.pending.toList.length

def offer (owner : Owner Value Fault Delay Context) : Owner Value Fault Delay Context :=
  match owner.pending with
  | some _ => owner
  | none => match read owner.cursor with
    | .returned item next =>
      { owner with cursor := next, pending := some item, issued := owner.issued + 1 }
    | .stopped _ => owner

inductive Consumer where
  | decline | accept

def settle (command : Consumer) (owner : Owner Value Fault Delay Context) :
    Option (Returned Value Fault Delay Context) × Owner Value Fault Delay Context :=
  match command, owner.pending with
  | .accept, some item =>
    (some item, { owner with pending := none, accepted := owner.accepted + 1 })
  | _, _ => (none, owner)

theorem offer_leaves_observable_suffix (owner : Owner Value Fault Delay Context) :
    remaining (offer owner) = remaining owner := by
  cases pending : owner.pending with
  | some _ => simp [offer, pending]
  | none =>
    cases next : read owner.cursor with
    | stopped _ => simp [offer, pending, next]
    | returned item cursor =>
      simp [offer, remaining, pending, next, read_returned_residual next]

theorem offer_balanced (owner : Owner Value Fault Delay Context) (balance : Balanced owner) :
    Balanced (offer owner) := by
  cases pending : owner.pending with
  | some _ => simp [offer, pending, balance]
  | none =>
    cases next : read owner.cursor with
    | stopped _ => simp [offer, pending, next, balance]
    | returned item cursor =>
      simp [Balanced, pending] at balance
      simp [Balanced, offer, pending, next, balance]

theorem settled_balanced (owner : Owner Value Fault Delay Context) (balance : Balanced owner)
    (command : Consumer) : Balanced (settle command owner).2 := by
  cases command <;> cases pending : owner.pending <;> simp_all [Balanced, settle]

/-- Acceptance takes exactly the first logical occurrence. Refusal consumes
nothing, even when the producer's physical cursor already passed the item. -/
theorem settlement_partitions (owner : Owner Value Fault Delay Context) (command : Consumer) :
    remaining owner = ((settle command owner).1.toList ++
      (remaining (settle command owner).2).1, (remaining (settle command owner).2).2) := by
  cases command <;> cases pending : owner.pending <;> simp [settle, pending, remaining]

theorem refused_reoffer_preserves_loan (owner : Owner Value Fault Delay Context)
    {item : Returned Value Fault Delay Context} (pending : (offer owner).pending = some item) :
    offer (settle .decline (offer owner)).2 = offer owner := by
  change offer (offer owner) = offer owner
  generalize offer owner = leased at pending ⊢
  unfold offer
  rw [pending]

inductive Request where
  | offer | settle (command : Consumer)

def transition (request : Request) (owner : Owner Value Fault Delay Context) :
    Option (Returned Value Fault Delay Context) × Owner Value Fault Delay Context :=
  match request with
  | .offer => (none, offer owner)
  | .settle command => settle command owner

def run : List Request → Owner Value Fault Delay Context →
    List (Returned Value Fault Delay Context) × Owner Value Fault Delay Context
  | [], owner => ([], owner)
  | request :: suffix, owner =>
    let first := transition request owner
    let rest := run suffix first.2
    (first.1.toList ++ rest.1, rest.2)

/-- An arbitrary mix of reborrows, rejections and acceptances preserves the
independent list of returned packets, with its contexts and terminal reason. -/
theorem history_partitions (requests : List Request)
    (owner : Owner Value Fault Delay Context) :
    remaining owner =
      ((run requests owner).1 ++ (remaining (run requests owner).2).1,
        (remaining (run requests owner).2).2) := by
  induction requests generalizing owner with
  | nil => simp [run]
  | cons request requests ih =>
    have one : remaining owner =
        ((transition request owner).1.toList ++ (remaining (transition request owner).2).1,
          (remaining (transition request owner).2).2) := by
      cases request with
      | offer =>
        simp only [transition, Option.toList, List.nil_append]
        exact (offer_leaves_observable_suffix owner).symm.trans (Prod.eta _).symm
      | settle command => exact settlement_partitions owner command
    conv_lhs => rw [one]
    rw [ih (transition request owner).2]
    simp [run, List.append_assoc]

/-- The counters stay bounded by acceptance: no amount of repeated borrowing
can create a second unaccepted occurrence. -/
theorem history_balanced (requests : List Request) (owner : Owner Value Fault Delay Context)
    (balance : Balanced owner) : Balanced (run requests owner).2 := by
  induction requests generalizing owner with
  | nil => exact balance
  | cons request requests ih =>
    apply ih
    cases request with
    | offer => exact offer_balanced owner balance
    | settle command => exact settled_balanced owner balance command

def closes (accepted offeredFinal completeNow authorized : Bool) : Bool :=
  accepted && offeredFinal && completeNow && authorized

theorem closure_requires_acceptance_and_live_authority
    {accepted offeredFinal completeNow authorized : Bool}
    (closed : closes accepted offeredFinal completeNow authorized = true) :
    accepted = true ∧ offeredFinal = true ∧ completeNow = true ∧ authorized = true := by
  simpa [closes, Bool.and_eq_true, and_assoc] using closed

/-- In the independent stream, a pending item is final exactly when the
physical cursor has no other readable occurrence and reaches normal
completion, not cancellation or failure. -/
def finalClaim (owner : Owner Value Fault Delay Context) : Bool :=
  let rest := residual owner.cursor
  owner.pending.isSome && rest.1.isEmpty && (rest.2 == .complete)

def closesAfter (command : Consumer) (owner : Owner Value Fault Delay Context)
    (authorized : Bool) : Bool :=
  closes (settle command owner).1.isSome (finalClaim owner) true authorized

theorem checked_close_no_residue (command : Consumer) (owner : Owner Value Fault Delay Context)
    (authorized : Bool) (closed : closesAfter command owner authorized = true) :
    authorized = true ∧ remaining (settle command owner).2 = ([], .complete) := by
  cases command <;> cases pending : owner.pending <;>
    simp_all [closesAfter, closes, settle, finalClaim, remaining, Bool.and_eq_true]

namespace Controls

def duplicate : Owner String String Unit Nat :=
  ⟨⟨.frontier .completed #["answer", "answer"], 7, 0⟩, none, 0, 0⟩

theorem equal_payloads_are_two_acceptances :
    let result := run [.offer, .settle .decline, .offer, .settle .accept,
      .offer, .offer, .settle .accept] duplicate
    result.1 = [(7, .value .completed "answer"), (7, .value .completed "answer")] ∧
      result.2.issued = 2 ∧ result.2.accepted = 2 ∧
      remaining result.2 = ([], .complete) := by
  decide_cbv

theorem same_final_offer_different_disposition :
    closes true true true true = true ∧ closes true true true false = false ∧
      closes false true true true = false := by decide_cbv

theorem equal_first_payload_does_not_determine_closure :
    let one : Owner String String Unit Nat :=
      ⟨⟨.frontier .completed #["answer"], 7, 0⟩, none, 0, 0⟩
    (offer one).pending = (offer duplicate).pending ∧
      closesAfter .accept (offer one) true = true ∧
      closesAfter .accept (offer duplicate) true = false := by
  decide_cbv

end Controls
end Mettapedia.Machines.NativeCallAcceptance
