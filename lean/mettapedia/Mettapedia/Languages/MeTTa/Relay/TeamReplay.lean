module

public import Mettapedia.Languages.MeTTa.Relay.TeamPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.BirthCuts

/-!
# Revalidate the selection, then commit with the original permissions

A private request holds its ordered roster, the original physical picks
and assignment, and one ticket. Revalidation may replace the prepared
update. The subsequent ordinary commit still tests the current cut,
including withdrawals and competing uses of that same ticket.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.TeamPublication

open Mettapedia.OSLF.Binding (Signature)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.JointFirings Ports
open Mettapedia.Machines.VersionedValidation.DeferredStep

variable {S : Signature} {u : Ports S} (p : Ports.Plan u ℕ)
    (f : u.Family (Closed S)) (r : Roster u)
    (a b : Ports.Cut S) (ticket : ℕ) (take : ℕ → Bool)

/-- No oracle for testing a future edit. This relation describes
admission at one cut under a fixed interpretation. -/
def Recheck (s : State (Store S ℕ)) (rev : ℕ) (members : List ℕ)
    (item : Pending S ℕ) : Prop :=
  members = p.order.map r.grant ∧ authorized (r.entries p) s rev = true ∧
  ticket ∉ s.spent ∧ p.intact f a b take ∧
  item = save s r (p.allocate b.next) ticket (p.publishAt f b)

variable {tx mk : ℕ → Bool}

/-- The two doors can be arbitrarily far apart in time. Equality of
the data version is required only from revalidation to commitment.
The selection need not be the first solution of a new search. -/
theorem rechecked_commit_iff (prior : p.presentAt f a.store tx mk)
    (history : a.Later b) (s t z : State (Store S ℕ)) (atCut : s.data = b.store)
    (edits : Later s t) (checked current : ℕ) (holders signers : List ℕ) :
    (∃ item, Recheck p f r a b ticket take s checked holders item ∧
      commit t current signers item = some z) ↔
    holders = p.order.map r.grant ∧ r.Live s checked ∧
      (p.allocate b.next).presentAt f b.store take (fun o => decide (b.next ≤ o)) ∧
      signers = p.order.map r.grant ∧ r.Live t current ∧
      t.clock = s.clock ∧ ticket ∉ t.spent ∧
      z = ⟨(p.publishAt f b).apply t.data, t.clock + changes (p.allocate b.next),
        t.revoked, insert ticket t.spent⟩ := by
  rw [← p.intact_iff f prior history]
  have gate (ok : p.intact f a b take) (same : t.clock = s.clock) :=
    saved_commit_iff (p.allocate b.next) s t z r ticket current signers (p.publishAt f b)
      (by rw [← (evolution edits).2.1 same.symm, atCut]
          exact p.intact_source f prior history ok) edits
  constructor
  · rintro ⟨_,⟨ids,auth,_,ok,rfl⟩,done⟩
    exact ⟨ids,(authorized_iff ..).mp auth,ok,
      (gate ok ((commit_iff ..).mp done).2.2.1).mp done⟩
  · rintro ⟨ids,auth,ok,rest⟩
    exact ⟨_,⟨ids,(authorized_iff ..).mpr auth,fun h => rest.2.2.2.1 ((evolution edits).2.2.2 h),
      ok,rfl⟩,(gate ok rest.2.2.1).mpr rest⟩

end Mettapedia.Languages.MeTTa.Relay.TeamPublication
