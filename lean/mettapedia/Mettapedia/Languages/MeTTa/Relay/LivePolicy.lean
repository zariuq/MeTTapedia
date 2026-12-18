module

public import Mettapedia.Languages.MeTTa.Relay.PolicyObjection
public import Mettapedia.Languages.MeTTa.Relay.AllResults
public import Mettapedia.Languages.MeTTa.Relay.Publication
public import Mettapedia.Languages.MeTTa.Relay.JointPublication

/-!
# Checked decisions at deferred publication

A declaration coordinate denotes a fixed interpretation of a policy.
It includes the identity of its home, not just a local revision number.
Only its projection to a gate chain is used here. The queue of work,
revocation and ticket consumption evolve separately.

A key adequate for the question "does any gate object now?" can be
too coarse for "is this still the particular review I delegated?".
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LivePolicy

open Mettapedia.CognitiveArchitecture.GodelClaw.GateChain
open Mettapedia.Machines.VersionedValidation
open Mettapedia.Machines.VersionedValidation.DeferredStep
open PolicyObjection (Objection veto_iff veto_holds)

variable {D C K : Type} {gates : D → List (Gate C)} {now : D} {x : C}

/-- A decision and a refutation of every contrary witness for this input.
Neither component grants the right to publish. -/
structure Clearance (gs : List (Gate C)) (request : C) where
  yes : chainAllows gs request = true
  exclude : Objection request gs → Empty

def approve {gs : List (Gate C)} (yes : chainAllows gs x = true) : Clearance gs x :=
  ⟨yes, fun o => nomatch yes.symm.trans (veto_holds o)⟩

theorem cleared_iff {gs : List (Gate C)} :
    Nonempty (Clearance gs x) ↔ ¬ Nonempty (Objection x gs) := by
  constructor
  · exact fun ⟨a⟩ ⟨o⟩ => (a.exclude o).elim
  · intro no
    exact ⟨approve (Bool.eq_true_of_not_eq_false (fun h => no (veto_iff.mp h)))⟩

/-- Only the truth of an approval is requested here, not a way to
transport a particular proof or to recover the review that issued it. -/
theorem reuse_iff (gates : D → List (Gate C)) (key : D → K) :
    (∀ i j, key i = key j → ∀ r, Clearance (gates i) r →
      ¬ Nonempty (Objection r (gates j))) ↔
    ∀ i j, key i = key j → chainAllows (gates i) = chainAllows (gates j) := by
  constructor
  · intro safe i j eq
    funext r
    cases hi : chainAllows (gates i) r <;> cases hj : chainAllows (gates j) r
    · rfl
    · exact (safe j i eq.symm r (approve hj) (veto_iff.mp hi)).elim
    · exact (safe i j eq r (approve hi) (veto_iff.mp hj)).elim
    · rfl
  · rintro same i j eq r claim ⟨o⟩
    have denied := veto_holds o
    rw [← same i j eq, claim.yes] at denied
    contradiction


variable {S X : Type}

/-- Issue once under a particular interpretation. The owner chooses
the request and rule; the grant number is never reassigned. -/
structure Permit (gates : D → List (Gate C)) (request : C) where
  number : ℕ
  basis : D
  evidence : Clearance (gates basis) request

/-- No gate is evaluated on this path. -/
def commit [DecidableEq D] (grant : Permit gates x) (live : D) (s : State S)
    (p : Offer S X) : Option (X × State S) :=
  if grant.basis = live then publish s grant.number p else none

theorem commit_iff [DecidableEq D] {grant : Permit gates x} {s t : State S}
    {p : Offer S X} {v : X} :
    commit grant now s p = some (v,t) ↔
      grant.basis = now ∧ publish s grant.number p = some (v,t) := by
  by_cases eq : grant.basis = now <;> simp [commit,eq]

/-- A compressed coordinate gives exactly the same publication
behaviour on *all* stores iff it separates each possible issuing
coordinate from every other coordinate. Necessity already follows
from a single queued item. -/
theorem continuity_iff [DecidableEq D] [DecidableEq K] (gates : D → List (Gate C))
    (key : D → K) :
    (∀ {U Y : Type} {r : C} (grant : Permit gates r) (live : D)
        (s : State U) (p : Offer U Y),
      (if key grant.basis = key live then publish s grant.number p else none) =
        commit grant live s p) ↔
    ∀ i, (∃ r, chainAllows (gates i) r = true) → ∀ j, key i = key j → i = j := by
  constructor
  · rintro same i ⟨r,h⟩ j eq
    by_contra changed
    have test := same (r := r) ⟨0,i,approve h⟩ j
      DeferredStep.Controls.ready DeferredStep.Controls.first
    simp [commit,eq,changed,DeferredStep.Controls.applies] at test
  · intro separated U Y r grant live s p
    have reflect := separated grant.basis ⟨r,grant.evidence.yes⟩ live
    simp only [commit, show key grant.basis = key live ↔ grant.basis = live from
      ⟨reflect, congrArg key⟩]

section Scoped

open Mettapedia.OSLF.Binding
open ContextualFamily (Assignment)
open ScopedEncoding (Scope)
open Mettapedia.GSLT.Dynamics.LiveRoutes
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open ScopedTransfers Reviewed

variable {S : Signature} {V O P : Type} {d : V → MetaArity S}
  {outer : O → Scope (ScopedRuleUse.Ext S d)}
  {I : Type} {View : I → Type} {N : Network View P}
  {a b : Sigma View} [LinearOrder P] [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]
  (policy : Review d O N a b) (rule : Live.Rule S d O)

local notation "R" => ScopedOccurrences.Roots (S := ScopedRuleUse.Ext S d) outer

/-- A published edit has an actual scoped substitution with a current
route. The approved input passes every current gate. A later policy
change cannot give a spent ticket another use. -/
theorem scoped_publication [DecidableEq D] {grant : Permit gates x} {s t u : State R}
    {k : ℕ} {p : Offer R (Live.Entry S d O)} {e : Live.Entry S d O}
    (draft : prepare (Publication.select policy rule) s grant.number k = some p)
    (trace : Later s t) (ok : commit grant now t p = some (e,u)) :
    grant.number ∉ t.revoked ∧ (∀ g ∈ gates now, g x = true) ∧
    IsEmpty (Objection x (gates now)) ∧ Approved policy rule t.data u.data e.answer ∧
    ∀ v, Later u v → ∀ atVersion, commit grant atVersion v p = none := by
  obtain ⟨rfl,posted⟩ := commit_iff.mp ok
  obtain ⟨_,active,valid,spent⟩ := Publication.delayed policy rule draft trace posted
  refine ⟨active, chainAllows_implies_all _ _ grant.evidence.yes,
    ⟨fun no => (grant.evidence.exclude no).elim⟩,valid,?_⟩
  intro v later atVersion
  simp [commit, spent v later]

/-- The owner constructs the rule from the same request that was
checked. Immediate publication has no extra successes or failures
relative to the combined policy and scoped transfer relation. -/
theorem realizes [DecidableEq D] (gates : D → List (Gate C)) (live : D)
    (action : C → Live.Rule S d O) (request : C) (s : State R)
    (g k : ℕ) (assignment : Assignment d d) (next : R) :
    (∃ permit : Permit gates request, ∃ e p t, permit.number = g ∧
        prepare (Publication.select policy (action request)) s g k = some p ∧
        commit permit live s p = some (e,t) ∧ t.data = next ∧ e.answer = assignment) ↔
      (¬ Nonempty (Objection request (gates live))) ∧
        g ∉ s.revoked ∧ k ∉ s.spent ∧
        Approved policy (action request) s.data next assignment := by
  rw [← cleared_iff, ← Publication.realizes]
  constructor
  · rintro ⟨permit,e,p,t,rfl,draft,ok,ht,he⟩
    obtain ⟨rfl,posted⟩ := commit_iff.mp ok
    exact ⟨⟨permit.evidence⟩,e,p,t,draft,posted,ht,he⟩
  · rintro ⟨⟨proof⟩,e,p,t,draft,posted,ht,he⟩
    exact ⟨⟨g,live,proof⟩,e,p,t,rfl,draft,commit_iff.mpr ⟨rfl,posted⟩,ht,he⟩

open Handler AllResults

/-- Connect all branches of the request program to the actual input
of the scoped rule. The owner uses the evidence from the selected
occurrence. Its presence does not dispense with any other condition.
This is a support statement, not a promise about which occurrence an
individual scheduler will return first. -/
theorem reachable_publication [DecidableEq D] {Q : Type} {Reply : Q → Type}
    (gates : D → List (Gate C)) (live : D)
    (action : C → Live.Rule S d O) (request : C) (s : State R)
    (g k : ℕ) (assignment : Assignment d d) (next : R)
    (serve : Server Reply) (client : Program Q Reply C)
    (safe : Reasons (fun c => PLift (chainAllows (gates live) c = true)) client) :
    (∃ h : PLift (chainAllows (gates live) request = true),
      Verdict.ok ⟨request,h⟩ ∈ observe serve (certify _ client safe) ∧
      ∃ e p t, prepare (Publication.select policy (action request)) s g k = some p ∧
        commit (gates := gates) (x := request) ⟨g,live,approve h.down⟩ live s p = some (e,t) ∧
        t.data = next ∧ e.answer = assignment) ↔
      Verdict.ok request ∈ observe serve client ∧
        g ∉ s.revoked ∧ k ∉ s.spent ∧
        Approved policy (action request) s.data next assignment := by
  rw [← witness_iff serve client safe request, ← Publication.realizes]
  constructor
  · rintro ⟨h,mem,e,p,t,draft,ok,ht,he⟩
    exact ⟨⟨h,mem⟩,e,p,t,draft,(commit_iff.mp ok).2,ht,he⟩
  · rintro ⟨⟨h,mem⟩,e,p,t,draft,posted,ht,he⟩
    exact ⟨h,mem,e,p,t,draft,commit_iff.mpr ⟨rfl,posted⟩,ht,he⟩

end Scoped

section Joint

open JointPublication
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound

/-- Only some grants in a round rely on decisions. Ordinary members
remain subject to all resource and revocation tests of the round. -/
abbrev Book (gates : D → List (Gate C)) := ℕ → Option (Σ r : C, Permit gates r)

def liveEntry [DecidableEq D] (book : Book gates) (live : D) (i : ℕ) : Bool :=
  match book i with
  | none => true
  | some ⟨_, grant⟩ => decide (grant.number = i ∧ grant.basis = live)

def commitRound [DecidableEq D] (book : Book gates) (live : D) (s : State S)
    (ids : Finset ℕ) (p : Plan S) : Option (State S) :=
  if ∀ i ∈ ids, liveEntry book live i = true then publishRound s ids p else none

/-- No ordering of the work can mask a lapsed review. Every allowed
ordering still produces the published result. -/
theorem serial [DecidableEq S] [DecidableEq D] {book : Book gates}
    {fire : S → ℕ → Option S} {batch ids : Finset ℕ} {ticket : ℕ}
    {s t u : State S} {p : Plan S}
    (drafted : draft fire s batch ticket = some p) (later : Later s t)
    (posted : commitRound book now t ids p = some u) :
    (∀ i ∈ batch, ∀ {r : C} {grant : Permit gates r}, book i = some ⟨r,grant⟩ →
      grant.basis = now ∧ ∀ g ∈ gates now, g r = true) ∧
    Disjoint batch t.revoked ∧ ticket ∈ u.spent ∧
    ∀ order : List ℕ, order.Nodup → order.toFinset = batch →
      run fire t.data order = some u.data := by
  unfold commitRound at posted
  split at posted
  · rename_i all
    obtain ⟨rfl,allowed,spent,orders⟩ := serializable drafted later posted
    refine ⟨?_,allowed,spent,orders⟩
    intro i mem r grant issued
    have entry := all i mem
    simp [liveEntry,issued] at entry
    rw [← entry.2]
    exact ⟨rfl,chainAllows_implies_all _ _ grant.evidence.yes⟩
  · contradiction

end Joint

namespace Controls

open DeferredStep.Controls (ready first applies)

/-- A sender can always keep a draft. The middle review objects to sending. -/
def policy (revision : ℕ) : List (Gate Bool) :=
  [fun _ => true, fun send => !(send && revision == 1)]

def sendPermit : Permit policy true := ⟨0,0,approve rfl⟩

theorem withdrawn : Nonempty (Objection true (policy 1)) ∧
    (publish ready sendPermit.number first).isSome ∧
    commit sendPermit 1 ready first = none := by
  refine ⟨veto_iff.mp rfl,?_,?_⟩
  · exact Option.isSome_iff_exists.mpr ⟨_,applies⟩
  · simp [commit,sendPermit]

theorem reinstalled :
    chainAllows (policy 0) = chainAllows (policy 2) ∧
    (commit sendPermit 0 ready first).isSome ∧
    commit sendPermit 2 ready first = none := by
  refine ⟨by funext r; cases r <;> rfl,?_,?_⟩
  · exact Option.isSome_iff_exists.mpr ⟨_,commit_iff.mpr ⟨rfl,applies⟩⟩
  · simp [commit,sendPermit]

end Controls

end Mettapedia.Languages.MeTTa.Relay.LivePolicy
