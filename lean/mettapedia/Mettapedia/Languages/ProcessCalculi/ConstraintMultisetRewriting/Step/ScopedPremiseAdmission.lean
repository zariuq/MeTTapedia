module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseContinuation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Interface
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# A retained scoped premise restricts the existing Transform step

Opening identity and the observations that supplied the witness are
independent. Either can change while the other stays fixed. A retained
premise can restrict the permission for a firing, but can neither change
its selected effects nor substitute for the step's own live guards.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation

open Mettapedia.Machines.ReadOnlyQuery (Program Reads Agrees checkReads checkReads_iff)

universe c j u v k w
variable {F : Judgments.{c, j, u}} {A : Type v} {K : Type k} {V : Type w}

abbrev Premise (F : Judgments.{c, j, u}) (K : Type k) (V : Type w) (A : Type v) :=
  Program K V (Pending F A)

local notation "observe" => Mettapedia.Machines.ReadOnlyQuery.run

/-- The computational data retain neither the old root view nor the old
opening registry. The proof binds the receipt to the adaptive query and
to the particular dependent continuation it produced. -/
structure Retained [DecidableEq F.Context] (query : Premise F K V A) where
  spent : Nat
  reads : Reads K V
  suspended : Pending F A
  prepared : ∃ (view : K → V) (scopes : OpenScopes F.Context),
    (observe view query).reads = reads ∧
      run scopes spent (observe view query).answer = .paused suspended

variable [DecidableEq F.Context] {query : Premise F K V A}

def Retained.issue (query : Premise F K V A) (view : K → V) (scopes : OpenScopes F.Context)
    (fuel : Nat) (saved : Pending F A)
    (paused : run scopes fuel (observe view query).answer = .paused saved) : Retained query :=
  ⟨fuel, (observe view query).reads, saved, ⟨view, scopes, rfl, paused⟩⟩

/-- A read mismatch invalidates the reuse, not the underlying rule.
Scope expiry and a still-pending continuation have distinct results. -/
def Retained.review [DecidableEq V] (receipt : Retained query) (scope : OpenScopes F.Context) (view : K → V)
    (fuel : Nat) : Option (Progress F A) :=
  if checkReads view receipt.reads then some (resume scope fuel (.paused receipt.suspended))
  else none

def Retained.Licensed (receipt : Retained query) (scope : OpenScopes F.Context) (view : K → V)
    (fuel : Nat) (witness : A) : Prop :=
  Agrees view receipt.reads ∧ resume scope fuel (.paused receipt.suspended) = .finished witness

theorem Retained.review_exact [DecidableEq V] (receipt : Retained query)
    (scope : OpenScopes F.Context) (view : K → V) (fuel : Nat) (witness : A) :
    receipt.review scope view fuel = some (.finished witness) ↔
      receipt.Licensed scope view fuel witness := by
  unfold review Licensed
  cases h : checkReads view receipt.reads <;> simp [h, ← checkReads_iff]

/-- The re-used witness is exactly a witness of a fresh run on the live cut.
Agreement is checked on the actual observations, including misses, not
on all of the world. The theorem concerns the same chosen premise program. -/
theorem Retained.licence_iff_live (receipt : Retained query)
    (scope : OpenScopes F.Context) (view : K → V) (fuel : Nat) (witness : A) :
    receipt.Licensed scope view fuel witness ↔ Agrees view receipt.reads ∧
      run scope (receipt.spent + fuel) (observe view query).answer = .finished witness := by
  unfold Licensed
  apply and_congr_right
  intro agrees
  obtain ⟨oldView, oldScope, word, paused⟩ := receipt.prepared
  have observations := Mettapedia.Machines.ReadOnlyQuery.run_eq_of_agrees oldView view query
    (word ▸ agrees : Agrees view (observe oldView query).reads)
  rw [observations]
  exact resume_finished_iff_replay oldScope scope fuel paused

theorem Retained.expired_refuses (receipt : Retained query)
    (scope : OpenScopes F.Context) (view : K → V) (fuel : Nat) (witness : A)
    {dead : Scope F.Context} (expired : firstExpired scope receipt.suspended = some dead) :
    ¬receipt.Licensed scope view fuel witness := by
  intro accepted
  have h := accepted.2
  rw [stale_pause_refused scope fuel expired] at h
  cases h

structure Ticket (F : Judgments.{c, j, u}) [DecidableEq F.Context]
    (K : Type k) (V : Type w) (A : Type v) where
  query : Premise F K V A
  receipt : Retained query
  fuel : Nat
  witness : A

def Ticket.Allows (ticket : Ticket F K V A) (scope : OpenScopes F.Context) (view : K → V) : Prop :=
  ticket.receipt.Licensed scope view ticket.fuel ticket.witness

namespace OnStep

universe uO uT uH uOcc uS uF

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} [DecidableEq O] {State : Type uS}
  {Firing : State → Type uF} {Witness : {s : State} → Firing s → Type v}
  (P : Step X O State Firing) (scopes : State → OpenScopes F.Context) (reads : State → K → V)
  (ticket : ∀ {s : State} (f : Firing s), Ticket F K V (Witness f))

/-- Each ticket witnesses this very firing, and is asked at that firing's
state. The result and the information refinement are those of the original
step, not a reconstruction that publishes individual premises. -/
def restrict : Step X O State Firing :=
  Step.ofEffect P.effectCore
    (fun {s} f prepared => P.eventAdmission f prepared ∧ (ticket f).Allows (scopes s) (reads s))

theorem admits_pair {s : State} (f : Firing s) :
    (restrict P scopes reads ticket).Admits f ↔
      P.Admits f ∧ (ticket f).Allows (scopes s) (reads s) :=
  ⟨fun ⟨_, admitted, allowed⟩ => ⟨admitted, allowed⟩,
   fun ⟨admitted, allowed⟩ => ⟨P.prepares admitted, admitted, allowed⟩⟩

/-- Exactly one ordinary live firing and one live derivation of the expected
premise witness are needed. Neither one justifies the other. -/
theorem admits_exact {s : State} (f : Firing s) :
    (restrict P scopes reads ticket).Admits f ↔
      P.Admits f ∧ Agrees (reads s) (ticket f).receipt.reads ∧
        run (scopes s) ((ticket f).receipt.spent + (ticket f).fuel)
          (observe (reads s) (ticket f).query).answer = .finished (ticket f).witness :=
  (admits_pair P scopes reads ticket f).trans
    (and_congr_right (fun _ => (ticket f).receipt.licence_iff_live ..))

theorem publishes_exactly_original_result {s : State} (f : Firing s)
    (accepted : (restrict P scopes reads ticket).Admits f) :
    (restrict P scopes reads ticket).result f accepted =
      P.result f ((admits_pair P scopes reads ticket f).mp accepted).1 := rfl

theorem stale_refuses {s : State} (f : Firing s) {dead : Scope F.Context}
    (expired : firstExpired (scopes s) (ticket f).receipt.suspended = some dead) :
    ¬(restrict P scopes reads ticket).Admits f :=
  fun accepted => (ticket f).receipt.expired_refuses _ _ _ _ expired
    ((admits_pair P scopes reads ticket f).mp accepted).2

theorem changed_observation_refuses {s : State} (f : Firing s)
    (changed : ¬Agrees (reads s) (ticket f).receipt.reads) :
    ¬(restrict P scopes reads ticket).Admits f :=
  fun accepted => changed ((admits_pair P scopes reads ticket f).mp accepted).2.1

end OnStep
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
