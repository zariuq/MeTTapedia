module

public import Mettapedia.Machines.NativeCallAncestry

/-!
# Checking delivery of an original native return

The producer issues a completed answer or a request for host work. The
latter is a transfer only if the producer exposed a terminal continuation
and the receiver can retire its ownership. An observer compares the
receipt at issue with the receipt at acceptance, without running the
payload. Acceptance is not evidence that the underlying query exhausted.

The reference retains a binding for every ticket. A bounded implementation
may retain only the latest occupant of an address. Lost evidence yields no
verdict; a different occupant cannot license either verdict.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.NativeCallDeliveryAudit

inductive IssuedRole where
  | completed
  | host (terminal : Bool)
  deriving DecidableEq, Repr

inductive DeliveredRole where
  | completed
  | host
  | transfer
  deriving DecidableEq, Repr

def expected (role : IssuedRole) (ownerCanRetire : Bool) : DeliveredRole :=
  match role with
  | .completed => .completed
  | .host terminal => if terminal && ownerCanRetire then .transfer else .host

structure Receipt where
  ticket : Nat
  owner : Nat
  branch : Nat
  deriving DecidableEq, Repr

structure Issue where
  receipt : Receipt
  role : IssuedRole
  consumed : Bool := false
  deriving DecidableEq, Repr

structure Acceptance where
  auditKey : Nat
  delivered : Receipt
  role : DeliveredRole
  ownerCanRetire : Bool
  deriving DecidableEq, Repr

def Issue.check (issued : Issue) (seen : Acceptance) : Bool :=
  !issued.consumed && decide (issued.receipt = seen.delivered) &&
    decide (expected issued.role seen.ownerCanRetire = seen.role)

def Issue.used (entry : Issue) : Issue := {entry with consumed := true}

def publish {Slot : Type*} [DecidableEq Slot] (home : Nat → Slot)
    (book : Slot → Option Issue) (entry : Issue) : Slot → Option Issue :=
  Function.update book (home entry.receipt.ticket) (some entry)

def qualified {Slot : Type*} (home : Nat → Slot) (book : Slot → Option Issue)
    (key : Nat) : Option Issue :=
  (book (home key)).filter fun entry => entry.receipt.ticket == key

def settle {Slot : Type*} [DecidableEq Slot] (home : Nat → Slot)
    (book : Slot → Option Issue) (seen : Acceptance) :
    Option Bool × (Slot → Option Issue) :=
  match qualified home book seen.auditKey with
  | none => (none,book)
  | some entry => (some (entry.check seen),publish home book entry.used)

def Tracks {Slot : Type*} (home : Nat → Slot)
    (full : Nat → Option Issue) (resident : Slot → Option Issue) : Prop :=
  ∀ slot entry, resident slot = some entry →
    home entry.receipt.ticket = slot ∧ full entry.receipt.ticket = some entry

variable {Slot : Type*} [DecidableEq Slot] {home : Nat → Slot}
  {full : Nat → Option Issue} {resident : Slot → Option Issue}

theorem publish_tracks (tracked : Tracks home full resident) (entry : Issue) :
    Tracks home (publish id full entry) (publish home resident entry) := by
  intro slot other found
  by_cases same : slot = home entry.receipt.ticket
  · subst slot
    have eq : entry = other := by simpa [publish] using found
    subst other
    simp [publish]
  · have old : resident slot = some other := by simpa [publish,same] using found
    obtain ⟨there,atFull⟩ := tracked slot other old
    have distinct : other.receipt.ticket ≠ entry.receipt.ticket :=
      fun key => same (there.symm.trans (congrArg home key))
    exact ⟨there,by simpa [publish,distinct] using atFull⟩

omit [DecidableEq Slot] in
theorem qualified_sound (tracked : Tracks home full resident) (key : Nat) (entry : Issue)
    (hit : qualified home resident key = some entry) :
    qualified id full key = some entry := by
  obtain ⟨localHit,keyEq⟩ := Option.filter_eq_some_iff.mp hit
  have equal : entry.receipt.ticket = key := by simpa using keyEq
  have known := (tracked (home key) entry localHit).2
  unfold qualified
  rw [← equal]
  simp [known]

/-- Every verdict given by the bounded observer is the corresponding
verdict of the full reference. The direction is intentionally one-way. -/
theorem verdict_refines (tracked : Tracks home full resident) (seen : Acceptance)
    {good : Bool} (got : (settle home resident seen).1 = some good) :
    (settle id full seen).1 = some good := by
  cases h : qualified home resident seen.auditKey with
  | none => simp [settle,h] at got
  | some entry =>
    simpa [settle,qualified_sound tracked seen.auditKey entry h] using
      (show some (entry.check seen) = some good by simpa [settle,h] using got)

/-- An observation for an evicted ticket does not damage the next
occupant, even if the full reference is able to settle the old ticket. -/
theorem settle_tracks (tracked : Tracks home full resident) (seen : Acceptance) :
    Tracks home (settle id full seen).2 (settle home resident seen).2 := by
  cases h : qualified home resident seen.auditKey with
  | some entry =>
    simpa [settle,h,qualified_sound tracked seen.auditKey entry h] using
      publish_tracks tracked entry.used
  | none =>
    cases hFull : qualified id full seen.auditKey with
    | none => simpa [settle,h,hFull] using tracked
    | some entry =>
      have key : entry.receipt.ticket = seen.auditKey := by
        simpa using (Option.filter_eq_some_iff.mp hFull).2
      intro slot other found
      have read : resident slot = some other := by simpa [settle,h] using found
      obtain ⟨there,was⟩ := tracked slot other read
      have distinct : other.receipt.ticket ≠ entry.receipt.ticket := by
        intro same
        have place : slot = home seen.auditKey := there.symm.trans (congrArg home (same.trans key))
        have kept : qualified home resident seen.auditKey = some other := by
          unfold qualified
          simp [← place,read,same,key]
        simp [h] at kept
      exact ⟨there,by simpa [settle,hFull,publish,Issue.used,distinct] using was⟩

theorem no_double_accept (entry : Issue) (seen : Acceptance)
    (named : entry.receipt.ticket = seen.auditKey)
    (book : Slot → Option Issue) :
    (settle home (publish home book entry.used) seen).1 = some false := by
  have hit : qualified home (publish home book entry.used) seen.auditKey = some entry.used := by
    rw [← named]
    simp [qualified,publish,Issue.used,Option.filter]
  rw [settle,hit]
  simp [Issue.used,Issue.check]

inductive Event where
  | issue (entry : Issue)
  | accepted (seen : Acceptance)

def advance {Site : Type*} [DecidableEq Site] (locate : Nat → Site)
    (book : Site → Option Issue) : Event → (Site → Option Issue)
  | .issue entry => publish locate book entry
  | .accepted seen => (settle locate book seen).2

theorem advance_tracks (tracked : Tracks home full resident) (event : Event) :
    Tracks home (advance id full event) (advance home resident event) := by
  cases event with
  | issue entry => exact publish_tracks tracked entry
  | accepted seen => exact settle_tracks tracked seen

theorem history_tracks (history : List Event) :
    Tracks home (history.foldl (advance id) (fun _ => none))
      (history.foldl (advance home) (fun _ => none)) := by
  suffices general : ∀ (whole : Nat → Option Issue) (book : Slot → Option Issue),
      Tracks home whole book →
        Tracks home (history.foldl (advance id) whole) (history.foldl (advance home) book) from
    general _ _ (by simp [Tracks])
  induction history with
  | nil => simp
  | cons event events ih =>
    intro whole book tracked
    rw [List.foldl_cons,List.foldl_cons]
    exact ih _ _ (advance_tracks tracked event)

/-- In a run starting with an empty observer, every verdict is earned
from the issued and accepted events alone. -/
theorem history_verdict (history : List Event) (seen : Acceptance)
    {good : Bool}
    (got : (settle home (history.foldl (advance home) (fun _ => none)) seen).1 = some good) :
    (settle id (history.foldl (advance id) (fun _ => none)) seen).1 = some good :=
  verdict_refines (history_tracks history) seen got

theorem agreement_exact (book : Slot → Option Issue) (seen : Acceptance) :
    (settle home book seen).1 = some true ↔
      ∃ source, qualified home book seen.auditKey = some source ∧
        source.consumed = false ∧ source.receipt = seen.delivered ∧
        expected source.role seen.ownerCanRetire = seen.role := by
  cases atKey : qualified home book seen.auditKey with
  | none => simp [settle,atKey]
  | some entry => simp [settle,atKey,Issue.check,and_assoc]

/-- Reading a later log is still reading the original branch, not the
most recent frame. This assertion concerns the context of the observed
return, not a permission to resume after a store edit. -/
theorem accepted_ancestry {Origin : Type*} (book : Slot → Option Issue)
    (seen : Acceptance) (source : Issue)
    (known : qualified home book seen.auditKey = some source)
    (agreed : (settle home book seen).1 = some true)
    (log added : List (NativeCallAncestry.Link Origin))
    (inside : source.receipt.branch ≤ log.length) :
    NativeCallAncestry.ancestry (log ++ added) seen.delivered.branch =
      NativeCallAncestry.ancestry log source.receipt.branch := by
  obtain ⟨received,key,_,names,_⟩ := (agreement_exact book seen).mp agreed
  have equal := Option.some.inj (key.symm.trans known)
  subst received
  rw [← names]
  exact NativeCallAncestry.old_append log added _ inside

namespace Controls

def answer : Issue := ⟨⟨1,2,3⟩,.completed,false⟩
def hostWork : Issue := ⟨⟨9,2,3⟩,.host true,false⟩
def install : Acceptance := ⟨9,hostWork.receipt,.transfer,true⟩
def ring (key : Nat) : Nat := key % 8
def emptyBook : Nat → Option Issue := fun _ => none

theorem identical_branch_different_ticket :
    ((settle ring (publish ring (publish ring emptyBook answer) hostWork)
        ⟨1,answer.receipt,.completed,true⟩).1 = none) ∧
      ((settle ring (publish ring (publish ring emptyBook answer) hostWork) install).1 =
        some true) := by
  decide_cbv

theorem terminal_without_ownership_is_not_transfer :
    (settle ring (publish ring emptyBook hostWork) {install with ownerCanRetire := false}).1 =
      some false := by
  decide_cbv

end Controls
end Mettapedia.Machines.NativeCallDeliveryAudit
