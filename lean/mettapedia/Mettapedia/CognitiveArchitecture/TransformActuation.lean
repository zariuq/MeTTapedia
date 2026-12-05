import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.GroundFirings

/-! # Actuation at the Transform step

A proposal binds physical occurrence identities. The agent can compute it
from any belief. At enactment, the installed rule and the chosen occurrences
are checked in the current configuration. The ground visit fixture composes
withdrawal and renewal with the actual Transform step, retaining independent
occurrences for two grants bearing the same label. The source of a grant is
a boundary of the modeled protocol.
-/
set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.TransformActuation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)
variable {T V O M : Type*} [DecidableEq O]

structure Proposal (T O : Type*) where
  rule : RuleInstance T
  selection : Selection O

def Enacts (A : SubstitutionAction T V) (label : O → T) (installed : Set (RuleInstance T))
    (offer : M → Proposal T O → Prop) (belief : M) (command : Proposal T O)
    (before after : Configuration T O) : Prop :=
  offer belief command ∧ command.rule ∈ installed ∧ command.selection.Valid A label command.rule before ∧
    after = command.selection.result label command.rule before

theorem actual_step {A : SubstitutionAction T V} {label : O → T} {installed offer} {belief : M}
    {cmd : Proposal T O} {before after} (run : Enacts A label installed offer belief cmd before after) :
    cmd.rule ∈ installed ∧ Step A label cmd.rule before after :=
  ⟨run.2.1,cmd.selection,run.2.2⟩

theorem needs_live_read {A : SubstitutionAction T V} {label : O → T} {installed offer} {belief : M}
    {cmd : Proposal T O} {before after} (run : Enacts A label installed offer belief cmd before after)
    {ticket : O} (read : ticket ∈ cmd.selection.read) : ticket ∈ before.present :=
  run.2.2.1.occurrences.kept_subset (List.mem_toFinset.mpr read)

theorem veto_missing {A : SubstitutionAction T V} {label : O → T} {cmd : Proposal T O}
    {before : Configuration T O} {ticket : O} (read : ticket ∈ cmd.selection.read) (missing : ticket ∉ before.present)
    (installed : Set (RuleInstance T)) (offer : M → Proposal T O → Prop) (belief : M) :
    ¬ ∃ after, Enacts A label installed offer belief cmd before after :=
  fun ⟨_,run⟩ => missing (needs_live_read run read)

namespace Visit
open NamesOnTheStep NamesOnTheStep.IssuingControls
open FragmentsOfTheStep.GroundFirings (ground_valid)
private def slot : Occ := (.sym 0,0)
private def grant (issue : ℕ) : Occ := (.sym 1,issue)
private def receipt : Occ := (.sym 2,0)
private def renewOrder : Occ := (.sym 3,0)

def visit : RuleInstance Expr := ⟨[.sym 0],[.sym 1],[],[],[.sym 2]⟩
/-- Passive deferral records a decision while retaining the open slot. -/
def deferRule : RuleInstance Expr := ⟨[],[.sym 0],[],[],[.sym 4]⟩
def deferBooking : Proposal Expr Occ := ⟨deferRule,⟨[],[slot],[(.sym 4,0)]⟩⟩
def readReceipt (c : Conf) : Fin 2 := if receipt ∈ c.present then 0 else 1

def withdraw : RuleInstance Expr := ⟨[.sym 1],[],[],[],[]⟩
def renew : RuleInstance Expr := ⟨[.sym 3],[],[],[],[.sym 1]⟩

def book (issue : ℕ) : Proposal Expr Occ := ⟨visit,⟨[slot],[grant issue],[receipt]⟩⟩
private def cancel : Selection Occ := ⟨[grant 0],[],[]⟩
private def reissue : Selection Occ := ⟨[renewOrder],[],[grant 1]⟩

def before : Conf := ⟨[],{slot,grant 0,renewOrder}⟩
def cancelled := cancel.result Prod.fst withdraw before
def renewed := reissue.result Prod.fst renew cancelled

private theorem initial_valid : (book 0).selection.Valid ground Prod.fst visit before := by
  apply ground_valid <;> first | decide | simp [before,visit]

private theorem cancel_valid : cancel.Valid ground Prod.fst withdraw before := by
  apply ground_valid <;> first | decide | simp [before,withdraw]

private theorem renew_valid : reissue.Valid ground Prod.fst renew cancelled := by
  apply ground_valid <;> first | decide | simp [renew,cancelled,cancel,before,withdraw,Selection.result,
    Selection.problem,Selection.equations]

private theorem renewed_valid : (book 1).selection.Valid ground Prod.fst visit renewed := by
  apply ground_valid <;> first | decide | simp [renewed,renew,reissue,cancelled,cancel,before,withdraw,visit,
    Selection.result,Selection.problem,Selection.equations]

/-- These are two genuine world transitions, and permission to fire changes
between them even for an agent whose internal state stays fixed. -/
theorem withdrawal_and_renewal :
    Step ground Prod.fst withdraw before cancelled ∧ Step ground Prod.fst renew cancelled renewed :=
  ⟨⟨cancel,cancel_valid,rfl⟩,⟨reissue,renew_valid,rfl⟩⟩

theorem stale_after_renewal (installed : Set (RuleInstance Expr)) (offer : M → Proposal Expr Occ → Prop) (m : M) :
    ¬ ∃ next, Enacts ground Prod.fst installed offer m (book 0) renewed next :=
  veto_missing (ticket := grant 0) (by decide) (by decide) installed offer m

theorem stale_after_withdrawal (installed : Set (RuleInstance Expr)) (offer : M → Proposal Expr Occ → Prop) (m : M) :
    ¬ ∃ next, Enacts ground Prod.fst installed offer m (book 0) cancelled next :=
  veto_missing (ticket := grant 0) (by decide) (by decide) installed offer m

/-- A new proposal may run under the renewed grant, consuming the one slot
and writing the visit receipt. The old proposal was enabled before withdrawal. -/
theorem booking {m : M} (installed : Set (RuleInstance Expr)) (live : visit ∈ installed)
    (offer : M → Proposal Expr Occ → Prop) (old : offer m (book 0)) (new : offer m (book 1)) :
    (∃ next, Enacts ground Prod.fst installed offer m (book 0) before next) ∧
    ∃ next, Enacts ground Prod.fst installed offer m (book 1) renewed next ∧
      receipt ∈ next.present ∧ slot ∉ next.present :=
  ⟨⟨_,old,live,initial_valid,rfl⟩,⟨_,⟨new,live,renewed_valid,rfl⟩,by decide,by decide⟩⟩

theorem fresh_booking_reports {m : M} (installed : Set (RuleInstance Expr)) (live : visit ∈ installed)
    (offer : M → Proposal Expr Occ → Prop) (allows : offer m (book 1)) :
    ∃ next, Enacts ground Prod.fst installed offer m (book 1) renewed next ∧ readReceipt next = 0 :=
  ⟨_,⟨allows,live,renewed_valid,rfl⟩,by decide⟩

theorem defer_still_works {m : M} (installed : Set (RuleInstance Expr)) (live : deferRule ∈ installed)
    (offer : M → Proposal Expr Occ → Prop) (allows : offer m deferBooking) :
    ∃ next, Enacts ground Prod.fst installed offer m deferBooking cancelled next ∧ readReceipt next = 1 ∧
      slot ∈ next.present := by
  have valid : deferBooking.selection.Valid ground Prod.fst deferRule cancelled := by
    apply ground_valid <;> first | decide | simp [deferRule,cancelled,cancel,before,withdraw,Selection.result,
      Selection.problem,Selection.equations]
  exact ⟨_,⟨allows,live,valid,rfl⟩,by decide,by decide⟩

def grantIssues (c : Conf) : Finset ℕ :=
  (c.present.filter (fun o => o.1 = Expr.sym 1)).image Prod.snd

theorem grant_sensor : grantIssues before = {0} ∧ grantIssues cancelled = ∅ ∧ grantIssues renewed = {1} := by decide

end Visit
end Mettapedia.CognitiveArchitecture.TransformActuation
