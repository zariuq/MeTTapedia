module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseBeta
public import Mettapedia.OSLF.Syntax.LambdaContextualRung

/-!
# A live guard in another space can stop a prepared transfer

Both cuts permit the very same take and make on the primary space.
Only the separate guard space differs. Preparation of the products at
the second cut does not permit publication there.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Step.Controls

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.LambdaContextualRung (Srt Op sig lamT)
open Mettapedia.OSLF.Binding.ScopedEncoding (Scope)
open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)
open Batch (Plan)

local instance : DecidableEq sig.Srt := inferInstanceAs (DecidableEq Srt)

inductive Slot | consumed | published | blocker deriving DecidableEq

abbrev Home := Slot
abbrev primary : Home := .consumed
abbrev output : Home := .published
abbrev inhibitor : Home := .blocker
def guardSpace : Home → Bool
  | .blocker => true
  | _ => false
def region (_ : Home) : Scope sig := ([], .term)

def frame : Frames.Frame sig := ⟨Unit, fun _ => ([], .term)⟩

def boundAtom : Term (SignatureAt frame) [] .term :=
  @Term.op (SignatureAt frame) [] Srt.term (.inl Op.lam)
    (@Args.cons (SignatureAt frame) [Srt.term] Srt.term [] [] (.var .zero) Args.nil)

def entryRoots (blocked : Bool) : RootsAt region frame := fun slot =>
  if slot = primary then some boundAtom
  else if slot = inhibitor ∧ blocked then some boundAtom else none

def liveSet (blocked : Bool) : Finset Home :=
  if blocked then {primary, inhibitor} else {primary}

def world (blocked : Bool) : State sig Home region where
  frame := frame
  knowledge := []
  present := liveSet blocked
  roots := entryRoots blocked
  reflects := by
    intro slot
    cases blocked <;> cases slot <;> decide +kernel

def products (blocked : Bool) : RootsAt region frame := fun slot =>
  if slot = output then some boundAtom
  else if slot = inhibitor ∧ blocked then some boundAtom else none

def edits (blocked : Bool) :
    Plan (S := SignatureAt frame) (fun o => region o)
      ((world blocked).extend (ContextualFamily.generator frame.arity)) where
  touched := {primary, output}
  edit := fun ⟨slot, inside⟩ => by
    cases slot with
    | consumed => exact .take boundAtom rfl
    | published => exact .make boundAtom rfl
    | blocker => exact False.elim ((show inhibitor ∉ ({primary, output} : Finset Home) by decide +kernel) inside)

def candidate (blocked : Bool) : Firing (world blocked) where
  target := frame
  opening := ContextualFamily.generator frame.arity
  selects := ⟨[primary], [], [output]⟩
  matching := []
  tells := []
  edits := edits blocked
  products := products blocked

def writer : Writer sig Home region := fun _ _ _ => true
def guard : Guard sig Home region := fun {s} _ _ _ => s.roots inhibitor = none

theorem prepared_at_both_cuts (blocked : Bool) : (candidate blocked).Prepared writer := by
  refine ⟨by cases blocked <;> decide +kernel, by cases blocked <;> decide +kernel, ?_⟩
  change (edits blocked).publish? (fun _ _ => true) = some (products blocked)
  apply ((edits blocked).publish_exact _ _).mpr
  constructor
  · intro slot
    rcases slot with ⟨slot, inside⟩
    cases slot with
    | consumed => exact ⟨rfl, rfl⟩
    | published => exact ⟨rfl, rfl⟩
    | blocker => exact False.elim ((show inhibitor ∉ ({primary, output} : Finset Home) by decide +kernel) inside)
  · intro slot outside
    cases slot with
    | consumed => exact False.elim (outside (show primary ∈ ({primary, output} : Finset Home) from by decide +kernel))
    | published => exact False.elim (outside (show output ∈ ({primary, output} : Finset Home) from by decide +kernel))
    | blocker => cases blocked <;> rfl

theorem permissible_when_clear : (instanceStep writer guard).Admits (candidate false) := by
  apply (admission_exact writer guard _).mpr
  refine ⟨prepared_at_both_cuts false, ?_, ?_, ?_⟩
  · decide +kernel
  · exact ⟨frame, ContextualFamily.generator frame.arity, by intro e mem; cases mem⟩
  · intro _ _ _
    rfl

theorem guard_arrival_stops_publication :
    (candidate true).Prepared writer ∧ ¬(instanceStep writer guard).Admits (candidate true) := by
  refine ⟨prepared_at_both_cuts true, fun alleged => ?_⟩
  obtain ⟨_, _, ⟨target, solution, solves⟩, asks⟩ := (admission_exact writer guard _).mp alleged
  have impossible := asks target solution solves
  change some boundAtom = none at impossible
  cases impossible

theorem separate_spaces :
    guardSpace inhibitor = true ∧ guardSpace primary = false ∧ guardSpace output = false := by
  decide +kernel

theorem clear_publication :
    ((instanceStep writer guard).result (candidate false) permissible_when_clear).roots primary = none ∧
      ((instanceStep writer guard).result (candidate false) permissible_when_clear).roots output = some boundAtom :=
  ⟨rfl, rfl⟩

section Resumption

open Interface.ScopedPremiseContinuation (Premise Retained Ticket)
local notation "BetaPremise" => Interface.ScopedPremiseContinuation.Beta.betaJudgments
local notation "Answer" => Interface.ScopedPremiseContinuation.Beta.Answer

def observations (state : State sig Home region) (key : Home) : Bool :=
  (state.roots key).isSome

def preview : Premise BetaPremise Home Bool Answer :=
  .read inhibitor (fun blocked => .pure (if blocked then
    ⟨[], .finish (lamT (.var .zero))⟩ else Interface.ScopedPremiseContinuation.Beta.start))

def receipt : Retained preview :=
  Retained.issue preview (observations (world false))
    Interface.ScopedPremiseContinuation.Beta.liveWorld.read 1 Interface.ScopedPremiseContinuation.Beta.suspended
    Interface.ScopedPremiseContinuation.Beta.first_premise_pauses

def ticket : Ticket BetaPremise Home Bool Answer :=
  ⟨preview, receipt, 1, Interface.ScopedPremiseContinuation.Beta.result⟩

abbrev resumed :=
  withPremises (Family := BetaPremise) (Witness := fun _ => Answer)
    writer guard (fun _ => Interface.ScopedPremiseContinuation.Beta.liveWorld.read)
    observations (fun _ => ticket)

theorem live_witness_authorizes_joint_firing : resumed.Admits (candidate false) := by
  apply (Interface.ScopedPremiseContinuation.OnStep.admits_pair
    (F := BetaPremise) (instanceStep writer guard)
    (fun _ => Interface.ScopedPremiseContinuation.Beta.liveWorld.read)
    observations (fun _ => ticket) (candidate false)).mpr
  refine ⟨permissible_when_clear, ?_⟩
  exact ⟨Mettapedia.Machines.ReadOnlyQuery.run_agrees _ _,
    Interface.ScopedPremiseContinuation.Beta.resume_imports_outer_variable⟩

theorem changed_observed_absence_refuses_old_witness :
    ¬resumed.Admits (candidate true) := by
  apply Interface.ScopedPremiseContinuation.OnStep.changed_observation_refuses
  intro agrees
  have wrong := agrees (inhibitor, false) (by
    change (inhibitor, false) ∈ [(inhibitor, false)]
    exact List.mem_cons_self)
  change true = false at wrong
  cases wrong

end Resumption

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Step.Controls
