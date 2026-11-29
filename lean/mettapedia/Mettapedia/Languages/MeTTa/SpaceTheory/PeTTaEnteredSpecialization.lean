import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSpecialization
import Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredAskPoll

/-!
# PeTTa specialized along its reached stores

Use the dialect's evaluator rules. Preparations use the store at the
current poll, including stores reached after publication. The poll law
relates the entire returned state and debit, not just a final answer.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEnteredSpecialization

open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (labelCode)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed reports)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result observe)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic (Tm)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Mettapedia.Machines.Specialization.Driving (Interleaved)
open Rows (matcher answers Bindings)
open MachineReports (single)
open MachineReports.Enumerations.PeTTaRows (enumeration)
open MachineReports.Enumerations.PeTTaLookup (call done lookup storeAt)
open PeTTaCompiledReports (readReturned)
open PeTTaSpecialization (Rule checkCompiled checkCompiled_eq)
open EvaluationObservations (pettaView pettaEmit)

theorem compiled_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    (source : Eval.Configuration) (cells : List String)
    (empty : NamedSpaces.Store.EmptyTail source.state []) (cover : ∀ n, n ∉ cells → source.state.cells n = none)
    (demand : Demand) (answer : Result Atom demand) :
    reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source) demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
          fuel (fun _ => true) choices (.run capacity (single (PeTTaLiveOnTheStep.configurationCode source cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer := by
  let start := single (PeTTaLiveOnTheStep.configurationCode source cells)
  let plan := EnteredAsks.compile matcher (answers enumeration) known PeTTaLiveOnTheStep.rules start
  simpa only [EnteredAsks.poll_exact, FiringCursor.compiled_eq] using
    (PeTTaCompiledReports.compiled_reports_iff plan source cells empty cover demand answer)

def application (key : AskKey Nat Tm Bindings) : Bool :=
  key.condition.name == labelCode "petta-application"

-- The entered fixture supplies a finite, fixed service at every reached
-- store, so its earlier asks can also be partially evaluated.
private def knownLookup (_ : AskKey Nat Tm Bindings) : Bool := true

def runLookup (rules : List Rule) : FiringSchedule.Packet Nat Tm Expr Bindings :=
  FiringSchedule.follow (EnteredAsks.poll matcher (answers enumeration) rules knownLookup)
    512 (fun _ => true) (List.replicate 6 .publish) (.run 6 (storeAt 0 call))

private def applicationPrepared (rules : List Rule) : Bool :=
  let service := answers enumeration
  let store := storeAt 1 lookup
  let plan := EnteredAsks.compilePrefix matcher service knownLookup rules store
  let driven := Interleaved.run (core matcher service rules true) (plan.prepare rules true) 256 (.run 1 store)
  plan.blocks.any (fun block => application block.config) && (driven.compiled != 0)

def lookup_check (rules : List Rule) : Bool :=
  let packet := runLookup rules
  let reported : Option (List Atom) := FiringSequence.report? packet readReturned Option.isSome pettaEmit .ordered
  applicationPrepared rules && packet.effects.length == 6 && reported == some [done]

#guard checkCompiled lookup_check

theorem actual_application_prepared : applicationPrepared PeTTaLiveOnTheStep.rules = true := by
  rw [← checkCompiled_eq applicationPrepared]
  decide +kernel

theorem lookup_at_every_demand (demand : Demand) :
    FiringSequence.report? (runLookup PeTTaLiveOnTheStep.rules) readReturned Option.isSome pettaEmit demand =
      some (observe demand ([[], [], [], [], [], [done]] : List (List Atom))) := by
  have same : runLookup PeTTaLiveOnTheStep.rules =
      PeTTaSpecialization.lookupUninterrupted PeTTaLiveOnTheStep.rules := by
    unfold runLookup PeTTaSpecialization.lookupUninterrupted
    rw [EnteredAsks.poll_exact, FiringCursor.compiled_eq]
    rfl
  rw [same, ← PeTTaSpecialization.handback_exact]
  exact PeTTaSpecialization.handback_all_demands demand

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEnteredSpecialization
