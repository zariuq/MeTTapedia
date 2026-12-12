module

public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReportsPeTTaRows
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence

/-!
# Executable reports from compiled PeTTa firings

Decode the returned value from the same stores used in the one-step correspondence, and
compose that correspondence with scheduled specialization. Every reported answer has a
source run, and a finite compiled schedule can realize each completed source observation.
The publication trace, not the compiled instruction count, measures the timed demand.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaCompiledReports

open Mettapedia.GSLT
open IndexedOperational (ExecutionPath)
open Contracts.OccurrenceExecution (MatchingSteps batches completed nodes ofTerm readCompleted reflect_nodes reports reports_congr)
open Contracts.OccurrenceObservers (Demand Result Trace)
open Mettapedia.GSLT.Compilation.Uniform
open RowReadback (readPattern readPattern_encode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (SState Tm)
open RuleSyntax.Machines (ReadsBag)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Rows (Bindings matcher answers bagOf machineSystem exists_readsBag)
open EvaluationObservations (pettaView pettaEmit)
open MachineReports (pettaStoreShows petta_fragment single single_wellFormed readsBag_unique)
open MachineReports.Enumerations (reflect_run)
open MachineReports.Enumerations.PeTTaRows (enumeration enumeration_sound petta_machine_reports_unconditional)

/-- A source report becomes available only on the returned configuration of the outer call. -/
def readReturned : Store Expr → Option (List Atom)
  | ⟨[(_, encoded)], _⟩ => do
    pettaView (← ConfigurationEncoding.decode (← readPattern encoded))
  | _ => none

theorem readReturned_eq {s : Store Expr} {config : Eval.Configuration} (shown : pettaStoreShows config s) :
    readReturned s = pettaView config := by
  obtain ⟨cells, empty, cover, stored⟩ := shown
  rcases s with ⟨occurrences, next⟩
  have size : occurrences.length = 1 := by simpa [bagOf] using congrArg Multiset.card stored
  cases occurrences with
  | nil => cases size
  | cons first rest =>
    have noMore : rest = [] := List.length_eq_zero_iff.mp (Nat.succ.inj size)
    rcases first with ⟨id, encoded⟩
    subst rest
    have equal : encoded = PeTTaLiveOnTheStep.configurationCode config cells := by
      simpa [bagOf] using stored
    simp only [readReturned, equal, PeTTaLiveOnTheStep.configurationCode, readPattern_encode]
    change (ConfigurationEncoding.decode (ConfigurationEncoding.encode config cells)).bind pettaView = _
    rw [ConfigurationEncoding.decode_encode config cells empty cover]
    rfl

private theorem store_shown {s : Store Expr} {config : Eval.Configuration} {theory : SState Nat}
    (shown : EvalOnTheStep.Shows config theory) (reads : ReadsBag theory (bagOf s)) : pettaStoreShows config s := by
  obtain ⟨cells, empty, cover, encoded⟩ := shown
  exact ⟨cells, empty, cover, readsBag_unique reads encoded⟩

private theorem stores_shown {configs : List Eval.Configuration} {theories : List (SState Nat)}
    {stores : List (Store Expr)} (shown : List.Forall₂ EvalOnTheStep.Shows configs theories)
    (reads : List.Forall₂ (fun theory s => ReadsBag theory (bagOf s)) theories stores) :
    List.Forall₂ pettaStoreShows configs stores := by
  induction shown generalizing stores with
  | nil => cases reads; exact .nil
  | cons current _ ih =>
    cases reads with
    | cons read tail => exact .cons (store_shown current read) (ih tail)

noncomputable abbrev EvaluatorSystem := machineSystem enumeration PeTTaLiveOnTheStep.rules

/-- Even a nonterminal firing prefix from an encoded configuration is read off an actual
source prefix. The compiled driver can therefore expose an unfinished continuation without
claiming that its caller has an answer. -/
theorem reflect_prefix (source : Eval.Configuration) (cells : List String)
    (empty : NamedSpaces.Store.EmptyTail source.state []) (cover : ∀ n, n ∉ cells → source.state.cells n = none)
    {finish : Store Expr}
    (path : ExecutionPath EvaluatorSystem (single (PeTTaLiveOnTheStep.configurationCode source cells)) finish) :
    ∃ last, ∃ sourcePath : ExecutionPath LiveRegistry.theory source last,
      pettaStoreShows last finish ∧ List.Forall₂ pettaStoreShows (nodes sourcePath) (nodes path) := by
  let encoded := PeTTaLiveOnTheStep.configurationCode source cells
  have wellFormed := single_wellFormed encoded
  obtain ⟨before, reads⟩ := exists_readsBag (single encoded) wellFormed.1
  have initial : EvalOnTheStep.Shows source before := ⟨cells, empty, cover, reads⟩
  obtain ⟨after, theoryPath, lastRead, stateReads⟩ := reflect_run petta_fragment enumeration_sound path reads wellFormed
  let correspondence : MatchingSteps (source := LiveRegistry.theory) (target := PeTTaLiveOnTheStep.theory Nat)
      EvalOnTheStep.Shows := ⟨PeTTaLiveOnTheStep.realize_step, PeTTaLiveOnTheStep.reflect_step⟩
  obtain ⟨last, sourcePath, lastShown, stateShown⟩ := reflect_nodes correspondence initial theoryPath
  exact ⟨last, sourcePath, store_shown lastShown lastRead, stores_shown stateShown stateReads⟩

private theorem readings_on_shown {configs : List Eval.Configuration} {stores : List (Store Expr)}
    (shown : List.Forall₂ pettaStoreShows configs stores) :
    List.Forall₂ (ofTerm pettaStoreShows pettaView) stores (stores.map readReturned) := by
  induction shown with
  | nil => exact .nil
  | cons head _ tail => exact .cons ⟨_, head, (readReturned_eq head).symm⟩ tail

private theorem reading_eq {store : Store Expr} {view : Option (List Atom)}
    (reads : ofTerm pettaStoreShows pettaView store view) : readReturned store = view := by
  obtain ⟨config, shown, value⟩ := reads
  exact (readReturned_eq shown).trans value

private theorem readings_eq {stores : List (Store Expr)} {views : List (Option (List Atom))}
    (reads : List.Forall₂ (ofTerm pettaStoreShows pettaView) stores views) : stores.map readReturned = views := by
  induction reads with
  | nil => rfl
  | cons head _ tail => exact congrArg₂ List.cons (reading_eq head) tail

theorem exe_reads_iff (source : Eval.Configuration) (cells : List String)
    (empty : NamedSpaces.Store.EmptyTail source.state []) (cover : ∀ n, n ∉ cells → source.state.cells n = none)
    (trace : Trace Atom) :
    readCompleted (sys := EvaluatorSystem) (ofTerm pettaStoreShows pettaView) (·.isSome = true) pettaEmit
      (single (PeTTaLiveOnTheStep.configurationCode source cells)) trace ↔
    completed (sys := EvaluatorSystem) readReturned (·.isSome = true) pettaEmit
      (single (PeTTaLiveOnTheStep.configurationCode source cells)) trace := by
  constructor
  · rintro ⟨finish, path, views, reading, ⟨last, after, done⟩, traced⟩
    exact ⟨finish, path, (reading_eq after).symm ▸ done,
      (congrArg (batches pettaEmit) (readings_eq reading)).trans traced⟩
  · rintro ⟨finish, path, done, traced⟩
    obtain ⟨last, _, lastShown, states⟩ := reflect_prefix source cells empty cover path
    exact ⟨finish, path, (nodes path).map readReturned, readings_on_shown states,
      ⟨readReturned finish, ⟨last, lastShown, (readReturned_eq lastShown).symm⟩, done⟩, traced⟩

abbrev Plan := SpecializedAsks matcher (answers enumeration)

/-- The compiled machine is exact for every completed PeTTa demand. The quantifiers over
selection, firing allowance and polling allowance are on the executable side only. Both
qualification and reflection apply to any residual plan produced by the specialization proof. -/
theorem compiled_reports_iff (plan : Plan) (source : Eval.Configuration) (cells : List String)
    (empty : NamedSpaces.Store.EmptyTail source.state []) (cover : ∀ n, n ∉ cells → source.state.cells n = none)
    (demand : Demand) (answer : Result Atom demand) :
    reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source) demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow (FiringCursor.compiled matcher (answers enumeration) PeTTaLiveOnTheStep.rules plan)
          fuel (fun _ => true) choices (.run capacity (single (PeTTaLiveOnTheStep.configurationCode source cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer := by
  refine (petta_machine_reports_unconditional source cells empty cover demand answer).trans ?_
  refine (reports_congr (exe_reads_iff source cells empty cover) demand answer).trans ?_
  exact FiringSequence.compiled_reports_iff matcher (answers enumeration) PeTTaLiveOnTheStep.rules plan
    readReturned Option.isSome pettaEmit _ demand answer

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaCompiledReports
