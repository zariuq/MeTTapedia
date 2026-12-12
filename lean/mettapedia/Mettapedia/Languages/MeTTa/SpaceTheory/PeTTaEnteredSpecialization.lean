module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaCompiledEquationEntry
import all Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaCompiledEquationEntry
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSpecialization
import all Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSpecialization
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSpecialization
public import Mettapedia.Languages.MeTTa.PeTTa.TypedCallLowering
import all Mettapedia.Languages.MeTTa.PeTTa.TypedCallLowering
public import Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredAskPoll
import all Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredAskPoll
public import Mettapedia.Logic.LP.RuntimeTermAcyclic
import all Mettapedia.Logic.LP.RuntimeTermAcyclic
public import Mathlib.Data.List.Pairwise
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mathlib.Data.Multiset.Defs

/-!
# PeTTa specialized along its reached stores

Use the dialect's evaluator rules. Preparations use the store at the
current poll, including stores reached after publication. The poll law
relates the entire returned state and debit, not just a final answer.
-/


@[expose] public section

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
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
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

/-- Each residual instruction hands the next poll a state reached by the
live evaluator. Entered code publishes and interrupts under the ordinary
poll contract at that state. -/
theorem reached_site_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    (before source : Eval.Configuration) (site : PeTTaOccurrenceSlots.ReachedSite before)
    (handoff : site.advance (PeTTaExecution.programAt before.state.core) = some source)
    (cells : List String) (empty : NamedSpaces.Store.EmptyTail source.state [])
    (cover : ∀ n, n ∉ cells → source.state.cells n = none) (demand : Demand) (answer : Result Atom demand) :
    LiveRegistry.theory.Step before source ∧
    (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source) demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
          fuel (fun _ => true) choices (.run capacity (single (PeTTaLiveOnTheStep.configurationCode source cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) :=
  ⟨(PeTTaLiveOnTheStep.reached_site_iff site source).mpr handoff,
    compiled_reports_iff known source cells empty cover demand answer⟩

/-- Compiled reporting resumes behind a rejected empty child with the
same ordered obligations and the same reached state and output. -/
theorem rejected_empty_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    (caller : Eval.Configuration) (bindings : Subst) (pending : List Eval.Control)
    (collected : List Atom) (cells : List String) (empty : NamedSpaces.Store.EmptyTail caller.state [])
    (cover : ∀ n ∉ cells, caller.state.cells n = none) (demand : Demand) (answer : Result Atom demand)
    (fuel : Nat) :
    let visit := Eval.Control.evaluate bindings (.expression [.symbol "empty"])
    let before := { caller with control := .sequence (visit :: pending) collected }
    let source := { caller with control := .sequence pending collected }
    PeTTaOccurrenceSlots.drive LiveRegistry.step (fuel + 3) before =
        PeTTaOccurrenceSlots.drive LiveRegistry.step fuel source ∧
      (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source) demand answer ↔
        ∃ capacity fuel choices,
          let packet := FiringSchedule.follow (EnteredAsks.poll matcher (answers enumeration)
            PeTTaLiveOnTheStep.rules known) fuel (fun _ => true) choices
            (.run capacity (single (PeTTaLiveOnTheStep.configurationCode source cells)))
          FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) :=
  ⟨PeTTaLiveOnTheStep.reject_authored_empty caller bindings pending collected fuel,
    compiled_reports_iff known { caller with control := .sequence pending collected }
      cells empty cover demand answer⟩

/-- The constructor handoff keeps the entire observation contract of the
ordered field continuation, including productions after an earlier field
has committed effects. -/
theorem entered_constructor_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    (caller source : Eval.Configuration) (bindings : Subst) (head : String) (written : List Atom)
    (layout : List String) (fields : List PeTTaOccurrenceSlots.SlotTerm)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (ordinary : head ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"])
    (handoff : PeTTaOccurrenceSlots.enterConstructor (PeTTaExecution.programAt caller.state.core)
      caller bindings head written layout fields = some source)
    (cells : List String) (empty : NamedSpaces.Store.EmptyTail source.state [])
    (cover : ∀ n ∉ cells, source.state.cells n = none) (demand : Demand) (answer : Result Atom demand) :
    LiveRegistry.theory.Step (PeTTaOccurrenceSlots.constructorSource caller bindings head written) source ∧
    (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source) demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
          fuel (fun _ => true) choices (.run capacity (single (PeTTaLiveOnTheStep.configurationCode source cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) :=
  ⟨(PeTTaLiveOnTheStep.slot_constructor_iff caller bindings head written layout fields source lowered ordinary).mpr handoff,
    compiled_reports_iff known source cells empty cover demand answer⟩

theorem entered_named_arguments_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    (caller source : Eval.Configuration) (bindings : Subst) (head : String) (written : List Atom)
    (layout : List String) (fields : List PeTTaOccurrenceSlots.SlotTerm)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (ordinary : head ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"])
    (notIntrinsic : StdLib.known head = false)
    (handoff : PeTTaOccurrenceSlots.enterNamedArguments (PeTTaExecution.programAt caller.state.core)
      caller bindings head written layout fields = some source)
    (cells : List String) (empty : NamedSpaces.Store.EmptyTail source.state [])
    (cover : ∀ n ∉ cells, source.state.cells n = none) (demand : Demand) (answer : Result Atom demand) :
    LiveRegistry.theory.Step (PeTTaOccurrenceSlots.constructorSource caller bindings head written) source ∧
    (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source) demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
          fuel (fun _ => true) choices (.run capacity (single (PeTTaLiveOnTheStep.configurationCode source cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) :=
  reached_site_reports_iff known _ source
    (.namedArguments caller bindings head written layout fields lowered ordinary notIntrinsic)
    handoff cells empty cover demand answer

section UncheckedOperands

open Mettapedia.Machines.OrderedProtocol (Kernel execute)
open PeTTaOccurrenceSlots (SlotTerm capture force lower)
open CallGuardOptimization (Signature demand)
open TypedCallLowering (Action Services)

variable {Local World Fault Pause Observation : Type}

/-- Read authored operand syntax by position. Its evaluator receives the
world and local state at the scheduled visit, through its kernel. -/
def authoredOperandServices (arguments : List Atom)
    (operand : Nat → Atom → Kernel Local World Fault Pause Observation)
    (services : Services Local World Fault Pause Observation) :
    Services Local World Fault Pause Observation
  | .translate position =>
      (arguments[position - 1]?).elim (services (.translate position)) (operand position)
  | action => services action

/-- The entered signature is selected before any operand runs. The runner
keeps that selection through subsequent effects and passes the reached
world to each operand and to the ordinary call body. -/
def uncheckedOperandKernel (layout : List String) (fields : List SlotTerm) (family : List Signature)
    (operand : Nat → Atom → Kernel Local World Fault Pause Observation)
    (services : Services Local World Fault Pause Observation) :
    Option (Kernel Local World Fault Pause Observation) := do
  let [signature] := family | none
  let arguments ← force.forceArgs (capture layout (Subst.lookup [])) fields
  if signature.domains.length == arguments.length &&
      signature.domains.all (fun formal => demand formal == .translate) &&
      demand signature.codomain == .translate then
    let actions := (List.range' 1 arguments.length).map Action.translate
    some (execute (authoredOperandServices arguments operand services)
      (.activate signature :: (actions ++ [.body false, .publish])))
  else none

theorem uncheckedOperandKernel_exact (layout : List String) (written : List Atom)
    (fields : List SlotTerm) (signature : Signature)
    (operand : Nat → Atom → Kernel Local World Fault Pause Observation)
    (services : Services Local World Fault Pause Observation)
    (lowered : lower.lowerArgs layout written = some fields)
    (arity : signature.domains.length = written.length)
    (inputs : ∀ formal ∈ signature.domains, demand formal = .translate)
    (output : demand signature.codomain = .translate) :
    uncheckedOperandKernel layout fields [signature] operand services =
      some (TypedCallLowering.sourceCall (authoredOperandServices written operand services) false signature) := by
  have authored := PeTTaOccurrenceSlots.force_lower.force_lowerArgs layout [] written fields lowered
  rw [Mettapedia.Languages.ProcessCalculi.MORK.applySubst_nil.applySubstList_nil] at authored
  have translates : signature.domains.all (fun formal => demand formal == .translate) = true :=
    List.all_eq_true.mpr (fun formal belongs => by simp [inputs formal belongs])
  unfold uncheckedOperandKernel
  rw [authored]
  change (if signature.domains.length == written.length &&
      signature.domains.all (fun formal => demand formal == .translate) &&
      demand signature.codomain == .translate then
    some (execute (authoredOperandServices written operand services)
      (.activate signature :: ((List.range' 1 written.length).map Action.translate ++ [.body false, .publish])))
    else none) = _
  rw [← arity, beq_self_eq_true, translates, output]
  exact congrArg some (TypedCallLowering.uncheckedCall_exact _ signature inputs output)

theorem uncheckedOperandKernel_rejects_raw (field : SlotTerm) (layout : List String)
    (operand : Nat → Atom → Kernel Local World Fault Pause Observation)
    (services : Services Local World Fault Pause Observation) :
    uncheckedOperandKernel layout [field] [⟨[.symbol "Atom"], .symbol "%Undefined%"⟩] operand services =
      none := by
  unfold uncheckedOperandKernel
  cases force.forceArgs (capture layout (Subst.lookup [])) [field] <;> simp [demand, formalArgumentIsRaw]

abbrev DemandTrace := Bool × List Nat

def recordOperand (position : Nat) (_ : Atom) :
    Kernel Unit DemandTrace Unit Unit DemandTrace :=
  fun localState success pending _ _ _ world =>
    success localState pending (world.1 || position == 1, world.2 ++ [position])

def observeDemandTrace (kernel : Kernel Unit DemandTrace Unit Unit DemandTrace) : DemandTrace :=
  kernel () (fun _ _ world => world) id id (fun _ => id) (fun _ => id) (false, [])

/-- The first operand replaces the demand. Its entered continuation visits
the second operand once and leaves the replacement visible. -/
theorem entered_unchecked_visits_after_write :
    (uncheckedOperandKernel [] [.literal (.symbol "change"), .literal (.symbol "after")]
      [⟨[.symbol "%Undefined%", .symbol "%Undefined%"], .symbol "%Undefined%"⟩]
      recordOperand (fun _ => Mettapedia.Machines.OrderedProtocol.done)).map observeDemandTrace =
      some (true, [1, 2]) := rfl

end UncheckedOperands

/-- Read the settled batch from a completed unifying execution. Timed
observations use the source step protocol, including its silent debits. -/
def settledUnifying (demand : Demand) (outcome : Unifying.Outcome) : Option (Result Atom demand) :=
  if demand = .timed then none else
    match outcome with
    | .complete _ answers _ _ => some (observe demand [answers])
    | .exhausted _ | .fault _ _ => none

namespace BoundLetOperands

open Mettapedia.Languages.MeTTa.PeTTa.Unifying
open PeTTaCompiledEquationEntry (OpenArguments prepareOpenArguments)

/-- The binder owns its frontier. Each surviving alternative lends its
reached binding version to the already prepared operand reads. -/
def enter {layout : List String} {written : List Atom} (plan : OpenArguments layout written)
    (pattern : Atom) : List Answer → Option (List (List Atom))
  | [] => some []
  | answer :: rest => do
      let others ← enter plan pattern rest
      match unifyBinding answer.bindings pattern answer.value with
      | .ok bound =>
          let values ← plan.read (.shared (.root bound.lookup))
          some (values :: others)
      | .clash => some others
      | .exhausted => none

def demanded (written : List Atom) : Control → List Atom
  | .evaluate bindings _ => written.map (resolve bindings)
  | _ => []

theorem enter_exact {layout : List String} {written : List Atom} (plan : OpenArguments layout written)
    (pattern body : Atom) (answers : List Answer) :
    enter plan pattern answers = (bindAnswers pattern body answers).map (List.map (demanded written)) := by
  induction answers with
  | nil => rfl
  | cons answer rest ih =>
      simp only [enter, bindAnswers, ih]
      cases bindAnswers pattern body rest <;>
        cases unifyBinding answer.bindings pattern answer.value <;> simp [demanded]
      rename_i controls bound
      rw [plan.read_exact (.shared (.root bound.lookup)) bound rfl]
      rfl

/-- Successful refinements are additional information to the capture. A
suspended sibling will still read its own version when it resumes. -/
theorem read_reached {layout : List String} {written : List Atom} (plan : OpenArguments layout written)
    (answer : Answer) (pattern : Atom) (bound : Subst) (captured : BindingVersions.Image)
    (valid : Idempotent answer.bindings) (kept : captured.denote = answer.bindings.lookup)
    (matched : unifyBinding answer.bindings pattern answer.value = .ok bound) :
    plan.read (.shared (.root bound.lookup)) =
      (plan.read captured).map (List.map (resolve bound)) := by
  exact plan.read_after_refinement _ bound captured _ kept rfl
    (unifyBinding_refines answer.bindings bound pattern answer.value valid matched).2

private def slots : Subst := [("slot", .var "caller")]
private def values : List Answer := [⟨.symbol "A", slots⟩, ⟨.symbol "B", slots⟩, ⟨.symbol "A", slots⟩]

example : (prepareOpenArguments ["slot"] [.var "slot"]).bind (fun plan =>
    enter plan (.var "slot") values) = some [[.symbol "A"], [.symbol "B"], [.symbol "A"]] := rfl

example : (prepareOpenArguments ["slot"] [.var "slot"]).bind (fun plan =>
    plan.read (.shared (.root slots.lookup))) = some [.var "caller"] := rfl

end BoundLetOperands

/-- The selected result rejoins the same receiver after its source debit.
Any subsequent answer, effect, refusal, or fuel cut uses that continuation. -/
theorem fresh_equation_result_reports {equation : SpaceSemantics.Equation}
    (code : PeTTaLiveOnTheStep.FreshEquationResult.Code equation)
    (caller : Unifying.Configuration) (bindings : Subst) (use fuel : Nat) (demand : Demand)
    (fresh : bindings.lookup (Unifying.freshName use code.name) = none) :
    let registry := PeTTaExecution.programAt caller.state.core
    settledUnifying demand (Unifying.run registry (fuel + 1)
      (PeTTaLiveOnTheStep.FreshEquationResult.source caller bindings use equation)) =
    settledUnifying demand (Unifying.run registry fuel (code.publish caller bindings use)) :=
  congrArg (settledUnifying demand) (code.run_exact _ caller bindings use fuel fresh)

/-- A staged materialized inventory supplies the absence premise at the
private write. Escaping that write keeps the reached caller's bindings,
and reporting still starts behind the same binder debit. -/
theorem staged_private_slot_reports (caller : Unifying.Configuration) (bindings : Subst)
    (region : BindingVersions.ExclusiveRegion) (slots : Array Atom) (input : Nat)
    (key : String) (value body : Atom) (fuel : Nat) (demand : Demand)
    (aligned : region.denote = bindings.lookup)
    (ready : slots[input]? = some (Unifying.resolve bindings value))
    (fresh : Unifying.FreshLocal key bindings)
    (decode : String → Option PeTTaLiveOnTheStep.MaterializedSupport.Coordinate)
    (frame slot : Nat) (support : List PeTTaLiveOnTheStep.MaterializedSupport.Coordinate)
    (destination : decode key = some (frame, slot))
    (staged : PeTTaLiveOnTheStep.MaterializedSupport.stage decode frame value = some support) :
    let registry := PeTTaExecution.programAt caller.state.core
    let extended := (key, Unifying.resolve bindings value) :: bindings
    ∃ entered, PeTTaLiveOnTheStep.writePrivateSlot region slots input key = some entered ∧
      (BindingVersions.Image.exclusive entered).escape.denote = Subst.lookup extended ∧
      settledUnifying demand (Unifying.run registry (fuel + 1)
        { caller with control := .returned [⟨value, bindings⟩], frames := .bind (.var key) body :: caller.frames }) =
      settledUnifying demand (Unifying.run registry fuel
        { caller with control := .sequence [.evaluate extended body] [] }) := by
  obtain ⟨entered, write, published, run⟩ := PeTTaLiveOnTheStep.writePrivateSlot_handoff
    caller bindings region slots input key value body fuel aligned ready fresh
    (PeTTaLiveOnTheStep.MaterializedSupport.stage_avoids_destination decode frame value support
      key slot destination staged)
  exact ⟨entered, write, published, congrArg (settledUnifying demand) run⟩

/-- Root observation runs behind the same branch frame and charges its one
source debit. The equality includes the pending or fault configuration. -/
theorem reached_condition_run (caller : Unifying.Configuration)
    (answers : List Unifying.Answer) (yes no : Atom) (fuel : Nat) :
    let registry := PeTTaExecution.programAt caller.state.core
    Unifying.run registry fuel (PeTTaLiveOnTheStep.ReachedOperands.resumeCondition caller answers yes no) =
      Unifying.run registry (fuel + 1)
        (PeTTaLiveOnTheStep.ReachedOperands.conditionSource caller answers yes no) := by
  dsimp only
  exact (Unifying.run_succ_of_step _ _ _ _ (PeTTaLiveOnTheStep.ReachedOperands.resumeCondition_step
    (PeTTaExecution.programAt caller.state.core) caller answers yes no)).symm

/-- The ready packet is used once in the store and substitution in which
its roots were read. Both successful entry and exhaustion retain the
ordinary evaluator's ordered, fuelled observation. -/
theorem borrowed_roots_reports (caller : Unifying.Configuration) (bindings : Subst)
    (valid : Unifying.Idempotent bindings) (target : Eval.Target) (fields : List Atom)
    (index fuel : Nat) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    settledUnifying demand
        (PeTTaLiveOnTheStep.ReachedOperands.runBorrowedRoots registry caller bindings target fields index fuel) =
      settledUnifying demand
        (Unifying.run registry fuel { caller with control := .arguments bindings target [] fields index }) :=
  congrArg (settledUnifying demand)
    (PeTTaLiveOnTheStep.ReachedOperands.runBorrowedRoots_exact _ caller bindings valid target fields index fuel)

open PeTTaOccurrenceSlots (SlotTerm lower) in
/-- Cons lets the ordinary continuation consume each answer of its first
operand. Any reads or effects in the second occur in the reached state. -/
theorem entered_cons_reports (caller : Unifying.Configuration) (bindings : Subst)
    (layout : List String) (fields : List SlotTerm) (head tail : Atom) (fuel : Nat)
    (lowered : lower.lowerArgs layout [head, tail] = some fields) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (PeTTaLiveOnTheStep.ReachedOperands.enterConsOperands caller bindings layout fields).bind
        (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
      settledUnifying demand (Unifying.run registry (fuel + 1)
        { caller with control := .evaluate bindings (.expression [.symbol "cons-atom", head, tail]) }) := by
  dsimp only
  have exactRun := PeTTaLiveOnTheStep.ReachedOperands.enterConsOperands_run
    caller bindings layout fields head tail fuel lowered
  calc
    _ = ((PeTTaLiveOnTheStep.ReachedOperands.enterConsOperands caller bindings layout fields).map
          (Unifying.run (PeTTaExecution.programAt caller.state.core) fuel)).bind (settledUnifying demand) := by
      cases PeTTaLiveOnTheStep.ReachedOperands.enterConsOperands caller bindings layout fields <;> rfl
    _ = _ := by rw [exactRun]; rfl

/-- A completed passive application gives the caller its data value under
the same capture. It spends the ordinary application's source debit. -/
theorem reached_data_application_run (caller : Unifying.Configuration) (bindings : Subst)
    (writtenHead : Atom) (writtenArgs head args : List Atom) (fuel : Nat)
    (ready : PeTTaLiveOnTheStep.ReachedOperands.readyFields bindings (writtenHead :: writtenArgs) =
      some (.expression head :: args)) (passive : Unifying.partial? (.expression head) = none) :
    let registry := PeTTaExecution.programAt caller.state.core
    Unifying.run registry fuel
        { caller with control := .returned [⟨.expression (.expression head :: args), bindings⟩] } =
      Unifying.run registry (fuel + 1)
        { caller with control := .dynamic bindings writtenHead writtenArgs } := by
  dsimp only
  exact (Unifying.run_succ_of_step _ _ _ _
    (PeTTaLiveOnTheStep.ReachedOperands.readyExpressionApplication_step
      (PeTTaExecution.programAt caller.state.core) caller bindings writtenHead writtenArgs head args ready passive)).symm

/-- The direct body dispatch and the ordinary ready continuation start the
same search in the reached store, after charging the source's dispatch. -/
theorem ready_body_reports (caller : Unifying.Configuration) (bindings : Subst)
    (head : String) (written : List Atom) (layout : List String)
    (fields : List PeTTaOccurrenceSlots.SlotTerm)
    (plan : (values : List Atom) → PeTTaOpenHeadSlots.HeadPlan bindings values)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (valid : Unifying.Idempotent bindings) (named : Eval.ioHead head = false)
    (notRemove : head ≠ "remove-atom") (notMatch : head ≠ "match")
    (notNative : StdLib.known head = false)
    (entered : written.length ∈ Eval.arities (Unifying.codeRegistry
      (PeTTaExecution.programAt caller.state.core) caller.privateCode) head)
    (fuel : Nat) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (PeTTaOpenHeadSlots.enterReadyBody caller bindings head layout fields plan).bind
      (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
    settledUnifying demand (Unifying.run registry (fuel + 1)
      (PeTTaOpenHeadSlots.readyBodySource caller bindings head written)) := by
  dsimp only
  rw [PeTTaOpenHeadSlots.enterReadyBody_run (PeTTaExecution.programAt caller.state.core)
    caller bindings head written layout fields plan lowered valid named notRemove notMatch notNative entered fuel]
  cases PeTTaOpenHeadSlots.enterReadyBody caller bindings head layout fields plan <;>
    simp [settledUnifying]

/-- Joining the prepared symbol comparison to its branch preserves the
settled observation of the reached continuation and both source debits. -/
theorem prepared_symbol_comparison_reports (caller : Unifying.Configuration)
    (bindings : Subst) (value expected : String) (yes no : Atom) (fuel : Nat) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (PeTTaOpenHeadSlots.enterSymbolBranch caller bindings (.symbol value) (.symbol expected) yes no).bind
      (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
    settledUnifying demand (Unifying.run registry (fuel + 2)
      (PeTTaOpenHeadSlots.equalitySource caller bindings value expected yes no)) := by
  dsimp only
  rw [PeTTaOpenHeadSlots.enterSymbolBranch_run (PeTTaExecution.programAt caller.state.core)]
  cases PeTTaOpenHeadSlots.enterSymbolBranch caller bindings (.symbol value) (.symbol expected) yes no <;>
    simp [settledUnifying]

/-- Passive operands keep the ready application's dispatch continuation.
The observation uses the same run after charging the source visits. -/
theorem ready_application_reports (caller : Unifying.Configuration) (bindings : Subst)
    (layout : List String) (fields : List PeTTaOccurrenceSlots.SlotTerm)
    (name : String) (first : Atom) (rest : List Atom) (fuel : Nat)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout (.var name :: first :: rest) = some fields)
    (ready : PeTTaOccurrenceSlots.readyApplicationHead (Unifying.resolve bindings (.var name)) = true)
    (passive : ∀ argument ∈ first :: rest, Eval.passiveArgument argument = true)
    (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (PeTTaOccurrenceSlots.enterReadyApplication caller bindings layout fields).bind
      (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
    settledUnifying demand (Unifying.run registry (fuel + 4 * (rest.length + 2) + 1)
      { caller with control := .evaluate bindings (.expression (.var name :: first :: rest)) }) := by
  dsimp only
  have exactRun := PeTTaOccurrenceSlots.enterReadyApplication_run
    (PeTTaExecution.programAt caller.state.core) caller bindings layout fields name first rest fuel
    lowered ready passive
  calc
    _ = ((PeTTaOccurrenceSlots.enterReadyApplication caller bindings layout fields).map
          (Unifying.run (PeTTaExecution.programAt caller.state.core) fuel)).bind (settledUnifying demand) := by
      cases PeTTaOccurrenceSlots.enterReadyApplication caller bindings layout fields <;> rfl
    _ = _ := by rw [exactRun]; rfl

/-- The entered lexical operand resumes in the reached store with the
same head retained by the source evaluator. Its remaining work is live. -/
theorem lexical_unary_operand_reports (caller : Unifying.Configuration) (bindings : Subst)
    (layout : List String) (head : PeTTaOccurrenceSlots.SlotTerm) (name : String)
    (operand : Atom) (fuel : Nat)
    (lowered : PeTTaOccurrenceSlots.lower layout (.var name) = some head)
    (pair : PeTTaOccurrenceSlots.lexicalPairHead (Unifying.resolve bindings (.var name)) = true)
    (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (PeTTaOccurrenceSlots.enterLexicalUnaryOperand caller bindings layout head operand).bind
      (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
    settledUnifying demand (Unifying.run registry (fuel + 6)
      (PeTTaOccurrenceSlots.lexicalUnarySource caller bindings name operand)) := by
  dsimp only
  have exactRun := PeTTaLiveOnTheStep.lexical_unary_live_run
    caller bindings layout head name operand fuel lowered pair
  calc
    _ = ((PeTTaOccurrenceSlots.enterLexicalUnaryOperand caller bindings layout head operand).map
          (Unifying.run (PeTTaExecution.programAt caller.state.core) fuel)).bind (settledUnifying demand) := by
      cases PeTTaOccurrenceSlots.enterLexicalUnaryOperand caller bindings layout head operand <;> rfl
    _ = _ := by rw [exactRun]; rfl

/-- Publishing the selected region retains answer order and duplicates.
An unfinished or faulted branch cannot report absence. -/
theorem integerBranch_reports (operation : PeTTaOccurrenceSlots.ReadyInteger.Operation)
    (slots : Array Atom) (left right index fuel : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (writtenLeft writtenRight yes no : Atom) (lhs rhs : Int)
    (readLeft : slots[left]? = some (.grounded (.int lhs)))
    (readRight : slots[right]? = some (.grounded (.int rhs)))
    (valueLeft : Unifying.resolve bindings writtenLeft = .grounded (.int lhs))
    (valueRight : Unifying.resolve bindings writtenRight = .grounded (.int rhs))
    (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (PeTTaLiveOnTheStep.integerBranch operation slots left right caller bindings yes no).bind
      (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
      settledUnifying demand (Unifying.run registry (fuel + 2) { caller with
        control := .arguments bindings (.function operation.head) [] [writtenLeft, writtenRight] index
        frames := .branch yes no :: caller.frames }) := by
  dsimp only
  have exactOutcome := PeTTaLiveOnTheStep.integerBranch_run operation slots left right index fuel
    caller bindings writtenLeft writtenRight yes no lhs rhs readLeft readRight valueLeft valueRight
  calc
    _ = ((PeTTaLiveOnTheStep.integerBranch operation slots left right caller bindings yes no).map
          (Unifying.run (PeTTaExecution.programAt caller.state.core) fuel)).bind (settledUnifying demand) := by
      cases PeTTaLiveOnTheStep.integerBranch operation slots left right caller bindings yes no <;> rfl
    _ = _ := by rw [exactOutcome]; rfl

/-- The entered prefix retains the actual destination and older work.
The match is the second source step, before any constructor field runs. -/
theorem constructor_destination_prefix {Context : Type} (registry : SpaceSemantics.Program)
    (caller : EagerDFS.Destination.Cursor Context) (head : String) (fields : List Atom)
    (destination : Atom) (older : List EagerDFS.Destination.Goal)
    (atGoal : caller.control.goals = .evaluate (.expression (.symbol head :: fields)) destination :: older)
    (ordinary : EagerDFS.Destination.Source.lexicalForm (.expression (.symbol head :: fields)) = false)
    (unscoped : EagerDFS.Destination.Source.scopedForm (.expression (.symbol head :: fields)) = false)
    (data : EagerDFS.Destination.callable registry head = false) :
    let source := EagerDFS.Destination.machine .relational registry
    (source.step caller).bind (fun action =>
      match action with
      | .silent reached => source.step reached
      | _ => none) =
      some (PeTTaLiveOnTheStep.ConstructorDestination.meetShape caller head fields destination older) := by
  dsimp only
  rw [PeTTaLiveOnTheStep.ConstructorDestination.enter_step registry caller head fields destination older
    atGoal ordinary unscoped data]
  exact PeTTaLiveOnTheStep.ConstructorDestination.meetShape_step registry caller head fields destination older

/-- Groundness licenses reading the existing operand directly. Permissions,
answer observations, and any remaining fuel are the reached caller's. -/
theorem reached_closed_metatype_reports (permitted : Bool) (slots : Array Atom)
    (input index fuel : Nat) (caller : Unifying.Configuration) (bindings : Subst)
    (value : Atom) (closed : Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom value = true)
    (ready : slots[input]? = some value) (demand : Demand) :
    settledUnifying demand (PeTTaLiveOnTheStep.ReachedMetatype.run permitted slots input index
        caller bindings value fuel) =
      settledUnifying demand (Unifying.run (PeTTaExecution.programAt caller.state.core) fuel
        (PeTTaLiveOnTheStep.ReachedMetatype.source caller bindings value index)) :=
  congrArg (settledUnifying demand) (PeTTaLiveOnTheStep.ReachedMetatype.run_closed
    permitted slots input index caller bindings value fuel closed ready)

theorem metatypeBranch_reports (slots : Array Atom) (input index fuel : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (tag : String) (metatypeFirst : Bool) (operand yes no : Atom)
    (ready : slots[input]? = some (Unifying.resolve bindings operand)) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (PeTTaLiveOnTheStep.metatypeBranch slots input caller bindings tag metatypeFirst yes no).bind
      (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
    settledUnifying demand (Unifying.run registry (fuel + if metatypeFirst then 13 else 7)
      (PeTTaLiveOnTheStep.metatypeBranchSource caller bindings operand index tag metatypeFirst yes no)) := by
  dsimp only
  have agreement := PeTTaLiveOnTheStep.metatypeBranch_run slots input index fuel caller bindings
    tag metatypeFirst operand yes no ready
  calc
    _ = ((PeTTaLiveOnTheStep.metatypeBranch slots input caller bindings tag metatypeFirst yes no).map
          (Unifying.run (PeTTaExecution.programAt caller.state.core) fuel)).bind (settledUnifying demand) := by
      cases PeTTaLiveOnTheStep.metatypeBranch slots input caller bindings tag metatypeFirst yes no <;> rfl
    _ = _ := by rw [agreement]; rfl

theorem nativeMetatypeBranch_reports (test : PeTTaLiveOnTheStep.NativeMetatype.Test)
    (slots : Array Atom) (input index fuel : Nat) (caller : Unifying.Configuration) (bindings : Subst)
    (operand yes no : Atom) (ready : slots[input]? = some (Unifying.resolve bindings operand))
    (ordinary : PeTTaOccurrenceSlots.ReadySequence.ordinaryResult (Unifying.resolve bindings operand) =
      some (Unifying.resolve bindings operand)) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (PeTTaLiveOnTheStep.NativeMetatype.branch test slots input caller bindings yes no).bind
      (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
    settledUnifying demand (Unifying.run registry (fuel + 13)
      (PeTTaLiveOnTheStep.metatypeBranchSource caller bindings operand index test.name true yes no)) := by
  rw [PeTTaLiveOnTheStep.NativeMetatype.branch_exact test slots input caller bindings _ yes no ready ordinary]
  exact metatypeBranch_reports slots input index fuel caller bindings test.name true operand yes no ready demand

open PeTTaOccurrenceSlots.ReadySequence in
theorem readySequenceSize_reports (slots : Array Atom) (input index fuel : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) (written : Atom) (items : List Atom)
    (ready : slots[input]? = some (.expression items))
    (resolved : Unifying.resolve bindings written = .expression items) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (enter .size slots input caller bindings).bind
      (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
    settledUnifying demand (Unifying.run registry (fuel + 1) { caller with
      control := .arguments bindings (.function "size-atom") [] [written] index }) := by
  dsimp only
  have exactRun := PeTTaLiveOnTheStep.readySequenceSize_run
    slots input index fuel caller bindings written items ready resolved
  calc
    _ = ((enter .size slots input caller bindings).map
          (Unifying.run (PeTTaExecution.programAt caller.state.core) fuel)).bind (settledUnifying demand) := by
      cases enter .size slots input caller bindings <;> rfl
    _ = _ := by rw [exactRun]; rfl

open Mettapedia.Machines.TIsa.PreparedSequenceViews (View encode) in
open PeTTaLiveOnTheStep.PackedSequence in
theorem packedSequenceSize_reports (heap : Nat → List Atom) (view : View) (index fuel : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) (written : Atom)
    (resolved : Unifying.resolve bindings written = .expression (fields heap (encode view))) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (enter .size heap view caller bindings).bind (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
      settledUnifying demand (Unifying.run registry (fuel + 1) { caller with
        control := .arguments bindings (.function "size-atom") [] [written] index }) := by
  have fits (different : PeTTaOccurrenceSlots.ReadySequence.Operation.size = .tail) :
      view.start.val + 1 < 2^29 := by cases different
  rw [handoff .size heap view caller bindings fits]
  exact readySequenceSize_reports _ 0 index fuel caller bindings written _ rfl resolved demand

open Mettapedia.Machines.TIsa.PreparedHeadViews (borrow) in
open PeTTaLiveOnTheStep.BorrowedHead in
theorem borrowedHeadSize_reports (owner : Fin (2^32)) (first second : Atom) (rest : List Atom)
    (fits : rest.length + 2 < 2^32) (index fuel : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (written : Atom)
    (resolved : Unifying.resolve bindings written = .expression (first :: second :: rest)) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    (enter .size (borrow owner first second rest fits) caller bindings).bind
      (fun state => settledUnifying demand (Unifying.run registry fuel state)) =
    settledUnifying demand (Unifying.run registry (fuel + 1) { caller with
      control := .arguments bindings (.function "size-atom") [] [written] index }) := by
  rw [handoff .size (by intro impossible; cases impossible) owner first second rest fits caller bindings]
  exact readySequenceSize_reports _ 0 index fuel caller bindings written _ rfl resolved demand

theorem exhausted_unifying_keeps_absence_pending (caller : Unifying.Configuration) :
    settledUnifying .absence (.exhausted caller) = none := rfl

/-- An ordinary hole of entered code publishes under the same demand as
the authored body. Its caller supplies the reached store and its retained
frames, including every effect already committed by the prefix. -/
theorem reopened_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    (caller : Eval.Configuration) (bindings : Subst) (body : Atom)
    (layout : List String) (code : PeTTaOccurrenceSlots.SlotTerm)
    (lowered : PeTTaOccurrenceSlots.lower layout body = some code)
    (cells : List String) (empty : NamedSpaces.Store.EmptyTail caller.state [])
    (cover : ∀ n, n ∉ cells → caller.state.cells n = none) (demand : Demand) (answer : Result Atom demand) :
    let source := { caller with control := .evaluate bindings body }
    ∃ entered,
      PeTTaOccurrenceSlots.reopen layout code caller bindings = some entered ∧
      (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source)
        demand answer ↔
        ∃ capacity fuel choices,
          let packet := FiringSchedule.follow
            (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
            fuel (fun _ => true) choices (.run capacity (single (PeTTaLiveOnTheStep.configurationCode entered cells)))
          FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) := by
  exact ⟨_, PeTTaOccurrenceSlots.reopen_lower layout body code caller bindings lowered,
    compiled_reports_iff known { caller with control := .evaluate bindings body }
      cells empty cover demand answer⟩

namespace HostSlotReadback

open PeTTaOccurrenceSlots (SlotTerm)
open PeTTaLiveOnTheStep.HostSlotReadback (Packet emit reference)
open EagerDFS.Destination (Cursor machine)

/-- The host receives the same goal, receiver and private-cell inventory at
every budget. The cursor carries the reached world and its older requests
into both runs. -/
theorem run_exact {Context : Type} (caller : Cursor Context) (registry : SpaceSemantics.Program)
    (fuel : Nat) (slots : Array Atom) (bindings : Subst) (owned : String → Bool)
    (goal receiver : SlotTerm) :
    let run (packet : Packet) :=
      let pending := EagerDFS.Destination.Goal.evaluate packet.goal packet.receiver :: caller.control.goals
      let entered := { caller with control := { caller.control with goals := pending } }
      (packet.cells, (machine .relational registry).run fuel entered)
    (emit slots bindings owned goal receiver).map run =
      (reference slots bindings owned goal receiver).map run := by
  dsimp only
  rw [PeTTaLiveOnTheStep.HostSlotReadback.export_exact]

/-- Sharing images during packet preparation preserves the entered world,
older requests, and the same budgeted host run. -/
theorem run_with_images_exact {Context : Type} (caller : Cursor Context) (registry : SpaceSemantics.Program)
    (fuel : Nat) (slots : Array Atom) (bindings : Subst) (owned : String → Bool)
    (sources : Nat → SlotTerm) (goal receiver : Nat) :
    let run (packet : Packet) :=
      let pending := EagerDFS.Destination.Goal.evaluate packet.goal packet.receiver :: caller.control.goals
      let entered := { caller with control := { caller.control with goals := pending } }
      (packet.cells, (machine .relational registry).run fuel entered)
    (PeTTaLiveOnTheStep.HostSlotReadback.emitWithImages slots bindings owned sources goal receiver).map run =
      (reference slots bindings owned (sources goal) (sources receiver)).map run := by
  dsimp only
  rw [PeTTaLiveOnTheStep.HostSlotReadback.emitWithImages_exact]
  exact run_exact caller registry fuel slots bindings owned (sources goal) (sources receiver)

end HostSlotReadback

namespace LiveBindingHandoff

open EagerDFS.Destination (Cursor machine)
open PeTTaOccurrenceSlots (SlotTerm lower)
open PeTTaLiveOnTheStep.LiveBindingHandoff (enter source)

/-- The handed-off schedule spends one authored transition. At any remaining
budget it has the same pending cursor, requests or completed observations as
the relational destination machine of the source occurrence. -/
theorem run_exact {Context : Type} (caller : Cursor Context) (bindings : Subst)
    (pattern producer body receiver : Atom) (registry : SpaceSemantics.Program)
    (layout : List String) (code : SlotTerm) (fuel : Nat)
    (lowered : lower layout (.expression [.symbol "let", pattern, producer, body]) = some code) :
    (enter layout code caller bindings receiver registry).map
      (fun entered => (machine .relational registry).run fuel entered) =
    some ((machine .relational registry).run (fuel + 1) (source caller bindings pattern producer body receiver)) := by
  have step := PeTTaLiveOnTheStep.LiveBindingHandoff.enter_exact
    caller bindings pattern producer body receiver registry layout code lowered
  cases opened : enter layout code caller bindings receiver registry with
  | none => simp [opened, source, machine] at step
  | some entered =>
      have moved : (machine .relational registry).step
          (source caller bindings pattern producer body receiver) = some (.silent entered) := by
        simpa only [opened, Option.map_some] using step.symm
      exact congrArg some
        ((machine .relational registry).run_succ_silent (fuel := fuel) moved).symm

/-- A retained binding sequence reaches the ordinary nested-let continuation
with the same lexical bindings, output log, store, and older frames. -/
theorem reopen_star_exact (caller : Eval.Configuration) (bindings : Subst)
    (pairs : List Atom) (body nested : Atom)
    (layout : List String) (code : SlotTerm)
    (lowered : lower layout (.expression [.symbol "let*", .expression pairs, body]) = some code)
    (expanded : Eval.nestedLets pairs body = some nested) :
    (PeTTaOccurrenceSlots.reopen layout code caller bindings).bind LiveRegistry.step =
      some { caller with control := .evaluate bindings nested } := by
  rw [PeTTaOccurrenceSlots.reopen_lower _ _ _ _ _ lowered, Option.bind_some, LiveRegistry.step_eq_indexed]
  simp [Eval.step, expanded]

end LiveBindingHandoff

def application (key : AskKey Nat Tm Bindings) : Bool :=
  key.condition.name == labelCode "petta-application"

-- The entered fixture supplies a finite, fixed service at every reached
-- store, so its earlier asks can also be partially evaluated.
def knownLookup (_ : AskKey Nat Tm Bindings) : Bool := true

def runLookup (rules : List Rule) : FiringSchedule.Packet Nat Tm Expr Bindings :=
  FiringSchedule.follow (EnteredAsks.poll matcher (answers enumeration) rules knownLookup)
    512 (fun _ => true) (List.replicate 6 .publish) (.run 6 (storeAt 0 call))

def applicationPrepared (rules : List Rule) : Bool :=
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

/-- Report from the boundary of any certified source segment, including a
retained binding or case continuation after a live producer returns. -/
theorem resumed_prefix_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    {before : Eval.Configuration} {fuel : Nat}
    (driven : Mettapedia.Machines.Specialization.Driving.Prefix
      PeTTaSourceSpecialization.sourceCore before fuel)
    (cells : List String) (empty : NamedSpaces.Store.EmptyTail driven.target.state [])
    (cover : ∀ n, n ∉ cells → driven.target.state.cells n = none) (demand : Demand) (answer : Result Atom demand) :
    LiveRegistry.theory.MultiStep before driven.target ∧
    (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit driven.target)
      demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow
          (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
          fuel (fun _ => true) choices
          (.run capacity (single (PeTTaLiveOnTheStep.configurationCode driven.target cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) :=
  ⟨PeTTaSourceSpecialization.prefix_reaches driven,
    compiled_reports_iff known driven.target cells empty cover demand answer⟩

/-- The entered Transform evaluator reports from the actual handoff reached
by the source-directed compiler. The certificate retains all source frames
and therefore permits an arbitrary demand on the resumed computation. -/
theorem specialized_prefix_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    {layout : List String} {written : Atom} (code : PeTTaSourceSpecialization.Code layout written)
    (caller source : Eval.Configuration) (bindings : Subst) (fuel : Nat)
    (handoff : (code.enter caller bindings fuel).target = source)
    (cells : List String) (empty : NamedSpaces.Store.EmptyTail source.state [])
    (cover : ∀ n, n ∉ cells → source.state.cells n = none) (demand : Demand) (answer : Result Atom demand) :
    LiveRegistry.theory.MultiStep { caller with control := .evaluate bindings written } source ∧
    (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source) demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow
          (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
          fuel (fun _ => true) choices (.run capacity (single (PeTTaLiveOnTheStep.configurationCode source cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) := by
  subst source
  exact resumed_prefix_reports_iff known (code.enter caller bindings fuel) cells empty cover demand answer

/-- The entered evaluator reports from the live continuation reached after
the bounded sequence of branch observations. -/
theorem specialized_branches_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    {layout : List String} {written : Atom} (code : PeTTaSourceSpecialization.Code layout written)
    (caller : Eval.Configuration) (bindings : Subst) (rounds fuel : Nat)
    (cells : List String) (empty : NamedSpaces.Store.EmptyTail caller.state [])
    (cover : ∀ n, n ∉ cells → caller.state.cells n = none) (demand : Demand) (answer : Result Atom demand) :
    let driven := code.enterBranches caller bindings rounds fuel
    LiveRegistry.theory.MultiStep { caller with control := .evaluate bindings written } driven.target ∧
    (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit driven.target)
      demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow
          (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
          fuel (fun _ => true) choices
          (.run capacity (single (PeTTaLiveOnTheStep.configurationCode driven.target cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) := by
  have world := (PeTTaLiveOnTheStep.specialized_branches_exact code caller bindings rounds fuel).2.2.1
  exact resumed_prefix_reports_iff known (code.enterBranches caller bindings rounds fuel) cells
    (world.symm ▸ empty) (world.symm ▸ cover) demand answer

/-- The entered evaluator reports from the reached boundary, carrying the
state left by the ordinary lexical producer and the selected body prefix. -/
theorem specialized_producer_sequence_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    {written : Atom} (focus : PeTTaSourceSpecialization.ProducerFocus written)
    (caller : Eval.Configuration) (bindings : Subst) (producerFuel bodyFuel : Nat)
    (cells : List String)
    (empty : NamedSpaces.Store.EmptyTail (focus.runSequence caller bindings producerFuel bodyFuel).target.state [])
    (cover : ∀ n, n ∉ cells → (focus.runSequence caller bindings producerFuel bodyFuel).target.state.cells n = none)
    (demand : Demand) (answer : Result Atom demand) :
    let driven := focus.runSequence caller bindings producerFuel bodyFuel
    LiveRegistry.theory.MultiStep { caller with control := .evaluate bindings written } driven.target ∧
    (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit driven.target)
      demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow
          (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
          fuel (fun _ => true) choices
          (.run capacity (single (PeTTaLiveOnTheStep.configurationCode driven.target cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) :=
  resumed_prefix_reports_iff known (focus.runSequence caller bindings producerFuel bodyFuel) cells
    empty cover demand answer

/-- Observe the reached consumer after driving the live producer to its
saved return frame or to its source limit. -/
theorem specialized_producer_return_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    {written : Atom} (focus : PeTTaSourceSpecialization.ProducerFocus written)
    (caller : Eval.Configuration) (bindings : Subst) (fuel : Nat) (cells : List String)
    (empty : NamedSpaces.Store.EmptyTail (focus.runToReturn caller bindings fuel).target.state [])
    (cover : ∀ n, n ∉ cells → (focus.runToReturn caller bindings fuel).target.state.cells n = none)
    (demand : Demand) (answer : Result Atom demand) :
    let driven := focus.runToReturn caller bindings fuel
    LiveRegistry.theory.MultiStep { caller with control := .evaluate bindings written } driven.target ∧
    (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit driven.target)
      demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow
          (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
          fuel (fun _ => true) choices
          (.run capacity (single (PeTTaLiveOnTheStep.configurationCode driven.target cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) :=
  resumed_prefix_reports_iff known (focus.runToReturn caller bindings fuel) cells empty cover demand answer

open PeTTaCompiledEquationEntry in
/-- Ready open operands leave the caller's observation, including the
order and multiplicity of the selected alternatives, unchanged. -/
theorem captured_open_call_reports {layout : List String} {written : List Atom} {head : String}
    (plan : CompiledHead head) (operands : Option (OpenArguments layout written))
    (registry : SpaceSemantics.Program) (caller : Unifying.Configuration) (bindings : Subst)
    (image : BindingVersions.Image) (index fuel : Nat) (demand : Demand)
    (kept : image.denote = bindings.lookup) (valid : Unifying.Idempotent bindings) :
    settledUnifying demand (PeTTaLiveOnTheStep.runCapturedOpen plan operands registry caller bindings image index fuel) =
      settledUnifying demand (Unifying.run registry (fuel + 1) (readyOpenSource caller bindings head written index)) := by
  rw [PeTTaLiveOnTheStep.runCapturedOpen_exact _ _ _ _ _ _ _ _ kept valid]

open PeTTaCompiledEquationEntry in
/-- The selected consumer reports in producer order, using the bindings of
that answer and the theory reached after the producer. -/
theorem captured_open_answer_reports {layout : List String} {written : List Atom} {head : String}
    (plan : CompiledHead head) (operands : OpenArguments layout written) (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (answers : List Unifying.Answer) (index fuel : Nat) (demand : Demand)
    (valid : ∀ answer ∈ answers, Unifying.Idempotent answer.bindings) :
    (PeTTaLiveOnTheStep.runCapturedOpenAnswers plan operands registry caller answers index fuel).map
      (settledUnifying demand) =
      answers.map (fun answer => settledUnifying demand (Unifying.run registry (fuel + 1)
        (readyOpenSource caller answer.bindings head written index))) := by
  rw [PeTTaLiveOnTheStep.runCapturedOpenAnswers_exact _ _ _ _ _ _ _ valid, List.map_map]
  rfl

open PeTTaSourceSpecialization in
/-- Observe the continuation after a live condition has returned under the
reached theory. The ordinary condition's effects have already happened. -/
theorem live_conditional_reports {layout : List String} {yes no : Atom}
    (positive : Code layout yes) (negative : Code layout no)
    (caller : Unifying.Configuration) (answers : List Unifying.Answer) (fuel : Nat) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    settledUnifying demand (Unifying.run registry fuel
      (PeTTaLiveOnTheStep.resumeLiveConditional positive negative caller answers)) =
      settledUnifying demand (Unifying.run registry (fuel + 1) { caller with
        control := .returned answers, frames := .branch yes no :: caller.frames }) := by
  dsimp only
  rw [PeTTaLiveOnTheStep.resumeLiveConditional_run]

open PeTTaCompiledEquationEntry in
/-- A licensed argument has the same readiness decision as full reification
and the same entered observations, including under interruption. -/
theorem demanded_argument_reports {layout : List String} {written : Atom} {code : PeTTaOccurrenceSlots.SlotTerm}
    (carriers : ArgumentDemand.CarrierTest) (authoredValue : Bool)
    (registry : SpaceSemantics.Program) (caller : Unifying.Configuration) (bindings : Subst)
    (target : Eval.Target) (pending values : List Atom) (index fuel : Nat) (demand : Demand)
    (lowered : PeTTaOccurrenceSlots.lower layout written = some code)
    (image : BindingVersions.Image) (kept : image.denote = bindings.lookup)
    (admitted : ArgumentDemand.defers authoredValue code = true) :
    ArgumentDemand.eagerNeedsEvaluation carriers authoredValue (Unifying.resolve bindings written) = true ∧
      settledUnifying demand
        (PeTTaLiveOnTheStep.runDemandedArgument code authoredValue registry caller bindings
          target written pending values index fuel) =
      settledUnifying demand
        (Unifying.run registry (fuel + 1) (ArgumentDemand.source caller bindings target written pending values index)) := by
  refine ⟨ArgumentDemand.authored_readback carriers lowered image bindings kept authoredValue admitted, ?_⟩
  rw [PeTTaLiveOnTheStep.runDemandedArgument_exact]

/-- Report from the live continuation reached through a prepared equation
view. The entered alternatives retain the exact bindings and order produced
by the source dispatch. -/
theorem compiled_equation_reports_iff (known : AskKey Nat Tm Bindings → Bool)
    {head : String} (plan : PeTTaCompiledEquationEntry.CompiledHead head)
    (caller source : Eval.Configuration) (bindings : Subst) (values : List Atom) (index fuel : Nat)
    (handoff : (plan.enter caller bindings values index fuel).map (·.target) = some source)
    (cells : List String) (empty : NamedSpaces.Store.EmptyTail source.state [])
    (cover : ∀ n, n ∉ cells → source.state.cells n = none) (demand : Demand) (answer : Result Atom demand) :
    LiveRegistry.theory.MultiStep (PeTTaCompiledEquationEntry.readyCall caller bindings head values index) source ∧
    (reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source) demand answer ↔
      ∃ capacity fuel choices,
        let packet := FiringSchedule.follow
          (EnteredAsks.poll matcher (answers enumeration) PeTTaLiveOnTheStep.rules known)
          fuel (fun _ => true) choices (.run capacity (single (PeTTaLiveOnTheStep.configurationCode source cells)))
        FiringSequence.report? packet readReturned Option.isSome pettaEmit demand = some answer) := by
  obtain ⟨driven, _, rfl⟩ := Option.map_eq_some_iff.mp handoff
  exact resumed_prefix_reports_iff known driven cells empty cover demand answer

namespace RegisterEntryAdmission

open PeTTaCompiledEquationEntry (CompiledHead headEquations prepare)
open SpaceSemantics (Equation Program)

/-- A fixed requirement belongs to the authored body root in this mode.
Only missing instructions are decided here. Matching and lowering retain
their own obligations after the check. -/
def checkedEntry (required : Equation → Option String) (available : String → Bool)
    (program : Program) (head : String) : Option (CompiledHead head) :=
  if (headEquations program head).all (fun row =>
      match required row with
      | some instruction => available instruction
      | none => true) then
    some (prepare program head)
  else none

/-- Every authored equation of the entry head must pass the check, even
when other equations could match the current call. A retained witness and
the corresponding capability suffice to reuse a refusal after edits. -/
theorem rejects_retained_equation (required : Equation → Option String)
    (available : String → Bool) (later : Program) {head instruction : String} {row : Equation}
    (retained : row ∈ headEquations later head) (needs : required row = some instruction)
    (missing : available instruction = false) : checkedEntry required available later head = none := by
  unfold checkedEntry
  split
  · rename_i allAccepted
    have accepted := List.all_eq_true.mp allAccepted row retained
    simp [needs, missing] at accepted
  · rfl

theorem refuses_after_unrelated_edits (required : Equation → Option String)
    (beforeCapability laterCapability : String → Bool) (before later : Program)
    {head instruction : String} {row : Equation}
    (authored : row ∈ headEquations before head)
    (sameHead : headEquations later head = headEquations before head)
    (needs : required row = some instruction) (missing : beforeCapability instruction = false)
    (sameCapability : laterCapability instruction = beforeCapability instruction) :
    checkedEntry required laterCapability later head = none :=
  rejects_retained_equation required laterCapability later
    (sameHead.symm ▸ authored) needs (sameCapability.trans missing)

private def neededInstruction (row : Equation) : Option String :=
  match row.body with
  | .expression (.symbol "sort" :: _) => some "sort"
  | _ => none

private def original : Equation := ⟨"f", [.var "xs"], .expression [.symbol "sort", .var "xs"]⟩
private def replacement : Equation := ⟨"f", [.var "xs"], .var "xs"⟩
private def unrelated : Equation := ⟨"g", [], .symbol "g-data"⟩

example : (checkedEntry neededInstruction (fun _ => false)
    { equations := [unrelated, original], declarations := [] } "f").isSome = false := by decide

example : (checkedEntry neededInstruction (fun _ => false)
    { equations := [unrelated, replacement], declarations := [] } "f").isSome = true := by decide

example : (checkedEntry neededInstruction (· == "sort")
    { equations := [unrelated, original], declarations := [] } "f").isSome = true := by decide

def callEdge (calls : Equation → List String) (program : Program) (source target : String) : Prop :=
  ∃ row ∈ headEquations program source, target ∈ calls row

def reachesWrite (calls : Equation → List String) (writes : Equation → Bool)
    (program : Program) (head : String) : Prop :=
  ∃ writer, Relation.ReflTransGen (callEdge calls program) head writer ∧
    ∃ row ∈ headEquations program writer, writes row = true

/-- When the dialect keeps the interpretation of written calls and writes,
appending equations preserves any finite path to a written effect. -/
theorem reachesWrite_append (calls : Equation → List String) (writes : Equation → Bool)
    (program : Program) (extra : List Equation) {head : String}
    (refused : reachesWrite calls writes program head) :
    reachesWrite calls writes { program with equations := program.equations ++ extra } head := by
  let later := { program with equations := program.equations ++ extra }
  have stay (key : String) (row : Equation) (stored : row ∈ headEquations program key) :
      row ∈ headEquations later key := by
    have ⟨member, named⟩ := List.mem_filter.mp stored
    exact List.mem_filter.mpr ⟨List.mem_append_left extra member, named⟩
  have edges : callEdge calls program ≤ callEdge calls later := by
    intro source target edge
    obtain ⟨row, stored, callsTarget⟩ := edge
    exact ⟨row, stay source row stored, callsTarget⟩
  obtain ⟨writer, path, row, stored, writing⟩ := refused
  exact ⟨writer, Relation.ReflTransGen.mono edges head writer path, row, stay writer row stored, writing⟩

private def forwardsWrite : Equation := ⟨"f", [], .expression [.symbol "write"]⟩
private def performsWrite : Equation := ⟨"write", [], .expression [.symbol "add-atom"]⟩
private def callNames (row : Equation) : List String :=
  match row.body with
  | .expression (.symbol "write" :: _) => ["write"]
  | _ => []
private def writesHere (row : Equation) : Bool :=
  match row.body with
  | .expression (.symbol "add-atom" :: _) => true
  | _ => false

example : reachesWrite callNames writesHere
    { equations := [forwardsWrite, performsWrite], declarations := [] } "f" := by
  refine ⟨"write", Relation.ReflTransGen.single ?_, performsWrite, ?_, rfl⟩
  · exact ⟨forwardsWrite, by simp [headEquations, forwardsWrite, performsWrite], by decide⟩
  · simp [headEquations, forwardsWrite, performsWrite]

example : ¬ reachesWrite callNames writesHere
    { equations := [forwardsWrite], declarations := [] } "f" := by
  rintro ⟨_, _, row, stored, writes⟩
  have authored := (List.mem_filter.mp stored).1
  simp only [List.mem_singleton] at authored
  subst row
  contradiction

end RegisterEntryAdmission

namespace EquationHeadLength

structure Summary where
  count : Nat
  uniform : Nat

def note (summary : Summary) (length : Nat) : Summary :=
  ⟨summary.count + 1,
    if summary.count = 0 then length
    else if summary.uniform = length then summary.uniform else 0⟩

def Valid (summary : Summary) (lengths : List Nat) : Prop :=
  summary.count = lengths.length ∧
    (summary.uniform ≠ 0 → ∀ length ∈ lengths, length = summary.uniform)

/-- From the first indexed occurrence, maintain a certificate of a common
nonempty head length. Zero covers mixed heads and atomic left sides. -/
theorem note_valid (summary : Summary) (lengths : List Nat) (length : Nat)
    (valid : Valid summary lengths) : Valid (note summary length) (lengths ++ [length]) := by
  refine ⟨by simp [note, valid.1], ?_⟩
  cases lengths with
  | nil => simp [note, valid.1]
  | cons first rest =>
      have counted : summary.count ≠ 0 := by simp [valid.1]
      by_cases same : summary.uniform = length
      · intro positive member present
        have kept : (note summary length).uniform = summary.uniform := by
          simp [note, counted, same]
        rw [kept] at positive ⊢
        rcases List.mem_append.mp present with observed | last
        · exact valid.2 positive member observed
        · exact (List.mem_singleton.mp last).trans same.symm
      · simp [note, counted, same]

private theorem fold_valid (before remaining : List Nat) (summary : Summary)
    (valid : Valid summary before) : Valid (remaining.foldl note summary) (before ++ remaining) := by
  induction remaining generalizing before summary with
  | nil => simpa using valid
  | cons first rest ih =>
      simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using
        ih (before ++ [first]) (note summary first) (note_valid summary before first valid)

def summarize (lengths : List Nat) : Summary := lengths.foldl note ⟨0, 0⟩

theorem summarize_valid (lengths : List Nat) : Valid (summarize lengths) lengths := by
  simpa only [summarize, List.nil_append] using
    fold_valid [] lengths ⟨0, 0⟩ ⟨rfl, by simp⟩

/-- A current nonzero certificate gives both extrema and exact presence.
Only positive recorded lengths contribute an expression-head arity. -/
theorem exact_arity (summary : Summary) (lengths : List Nat) (supplied : Nat)
    (valid : Valid summary lengths) (positive : summary.uniform ≠ 0) (present : lengths ≠ []) :
    (∃ length ∈ lengths, length ≠ 0 ∧ length - 1 = supplied) ↔
      summary.uniform - 1 = supplied := by
  constructor
  · rintro ⟨length, member, _, count⟩
    exact (congrArg (· - 1) (valid.2 positive length member)).symm.trans count
  · intro count
    cases lengths with
    | nil => exact False.elim (present rfl)
    | cons first rest =>
        have member : first ∈ first :: rest := List.mem_cons_self
        exact ⟨first, member, by simpa only [valid.2 positive first member] using positive,
          (congrArg (· - 1) (valid.2 positive first member)).trans count⟩

example : (summarize [3, 3, 3]).uniform = 3 := rfl
example : (summarize [3, 2, 3]).uniform = 0 := rfl
example : (summarize [0, 1]).uniform = 0 := rfl

end EquationHeadLength

namespace SharedOccurrenceAudit

open Mettapedia.Logic.LP (LPSignature)
open Mettapedia.Logic.LP.RuntimeTerm (Addr Cell Heap)
open Mettapedia.Logic.LP.RuntimeTermAcyclic (BackEdge Clear check check_clear_iff)

variable {σ : LPSignature}

/-- An address becomes finished after every outgoing edge has reached an
earlier finished address. Ranks name completion order within one graph check. -/
structure Finished (heap : Heap σ) where
  order : Addr → Option Nat
  next : Nat
  beforeNext : ∀ address rank, order address = some rank → rank < next
  earlierChildren : ∀ address rank, order address = some rank →
    ∃ cell, heap[address]? = some cell ∧
      ∀ child ∈ cell.references, ∃ level < rank, order child = some level

def Finished.empty (heap : Heap σ) : Finished heap :=
  ⟨fun _ => none, 0, by simp, by simp⟩

/-- Finishing an address is justified by the same graph traversal that
checked its children. The recorded order of prior addresses remains valid. -/
def Finished.finish {heap : Heap σ} (done : Finished heap) (root : Addr) (cell : Cell σ)
    (fresh : done.order root = none) (live : heap[root]? = some cell)
    (ready : ∀ child ∈ cell.references, ∃ level, done.order child = some level) : Finished heap where
  order address := if address = root then some done.next else done.order address
  next := done.next + 1
  beforeNext address rank seen := by
    by_cases same : address = root
    · simp [same] at seen
      omega
    · have before := done.beforeNext address rank (by simpa [same] using seen)
      omega
  earlierChildren address rank seen := by
    by_cases same : address = root
    · subst address
      have level : rank = done.next := by simpa [eq_comm] using seen
      subst rank
      refine ⟨cell, live, ?_⟩
      intro child edge
      obtain ⟨level, recorded⟩ := ready child edge
      have different : child ≠ root := by
        intro same
        simp [same, fresh] at recorded
      exact ⟨level, done.beforeNext child level recorded, by simp [different, recorded]⟩
    · have previous : done.order address = some rank := by simpa [same] using seen
      obtain ⟨previousCell, present, children⟩ := done.earlierChildren address rank previous
      refine ⟨previousCell, present, ?_⟩
      intro child edge
      obtain ⟨level, earlier, recorded⟩ := children child edge
      have different : child ≠ root := by
        intro same
        simp [same, fresh] at recorded
      exact ⟨level, earlier, by simp [different, recorded]⟩

private theorem Finished.clearBelow {heap : Heap σ} (done : Finished heap) (rank : Nat)
    (active : List Addr) (root : Addr) (seen : done.order root = some rank)
    (later : ∀ address ∈ active, ∀ level, done.order address = some level → rank < level) :
    Clear heap active root := by
  induction rank using Nat.strong_induction_on generalizing root active with
  | ind rank ih =>
      have fresh : root ∉ active := fun repeated => (Nat.lt_irrefl rank) (later root repeated rank seen)
      obtain ⟨cell, live, children⟩ := done.earlierChildren root rank seen
      refine .cell fresh live ?_
      intro child edge
      obtain ⟨level, before, finished⟩ := children child edge
      refine ih level before (root :: active) child finished ?_
      intro address inPath stamp recorded
      rcases List.mem_cons.mp inPath with equal | previous
      · subst address
        have same : rank = stamp := Option.some.inj (seen.symm.trans recorded)
        omega
      · exact Nat.lt_trans before (later address previous stamp recorded)

/-- A second path to a finished node is safe in the actual active stack of
the traversal. Active nodes carry no finished mark. -/
theorem reuse_clear {heap : Heap σ} (done : Finished heap) (active : List Addr)
    (root rank : Nat) (seen : done.order root = some rank)
    (disjoint : ∀ address ∈ active, done.order address = none) : Clear heap active root :=
  done.clearBelow rank active root seen fun address inPath level recorded => by
    simp [disjoint address inPath] at recorded

theorem reuse_verdict {heap : Heap σ} (done : Finished heap)
    (root rank : Nat) (seen : done.order root = some rank) : check heap root = .clear :=
  (check_clear_iff heap root).mpr (reuse_clear done [] root rank seen (by simp))

theorem back_edge_cannot_be_finished {heap : Heap σ} (done : Finished heap)
    {root loop : Addr} (witness : BackEdge heap [] root loop) : done.order root = none := by
  cases seen : done.order root with
  | none => rfl
  | some rank => exact False.elim ((reuse_clear done [] root rank seen (by simp)).excludes_back_edge witness)

private def pairSignature : LPSignature :=
  { constants := Unit
    vars := Unit
    relationSymbols := Empty
    relationArity := fun symbol => nomatch symbol
    functionSymbols := Unit
    functionArity := fun _ => 2 }

private def twoPorts : Heap pairSignature := #[.var () none, .app () #[0, 0]]

private def firstFinished : Finished twoPorts :=
  (Finished.empty twoPorts).finish 0 (.var () none) rfl rfl (by simp [Cell.references])

private def bothFinished : Finished twoPorts :=
  firstFinished.finish 1 (.app () #[0, 0]) rfl rfl (by simp [Cell.references, firstFinished, Finished.finish])

example : check twoPorts 1 = .clear := reuse_verdict bothFinished 1 1 rfl

private def selfEdge : Heap pairSignature := #[.app () #[0, 0]]

example (done : Finished selfEdge) : done.order 0 = none := by
  apply back_edge_cannot_be_finished done (loop := 0)
  exact .descends (cell := .app () #[0, 0]) rfl (by decide +kernel) (.found (by simp))

end SharedOccurrenceAudit

namespace ScalarAdmission

inductive PatternHead (Key : Type) where
  | variable
  | literal (name : Key)
  | expression (arity : Nat) (rigidHead : Option Key)

variable {Key : Type} [BEq Key]

def disjoint : PatternHead Key → PatternHead Key → Bool
  | .variable, _ | _, .variable => false
  | .literal l, .literal r => l != r
  | .literal _, .expression .. | .expression .., .literal _ => true
  | .expression l lh, .expression r rh =>
      l != r || (l > 0 && (match lh, rh with
        | some a, some b => a != b
        | _, _ => false))

structure Clause (Key : Type) where
  patterns : List (PatternHead Key)
  scalarGuard : Bool

def separated (earlier later : Clause Key) : Bool :=
  earlier.patterns.length != later.patterns.length ||
    (earlier.patterns.zipWith disjoint later.patterns).any id

def pairwiseSeparated : List (Clause Key) → Bool
  | [] => true
  | first :: rest => rest.all (separated first) && pairwiseSeparated rest

/-- This check is one checkpoint in compilation. Ordered answer lowering
passes the checkpoint while scalar lowering also needs a discriminator
or a scalar guard. -/
def passes (answers : Bool) (clauses : List (Clause Key)) : Bool :=
  answers || (clauses.any (·.scalarGuard)) || pairwiseSeparated clauses

private theorem separation (clauses : List (Clause Key)) :
    pairwiseSeparated clauses = true ↔ clauses.Pairwise (fun left right => separated left right = true) := by
  induction clauses with
  | nil => simp [pairwiseSeparated]
  | cons first tail ih => simp [pairwiseSeparated, ih, List.pairwise_cons, List.all_eq_true]

/-- An authored overlapping pair forces this scalar compiler to decline
when the prepared bodies supply no scalar guard. Ordered answer lowering
retains its later checks. -/
theorem overlapping_pair_refuses (earlierRows middle suffix : List (Clause Key)) (left right : Clause Key)
    (overlap : separated left right = false)
    (noGuard : (earlierRows ++ left :: (middle ++ right :: suffix)).any (·.scalarGuard) = false) :
    passes false (earlierRows ++ left :: (middle ++ right :: suffix)) = false := by
  simp only [passes, Bool.false_or, noGuard]
  cases result : pairwiseSeparated (earlierRows ++ left :: (middle ++ right :: suffix)) with
  | false => rfl
  | true =>
      have ordered := (separation _).mp result
      have tail := (List.pairwise_append.mp ordered).2.1
      have distinct := (List.pairwise_cons.mp tail).1 right (by simp)
      simp [overlap] at distinct

/-- A published refusal requires the same prepared clauses in the same
inquiry. In that case the scalar checkpoint has the same result and
an ordered answer inquiry still passes this checkpoint. -/
theorem revalidate_scalar_only (earlierRows middle suffix : List (Clause Key)) (left right : Clause Key)
    (current : List (Clause Key))
    (unchanged : current = earlierRows ++ left :: (middle ++ right :: suffix))
    (overlap : separated left right = false)
    (noGuard : (earlierRows ++ left :: (middle ++ right :: suffix)).any (·.scalarGuard) = false) :
    passes false current = false ∧ passes true current = true := by
  subst current
  exact ⟨overlapping_pair_refuses earlierRows middle suffix left right overlap noGuard, rfl⟩

private def variableClause : Clause String := ⟨[.variable], false⟩

example : passes false [variableClause, variableClause] = false :=
  overlapping_pair_refuses [] [] [] variableClause variableClause rfl rfl

example : passes true [variableClause, variableClause] = true := rfl
example : passes false [variableClause] = true := rfl
example : passes false [⟨[.expression 1 (some "f")], false⟩, ⟨[.expression 2 (some "f")], false⟩] =
  true := rfl

end ScalarAdmission

namespace DeclaredMetatypeAdmission

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.CallGuardOptimization (demand)

/-- This part of register admission reads one visible arrow. Its last position is
the result contract. The source evaluator continues to interpret the declaration. -/
def positions (arity : Nat) (visible : List Atom) : Option (List Atom) :=
  match visible with
  | [.expression (.symbol "->" :: fields)] =>
      if fields.length = arity + 1 then some fields else none
  | _ => none

def isMetatype : Atom → Bool
  | .symbol name => ["Atom", "Symbol", "Variable", "Expression", "Grounded"].contains name
  | _ => false

def witness (arity : Nat) (visible : List Atom) : Option Atom :=
  (positions arity visible).bind (List.find? isMetatype)

/-- Only the part of the register target's prerequisite decided by a metatype
witness. A positive result still owes the other lowering and execution guards. -/
def prerequisite (arity : Nat) (visible : List Atom) : Bool :=
  ((positions arity visible).map (fun fields => fields.all fun formal => !isMetatype formal)).getD false

theorem witness_reads_position {arity : Nat} {visible : List Atom} {formal : Atom}
    (seen : witness arity visible = some formal) :
    ∃ fields, positions arity visible = some fields ∧ formal ∈ fields ∧ isMetatype formal = true := by
  cases selected : positions arity visible with
  | none => simp [witness, selected] at seen
  | some fields =>
      have found : fields.find? isMetatype = some formal := by simpa [witness, selected] using seen
      exact ⟨fields, rfl, List.mem_of_find?_eq_some found, List.find?_some found⟩

theorem witness_refuses {arity : Nat} {visible : List Atom} {formal : Atom}
    (seen : witness arity visible = some formal) : prerequisite arity visible = false := by
  obtain ⟨fields, selected, member, unsupported⟩ := witness_reads_position seen
  unfold prerequisite
  rw [selected]
  change fields.all (fun current => !isMetatype current) = false
  cases accepted : fields.all (fun current => !isMetatype current) with
  | false => rfl
  | true =>
      have agreed := List.all_eq_true.mp accepted formal member
      simp [unsupported] at agreed

/-- Distinct reached calls can share this refusal when their declaration
projection agrees. The actual operands play no part in this prerequisite. -/
theorem reuse_refusal {arity : Nat} {earlier later : List Atom} {formal : Atom}
    (same : positions arity later = positions arity earlier)
    (seen : witness arity earlier = some formal) :
    witness arity later = some formal ∧ prerequisite arity later = false := by
  have reached : witness arity later = some formal := by
    unfold witness at seen ⊢
    rw [same, seen]
  exact ⟨reached, witness_refuses reached⟩

private def arrow (domain : Atom) : Atom :=
  .expression [.symbol "->", domain, .symbol "%Undefined%"]

example : witness 1 [arrow (.symbol "Expression")] = some (.symbol "Expression") := by decide +kernel
example : prerequisite 1 [arrow (.symbol "Expression")] = false :=
  witness_refuses (formal := .symbol "Expression") (by decide +kernel)
example : witness 1 [arrow (.symbol "Expression"), arrow (.symbol "Number")] = none := rfl
example : witness 2 [arrow (.symbol "Expression")] = none := rfl
example : prerequisite 1 [arrow (.symbol "Number")] = true := by decide +kernel
example : demand (.symbol "Atom") = .raw ∧ demand (.symbol "Expression") = .checked := by decide +kernel

end DeclaredMetatypeAdmission

namespace ReachedCaseDefault

open PeTTaLiveOnTheStep.ReachedCaseDefault (Arm KeyCode read selectPrepared source)

/-- The selected body keeps its refined store and the original continuation.
An arbitrary observer of that continuation sees the same sequence of bodies
and the same completion on an entered case. -/
theorem reports_exact {Store Key Pattern Body Event : Type}
    (unify : Mettapedia.GSLT.LanguageDef.NativeControlCase.Match Store Key Pattern)
    (entry : Store) (arms : List (Arm Pattern Body)) (slots : Array Key)
    (observeKey : Key → Option (Option Key)) (key : KeyCode Key) (value : Key)
    (runBody : Store → Body → List Event)
    (delivered : read slots observeKey key = some (some value)) :
    (selectPrepared unify entry arms slots observeKey key).map
        (fun packet => (packet.1.flatMap (fun (store, body) => runBody store body), packet.2)) =
      some (let packet := source unify entry arms [value] true
        (packet.1.flatMap (fun (store, body) => runBody store body), packet.2)) := by
  rw [PeTTaLiveOnTheStep.ReachedCaseDefault.entered_exact unify entry arms slots observeKey key value delivered]
  rfl

end ReachedCaseDefault

namespace PreparedCondition

open Unifying.PreparedCondition (source resume)

/-- A delivered condition selects in its reached store. The dispatched body
and the ordinary return port give the same settled observation, including
any effect committed before selection. -/
theorem reports_exact (registry : SpaceSemantics.Program) (caller : Unifying.Configuration)
    (answer : Unifying.Answer) (yes no : Atom) (fuel : Nat) (demand : Demand) :
    settledUnifying demand (Unifying.run registry (fuel + 2) (source caller [answer] yes no)) =
      settledUnifying demand (Unifying.run registry fuel (resume caller answer yes no)) :=
  congrArg (settledUnifying demand)
    (Unifying.PreparedCondition.entered_exact registry caller answer yes no fuel)

end PreparedCondition

namespace ReadyCondition

open PeTTaLiveOnTheStep.ReadyCondition (source enter)

/-- The ready condition and the source condition report the same ordered
answers after the exact matcher has had the chance to refine caller cells. -/
theorem reports_exact (registry : SpaceSemantics.Program) (caller : Unifying.Configuration)
    (bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst)
    (head : String) (written : List Atom) (layout : List String)
    (fields : List PeTTaOccurrenceSlots.SlotTerm)
    (plan : (values : List Atom) → PeTTaOpenHeadSlots.HeadPlan bindings values)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (valid : Unifying.Idempotent bindings) (named : Eval.ioHead head = false)
    (notRemove : head ≠ "remove-atom") (notMatch : head ≠ "match")
    (notNative : StdLib.known head = false)
    (saturated : written.length ∈ Eval.arities (Unifying.codeRegistry registry caller.privateCode) head)
    (yes no : Atom) (fuel : Nat) (demand : Demand) :
    settledUnifying demand (Unifying.run registry (fuel + 1) (source caller bindings head written yes no)) =
      (enter caller bindings head layout fields plan yes no).bind
        (fun reached => settledUnifying demand (Unifying.run registry fuel reached)) := by
  rw [PeTTaLiveOnTheStep.ReadyCondition.enter_exact registry caller bindings head written layout fields plan
    lowered valid named notRemove notMatch notNative saturated yes no fuel]
  cases enter caller bindings head layout fields plan yes no <;> simp [settledUnifying]

end ReadyCondition

namespace ReadyBinding

open PeTTaLiveOnTheStep.ReadyBinding (receiver)

/-- The runtime's two entrances to the binder expose the same settled
observation of the source run after the dispatch debit. -/
theorem reports_exact (caller : Unifying.Configuration)
    (bindings : Mettapedia.Languages.ProcessCalculi.MORK.Subst)
    (head : String) (written : List Atom) (layout : List String)
    (fields : List PeTTaOccurrenceSlots.SlotTerm)
    (plan : (values : List Atom) → PeTTaOpenHeadSlots.HeadPlan bindings values)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (valid : Unifying.Idempotent bindings) (named : Eval.ioHead head = false)
    (notRemove : head ≠ "remove-atom") (notMatch : head ≠ "match")
    (notNative : StdLib.known head = false)
    (saturated : written.length ∈ Eval.arities (Unifying.codeRegistry
      (PeTTaExecution.programAt caller.state.core) caller.privateCode) head)
    (pattern body : Atom) (fuel : Nat) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    let bind := receiver caller pattern body
    (PeTTaOpenHeadSlots.enterReadyBody bind bindings head layout fields plan).bind
        (fun reached => settledUnifying demand (Unifying.run registry fuel reached)) =
      settledUnifying demand (Unifying.run registry (fuel + 1)
        (PeTTaOpenHeadSlots.readyBodySource bind bindings head written)) :=
  ready_body_reports (receiver caller pattern body) bindings head written layout fields plan
    lowered valid named notRemove notMatch notNative saturated fuel demand

end ReadyBinding

namespace DeferredCaseBody

open PeTTaLiveOnTheStep.DeferredCaseBody (eager forceSelected)

/-- The source default and the version-backed default have the same report
at every remaining fuel boundary, with the key's committed state in use. -/
theorem reports_exact (caller : Unifying.Configuration)
    (entry : Mettapedia.Languages.ProcessCalculi.MORK.Subst) (body : Atom)
    (layout : List String) (image : BindingVersions.Image) (code : PeTTaOccurrenceSlots.SlotTerm)
    (lowered : PeTTaOccurrenceSlots.lower layout body = some code)
    (saved : image.denote = entry.lookup) (keys : List Atom) (complete : Bool)
    (fuel : Nat) (demand : Demand) :
    let registry := PeTTaExecution.programAt caller.state.core
    let report := fun reached => settledUnifying demand (Unifying.run registry fuel reached)
    (forceSelected caller layout image code keys complete).bind report =
      (eager caller entry body keys complete).bind report := by
  dsimp only
  rw [PeTTaLiveOnTheStep.DeferredCaseBody.entered_exact caller entry body layout image code lowered saved keys complete]

end DeferredCaseBody

namespace CasePatternAuthority

open PeTTaLiveOnTheStep.CasePatternAuthority (footprint enter Entry)

/-- Reopening a case presents the original source program in the live state.
The consumer receives the effects already committed before the check. -/
theorem mutation_reports_authored {Head State Occurrence Observation : Type} (calls : Head → Bool)
    (consulted : List Head) (captured : List Bool) (name : Head)
    (readHere : name ∈ consulted) (callable : calls name = true)
    (reached : State) (written : Occurrence) (resume : Entry State Occurrence → Observation) :
    resume (enter captured (footprint calls consulted) reached written) = resume (.evaluate reached written) :=
  congrArg resume (PeTTaLiveOnTheStep.CasePatternAuthority.new_callable_reopens
    calls consulted captured name readHere callable reached written)

end CasePatternAuthority

namespace PreparedCallPreflight

inductive Mode where
  | closed
  | openReady
  deriving DecidableEq

/-- The gate's host inquiry can consume a backoff cell. Record the state it
returns, including when it declines to enter the worker. -/
abbrev Inquire (S : Type) := Mode → S → S × Bool
abbrev Worker (S V : Type) := Mode → S → S × Option V

def reference {S V : Type} (wide ground openReady : Bool) (inquire : Inquire S)
    (worker : Worker S V) (before : S) : S × Option V :=
  if wide || (!ground && !openReady) then (before, none)
  else
    let mode := if ground then Mode.closed else Mode.openReady
    if openReady then
      let tested := inquire mode before
      if tested.2 then (tested.1, none) else worker mode tested.1
    else worker mode before

def inspect {S : Type} (wide ground openReady : Bool) (inquire : Inquire S)
    (before : S) : S × Option Mode :=
  if wide then (before, none)
  else
    match ground, openReady with
    | false, false => (before, none)
    | true, false => (before, some .closed)
    | true, true =>
      let (after, decline) := inquire .closed before
      (after, if decline then none else some .closed)
    | false, true =>
      let (after, decline) := inquire .openReady before
      (after, if decline then none else some .openReady)

def withPreflight {S V : Type} (wide ground openReady : Bool) (inquire : Inquire S)
    (worker : Worker S V) (before : S) : S × Option V :=
  let (after, mode) := inspect wide ground openReady inquire before
  match mode with
  | none => (after, none)
  | some accepted => worker accepted after

/-- Leaving the mode decision outside the worker preserves the ordered
host inquiry and its returned state, even on a refusal. -/
theorem same_receipt {S V : Type} (wide ground openReady : Bool) (inquire : Inquire S)
    (worker : Worker S V) (before : S) :
    withPreflight wide ground openReady inquire worker before =
      reference wide ground openReady inquire worker before := by
  cases wide <;> cases ground <;> cases openReady <;> try rfl
  · rcases step : inquire .openReady before with ⟨next, decline⟩
    cases decline <;> simp [withPreflight, inspect, reference, step]
  · rcases step : inquire .closed before with ⟨next, decline⟩
    cases decline <;> simp [withPreflight, inspect, reference, step]

private def inquiry : Inquire Nat := fun _ before => (before + 1, true)
private def worker : Worker Nat Nat := fun _ before => (before + 10, some before)

example : withPreflight false false true inquiry worker 0 = (1, none) := by decide
example : withPreflight false true false inquiry worker 0 = (10, some 0) := by decide
example : withPreflight true false true inquiry worker 0 = (0, none) := by decide


end PreparedCallPreflight

namespace FixedRefusalReceipt

inductive Candidate (Evidence : Type) where
  | stable
  | fixed (stamp : Evidence)
  deriving DecidableEq

def admitted {E : Type} (current : E → Bool) : Candidate E → Bool
  | .stable => true
  | .fixed stamp => current stamp

def lookup {E : Type} (current : E → Bool) (entries : List (Candidate E)) : Bool :=
  entries.any (admitted current)

/-- `some none` certifies that no matching entry was found. A fixed entry
that failed its capability check leaves no slot for this lookup. -/
def capture {E : Type} (current : E → Bool) : List (Candidate E) → Option (Option (Candidate E))
  | [] => some none
  | first :: _ => if admitted current first then some (some first) else none

def check {E : Type} (current : E → Bool) (savedGeneration generation : Nat) :
    Option (Candidate E) → Option Bool
  | receipt => if savedGeneration = generation then
      match receipt with
      | none => some false
      | some found => if admitted current found then some true else none
    else none

def inquire {E : Type} (savedCurrent current : E → Bool) (savedGeneration generation : Nat)
    (saved entries : List (Candidate E)) : Bool :=
  match capture savedCurrent saved >>= check current savedGeneration generation with
  | some declined => declined
  | none => lookup current entries

/-- The slot borrows a stable entry only while the matching entry list
survives. Its capability is still rechecked under the reached authority. -/
theorem inquire_exact {E : Type} (savedCurrent current : E → Bool) (savedGeneration generation : Nat)
    (saved entries : List (Candidate E)) (same : savedGeneration = generation → saved = entries) :
    inquire savedCurrent current savedGeneration generation saved entries = lookup current entries := by
  by_cases generationEq : savedGeneration = generation
  · have sameEntries := same generationEq
    subst entries
    cases saved with
    | nil => simp [inquire, capture, check, lookup, generationEq]
    | cons first rest =>
      cases hs : admitted savedCurrent first <;> cases hn : admitted current first <;>
        simp [inquire, capture, check, lookup, generationEq, hs, hn]
  · cases hg : capture savedCurrent saved <;> simp [inquire, hg, check, generationEq]

example : inquire (fun n => n == 1) (fun n => n == 2) 1 1
    ([.fixed 1, .fixed 2] : List (Candidate Nat)) [.fixed 1, .fixed 2] = true := by decide
example : inquire (fun n => n == 1) (fun n => n == 2) 1 1
    ([.fixed 1] : List (Candidate Nat)) [.fixed 1] = false := by decide
example : inquire (fun _ => false) (fun _ => true) 1 1
    ([.fixed 1] : List (Candidate Nat)) [.fixed 1] = true := by decide
example : inquire (fun _ => true) (fun _ => true) 1 2
    ([] : List (Candidate Nat)) [.stable] = true := by decide


end FixedRefusalReceipt

namespace ReachedControlAuthority

open PeTTaLiveOnTheStep.ReachedControlAuthority (Action Packet Profile Theory enter handoff_exact referenceMode source)

/-- The selected packet continues with its saved bindings and committed
state. Every observer of the resumed packet reads the same result. -/
theorem reports_exact {State Binding Answer Event Report : Type}
    (theory : Theory) (profile : Profile) (arity : Nat)
    (intrinsic authored : Action State Binding Answer Event) (state : State)
    (observe : Packet State Binding Answer Event → Report) :
    observe (match enter theory arity intrinsic state with
      | none => source (referenceMode theory profile arity) intrinsic authored state
      | some compiled => compiled) =
    observe (source (referenceMode theory profile arity) intrinsic authored state) :=
  congrArg observe (handoff_exact theory profile arity intrinsic authored state)

end ReachedControlAuthority

namespace PreparedQueryObservation

structure Query (Head Payload : Type) where
  head : Head
  payload : Payload
  deriving DecidableEq

def admit {Head : Type} (observes : Head → Bool) (footprint : List Head) : Bool :=
  footprint.all (fun head => !(observes head))

def sourceTrace {Head Payload : Type} (observes : Head → Bool) :
    List (Query Head Payload) → List (Query Head Payload) :=
  List.filter (fun query => observes query.head)

/-- The footprint covers the roots and nested calls within a lowered segment. -/
theorem admitted_trace_empty {Head Payload : Type} (observes : Head → Bool)
    (footprint : List Head) (reached : List (Query Head Payload))
    (covers : ∀ query ∈ reached, query.head ∈ footprint)
    (admitted : admit observes footprint = true) : sourceTrace observes reached = [] := by
  have noneObserved := List.all_eq_true.mp admitted
  have absent (query : Query Head Payload) (present : query ∈ reached) : observes query.head = false := by
    simpa using noneObserved query.head (covers query present)
  simpa [sourceTrace] using absent

/-- Declining transfers the segment to the source before any of its work.
The already published history is retained on either route. -/
def guardedTrace {Head Payload : Type} (observes : Head → Bool)
    (footprint : List Head) (history reached : List (Query Head Payload)) : List (Query Head Payload) :=
  if admit observes footprint then history else history ++ sourceTrace observes reached

theorem guarded_exact {Head Payload : Type} (observes : Head → Bool)
    (footprint : List Head) (history reached : List (Query Head Payload))
    (covers : ∀ query ∈ reached, query.head ∈ footprint) :
    guardedTrace observes footprint history reached = history ++ sourceTrace observes reached := by
  cases h : admit observes footprint
  · simp [guardedTrace, h]
  · simp [guardedTrace, h, admitted_trace_empty observes footprint reached covers h]

private def packet (head payload : Nat) : Query Nat Nat := ⟨head, payload⟩

example : guardedTrace (fun x : Nat => x == 2) [1, 2] [packet 2 0]
    [packet 1 5, packet 2 7, packet 2 7] = [packet 2 0, packet 2 7, packet 2 7] := by decide
example : guardedTrace (fun x : Nat => x == 2) [1] [] [packet 2 7] ≠
    sourceTrace (fun x : Nat => x == 2) [packet 2 7] := by decide

inductive TraceSelection (Head : Type) where
  | disabled
  | every
  | named (head : Head)
  deriving DecidableEq

def observes {Head : Type} [DecidableEq Head] (head : Head) : TraceSelection Head → Bool
  | .disabled => false
  | .every => true
  | .named selected => decide (head = selected)

def slowRead {Head : Type} [DecidableEq Head] (head : Head)
    (parsed : TraceSelection Head) (cached : Option (TraceSelection Head)) : TraceSelection Head × Bool :=
  let selected := cached.getD parsed
  (selected, observes head selected)

def readSelection {Head : Type} [DecidableEq Head] (head : Head)
    (parsed : TraceSelection Head) (cached : Option (TraceSelection Head)) : TraceSelection Head × Bool :=
  match cached with
  | some .disabled => (.disabled, false)
  | _ => slowRead head parsed cached

/-- The absent-observer shortcut applies only after the shared parser
has established absence. An unread or active selector still takes its reading. -/
theorem read_selection_exact {Head : Type} [DecidableEq Head] (head : Head)
    (parsed : TraceSelection Head) (cached : Option (TraceSelection Head)) :
    readSelection head parsed cached = slowRead head parsed cached := by
  cases cached with
  | none => rfl
  | some selected => cases selected <;> rfl

example : readSelection (5 : Nat) (.named 5) none = (.named 5, true) := by decide +kernel
example : readSelection (5 : Nat) .every (some .disabled) = (.disabled, false) := by decide +kernel

end PreparedQueryObservation

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEnteredSpecialization
