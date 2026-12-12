module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELookupBatchCode
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HELookupBatchCode
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldRenamingExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldRenamingExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECertifiedMachineTrace
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HECertifiedMachineTrace
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence

/-! Run a checked duplicate equation lookup on the shared conditions machine. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELookupBatchCode.Examples

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Policy Result Frame)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (EquationWork)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)
open NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Rows (matcher answers)
open Mettapedia.Machines.Specialization.Driving (Interleaved)
open HEWorldStepRenaming.Examples (World environment)
open HEInvocationEntry (Input Request continuation)
open HEFocused (Focus)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm
local notation "RowBindings" => Rows.Bindings

def codec := HESnapshotExamples.code
def payload : Entry.Value := .expression .held [.symbol "payload", .symbol "data"]

theorem holds_when_bound_to_a_name :
    HE.CheckedAnnotatedUnification.solve .preserve 1 [] payload (.var "v") = some [("v", payload)] := by
  simp [HE.CheckedAnnotatedUnification.solve, HE.CheckedAnnotatedUnification.reduced,
    HE.CheckedAnnotatedUnification.reduceInto,
    HE.CheckedAnnotatedUnification.variableName, payload, Entry.Value.substitute, Entry.Value.resolve,
    Entry.Value.bind, Entry.Value.rebuildStatus, Entry.Value.erase, HE.Spec.Type.Presentation.TypeSubst.typeVars,
    HE.Spec.Type.Presentation.TypeSubst.typeVarsList]

def input : Input := ⟨[], [], .expression .active [.symbol "choose", payload], Frame.empty⟩
def rule : Atom := .expression [.symbol "=", .expression [.symbol "choose", .var "x"], .var "x"]
def missed : Atom := .expression [.symbol "=", .expression [.symbol "other", .var "x"], .var "x"]
def source : World := (fun active => if active then [.symbol "unrelated", rule, rule, missed] else [], [])
def changed : World := (fun active => if active then [.symbol "new-definition-space"] else [], [Frame.empty])

theorem ordinary : NonGroundedCallRel environment.dispatch input.value.erase := by
  simp [NonGroundedCallRel, Minimal.HostCall, Minimal.embeddedInstruction, environment,
    HEWorldStepRenaming.Examples.structuralDiagnostic, input, payload, Entry.Value.erase]

def checked (budget : Nat) := HECheckedLookupPort.compile (environment.view source true) input (.raw none) ["x#0"] 0 budget

theorem exhausted_match_does_not_prove_absence : (checked 0).isNone = true := by decide +kernel

#guard ((checked 48).map fun batch => batch.val.map EquationWork.position) == some [1, 2]

def resumeCheck (world : World) (budget : Nat) : Bool :=
  match checked 48 with
  | none => false
  | some batch =>
    match HECheckedLookupPort.retry environment .unmarked world true input (.raw none)
        (environment.view source true) batch batch.val (.refl _) budget with
    | none => false
    | some plan =>
      match continuation .unmarked environment.dispatch (.retained input none batch.val) plan.reply with
      | some (.work (.boundary _ _ _ .producer value _), frames) =>
        value.status == .held && value.erase == payload.erase && frames.length == 1 &&
          plan.next.1 true == world.1 true && plan.next.2.length == world.2.length
      | _ => false

#guard resumeCheck changed 24
#guard !(resumeCheck changed 0)

def compiled (budget : Nat) : Option (Compiled codec environment .unmarked) :=
  compileBatch codec environment .unmarked source true input none ["x#0"] 0 48 budget ordinary

def start : Store Expr := ⟨[(0, HEControlOnTransform.encodeFocus codec
    (⟨source, true, .work (Request.task (.invoke input (.raw none))), [], [], []⟩ : Focus Bool World))], 1⟩

def rulePrelude (rule : RuleWithCondition Nat RTm) : List (Goal Nat RTm) := (goals rule).takeWhile fun
  | .condition request => request.name != 9
  | _ => true

def service (program : Compiled codec environment .unmarked) :=
  answers (FinitePortQueries.distinctPoints program.offers)

def staticPlan (program : Compiled codec environment .unmarked) : SpecializedAsks matcher (service program) :=
  let entering := HEControlOnTransform.rules.filter (fun ρ => ρ.conditions.any (fun c => c.name == 9))
  let seeds := entering.flatMap fun ρ =>
    (solve matcher (service program) start (rulePrelude ρ) (PointedMatch.start matcher)).map
      fun reached => (ρ, reached.base.bindings)
  SpecializedAsks.compile matcher (service program) (fun key => key.condition.name == 9) seeds

def machineRun (program : Compiled codec environment .unmarked) : FiringSchedule.Packet Nat RTm Expr RowBindings :=
  FiringSchedule.follow (FiringCursor.compiled matcher (service program) HEControlOnTransform.rules (staticPlan program))
    512 (fun _ => true) (List.replicate 12 .publish) (.run 12 start)

def displayed (index : Nat) (pending published : List Result) : Store Expr :=
  ⟨[(index, HEControlOnTransform.encodeFocus codec
    (⟨source, true, .returning pending, [], [], published⟩ : Focus Bool World))], index + 1⟩

def actualPublications (program : Compiled codec environment .unmarked) : Bool :=
  let run := machineRun program
  match program.produced, run.rest with
  | [first, second], .run 0 complete =>
    first.1.status == .held && second.1.status == .held &&
    (first.1.erase == payload.erase && second.1.erase == payload.erase) &&
    complete == displayed 12 [] [first, second] && run.todo.isEmpty && run.effects.length == 12 &&
    ((run.effects.drop 10).map fun event => (event.before, event.after)) ==
      [(displayed 10 [first, second] [], displayed 11 [second] [first]),
        (displayed 11 [second] [first], displayed 12 [] [first, second])]
  | _, _ => false

def drivesKnownLookup (program : Compiled codec environment .unmarked) : Bool :=
  let ordinary := core matcher (service program) HEControlOnTransform.rules true
  let result := Interleaved.run ordinary ((staticPlan program).prepare HEControlOnTransform.rules true) 512 (.run 12 start)
  result.compiled == 1

#guard ((compiled 24).map actualPublications) == some true
#guard ((compiled 24).map drivesKnownLookup) == some true

def entry : WorldConfiguration Bool World := HEFocused.restore
  ⟨source, true, .work (Request.task (.invoke input (.raw none))), [], [], []⟩

theorem startWellFormed : start.WellFormed := by constructor <;> simp [start]

theorem startShows : Rows.bagOf start = {HEControlOnTransform.encodeFocus codec (HEFocused.focus entry)} := rfl

def successfulReturn (program : Compiled codec environment .unmarked) : WorldConfiguration Bool World :=
  HEFocused.restore ⟨source, true, .returning [], [], [], program.produced⟩

/-- The same execution returns the certificate of the independently specified source path. These
executable checks do not add native-computation axioms to the proof of that certificate. -/
def gotCertificate (capacity : Nat) (program : Compiled codec environment .unmarked) : Bool :=
  (HECertifiedMachineTrace.certifyTo environment .unmarked codec program.offers (staticPlan program)
    capacity 512 (List.replicate 12 .publish) (fun _ => true) start entry (successfulReturn program) startWellFormed
    startShows rfl).isSome

#guard ((compiled 24).map (gotCertificate 12)) == some true
#guard ((compiled 24).map (gotCertificate 0)) == some false

end Mettapedia.Languages.MeTTa.SpaceTheory.HELookupBatchCode.Examples
