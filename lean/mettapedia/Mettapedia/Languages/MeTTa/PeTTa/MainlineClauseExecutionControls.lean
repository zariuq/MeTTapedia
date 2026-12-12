module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineClauseExecution
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineBoundMetatype

/-! Source-arity holding, eta entry and stateful clause retry controls. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineClauseExecutionControls

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.UnificationRenaming (rename)
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm named)
open IndependentTypeOutput (row)
open MainlineCaptureEvidence (Carrier)
open MainlineOpenApplication (Answer BodyOccurrence BodyReply Source Exit Request)
open MainlineBodyPlanning (Mode EtaInventory AuthoredHead PreparedBody ReturnShape Clause)
open MainlineClauseExecution (Services Reports enter service)

abbrev World := Nat
abbrev Fault := Sum String MainlineRecursiveTypeQuery.Issue
abbrev Effect := String

inductive Goal where
  | note (event : String)
  | writeWorld
  | poisonLocal (coordinate : Nat)
  | abort
  | requireWorld (expected : Nat)

structure Resolved where
  head : String
  arguments : List TypeTerm
  output : TypeTerm

def number (spelling : String) : TypeTerm := .const (.number spelling)
def arrow (fields : List TypeTerm) : TypeTerm := row (named "->" :: fields)
def annotation (head scheme : TypeTerm) : TypeTerm := row [named ":", head, scheme]
def numType : TypeTerm := named "Number"
def unaryAtom : TypeTerm := annotation (named "f") (arrow [numType, named "Atom"])
def binaryAtom : TypeTerm := annotation (named "f") (arrow [numType, numType, named "Atom"])

theorem body_holding_requires_literal_source_name_and_source_arity :
    let wildcard := annotation (.var 7) (arrow [numType, named "Atom"])
    let variableArrow := annotation (named "f") (row [.var 7, numType, named "Atom"])
    MainlineBodyPlanning.bodyMode [unaryAtom] "f" 1 = .held ∧
    MainlineBodyPlanning.bodyMode [wildcard, variableArrow, binaryAtom] "f" 1 = .evaluated := by decide +kernel

def uniqueSource : EtaInventory := ⟨[2, 2, 0], false, true, false⟩
def ambiguousSource : EtaInventory := ⟨[3, 1, 2, 3], false, true, false⟩
def nativeOnly : EtaInventory := ⟨[3, 1, 2, 3], true, false, false⟩

theorem duplicate_arities_do_not_make_eta_ambiguous_but_a_pending_signature_does :
    uniqueSource.target? 1 = some 2 ∧ ambiguousSource.target? 1 = none ∧ nativeOnly.target? 1 = some 2 ∧
      ({nativeOnly with pendingSignature := true} : EtaInventory).target? 1 = none ∧
      ({nativeOnly with hasEquations := true} : EtaInventory).target? 1 = none := by decide +kernel

def pack (carrier : Carrier) : TypeTerm := row [named "partial", carrier.base, row carrier.bound]

def engine : Services Goal Resolved World Fault Effect where
  packPartial := pack
  goal := fun opening goal state success pending _ _ _ session =>
    match goal with
    | .note event => .effect event (success state pending session)
    | .writeWorld => .effect "write" (success state pending {session with world := session.world + 1})
    | .poisonLocal coordinate => success (Subst.comp (Subst.single (opening coordinate) (number "999")) state) pending session
    | .abort => pending session
    | .requireWorld expected => if session.world = expected then success state pending session else pending session
  eta := fun opening code state success pending _ _ _ session =>
    let arguments := code.arguments.map fun term => state.applyTerm (rename opening term)
    match code.output with
    | .var name => .effect "eta" (success (Subst.comp (Subst.single (opening name) (row (named code.head :: arguments))) state)
        pending session)
    | _ => pending session

def authored : AuthoredHead Goal := ⟨"f", [.var 0], [.note "head"], []⟩
def prepared : PreparedBody Goal := ⟨[.note "body"], .closure "pair" [.var 0], []⟩

def compiled (inventory : EtaInventory) : Clause Goal Resolved :=
  MainlineBodyPlanning.finish (fun _ => inventory) Resolved.mk authored .evaluated prepared

def heldSyntax : ReturnShape := .value (row [named "held-expression", .var 0])

def heldCode : Except String (Option (Clause Goal Resolved)) :=
  MainlineBodyPlanning.compile [unaryAtom] (fun _ => uniqueSource) Resolved.mk authored heldSyntax
    (fun _ => .error "would compile the held body")

def returned (trace : Reports World Fault Effect) : List TypeTerm := trace.answers.filterMap fun answer =>
  match answer.reply with
  | .value value => some value
  | .expression _ => none

def applyClauses (clauses : List (Clause Goal Resolved)) (supplied : List TypeTerm) (destination : Option TypeTerm := none) :=
  enter 128 engine clauses 0 [] (named "f") supplied destination

def invokeHeld : Reports World Fault Effect := match heldCode with
  | .ok (some clause) => applyClauses [clause] [number "7"]
  | _ => .fault (.source (.inl "no held clause"))

theorem held_body_bypasses_translation_and_keeps_its_source_formals :
    returned invokeHeld = [row [named "held-expression", number "7"]] ∧ invokeHeld.effects = ["head"] ∧
    invokeHeld.terminalFault.isNone = true := by decide +kernel

theorem eta_uses_compiled_arity_then_runs_head_body_and_resolved_target :
    let binary := applyClauses [compiled uniqueSource] [number "7", number "9"]
    let unary := applyClauses [compiled uniqueSource] [number "7"]
    returned binary = [row [named "pair", number "7", number "9"]] ∧ binary.effects = ["head", "body", "eta"] ∧
    unary.answers.isEmpty = true ∧ unary.effects = [] := by decide +kernel

theorem ambiguous_source_eta_leaves_the_reached_partial :
    let trace := applyClauses [compiled ambiguousSource] [number "7"]
    returned trace = [pack ⟨named "pair", [number "7"]⟩] ∧ trace.effects = ["head", "body"] := by decide +kernel

theorem joint_output_match_refuses_before_running_a_head_goal :
    let trace := applyClauses [compiled ambiguousSource] [number "7"] (some (named "unrelated"))
    trace.answers.isEmpty = true ∧ trace.effects = [] ∧ trace.terminalFault.isNone = true := by decide +kernel

def fixed (formals : List TypeTerm) (goals : List Goal) (output : TypeTerm) : Clause Goal Resolved :=
  ⟨⟨"f", formals, [], []⟩, .evaluated, [], ⟨goals, .value output, [output]⟩, .keep (.value output)⟩

def effectAndRefuse := fixed [.var 0] [.writeWorld, .poisonLocal 0, .abort] (.var 0)
def seesReachedWorld := fixed [number "7"] [.requireWorld 1, .note "selected"] (number "8")

theorem retry_keeps_world_and_discards_the_failed_local_bindings :
    let trace := applyClauses [effectAndRefuse, seesReachedWorld] [.var 42]
    returned trace = [number "8"] ∧ trace.effects = ["write", "selected"] ∧
      trace.answers.map BodyOccurrence.world = [1] ∧
      (trace.answers.map fun answer => answer.bindings.applyTerm (.var 42)) = [number "7"] := by decide +kernel

def needsGraphReadback (trace : Reports World Fault Effect) : Bool := match trace.terminalFault with
  | some (.constraintDelay _ .graphReadbackNeeded) => true
  | _ => false

theorem rational_head_match_is_pending_not_clause_refusal :
    let cyclic := fixed [.var 0] [.note "cyclic body"] (row [named "Cycle", .var 0])
    let later := fixed [.var 0] [.note "later clause"] (number "8")
    let trace := applyClauses [cyclic, later] [.var 42] (some (.var 42))
    needsGraphReadback trace = true ∧ trace.effects = [] ∧ trace.answers.isEmpty = true := by decide +kernel

def typed : Source World Fault Effect where
  request := fun _ _ => none
  ordinary := fun world _ term => .effect "ordinary" (.answer ⟨term, world, Subst.id signature, none⟩ .done)
  type := MainlineRecursiveTypeQuery.guard 128 5 (fun _ => []) (fun issue => .source (.inr issue))
  metatype := MainlineBoundMetatype.query (fun _ _ => false)
  enterBody := service 128 engine (fun _ => [compiled uniqueSource, compiled uniqueSource])
  packPartial := pack

def request : Request :=
  ⟨⟨named "f", []⟩, false, none, [number "7", number "9"],
    MainlineClauseExecution.equationArities (named "f") [compiled uniqueSource, compiled uniqueSource],
    [⟨[.atom, .atom], .unchecked⟩], none⟩

theorem typed_engine_uses_body_occurrences_without_reexecuting_their_results :
    let trace := MainlineOpenApplication.invoke typed (MainlineOpenApplication.evaluate typed 6) request 0 []
    trace.answers.map Answer.value = [row [named "pair", number "7", number "9"], row [named "pair", number "7", number "9"]] ∧
      trace.effects = ["head", "body", "eta", "head", "body", "eta"] := by decide +kernel

def liveProgram (world : World) : List (Clause Goal Resolved) :=
  [effectAndRefuse, fixed [number "7"] [] (number "8")] ++
    (if world = 0 then [] else [fixed [number "7"] [] (number "9")])

theorem the_entered_clause_word_is_fixed_but_the_next_call_reads_the_new_program :
    let first := service 128 engine liveProgram 0 [] (named "f") [number "7"]
    let second := first.answers.head?.map fun reached =>
      returned (service 128 engine liveProgram reached.world [] (named "f") [number "7"])
    returned first = [number "8"] ∧ first.effects = ["write"] ∧ second = some [number "8", number "9"] := by decide +kernel

theorem late_predicate_has_the_same_compiled_body_path :
    let trace := MainlineClauseExecution.predicate 128 engine (fun _ => [compiled uniqueSource]) 0 [] "f" [number "7", number "9"]
    trace.answers.map MainlineArgumentExecution.Delivery.value = [row [named "pair", number "7", number "9"]] ∧
      trace.effects = ["head", "body", "eta"] := by decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.MainlineClauseExecutionControls
