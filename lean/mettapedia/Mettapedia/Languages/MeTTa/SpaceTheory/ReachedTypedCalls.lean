module

public import Mettapedia.Languages.MeTTa.SpaceTheory.Assignments
public import Mettapedia.Languages.MeTTa.SpaceTheory.HETypeQueries
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaExecution
public import Mettapedia.Languages.MeTTa.PeTTa.Unifying
public import Mettapedia.Languages.MeTTa.PeTTa.DeclaredTypesAtACall
public import Mettapedia.Languages.MeTTa.PeTTa.JointCallExecution
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ClosedGuardErasure
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeReads
public import Mettapedia.Languages.MeTTa.HE.Spec.Eval
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# A written type at the reached delivery cut

The positive type judgment and the operational delivery judgment have
different observations. In particular membership in the assignment theory
forgets duplicates, while a typed call may run for each surviving declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachedTypedCalls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (Indexes)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open PeTTaExecution (programAt)
open Atoms (Content)

theorem indexed_assignment {atoms : List Atom} {program : SpaceSemantics.Program}
    (indexed : Indexes atoms program) (subject type : Atom) :
    (Content.assignment subject type).syntax ∈ program.declarations ↔
      Assignments.TypeAssignment (atoms : Multiset Atom) subject type := by
  have origin : (.expression [.symbol ":", subject, type] : Atom) ∈ program.declarations ↔
      (.expression [.symbol ":", subject, type] : Atom) ∈ atoms := by
    induction indexed with
    | nil => rfl
    | equation head args body tail ih => simp [ih]
    | declaration other name tail ih => simp [ih]
    | fact atom noEquation noAssignment tail ih =>
      simp [ih, Ne.symm (noAssignment subject type)]
  exact origin

/-- The legacy whole-call source model holds if any visible literal
Atom formal asks for it. Joint typed delivery has a different rule.
An arrow does not, by itself, prove call saturation. -/
theorem held_iff_written (atoms : List Atom) (head : String) (index : Nat)
    (notPrimitive : StdLib.known head = false) :
    Eval.argumentIsRaw (programAt atoms) head index = true ↔
      ∃ types, Assignments.TypeAssignment (atoms : Multiset Atom) (.symbol head)
        (.expression (.symbol "->" :: types)) ∧ types[index]? = some (.symbol "Atom") := by
  rw [Eval.argumentIsRaw_iff_declaredAtom _ _ _ notPrimitive]
  apply exists_congr
  intro types
  rw [← indexed_assignment (program := programAt atoms) (subject := .symbol head)
    (type := .expression (.symbol "->" :: types))]
  · rfl
  · rw [PeTTaExecution.programAt_exact]
    exact SpaceSemantics.index_exact atoms

def argumentSource (caller : Unifying.Configuration) (bindings : Subst) (head : String)
    (argument : Atom) (rest values : List Atom) (index : Nat) : Unifying.Configuration :=
  { caller with control := .arguments bindings (.function head) (argument :: rest) values index }

/-- Delivery is decided from the caller's current store. The raw branch
returns the resolved syntax with its current bindings and the original
world, output, frames and use counter; the eager branch enters the operand. -/
theorem argument_at_live_cut (caller : Unifying.Configuration) (bindings : Subst) (head : String)
    (argument : Atom) (rest values : List Atom) (index : Nat) :
    Unifying.step (programAt caller.state.core) (argumentSource caller bindings head argument rest values index) =
      some { caller with
        control := if Eval.argumentIsRaw (programAt caller.state.core) head index
          then .returned [⟨Unifying.resolve bindings argument, bindings⟩] else .evaluate bindings argument
        frames := .argument (.function head) rest values index :: caller.frames } := by
  by_cases held : Eval.argumentIsRaw (programAt caller.state.core) head index
  · simp only [Unifying.step, argumentSource, held, ↓reduceIte]
  · simp only [Unifying.step, argumentSource, held, Bool.false_eq_true, ↓reduceIte]

theorem raw_delivery_at_written_type (caller : Unifying.Configuration) (bindings : Subst)
    (head : String) (argument : Atom) (rest values : List Atom) (index : Nat) (types : List Atom)
    (notPrimitive : StdLib.known head = false)
    (written : Assignments.TypeAssignment (caller.state.core : Multiset Atom)
      (.symbol head) (.expression (.symbol "->" :: types)))
    (atPort : types[index]? = some (.symbol "Atom")) :
    Unifying.step (programAt caller.state.core) (argumentSource caller bindings head argument rest values index) =
      some { caller with
        control := .returned [⟨Unifying.resolve bindings argument, bindings⟩]
        frames := .argument (.function head) rest values index :: caller.frames } := by
  rw [argument_at_live_cut,
    ite_eq_left ((held_iff_written _ _ _ notPrimitive).mpr ⟨types, written, atPort⟩)]

section PureProtocol

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls

/-! Type-guided erasure is licensed only at the completed pure bag
observer. It never gives evidence about effects or bounded replay. -/

def writtenTypes (head : String) (atoms : List Atom) : List (Ty String) :=
  (PettaSourceTypeRows.annotations atoms (.symbol head)).filterMap PettaSourceTypeRows.parseType

theorem erased_closed_written_call (Γ : Decls) (kind : Atom → String)
    (head : String) (atoms : List Atom) (types : List ClosedGuardErasure.ClosedArrow)
    (inventory : dedupAlpha (writtenTypes head atoms) = types.map ClosedGuardErasure.ClosedArrow.row)
    (noRaw : ¬RawDemand (writtenTypes head atoms))
    (eval : Atom → Multiset Atom) (body : List Atom → Multiset Atom) (args : List Atom)
    (all : ∀ values ∈ evalArgs eval args, ∀ answer ∈ body values,
      ClosedGuardErasure.weight Γ kind types values answer = 1) :
    hostRoute Γ kind eval body (writtenTypes head atoms) args = (evalArgs eval args).bind body :=
  ClosedGuardErasure.host_erasure Γ kind inventory noRaw eval body args all

theorem written_type_word (head : String) (types : List (Ty String)) :
    writtenTypes head (types.map (PettaSourceTypeRows.declaration head)) = types := by
  unfold writtenTypes
  rw [PettaSourceTypeRows.written_declarations_order]
  exact PettaSourceTypeRows.parseTypes_filterMap _ _ (PettaSourceTypeRows.parse_typeAtoms types)

theorem a_repeated_written_declaration_can_erase (Γ : Decls) (kind : Atom → String)
    (head : String) (body : List Atom → Multiset Atom) (value : Atom) :
    let row := ClosedGuardErasure.Controls.first.row
    typedCall Γ kind body (writtenTypes head
      ([row, row].map (PettaSourceTypeRows.declaration head))) [value] = body [value] := by
  dsimp only
  rw [written_type_word]
  exact ClosedGuardErasure.Controls.repeated_declaration_leaves_body_multiplicity Γ kind body value

theorem distinct_passing_written_declarations_do_not_erase (Γ : Decls) (kind : Atom → String)
    (head : String) (body : List Atom → Multiset Atom) (value : Atom) :
    let first := ClosedGuardErasure.Controls.first.row
    let second := ClosedGuardErasure.Controls.second.row
    typedCall Γ kind body (writtenTypes head
      ([first, second].map (PettaSourceTypeRows.declaration head))) [value] =
      2 • body [value] := by
  dsimp only
  rw [written_type_word]
  exact ClosedGuardErasure.Controls.distinct_passing_declarations_repeat_body Γ kind body value

end PureProtocol

section JointDemand

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.PeTTa.DeclaredTypesAtACall (AgreeOnHeld HeldBySome)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.Controls (quoteRow numberRow)

/-- In the saturated fragment, enter each distinct, eligible declared
arrow. The remaining standing declarations at a later operand are those
that have passed the previous checks, not a rescan of the written arrows. -/
def saturatedArrows (head : String) (arity : Nat) (atoms : List Atom) : List (Ty String) :=
  (dedupAlpha (writtenTypes head atoms)).filter fun type =>
    (arrowSplit type).any fun (domain, _) => domain.length == arity

def jointlyHeld (standing : List (Ty String)) (port : Nat) : Bool :=
  !standing.isEmpty && standing.all fun type => (params type)[port]? == some (.sym "Atom")

theorem jointlyHeld_exact (standing : List (Ty String)) (port : Nat) :
    jointlyHeld standing port = true ↔ standing ≠ [] ∧
      ∀ type ∈ standing, (params type)[port]? = some (.sym "Atom") := by
  simp [jointlyHeld, List.all_eq_true]

/-- On a nonempty family the existential and universal decisions agree
at this port exactly when the standing declarations agree at this port.
This compares Boolean decisions, not the subsequent execution of the call. -/
theorem holding_decisions_agree_iff {standing : List (Ty String)}
    (present : standing ≠ []) (port : Nat) :
    decide (HeldBySome standing port) = jointlyHeld standing port ↔
      ∀ left ∈ standing, ∀ right ∈ standing,
        ((params left)[port]? = some (.sym "Atom") ↔
          (params right)[port]? = some (.sym "Atom")) := by
  constructor
  · intro same
    have propagate (left : Ty String) (member : left ∈ standing)
        (held : (params left)[port]? = some (.sym "Atom")) :
        ∀ right ∈ standing, (params right)[port]? = some (.sym "Atom") := by
      have someHeld : HeldBySome standing port := ⟨left, member, held⟩
      exact ((jointlyHeld_exact standing port).mp
        (same.symm.trans (decide_eq_true someHeld))).2
    exact fun left l right r => ⟨fun held => propagate left l held right r,
      fun held => propagate right r held left l⟩
  · intro all
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, jointlyHeld_exact]
    constructor
    · rintro ⟨first, mem, held⟩
      exact ⟨present, fun type inList => (all first mem type inList).mp held⟩
    · rintro ⟨_, held⟩
      cases standing with
      | nil => exact (present rfl).elim
      | cons first later => exact ⟨first, List.mem_cons_self, held first List.mem_cons_self⟩

theorem agree_on_holding_is_the_safe_region {standing : List (Ty String)}
    (agree : AgreeOnHeld standing) (port : Nat) :
    jointlyHeld standing port = true ↔ HeldBySome standing port := by
  cases standing with
  | nil => simp [jointlyHeld, HeldBySome]
  | cons first rest =>
    have same := (holding_decisions_agree_iff (List.cons_ne_nil first rest) port).mpr
      (fun left l right r => ⟨agree left l right r port, agree right r left l port⟩)
    rw [← same, decide_eq_true_eq]

/-- Later removal of an inapplicable scheme may make a *new* argument
hold. The check is on the surviving declaration instances. -/
theorem held_for_each_survivor {standing survivors : List (Ty String)} (port : Nat)
    (held : jointlyHeld standing port = true) (survives : survivors ⊆ standing)
    (notAborted : survivors ≠ []) : jointlyHeld survivors port = true :=
  (jointlyHeld_exact ..).mpr ⟨notAborted, fun _ member =>
    (jointlyHeld_exact ..).mp held |>.2 _ (survives member)⟩

theorem two_standing_arrows_can_disagree :
    let rows := [quoteRow, numberRow]
    let atoms := rows.map (PettaSourceTypeRows.declaration "h")
    saturatedArrows "h" 1 atoms = rows ∧ jointlyHeld rows 0 = false ∧
      HeldBySome rows 0 ∧ jointlyHeld [quoteRow] 0 = true := by decide +kernel

open Mettapedia.Machines.OrderedGuardPipeline
open Mettapedia.Machines.ScopedCommit (Body run eval collect finish andThen)
open Mettapedia.GSLT.Core.NonFactorization (Factors NonTrivialFiber)
open SchematicCallTyping
open JointSchemeContracts.Controls (sig number string)
open SchematicCallTyping.Controls (identityScheme)
open JointCallExecution.Controls (numberFields touching)

def numberScheme : Scheme sig := ⟨7, [.typed number], .typed number⟩

/-- In the joint protocol two distinct passing declarations are two
typing witnesses, not two executions of the body. The body below is
effectful so a duplicate execution would change both observations. -/
theorem distinct_joint_declarations_do_not_repeat_the_body :
    CallTyped [identityScheme] (numberFields.inputs 0) (numberFields.result 0) ∧
      CallTyped [numberScheme] (numberFields.inputs 0) (numberFields.result 0) ∧
      run (JointCallExecution.checked [identityScheme, numberScheme] numberFields touching) 0 0 =
        ([0], 1) := by
  have first : CallTyped [identityScheme] (numberFields.inputs 0) (numberFields.result 0) :=
    SchematicCallTyping.Controls.matching_polymorphic_call
  have checkedNumber : Checks (Mettapedia.Logic.LP.Subst.id sig) (.typed number)
      [Candidate.plain number] :=
    .typed List.mem_cons_self (by intro pair mem; cases mem) rfl
  have second : CallTyped [numberScheme] (numberFields.inputs 0) (numberFields.result 0) :=
    .call (show numberScheme ∈ [numberScheme] from List.mem_cons_self) _
      (.cons checkedNumber .nil) checkedNumber
  have paired : CallTyped [identityScheme, numberScheme] (numberFields.inputs 0) (numberFields.result 0) := by
    cases first with
    | call member witness inputs result =>
      exact .call (List.mem_cons.mpr (.inl (List.mem_singleton.mp member))) witness inputs result
  have accepted := (JointCallExecution.accepted_exact [identityScheme, numberScheme] numberFields 0).mpr paired
  refine ⟨first, second, ?_⟩
  unfold run
  rw [JointCallExecution.checked_eval (σ := sig) [identityScheme, numberScheme] numberFields touching]
  simp [touching, eval, accepted, collect, finish]

def wrongRange : Scheme sig := ⟨8, numberScheme.domains, .typed string⟩

private theorem wrongRange_refuses :
    ¬ CallTyped [wrongRange] (numberFields.inputs 0) (numberFields.result 0) := by
  intro typed
  cases typed with
  | call member witness inputs result =>
    simp only [List.mem_singleton] at member
    subst_vars
    cases result with
    | typed member _ compared =>
      have chosen := List.mem_singleton.mp member
      subst_vars
      change number = string at compared
      have distinct : ("Number" : String) ≠ "String" := by decide
      exact distinct (Mettapedia.Logic.LP.Term.const.inj compared)

/-- Two execution routes with the same argument domains. One checks both
result declarations after a shared body. The other pays for a second
body before its result check refuses. -/
def resultCheckRun (perDeclaration : Bool) : List Nat × Nat :=
  let check := fun schemes => JointCallExecution.checked schemes numberFields touching
  let body : Body Nat Nat := if perDeclaration then
    .choice (check [numberScheme]) (check [wrongRange]) else check [numberScheme, wrongRange]
  run body 0 0

theorem resultCheckRun_observations :
    resultCheckRun false = ([0], 1) ∧ resultCheckRun true = ([0], 2) := by
  have accepted := distinct_joint_declarations_do_not_repeat_the_body.2.1
  have yes := (JointCallExecution.accepted_exact [numberScheme] numberFields 0).mpr accepted
  have no : JointCallExecution.accepted [wrongRange] numberFields 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro held
    exact wrongRange_refuses ((JointCallExecution.accepted_exact [wrongRange] numberFields 0).mp held)
  have together : CallTyped [numberScheme, wrongRange] (numberFields.inputs 0) (numberFields.result 0) := by
    cases accepted with
    | call member witness arguments result =>
      exact .call (List.mem_cons.mpr (.inl (List.mem_singleton.mp member))) witness arguments result
  have joint := (JointCallExecution.accepted_exact [numberScheme, wrongRange] numberFields 0).mpr together
  simp [resultCheckRun, run, JointCallExecution.checked, JointCallExecution.checkingStates,
    Mettapedia.Machines.OrderedGuardPipeline.guard, andThen, touching, eval, yes, no, joint, collect, finish]

theorem same_input_demands_and_answers_do_not_determine_effects :
    numberScheme.domains = wrongRange.domains ∧
      ¬ Factors (fun branch => (resultCheckRun branch).1) (fun branch => (resultCheckRun branch).2) := by
  refine ⟨rfl, NonTrivialFiber.not_factors ⟨false, true, ?_, ?_⟩⟩
  · simp only [resultCheckRun_observations.1, resultCheckRun_observations.2]
  · rw [resultCheckRun_observations.1, resultCheckRun_observations.2]
    decide

end JointDemand

/-! HE has an ordered read and an invocation-local signature. In this
literal-storage region, a selected signature came from an actual written
declaration, and its Atom port delivers to that invocation's frame. -/
namespace HE

open Mettapedia.Languages.MeTTa.HE (Space)
open Mettapedia.Languages.MeTTa.HE.Spec.Type (AnnotationTypesRel StorageTypesRel rawTypeLookupRel)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed

theorem invocation_of_literal_arrow {space : Space} {policy : Policy}
    {live : List Atom} {scope : List String} {expression expected : Atom}
    {head : String} {declarations : List Atom} {before : Frame}
    {signature : SelectedTypePolicy} {frames : List Frame}
    (visible : AnnotationTypesRel (.symbol head) space.atoms declarations) (present : declarations ≠ [])
    (selected : InvocationSelectionRel space (fun _ => rawTypeLookupRel) policy
      live scope expression (.symbol head) expected before (.selected signature frames)) :
    Assignments.TypeAssignment (space.atoms : Multiset Atom) (.symbol head) signature.functionType := by
  obtain ⟨observed, read, scan⟩ := selected
  have actual : StorageTypesRel space (.symbol head) observed := read
  have written : signature.functionType ∈ declarations := by
    rw [← actual.unique (.symbolKnown visible present)]
    exact scan.selected_origin _ _ rfl
  exact (HETypeQueries.he_has_written_assignment visible).mpr written

theorem held_at_selected_port {space : Space} {dispatch : GroundedDispatch}
    {policy : Policy} {live : List Atom} {scope : List String} {expression expected : Atom}
    {head : String} {declarations : List Atom} {before frame : Frame}
    {signature : SelectedTypePolicy} {frames : List Frame} {port : Nat} {value : Entry.Value}
    (visible : AnnotationTypesRel (.symbol head) space.atoms declarations) (present : declarations ≠ [])
    (selected : InvocationSelectionRel space (fun _ => rawTypeLookupRel) policy
      live scope expression (.symbol head) expected before (.selected signature frames))
    (fromCall : frame ∈ frames) (atPort : signature.argumentTypes[port]? = some Atom.atomType) :
    Assignments.TypeAssignment (space.atoms : Multiset Atom) (.symbol head) signature.functionType ∧
      frame ∈ frames ∧ signature.argumentTypes[port]? = some Atom.atomType ∧
      ∀ results, AtomRel space dispatch (fun _ => rawTypeLookupRel) live scope
        value Atom.atomType frame results (policy := policy) ↔
        results = [(frame.read policy value, frame)] := by
  refine ⟨invocation_of_literal_arrow visible present selected, fromCall, atPort, fun results => ⟨?_, ?_⟩⟩
  · intro delivered
    exact delivered.delivery_exact (Entry.atom_demand policy.reentry _ _)
  · rintro rfl
    exact .delivered (Entry.atom_demand policy.reentry _ _)

end HE

namespace Controls

def atomArrow : Atom := .expression [.symbol "->", .symbol "Atom", .symbol "Atom"]
def numberArrow : Atom := .expression [.symbol "->", .symbol "Number", .symbol "Number"]
def annotation (type : Atom) : Atom := (Content.assignment (.symbol "h") type).syntax
def sumSyntax : Atom := .expression [.symbol "+", .grounded (.int 1), .grounded (.int 2)]
def effectSyntax : Atom := .expression [.symbol "println!", .symbol "side-effect"]
def rule : Atom := (Content.definition (.expression [.symbol "h", .var "x"]) (.var "x")).syntax

def answers (types : List Atom) (argument : Atom) : Option (List Atom × List Atom) :=
  let state : Effects.State := { Effects.empty with core := rule :: types.map annotation }
  match Eval.run (programAt state.core) 32 (Eval.start state (.expression [.symbol "h", argument])) with
  | .complete _ values _ output => some (values, output)
  | _ => none

theorem whole_call_holds_when_either_arrow_demands_atom :
    answers [atomArrow, numberArrow] sumSyntax = some ([sumSyntax], []) ∧
      answers [numberArrow] sumSyntax = some ([.grounded (.int 3)], []) := by decide +kernel

theorem effectful_argument_stays_held :
    answers [atomArrow] effectSyntax = some ([effectSyntax], []) ∧
      answers [] effectSyntax = some ([Effects.boolean true], [.symbol "side-effect"]) := by decide +kernel

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls

local notation "a" => Atom.symbol "A"
local notation "b" => Atom.symbol "B"
local notation "c" => Atom.symbol "C"

def subtype (lower upper : Atom) : Atom := (Content.subtype lower upper).syntax
def world : RetainedTypePayloads.ExternalView :=
  fun kind key => .grounded (.custom kind key)
def supply : TypeReadSupply.Supply := ⟨["caller"], 0⟩

def typeSubject : Atom := .symbol "sample"
def typeWritten : Atom := (Content.assignment typeSubject a).syntax
def subtypeBefore : List Atom := [typeWritten, subtype a b]
def subtypeAfter : List Atom := subtypeBefore ++ [subtype b c]

theorem appended_transitive_subtype_is_static_and_reached :
    Assignments.HasType (fun _ _ => False) (fun _ _ => False)
      (subtypeAfter : Multiset Atom) typeSubject c ∧
    (ScopedSubtypeReads.completeTypes world subtypeBefore "new" (· == ·) 8 [a] supply).1 =
      some [a, b] ∧
    (ScopedSubtypeReads.completeTypes world subtypeAfter "new" (· == ·) 8 [a] supply).1 =
      some [a, b, c] := by
  refine ⟨?_, by cbv⟩
  have written : Assignments.TypeAssignment (subtypeAfter : Multiset Atom) typeSubject a := by
    simp [Assignments.TypeAssignment, subtypeAfter, subtypeBefore, typeWritten]
  have first : Assignments.SubtypeAssignment (subtypeAfter : Multiset Atom) a b := by
    simp [Assignments.SubtypeAssignment, subtypeAfter, subtypeBefore, Content.syntax, subtype]
  have second : Assignments.SubtypeAssignment (subtypeAfter : Multiset Atom) b c := by
    simp [Assignments.SubtypeAssignment, subtypeAfter, Content.syntax, subtype]
  exact ⟨a, .inr written, (Relation.ReflTransGen.single (.inr first)).tail (.inr second)⟩

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.ReachedTypedCalls
