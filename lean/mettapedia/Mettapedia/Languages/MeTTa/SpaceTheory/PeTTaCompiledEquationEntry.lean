module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSourceSpecialization
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenHeadSlots
public import Mettapedia.Languages.MeTTa.PeTTa.EquationEquality
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingRefinement
import all Init.Data.Repr

@[expose] public section

/-!
# Compiled equation entry in the live PeTTa evaluator

Each occurrence in the ordered equations for a head has its own prepared
head tests and source-directed body code. A new call validates that
ordered view. Once it enters, alternatives carry the bindings made at
selection, including across live writes in an earlier body.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaCompiledEquationEntry

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst atomFreeVars)
open Mettapedia.Machines.Specialization.Driving (Prefix)
open PeTTaSourceSpecialization (CapturedBody Code sourceCore)
open SpaceSemantics (Equation Program)

private local instance : DecidableEq Equation := Equation.decideEq

def headEquations (program : Program) (head : String) : List Equation :=
  program.equations.filter (·.head == head)

/-- The lexical slots of the parameters are known before head matching. The
body compiler extends this layout at its own local binders. -/
def parameterLayout (equation : Equation) : List String :=
  (atomFreeVars.atomFreeVarsList equation.arguments).eraseDups

open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (subst)
open PeTTaOccurrenceSlots (capture force lower SlotTerm)

set_option quotPrecheck false in
local notation "renamedEnvironment" => (fun (logical : SubstitutionAlgebra.Subst) (use : Nat) (name : String) =>
  let fresh := Unifying.freshName use name
  some ((logical fresh).getD (.var fresh)))

private theorem subst_renamed (logical : SubstitutionAlgebra.Subst) (use : Nat) :
    ∀ source : Atom, subst (renamedEnvironment logical use) source = subst logical (Unifying.rename use source)
  | .symbol _ | .grounded _ | .var _ => rfl
  | .expression fields => congrArg Atom.expression (list fields)
where
  list : ∀ fields : List Atom,
      subst.substList (renamedEnvironment logical use) fields =
        subst.substList logical (Unifying.rename.renameList use fields)
    | [] => rfl
    | first :: rest => congrArg₂ List.cons (subst_renamed logical use first) (list rest)

/-- Read the renamed lexical identities through the binding image. The
authored syntax and its lowered slots can be shared across clause uses. -/
def captureRenamed (layout : List String) (image : BindingVersions.Image) (use : Nat) : Array Atom :=
  capture layout (renamedEnvironment image.denote use)

theorem captureRenamed_exact (layout : List String) (image : BindingVersions.Image) (bindings : Subst)
    (kept : image.denote = bindings.lookup) (use : Nat) (source : Atom) (code : SlotTerm)
    (lowered : lower layout source = some code) :
    force (captureRenamed layout image use) code = some (Unifying.resolve bindings (Unifying.rename use source)) := by
  rw [captureRenamed, PeTTaOccurrenceSlots.force_lower_view layout _ source code lowered, subst_renamed, kept]
  exact congrArg some (Mettapedia.Languages.ProcessCalculi.MORK.applySubst_eq_subst bindings _).symm

theorem captureRenamed_escape (layout : List String) (image : BindingVersions.Image) (use : Nat) :
    captureRenamed layout image.escape use = captureRenamed layout image use := by
  exact congrArg (fun logical => capture layout (renamedEnvironment logical use))
    (BindingVersions.escape_exact image)

structure CompiledEquation where
  occurrence : Nat
  headCode : PeTTaRigidHead.Clause
  headExact : headCode = PeTTaRigidHead.compileClause headCode.source
  bodyCode : Code (parameterLayout headCode.source) headCode.source.body

def lowerEquation (ordinal : Nat) (source : Equation) : CompiledEquation :=
  ⟨ordinal, PeTTaRigidHead.compileClause source, rfl,
    PeTTaSourceSpecialization.compile (parameterLayout source) source.body⟩

structure EnteredEquation where
  occurrence : Nat
  body : CapturedBody

def CompiledEquation.select (entry : CompiledEquation) (head : String) (values : List Atom) :
    Option EnteredEquation :=
  match entry.headCode.run head values with
  | some (.evaluate bindings _) =>
      some ⟨entry.occurrence, ⟨_, entry.headCode.source.body, bindings, entry.bodyCode⟩⟩
  | _ => none

theorem CompiledEquation.select_exact (entry : CompiledEquation) (head : String) (values : List Atom) :
    (entry.select head values).map (fun entered => entered.body.control) =
      PeTTaRigidHead.matchExact entry.headCode.source head values := by
  have shape : entry.headCode.run head values = PeTTaRigidHead.matchExact entry.headCode.source head values :=
    (congrArg (fun code => code.run head values) entry.headExact).trans
      (PeTTaRigidHead.compiled_clause_exact entry.headCode.source head values)
  rw [CompiledEquation.select, shape]
  by_cases same : entry.headCode.source.head = head
  · rw [PeTTaRigidHead.matchExact, ite_eq_left same]
    cases SpaceSemantics.matchValue.matchValues [] entry.headCode.source.arguments values <;> rfl
  · simp [PeTTaRigidHead.matchExact, same]

def lowerEquations : Nat → List Equation → List CompiledEquation
  | _, [] => []
  | ordinal, first :: rest => lowerEquation ordinal first :: lowerEquations (ordinal + 1) rest

private theorem controls_exact (ordinal : Nat) (equations : List Equation) (head : String) (values : List Atom) :
    ((lowerEquations ordinal equations).filterMap fun entry => entry.select head values).map
      (fun result => result.body.control) =
    equations.filterMap (fun entry => PeTTaRigidHead.matchExact entry head values) := by
  simp only [List.map_filterMap, CompiledEquation.select_exact]
  induction equations generalizing ordinal with
  | nil => rfl
  | cons first rest ih =>
      simp only [lowerEquations, List.filterMap_cons, ih, lowerEquation, PeTTaRigidHead.compileClause]

structure CompiledHead (head : String) where
  authored : List Equation
  entries : List CompiledEquation
  emitted : entries = lowerEquations 0 authored

def prepare (program : Program) (head : String) : CompiledHead head :=
  let ordered := headEquations program head
  ⟨ordered, lowerEquations 0 ordered, rfl⟩

def CompiledHead.select {head : String} (plan : CompiledHead head) (values : List Atom) :
    List EnteredEquation :=
  plan.entries.filterMap fun clause => clause.select head values

theorem CompiledHead.select_exact {head : String} (plan : CompiledHead head) (program : Program)
    (same : plan.authored = headEquations program head) (values : List Atom) :
    (plan.select values).map (fun entered => entered.body.control) = Eval.clauses program head values := by
  rw [CompiledHead.select, plan.emitted, controls_exact, same, Eval.clauses_use_only_the_named_equations]
  unfold headEquations
  apply List.filterMap_congr
  intro equation seen
  have found : equation.head = head := beq_iff_eq.mp (List.mem_filter.mp seen).2
  simp [PeTTaRigidHead.matchExact, found]

def readyCall (caller : Eval.Configuration) (bindings : Subst) (head : String)
    (values : List Atom) (index : Nat) : Eval.Configuration :=
  { caller with control := .arguments bindings (.function head) [] values index }

theorem CompiledHead.dispatch_exact {head : String} (plan : CompiledHead head)
    (caller : Eval.Configuration) (bindings : Subst) (values : List Atom) (index : Nat)
    (live : plan.authored = headEquations (SpaceSemantics.index caller.state.core) head)
    (pureDispatch : (Eval.ioHead head || StdLib.known head) = false)
    (saturated : values.length ∈ Eval.arities (SpaceSemantics.index caller.state.core) head) :
    ProgramReplay.LiveRegistry.step (readyCall caller bindings head values index) =
      some (CapturedBody.queue caller ((plan.select values).map EnteredEquation.body)) := by
  have noIO : Eval.ioHead head = false := by cases h : Eval.ioHead head <;> simp_all
  have noIntrinsic : StdLib.known head = false := by simpa [noIO] using pureDispatch
  rw [ProgramReplay.LiveRegistry.step_eq_indexed]
  simp only [readyCall, Eval.step, noIO, noIntrinsic, Bool.false_eq_true, ↓reduceIte,
    Eval.application_saturated saturated, CapturedBody.queue, List.map_map, Function.comp_def,
    plan.select_exact _ live values]

/-- View matching is structural here. A host index may replace it with any
checked read stamp that entails the same ordered equation view. -/
def CompiledHead.enter {head : String} (plan : CompiledHead head) (caller : Eval.Configuration)
    (bindings : Subst) (values : List Atom) (index fuel : Nat) :
    Option (Prefix sourceCore (readyCall caller bindings head values index) fuel) :=
  letI : DecidableEq Equation := Equation.decideEq
  let live := SpaceSemantics.index caller.state.core
  if same : plan.authored = headEquations live head then
    if ordinary : (Eval.ioHead head || StdLib.known head) = false then
      if saturated : values.length ∈ Eval.arities live head then
        some (CapturedBody.enterQueue _ caller ((plan.select values).map EnteredEquation.body)
          (plan.dispatch_exact caller bindings values index same ordinary saturated) fuel)
      else none
    else none
  else none

/-- A declined view continues at the live call. An entered view resumes at
the paid boundary and retains all selected alternatives. -/
def run {head : String} (plan : CompiledHead head) (caller : Eval.Configuration) (bindings : Subst)
    (values : List Atom) (index fuel : Nat) : Eval.Configuration × Nat :=
  match plan.enter caller bindings values index fuel with
  | none => sourceCore.runSlice fuel (readyCall caller bindings head values index)
  | some engaged =>
      let remaining := sourceCore.runSlice (fuel - engaged.used) engaged.target
      (remaining.1, engaged.used + remaining.2)

theorem run_exact {head : String} (plan : CompiledHead head) (caller : Eval.Configuration) (bindings : Subst)
    (values : List Atom) (index fuel : Nat) :
    run plan caller bindings values index fuel =
      sourceCore.runSlice fuel (readyCall caller bindings head values index) := by
  unfold run
  split
  · rfl
  · rename_i engaged _
    exact engaged.continue_exact

private theorem filtered_head_code (ordinal : Nat) (equations : List Equation) (keep : Equation → Bool) :
    ((lowerEquations ordinal equations).filter fun entry => keep entry.headCode.source).map
      CompiledEquation.headCode = (equations.filter keep).map PeTTaRigidHead.compileClause := by
  induction equations generalizing ordinal with
  | nil => rfl
  | cons first rest ih =>
      cases kept : keep first <;>
        simp [lowerEquations, lowerEquation, PeTTaRigidHead.compileClause, kept, ih]

/-- Open entry shares the compiled rigid tests and can capture surviving
fields in private slots. Demands that may bind the caller go to the unifier. -/
def CompiledHead.selectOpen {head : String} (plan : CompiledHead head) (bindings : Subst)
    (values : List Atom) (use : Nat) : Option (Unifying.Control × Nat) :=
  let matchingArity := (plan.entries.filter fun entry =>
    entry.headCode.source.arguments.length == values.length).map CompiledEquation.headCode
  (PeTTaOpenHeadSlots.selectCompiled bindings values use matchingArity).map fun selected =>
    (.sequence selected [], matchingArity.length)

theorem CompiledHead.selectOpen_exact {head : String} (plan : CompiledHead head)
    (registry : Program) (live : List Equation) (bindings : Subst) (values : List Atom) (use : Nat)
    (same : plan.authored = live.filter (·.head == head)) (valid : Unifying.Idempotent bindings)
    (saturated : values.length ∈ Eval.arities registry head) :
    plan.selectOpen bindings values use = Unifying.application registry live head values bindings use := by
  have candidateCode :
      ((plan.entries.filter fun entry => entry.headCode.source.arguments.length == values.length).map
        CompiledEquation.headCode) =
      (Unifying.candidates live head values.length).map PeTTaRigidHead.compileClause := by
    rw [plan.emitted, filtered_head_code 0 plan.authored
      (fun equation => equation.arguments.length == values.length), same, List.filter_filter,
      Unifying.candidates]
    simp only [Bool.and_comm]
  rw [CompiledHead.selectOpen, candidateCode, List.length_map, PeTTaOpenHeadSlots.selectCompiled_exact _ _ valid]
  exact PeTTaRigidHead.Open.entered_application_exact registry live head values bindings valid use saturated

def openApplication {head : String} (plan : CompiledHead head) (registry : Program) (live : List Equation)
    (bindings : Subst) (values : List Atom) (use : Nat) : Option (Unifying.Control × Nat) :=
  letI : DecidableEq Equation := Equation.decideEq
  if plan.authored = live.filter (·.head == head) ∧ values.length ∈ Eval.arities registry head then
    plan.selectOpen bindings values use
  else Unifying.application registry live head values bindings use

theorem openApplication_exact {head : String} (plan : CompiledHead head) (registry : Program)
    (live : List Equation) (bindings : Subst) (values : List Atom) (use : Nat)
    (valid : Unifying.Idempotent bindings) :
    openApplication plan registry live bindings values use =
      Unifying.application registry live head values bindings use := by
  unfold openApplication
  split
  · rename_i check
    exact plan.selectOpen_exact registry live bindings values use check.1 valid check.2
  · rfl

/-- A call retains its authored operand order and layout. Its code reads
these operands from the captured binding image at the ready call. -/
structure OpenArguments (layout : List String) (written : List Atom) where
  code : List SlotTerm
  emitted : lower.lowerArgs layout written = some code

def prepareOpenArguments (layout : List String) (written : List Atom) : Option (OpenArguments layout written) :=
  match lowered : lower.lowerArgs layout written with
  | none => none
  | some code => some ⟨code, lowered⟩

def OpenArguments.read {layout : List String} {written : List Atom} (plan : OpenArguments layout written)
    (image : BindingVersions.Image) : Option (List Atom) :=
  force.forceArgs (capture layout image.denote) plan.code

theorem OpenArguments.read_exact {layout : List String} {written : List Atom} (plan : OpenArguments layout written)
    (image : BindingVersions.Image) (bindings : Subst) (kept : image.denote = bindings.lookup) :
    plan.read image = some (written.map (Unifying.resolve bindings)) := by
  have listed (arguments : List Atom) :
      Mettapedia.Languages.ProcessCalculi.MORK.applySubst.applySubstList bindings arguments =
        arguments.map (Unifying.resolve bindings) := by
    induction arguments with
    | nil => rfl
    | cons argument rest ih =>
      simp only [Mettapedia.Languages.ProcessCalculi.MORK.applySubst.applySubstList, List.map_cons, ih]
  simpa only [OpenArguments.read, kept, listed] using
    (PeTTaOccurrenceSlots.force_lower.force_lowerArgs layout bindings written plan.code plan.emitted)

/-- An already demanded operand can keep its source in the continuation.
Read it through the captured branch image at the consumer, where the
source unifier's refinement absorbs the earlier substitution. -/
theorem OpenArguments.read_after_refinement {layout : List String} {written : List Atom}
    (plan : OpenArguments layout written) (before after : Subst) (captured reached : BindingVersions.Image)
    (capturedExact : captured.denote = before.lookup) (reachedExact : reached.denote = after.lookup)
    (refined : Unifying.Refines before after) :
    plan.read reached = (plan.read captured).map (List.map (Unifying.resolve after)) := by
  have read (term : Atom) :
      Unifying.resolve after (Unifying.resolve before term) = Unifying.resolve after term := refined term
  simp only [plan.read_exact captured before capturedExact, plan.read_exact reached after reachedExact,
    Option.map_some, List.map_map, Function.comp_def, read]

/-- Read retained operands independently at each reached producer answer.
The ordered list includes one read for every answer, including repeats. -/
theorem OpenArguments.read_after_producer {layout : List String} {written : List Atom}
    (plan : OpenArguments layout written) {registry : Program} {initial : Subst}
    {producer returned : Unifying.Configuration}
    (steps : Relation.ReflTransGen (Unifying.Transition registry) producer returned)
    (valid : Unifying.ConfigurationRefines initial producer)
    (answers : List Unifying.Answer) (complete : returned.control = .returned answers)
    (captured : BindingVersions.Image) (kept : captured.denote = initial.lookup) :
    (answers.map fun answer =>
      plan.read (.shared (.root answer.bindings.lookup))) =
      answers.map (fun answer => (plan.read captured).map (List.map (Unifying.resolve answer.bindings))) := by
  apply List.map_congr_left
  intro answer member
  have refined := (Unifying.reached_answers_refine steps valid answers complete answer member).2
  exact plan.read_after_refinement initial answer.bindings captured _ kept rfl refined

def readyOpenSource (caller : Unifying.Configuration) (bindings : Subst) (head : String)
    (written : List Atom) (index : Nat) : Unifying.Configuration :=
  { caller with control := .arguments bindings (.function head) [] written index }

/-- A declined view continues at the ready call. At this boundary all
producer observations have already taken place. -/
def stepCapturedOpen {layout : List String} {written : List Atom} {head : String} (plan : CompiledHead head)
    (operands : Option (OpenArguments layout written)) (registry : Program) (caller : Unifying.Configuration)
    (bindings : Subst) (image : BindingVersions.Image) (index : Nat) : Option Unifying.Configuration :=
  let live := readyOpenSource caller bindings head written index
  if Eval.ioHead head = false ∧ head ≠ "remove-atom" ∧ head ≠ "match" ∧ StdLib.known head = false then
    match operands.bind (·.read image) with
    | none => Unifying.step registry live
    | some values =>
        (openApplication plan (Unifying.codeRegistry registry caller.privateCode)
          (Unifying.codeEquations caller.state caller.privateCode) bindings values caller.uses).map
            fun (control, used) => { caller with control, uses := caller.uses + used }
  else Unifying.step registry live

theorem stepCapturedOpen_exact {layout : List String} {written : List Atom} {head : String} (plan : CompiledHead head)
    (operands : Option (OpenArguments layout written)) (registry : Program) (caller : Unifying.Configuration)
    (bindings : Subst) (image : BindingVersions.Image) (index : Nat)
    (kept : image.denote = bindings.lookup) (valid : Unifying.Idempotent bindings) :
    stepCapturedOpen plan operands registry caller bindings image index =
      Unifying.step registry (readyOpenSource caller bindings head written index) := by
  by_cases ordinary : Eval.ioHead head = false ∧ head ≠ "remove-atom" ∧ head ≠ "match" ∧ StdLib.known head = false
  · cases operands with
    | none => simp [stepCapturedOpen, ordinary]
    | some code =>
      rw [stepCapturedOpen, ite_eq_left ordinary, Option.bind_some, code.read_exact image bindings kept]
      dsimp only
      rw [openApplication_exact _ _ _ _ _ _ valid]
      rcases ordinary with ⟨noIO, noRemove, noMatch, noIntrinsic⟩
      simp only [readyOpenSource, Unifying.step, noIO, noRemove, noMatch, noIntrinsic, Bool.false_eq_true,
        ↓reduceIte]
      cases Unifying.application (Unifying.codeRegistry registry caller.privateCode)
          (Unifying.codeEquations caller.state caller.privateCode) head
          (written.map (Unifying.resolve bindings)) bindings caller.uses <;> rfl
  · simp [stepCapturedOpen, ordinary]

namespace ArgumentDemand

def fixedSymbolShape : SlotTerm → Option (String × Nat)
  | .node (.literal (.symbol head) :: fields) => some (head, fields.length + 1)
  | _ => none

/-- Symbol-headed carriers of immediate values. Private tagged carriers
have a different head kind. A carrier's payload must still be checked. -/
def symbolValueHead (head : String) (length : Nat) : Bool :=
  (length == 2 && head == "prolog:compound") || (length == 3 && head == "Lam")

structure CarrierTest where
  isValue : Atom → Bool
  symbolHead : ∀ (head : String) (fields : List Atom),
    isValue (.expression (.symbol head :: fields)) = true → symbolValueHead head (fields.length + 1) = true

/-- The eager scheduler's decision on a reified open operand. -/
def eagerNeedsEvaluation (carriers : CarrierTest) (authoredValue : Bool) (value : Atom) : Bool :=
  !authoredValue && match value with
  | .expression (_ :: _) => !carriers.isValue value
  | _ => false

def defers (authoredValue : Bool) (code : SlotTerm) : Bool :=
  !authoredValue && (fixedSymbolShape code).any (fun (head, length) => !symbolValueHead head length)

private theorem forceArgs_length (slots : Array Atom) {codes : List SlotTerm} {values : List Atom}
    (reified : force.forceArgs slots codes = some values) : values.length = codes.length := by
  induction codes generalizing values with
  | nil =>
    simp [force.forceArgs] at reified
    subst values
    rfl
  | cons first rest ih =>
    cases head : force slots first with
    | none => simp [force.forceArgs, head] at reified
    | some headValue =>
      cases tail : force.forceArgs slots rest with
      | none => simp [force.forceArgs, head, tail] at reified
      | some restValues =>
        simp only [force.forceArgs, head, tail] at reified
        change some (headValue :: restValues) = some values at reified
        injection reified with reified
        subst values
        simp [ih tail]

theorem fixedSymbolShape_readback (slots : Array Atom) {code : SlotTerm} {head : String} {length : Nat}
    {value : Atom} (found : fixedSymbolShape code = some (head, length)) (reified : force slots code = some value) :
    ∃ fields, value = .expression (.symbol head :: fields) ∧ fields.length + 1 = length := by
  match code with
  | .node (.literal (.symbol writtenHead) :: writtenFields) =>
    have shape : writtenHead = head ∧ writtenFields.length + 1 = length := by
      simpa [fixedSymbolShape] using found
    cases pulled : force.forceArgs slots writtenFields with
    | none => simp [force, force.forceArgs, pulled] at reified
    | some fields =>
      simp [force, force.forceArgs, pulled] at reified
      refine ⟨fields, ?_, ?_⟩
      · rw [← reified, shape.1]
      · rw [forceArgs_length slots pulled, shape.2]
  | .literal _ | .read _ | .node [] | .node (.read _ :: _) | .node (.node _ :: _)
  | .node (.literal (.grounded _) :: _) | .node (.literal (.expression _) :: _)
  | .node (.literal (.var _) :: _) => simp [fixedSymbolShape] at found

/-- The preparation pass can classify this occurrence without walking the
arguments or rebuilding their images. -/
theorem eagerNeedsEvaluation_of_defers (carriers : CarrierTest) (authoredValue : Bool)
    (slots : Array Atom) {code : SlotTerm} {value : Atom}
    (admitted : defers authoredValue code = true) (reified : force slots code = some value) :
    eagerNeedsEvaluation carriers authoredValue value = true := by
  have split : authoredValue = false ∧
      (fixedSymbolShape code).any (fun (head, length) => !symbolValueHead head length) = true := by
    simpa [defers] using admitted
  obtain ⟨valueRole, inspected⟩ := split
  cases certificate : fixedSymbolShape code with
  | none => simp [certificate] at inspected
  | some shape =>
    obtain ⟨head, length⟩ := shape
    obtain ⟨fields, rfl, width⟩ := fixedSymbolShape_readback slots certificate reified
    have plain : symbolValueHead head (fields.length + 1) = false := by
      rw [width]
      simpa [certificate] using inspected
    have nonCarrier : carriers.isValue (.expression (.symbol head :: fields)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      have contradiction := carriers.symbolHead head fields hit
      simp [plain] at contradiction
    simp [eagerNeedsEvaluation, valueRole, nonCarrier]

theorem authored_readback (carriers : CarrierTest) {layout : List String} {written : Atom} {code : SlotTerm}
    (lowered : lower layout written = some code) (image : BindingVersions.Image) (bindings : Subst)
    (kept : image.denote = bindings.lookup) (authoredValue : Bool) (admitted : defers authoredValue code = true) :
    eagerNeedsEvaluation carriers authoredValue (Unifying.resolve bindings written) = true := by
  apply eagerNeedsEvaluation_of_defers carriers authoredValue (capture layout image.denote) admitted
  rw [kept]
  exact PeTTaOccurrenceSlots.force_lower layout bindings written code lowered

def source (caller : Unifying.Configuration) (bindings : Subst) (target : Eval.Target)
    (written : Atom) (pending values : List Atom) (index : Nat) : Unifying.Configuration :=
  { caller with control := .arguments bindings target (written :: pending) values index }

set_option quotPrecheck false in
local notation "rawDemand" => (fun (registry : Program) (target : Eval.Target) (index : Nat) =>
  match target with
  | .function head => Eval.argumentIsRaw registry head index
  | .data => false)

/-- The selected operand starts with its actual continuation, so subsequent
effects and results use the source scheduler. -/
def enter (code : SlotTerm) (authoredValue : Bool) (registry : Program)
    (caller : Unifying.Configuration) (bindings : Subst) (target : Eval.Target)
    (written : Atom) (pending values : List Atom) (index : Nat) : Option Unifying.Configuration :=
  if defers authoredValue code && !rawDemand registry target index then
    some { caller with
      control := .evaluate bindings written
      frames := .argument target pending values index :: caller.frames }
  else Unifying.step registry (source caller bindings target written pending values index)

theorem enter_exact (code : SlotTerm) (authoredValue : Bool) (registry : Program)
    (caller : Unifying.Configuration) (bindings : Subst) (target : Eval.Target)
    (written : Atom) (pending values : List Atom) (index : Nat) :
    enter code authoredValue registry caller bindings target written pending values index =
      Unifying.step registry (source caller bindings target written pending values index) := by
  unfold enter
  split
  · rename_i admitted
    have selected : defers authoredValue code = true ∧ rawDemand registry target index = false := by
      simpa using admitted
    cases target with
    | data => rfl
    | function head =>
      have later : Eval.argumentIsRaw registry head index = false := selected.2
      simp [source, Unifying.step, later]
  · rfl

theorem ordinary_open_operand :
    defers false (.node [.literal (.symbol "work"), .read 0]) = true := by decide +kernel

theorem carriers_and_value_roles_keep_their_boundary :
    defers false (.node [.literal (.symbol "prolog:compound"), .read 0]) = false ∧
    defers false (.node [.literal (.symbol "Lam"), .read 0, .read 1]) = false ∧
    defers false (.node [.read 0, .read 1]) = false ∧
    defers true (.node [.literal (.symbol "work"), .read 0]) = false := by decide +kernel

theorem interleaved_ready_operands :
    let read := fun (bindings : Subst) => (prepareOpenArguments ["held"] [.var "held"]).bind
      (·.read (.shared (.root bindings.lookup)))
    let left : Subst := [("held", .symbol "left")]
    let right : Subst := [("held", .symbol "right")]
    [left, right, left].map read = [some [.symbol "left"], some [.symbol "right"], some [.symbol "left"]] := by
  decide +kernel

theorem invalidated_capture_cannot_reuse_source :
    let before : Subst := [("held", .symbol "old")]
    let after : Subst := [("held", .symbol "new")]
    ¬ Unifying.Refines before after := by
  change ¬ Unifying.Refines [("held", .symbol "old")] [("held", .symbol "new")]
  intro refined
  have changed := refined (.var "held")
  simp [Unifying.resolve, Mettapedia.Languages.ProcessCalculi.MORK.applySubst,
    Mettapedia.Languages.ProcessCalculi.MORK.Subst.lookup] at changed

end ArgumentDemand

namespace Examples

set_option quotPrecheck false in
local notation "nested" => (fun (tag : String) (payload : Atom) =>
  Atom.expression [.symbol "Node", .expression [.symbol tag, payload]])

set_option quotPrecheck false in
local notation "hit" => (show Equation from ⟨"pick", [nested "Left" (.var "value")],
    .expression [.symbol "let", .var "bound", .var "value", .var "bound"]⟩)

set_option quotPrecheck false in
local notation "absent" => (show Equation from ⟨"pick", [nested "Right" (.var "value")], .symbol "miss"⟩)
set_option quotPrecheck false in
local notation "tail" => (show Equation from ⟨"pick", [.var "value"], .symbol "last"⟩)

set_option quotPrecheck false in
local notation "exampleCall" => (fun (rows : List Atom) => Eval.start (NamedSpaces.Store.new rows []) (.symbol "start"))

set_option quotPrecheck false in
local notation "openCaller" => (fun (rows : List Atom) => (show Unifying.Configuration from
  { state := NamedSpaces.Store.new rows [], control := .returned [], uses := 11 }))

set_option quotPrecheck false in
local notation "openQueueSize" => (fun (selected : Unifying.Configuration) =>
  match selected.control with
  | .sequence queue _ => (queue.length, selected.uses)
  | _ => (0, selected.uses))

theorem open_capture_matches_each_repeated_occurrence :
    let rows := [(absent).toAtom, (hit).toAtom, (hit).toAtom, (tail).toAtom]
    let registry := SpaceSemantics.index rows
    let bindings : Subst := [("held", nested "Left" (.var "unbound"))]
    let image := BindingVersions.Image.shared (.root bindings.lookup)
    let operands := prepareOpenArguments ["held"] [.var "held"]
    (stepCapturedOpen (prepare registry "pick") operands registry (openCaller rows)
      bindings image 1).map openQueueSize = some (3, 15) := by
  decide +kernel

theorem stale_open_view_uses_current_ordered_occurrences :
    let rows := [(hit).toAtom, (hit).toAtom]
    let registry := SpaceSemantics.index rows
    let original := prepare (SpaceSemantics.index [(hit).toAtom]) "pick"
    let bindings : Subst := [("held", nested "Left" (.var "unbound"))]
    let image := BindingVersions.Image.shared (.root bindings.lookup)
    (stepCapturedOpen original (prepareOpenArguments ["held"] [.var "held"])
      registry (openCaller rows) bindings image 1).map openQueueSize = some (2, 13) := by
  decide +kernel

theorem compiled_occurrences_keep_order_and_equal_repetitions :
    let rows := [(absent).toAtom, (hit).toAtom, (hit).toAtom, (tail).toAtom]
    let caller := exampleCall rows
    let plan := prepare (SpaceSemantics.index rows) "pick"
    let values := [nested "Left" (.symbol "payload")]
    let entered := (plan.enter caller [] values 1 100).map (fun segment =>
      (segment.used, segment.target.control))
    let final := run plan caller [] values 1 100
    (plan.select values).map EnteredEquation.occurrence = [1, 2, 3] ∧
      entered = some (7, .returned [.symbol "payload"]) ∧
      final.1.control = .returned [.symbol "payload", .symbol "payload", .symbol "last"] := by
  decide +kernel

theorem unrelated_definition_preserves_prepared_view :
    let rows := [(hit).toAtom]
    let unrelated : Equation := ⟨"other", [], .symbol "separate"⟩
    let caller := exampleCall (unrelated.toAtom :: rows)
    let plan := prepare (SpaceSemantics.index rows) "pick"
    let values := [nested "Left" (.symbol "payload")]
    (plan.enter caller [] values 1 100).map (fun segment => segment.target.control) =
      some (.returned [.symbol "payload"]) := by
  decide +kernel

set_option quotPrecheck false in
local notation "published" => (show Equation from ⟨"read", [], .symbol "new"⟩)
set_option quotPrecheck false in
local notation "writer" => (show Equation from ⟨"read", [],
  .expression [.symbol "add-atom", Effects.handleValue .self, (published).toAtom]⟩)
set_option quotPrecheck false in
local notation "old" => (show Equation from ⟨"read", [], .symbol "old"⟩)

theorem entered_choice_survives_write_and_new_call_declines_old_plan :
    let rows := [(writer).toAtom, (old).toAtom]
    let before := exampleCall rows
    let plan := prepare (SpaceSemantics.index rows) "read"
    let first := (plan.enter before [] [] 0 100).map (fun segment =>
      (segment.used, segment.target.control))
    let after := (run plan before [] [] 0 100).1
    first = some (2, .evaluate [] (writer).body) ∧
      after.state.core = [(writer).toAtom, (old).toAtom, (published).toAtom] ∧
      after.control = .returned [Effects.boolean true, .symbol "old"] ∧
      (plan.enter after [] [] 0 100).isNone = true ∧
      (run plan after [] [] 0 100).1.control =
        .returned [Effects.boolean true, .symbol "old", .symbol "new"] := by
  decide +kernel

theorem partial_call_keeps_its_live_boundary :
    let rows := [(hit).toAtom]
    let caller := exampleCall rows
    let plan := prepare (SpaceSemantics.index rows) "pick"
    (plan.enter caller [] [] 0 100).isNone = true ∧
      (run plan caller [] [] 0 100).1.control = .returned [Eval.partialValue "pick" []] := by
  decide +kernel

set_option quotPrecheck false in
local notation "alternativesAndUses" => (fun (selection : Unifying.Control × Nat) =>
  match selection with
  | (.sequence selected _, used) => (selected.length, used)
  | (_, used) => (0, used))

theorem unknown_head_field_remains_eligible_for_exact_unification :
    let rows := [(absent).toAtom, (hit).toAtom]
    let program := SpaceSemantics.index rows
    let plan := prepare program "pick"
    (openApplication plan program program.equations [] [.var "argument"] 5).map alternativesAndUses =
      some (2, 2) := by
  decide +kernel

theorem rigid_clash_keeps_the_clause_use_debit :
    let rows := [(absent).toAtom, (hit).toAtom]
    let program := SpaceSemantics.index rows
    let plan := prepare program "pick"
    (openApplication plan program program.equations [] [nested "Left" (.var "argument")] 5).map
      alternativesAndUses = some (1, 2) := by
  decide +kernel

theorem fresh_slots_preserve_bound_and_unbound_variables :
    let bindings : Subst := [(Unifying.freshName 8 "x", .symbol "caller-value")]
    let image := BindingVersions.Image.shared (.root bindings.lookup)
    let written := .expression [.symbol "payload", .var "x", .var "new", .var "x"]
    let plan := lower ["x", "new"] written
    plan.bind (force (captureRenamed ["x", "new"] image 8)) =
      some (.expression [.symbol "payload", .symbol "caller-value", .var "new#8", .symbol "caller-value"]) ∧
    plan.bind (force (captureRenamed ["x", "new"] image 9)) =
      some (.expression [.symbol "payload", .var "x#9", .var "new#9", .var "x#9"]) := by
  decide +kernel

end Examples

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaCompiledEquationEntry
