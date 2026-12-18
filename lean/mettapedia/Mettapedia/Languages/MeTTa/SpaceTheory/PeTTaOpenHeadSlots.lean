module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOccurrenceSlots

/-!
# Open arguments at a compiled equation head

A rigid test on a reached argument can rule out a clause. A resolved
constructor can expose fields that fill private slots, including fields
that still refer to caller variables. A comparison needing caller
bindings goes through the source unifier before the body is entered.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenHeadSlots

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst atomFreeVars)
open PeTTaOccurrenceSlots.OpenOperands (ReadsFields)
open Unifying

inductive HeadMatch (bindings : Subst) (patterns values : List Atom) where
  | rigidMiss (miss : PeTTaRigidHead.Open.admitsArguments patterns values bindings = false)
  | slots (updates : Subst) (reads : ReadsFields bindings patterns values updates)
  | unifier

def HeadMatch.execute {bindings : Subst} {patterns values : List Atom} :
    HeadMatch bindings patterns values → Unified
  | .rigidMiss _ => .clash
  | .slots updates _ => .ok (updates.reverse ++ bindings)
  | .unifier => unifyArguments bindings patterns values

theorem HeadMatch.execute_exact {bindings : Subst} {patterns values : List Atom}
    (valid : Idempotent bindings) (matchHead : HeadMatch bindings patterns values) :
    matchHead.execute = unifyArguments bindings patterns values := by
  cases matchHead with
  | rigidMiss miss => exact (PeTTaRigidHead.Open.rejected_arguments_clash valid miss).symm
  | slots _ reads => exact reads.arguments_exact.symm
  | unifier => rfl

def freshLocal (key : String) (bindings : Subst) : Bool :=
  bindings.all fun binding =>
    decide (binding.1 ≠ key) && decide (key ∉ atomFreeVars binding.2)

theorem freshLocal_sound {key : String} {bindings : Subst}
    (checked : freshLocal key bindings = true) : FreshLocal key bindings := by
  intro binding present
  have both := List.all_eq_true.mp checked binding present
  simp only [Bool.and_eq_true, decide_eq_true_eq] at both
  exact ⟨both.1, fun name member same => both.2 (same ▸ member)⟩

open PeTTaOccurrenceSlots.OpenOperands (ReadsPattern) in
mutual
  /-- Read a linear head from ready terms, borrowing open fields into fresh
  slots. Comparing a flexible field with a rigid pattern leaves the unifier
  responsible for any writes to the caller's bindings. -/
  def readPattern (bindings : Subst) (pattern value : Atom) :
      Option {updates : Subst // ReadsPattern bindings pattern value updates} :=
    match pattern, value with
    | .var key, value =>
        if fresh : freshLocal key bindings = true then
          if avoids : key ∉ atomFreeVars value then
            if ready : resolve bindings value = value then
              some ⟨[(key, value)], .slot key value (freshLocal_sound fresh) avoids ready⟩
            else none
          else none
        else none
    | .symbol expected, .symbol found =>
        if same : expected = found then
          if ordinary : expected ≠ "quote" then
            some ⟨[], same ▸ ReadsPattern.symbol bindings expected ordinary⟩
          else none
        else none
    | .expression patterns, .expression values =>
        if ordinary : consView patterns = false then
          if ready : resolve bindings (.expression values) = .expression values then
            (readFields bindings patterns values).map fun ⟨updates, fields⟩ =>
              ⟨updates, .tuple ordinary ready fields⟩
          else none
        else none
    | _, _ => none
  termination_by sizeOf pattern

  def readFields (bindings : Subst) (patterns values : List Atom) :
      Option {updates : Subst // ReadsFields bindings patterns values updates} :=
    match patterns, values with
    | [], [] => some ⟨[], .nil bindings⟩
    | pattern :: patterns, value :: values => do
        let ⟨first, head⟩ ← readPattern bindings pattern value
        let ⟨later, tail⟩ ← readFields (first.reverse ++ bindings) patterns values
        pure ⟨first ++ later, .cons head tail⟩
    | _, _ => none
  termination_by sizeOf patterns
end

def readReadyHead (bindings : Subst) (patterns values : List Atom) : HeadMatch bindings patterns values :=
  match readFields bindings patterns values with
  | some ⟨updates, reads⟩ => .slots updates reads
  | none => .unifier

/-- Admission distinguishes a known clash, private captures, and a comparison
which may refine the caller. Failed speculative reads publish no changes. -/
def checkedHead (bindings : Subst) (patterns values : List Atom) : HeadMatch bindings patterns values :=
  if miss : PeTTaRigidHead.Open.admitsArguments patterns values bindings = false then
    .rigidMiss miss
  else readReadyHead bindings patterns values

theorem checkedHead_exact (bindings : Subst) (patterns values : List Atom) (valid : Idempotent bindings) :
    (checkedHead bindings patterns values).execute = unifyArguments bindings patterns values :=
  HeadMatch.execute_exact valid _

/-- Every admission is about a particular fresh use of a source clause. -/
abbrev HeadPlan (bindings : Subst) (values : List Atom) :=
  (use : Nat) → (equation : SpaceSemantics.Equation) →
    HeadMatch bindings (equation.arguments.map (rename use)) values

def HeadMatch.usesSlots {bindings : Subst} {patterns values : List Atom} :
    HeadMatch bindings patterns values → Bool
  | .slots _ _ => true
  | _ => false

def HeadMatch.needsUnifier {bindings : Subst} {patterns values : List Atom} :
    HeadMatch bindings patterns values → Bool
  | .unifier => true
  | _ => false

def selections (bindings : Subst) (values : List Atom) (plan : HeadPlan bindings values) :
    Nat → List SpaceSemantics.Equation → Option (List Control)
  | _, [] => some []
  | use, equation :: rest => do
      let others ← selections bindings values plan (use + 1) rest
      match (plan use equation).execute with
      | .ok bound => some (.evaluate bound (rename use equation.body) :: others)
      | .clash => some others
      | .exhausted => none

theorem selections_exact (bindings : Subst) (values : List Atom) (valid : Idempotent bindings)
    (plan : HeadPlan bindings values) (use : Nat) (equations : List SpaceSemantics.Equation) :
    selections bindings values plan use equations = Unifying.selections bindings values use equations := by
  induction equations generalizing use with
  | nil => rfl
  | cons equation rest ih =>
      simp only [selections, Unifying.selections, ih, HeadMatch.execute_exact valid]
      rfl

/-- Select the same ordered continuations from the reached theory and
charge the same source uses, including clauses rejected by a rigid test. -/
theorem entered_application_exact (registry : SpaceSemantics.Program)
    (live : List SpaceSemantics.Equation) (head : String) (values : List Atom)
    (bindings : Subst) (valid : Idempotent bindings) (plan : HeadPlan bindings values)
    (use : Nat) (entered : values.length ∈ Eval.arities registry head) :
    let rows := candidates live head values.length
    (selections bindings values plan use rows).map (fun controls => (.sequence controls [], rows.length)) =
      application registry live head values bindings use := by
  dsimp only
  rw [selections_exact bindings values valid, application, ite_eq_left entered]

open PeTTaRigidHead in
/-- Inspect the saved syntax in its caller's frame. Only a surviving
equation needs the opened argument vector for slot reads or unification. -/
def inFrame (bindings : Subst) (owner : Nat) (arguments : List Atom) :
    HeadPlan bindings (arguments.map (rename owner)) :=
  fun use equation =>
    if miss : Open.probeInFrame.fields bindings owner
        (compile.compileFields equation.arguments) arguments = false then
      .rigidMiss (by rwa [← Open.probeArguments_exact])
    else
      readReadyHead bindings (equation.arguments.map (rename use)) (arguments.map (rename owner))

/-- A forwarded call preserves ordered alternatives, their fresh captures,
and the charge for every candidate, including rejected occurrences. -/
theorem entered_in_frame_exact (registry : SpaceSemantics.Program)
    (live : List SpaceSemantics.Equation) (head : String) (arguments : List Atom)
    (bindings : Subst) (valid : Idempotent bindings) (owner use : Nat)
    (entered : arguments.length ∈ Eval.arities registry head) :
    let rows := candidates live head arguments.length
    (selections bindings (arguments.map (rename owner)) (inFrame bindings owner arguments) use rows).map
        (fun controls => (.sequence controls [], rows.length)) =
      application registry live head (arguments.map (rename owner)) bindings use := by
  simpa only [List.length_map] using
    entered_application_exact registry live head (arguments.map (rename owner)) bindings valid
      (inFrame bindings owner arguments) use (by rwa [List.length_map])

open PeTTaRigidHead in
/-- Use the existing compiled rigid tests, then read the surviving head
into private slots or enter the ordinary unifier. -/
def selectCompiled (bindings : Subst) (values : List Atom) : Nat → List Clause → Option (List Control)
  | _, [] => some []
  | use, clause :: rest => do
      let others ← selectCompiled bindings values (use + 1) rest
      if mayAdmit (.tuple clause.patterns) (resolve bindings (.expression values)) then
        match (readReadyHead bindings (clause.source.arguments.map (rename use)) values).execute with
        | .ok bound => some (.evaluate bound (rename use clause.source.body) :: others)
        | .clash => some others
        | .exhausted => none
      else some others

theorem selectCompiled_exact (bindings : Subst) (values : List Atom) (valid : Idempotent bindings)
    (use : Nat) (clauses : List PeTTaRigidHead.Clause) :
    selectCompiled bindings values use clauses = PeTTaRigidHead.Open.selections bindings values use clauses := by
  induction clauses generalizing use with
  | nil => rfl
  | cons clause rest ih =>
      simp only [selectCompiled, PeTTaRigidHead.Open.selections, ih, HeadMatch.execute_exact valid]
      rfl

/-- The source continuation after the selected operand protocol has run.
Its values are held under the caller's reached bindings. -/
def readyBodySource (caller : Configuration) (bindings : Subst) (head : String)
    (written : List Atom) : Configuration :=
  { caller with control := .arguments bindings (.function head) [] written written.length }

/-- Read the argument fields directly and select from the theory reached by
the operand visits. The selection retains the original clause order. -/
def enterReadyBody (caller : Configuration) (bindings : Subst) (head : String)
    (layout : List String) (fields : List PeTTaOccurrenceSlots.SlotTerm)
    (plan : (values : List Atom) → HeadPlan bindings values) : Option Configuration :=
  match PeTTaOccurrenceSlots.force.forceArgs (PeTTaOccurrenceSlots.capture layout bindings.lookup) fields with
  | none => none
  | some values =>
      let rows := candidates (codeEquations caller.state caller.privateCode) head values.length
      match selections bindings values (plan values) caller.uses rows with
      | some selected => some { caller with control := .sequence selected [], uses := caller.uses + rows.length }
      | none => none

theorem enterReadyBody_step (registry : SpaceSemantics.Program) (caller : Configuration)
    (bindings : Subst) (head : String) (written : List Atom) (layout : List String)
    (fields : List PeTTaOccurrenceSlots.SlotTerm)
    (plan : (values : List Atom) → HeadPlan bindings values)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (valid : Idempotent bindings)
    (named : Eval.ioHead head = false)
    (notRemove : head ≠ "remove-atom") (notMatch : head ≠ "match")
    (notNative : StdLib.known head = false)
    (entered : written.length ∈ Eval.arities (codeRegistry registry caller.privateCode) head) :
    enterReadyBody caller bindings head layout fields plan =
      step registry (readyBodySource caller bindings head written) := by
  let values := written.map (resolve bindings)
  have read := PeTTaOccurrenceSlots.force_lower.force_lowerArgs layout bindings written fields lowered
  rw [applySubstList_eq_map] at read
  have exactBody := entered_application_exact (codeRegistry registry caller.privateCode)
    (codeEquations caller.state caller.privateCode) head values bindings valid (plan values) caller.uses
    (by simpa [values] using entered)
  simp only [enterReadyBody, read, readyBodySource, step, named, notRemove,
    notMatch, notNative, Bool.false_eq_true, ↓reduceIte]
  let rows := candidates (codeEquations caller.state caller.privateCode) head values.length
  change (match selections bindings values (plan values) caller.uses rows with
      | some selected => some { caller with control := .sequence selected [], uses := caller.uses + rows.length }
      | none => none) =
    (match application (codeRegistry registry caller.privateCode)
      (codeEquations caller.state caller.privateCode) head values bindings caller.uses with
      | some (control, used) => some { caller with control, uses := caller.uses + used }
      | none => none)
  rw [← exactBody]
  cases selections bindings values (plan values) caller.uses rows <;> rfl

theorem enterReadyBody_run (registry : SpaceSemantics.Program) (caller : Configuration)
    (bindings : Subst) (head : String) (written : List Atom) (layout : List String)
    (fields : List PeTTaOccurrenceSlots.SlotTerm)
    (plan : (values : List Atom) → HeadPlan bindings values)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (valid : Idempotent bindings) (named : Eval.ioHead head = false)
    (notRemove : head ≠ "remove-atom") (notMatch : head ≠ "match")
    (notNative : StdLib.known head = false)
    (entered : written.length ∈ Eval.arities (codeRegistry registry caller.privateCode) head)
    (fuel : Nat) :
    run registry (fuel + 1) (readyBodySource caller bindings head written) =
      match enterReadyBody caller bindings head layout fields plan with
      | some reached => run registry fuel reached
      | none => .exhausted (readyBodySource caller bindings head written) := by
  rw [run, enterReadyBody_step registry caller bindings head written layout fields plan
    lowered valid named notRemove notMatch notNative entered]
  rfl

def readyRows (answers : List String) : Option Control :=
  let rows := answers.map fun answer =>
    Atom.expression [.symbol "=", .expression [.symbol "ready"], .symbol answer]
  let caller := start (NamedSpaces.Store.new rows []) (.symbol "entered")
  (enterReadyBody caller [] "ready" [] [] (fun _ _ _ => .unifier)).map (·.control)

/-- Select the replacement body rows in order and preserve duplicate uses. -/
theorem readyBody_uses_reached_rows :
    readyRows ["old"] = some (.sequence [.evaluate [] (.symbol "old")] []) ∧
      readyRows ["new", "new", "last"] =
        some (.sequence [.evaluate [] (.symbol "new"), .evaluate [] (.symbol "new"),
          .evaluate [] (.symbol "last")] []) := by
  constructor <;> rfl

theorem readyBody_rejects_missing_field (caller : Configuration) (bindings : Subst) (head : String) :
    enterReadyBody caller bindings head [] [.read 0] (fun _ _ _ => .unifier) = none := rfl

section PreparedEquality

def equalitySource (caller : Configuration) (bindings : Subst)
    (value expected : String) (yes no : Atom) : Configuration :=
  { caller with
    control := .arguments bindings (.function "==") [] [.symbol value, .symbol expected] 2
    frames := .branch yes no :: caller.frames }

def equalityResult (caller : Configuration) (bindings : Subst)
    (value expected : String) (yes no : Atom) : Configuration :=
  { caller with
    control := .returned [⟨Effects.boolean (value == expected), bindings⟩]
    frames := .branch yes no :: caller.frames }

/-- Take the branch from a completed symbol operand and a written symbol.
The branch retains the capture and the store reached by the operand. -/
def enterSymbolBranch (caller : Configuration) (bindings : Subst)
    (value expected yes no : Atom) : Option Configuration :=
  match value, expected with
  | .symbol left, .symbol right =>
      some { caller with control := .sequence [.evaluate bindings (if left == right then yes else no)] [] }
  | _, _ => none

theorem equalitySource_step (registry : SpaceSemantics.Program) (caller : Configuration)
    (bindings : Subst) (value expected : String) (yes no : Atom) :
    step registry (equalitySource caller bindings value expected yes no) =
      some (equalityResult caller bindings value expected yes no) := by
  have ordinary : Eval.ioHead "==" = false := by decide +kernel
  have intrinsic : StdLib.known "==" = true := by decide +kernel
  simp [equalitySource, equalityResult, step, resolve,
    Mettapedia.Languages.ProcessCalculi.MORK.applySubst, ordinary, intrinsic, StdLib.structural_equality,
    primitiveInputs, primitiveOutputs, primitiveUses, primitiveCopies]
  rfl

theorem equalityResult_step (registry : SpaceSemantics.Program) (caller : Configuration)
    (bindings : Subst) (value expected : String) (yes no : Atom) :
    step registry (equalityResult caller bindings value expected yes no) =
      enterSymbolBranch caller bindings (.symbol value) (.symbol expected) yes no := by
  cases comparison : value == expected <;>
    simp [step, equalityResult, enterSymbolBranch, comparison, Effects.boolean]

private theorem equality_run_first (registry : SpaceSemantics.Program) (caller : Configuration)
    (bindings : Subst) (value expected : String) (yes no : Atom) (fuel : Nat) :
    run registry (fuel + 1) (equalitySource caller bindings value expected yes no) =
      run registry fuel (equalityResult caller bindings value expected yes no) := by
  conv_lhs => rw [run.eq_def]
  change (match step registry (equalitySource caller bindings value expected yes no) with
    | some next => run registry fuel next
    | none => .exhausted (equalitySource caller bindings value expected yes no)) = _
  rw [equalitySource_step]

/-- Equality and branch selection cost two source steps even when they
share one physical transition. With one debit left the selection is pending. -/
theorem enterSymbolBranch_run (registry : SpaceSemantics.Program) (caller : Configuration)
    (bindings : Subst) (value expected : String) (yes no : Atom) (fuel : Nat) :
    run registry (fuel + 2) (equalitySource caller bindings value expected yes no) =
      match enterSymbolBranch caller bindings (.symbol value) (.symbol expected) yes no with
      | some next => run registry fuel next
      | none => .exhausted (equalityResult caller bindings value expected yes no) := by
  rw [show fuel + 2 = (fuel + 1) + 1 from rfl, equality_run_first]
  conv_lhs => rw [run.eq_def]
  change (match step registry (equalityResult caller bindings value expected yes no) with
    | some next => run registry fuel next
    | none => .exhausted (equalityResult caller bindings value expected yes no)) = _
  rw [equalityResult_step]

theorem equality_interrupts_before_branch (registry : SpaceSemantics.Program) (caller : Configuration)
    (bindings : Subst) (value expected : String) (yes no : Atom) :
    run registry 1 (equalitySource caller bindings value expected yes no) =
      .exhausted (equalityResult caller bindings value expected yes no) := by
  rw [show (1 : Nat) = 0 + 1 from rfl, equality_run_first]
  rfl

theorem symbolBranch_matches (caller : Configuration) (bindings : Subst) (yes no : Atom) :
    enterSymbolBranch caller bindings (.symbol "choose") (.symbol "choose") yes no =
      some { caller with control := .sequence [.evaluate bindings yes] [] } := rfl

theorem symbolBranch_rejects_non_symbol (caller : Configuration) (bindings : Subst) (yes no : Atom) :
    enterSymbolBranch caller bindings (.var "choose") (.symbol "choose") yes no = none := rfl

end PreparedEquality

def pattern : Atom := .expression [.symbol "Box", .var "local"]

def openBox : Atom := .expression [.symbol "Box", .var "caller"]

theorem checked_borrows_open_field :
    (checkedHead [] [pattern] [openBox]).usesSlots = true := by decide +kernel

theorem checked_unknown_box_uses_unifier :
    (checkedHead [] [pattern] [.var "caller"]).needsUnifier = true := by decide +kernel

theorem checked_repeated_local_uses_unifier :
    (checkedHead [] [.var "local", .var "local"] [.var "first", .var "second"]).needsUnifier = true :=
  by decide +kernel

theorem checked_rigid_miss :
    (checkedHead [] [pattern] [.expression [.symbol "Other", .var "caller"]]).execute = .clash := rfl

theorem boxReads :
    ReadsFields [] [pattern] [openBox] [("local", .var "caller")] :=
  .cons (.tuple (by decide +kernel) (by decide +kernel)
    (.cons (.symbol [] "Box" (by decide +kernel))
      (.cons (.slot "local" (.var "caller")
        (by simp [FreshLocal, SupportedBindings]) (by simp [Avoids, atomFreeVars]) (by decide +kernel))
        (.nil [("local", .var "caller")])))) (.nil [("local", .var "caller")])

theorem box_borrows_caller :
    (HeadMatch.slots _ boxReads).execute = .ok [("local", .var "caller")] := rfl

theorem missing_box_has_no_slot_read (updates : Subst) :
    ¬ ReadsFields [] [pattern] [.var "unknown"] updates := by
  intro reads
  cases reads with
  | cons first _ => cases first

theorem missing_box_refines_caller :
    (HeadMatch.unifier : HeadMatch [] [pattern] [.var "unknown"]).execute =
      .ok [("unknown", pattern)] := by rfl

open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (subst)

private theorem substituted_fields_length (bindings : SubstitutionAlgebra.Subst) :
    ∀ fields : List Atom, (subst.substList bindings fields).length = fields.length
  | [] => rfl
  | field :: fields => by
      simp [subst.substList, substituted_fields_length bindings fields]

/-- These two symbolic carriers can become immediate as their fields
resolve. The branch that schedules an ordinary expression reads only its
written head and arity. -/
def rewriteCanWait : Atom → Bool
  | .expression (.symbol head :: args) =>
    !(args.length == 1 && head == "prolog:compound") && !(args.length == 2 && head == "Lam")
  | _ => false

theorem rewriteCanWait_symbolic (bindings : SubstitutionAlgebra.Subst)
    (head : String) (fields : List Atom) :
    rewriteCanWait (subst bindings (.expression (.symbol head :: fields))) =
      rewriteCanWait (.expression (.symbol head :: fields)) := by
  simp [subst, subst.substList, rewriteCanWait, substituted_fields_length]

theorem deferred_call_example : rewriteCanWait (.expression [.symbol "f", .var "x"]) = true := rfl

theorem carrier_reads_its_field :
    rewriteCanWait (.expression [.symbol "prolog:compound", .var "term"]) = false := rfl

#print axioms HeadMatch.execute_exact
#print axioms selections_exact
#print axioms entered_application_exact
#print axioms box_borrows_caller
#print axioms missing_box_has_no_slot_read
#print axioms missing_box_refines_caller
#print axioms rewriteCanWait_symbolic

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenHeadSlots
