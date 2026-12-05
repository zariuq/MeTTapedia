import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOccurrenceSlots
import Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
import Mettapedia.Machines.Specialization.Driving

/-!
# Source-directed specialization of PeTTa evaluation

A lowered value reads the captured slots and observes the current world.
A conditional reuses the same capture in the selected branch. Binding forms
install the exact substitution returned by their source matcher. A region
ends at a source occurrence whose evaluation belongs to the live engine.
The certificate is an equality of whole configurations with exact source
debits.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSourceSpecialization

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst atomFreeVars)
open Mettapedia.Machines (MachineCore)
open Mettapedia.Machines.Specialization.Driving (Prefix Advance)
open PeTTaOccurrenceSlots (SlotTerm lower capture force force_lower)

abbrev sourceCore : MachineCore Eval.Configuration :=
  ⟨Eval.Configuration, id, ProgramReplay.LiveRegistry.step⟩

private def atSource (caller : Eval.Configuration) (bindings : Subst) (written : Atom) :
    Eval.Configuration :=
  { caller with control := .evaluate bindings written }

private def returned (caller : Eval.Configuration) (value : Atom) : Eval.Configuration :=
  { caller with control := .returned [value] }

private theorem join {first middle last : Eval.Configuration} {i j : Nat}
    (left : sourceCore.runSlice i first = (middle, i))
    (right : sourceCore.runSlice j middle = (last, j)) :
    sourceCore.runSlice (i + j) first = (last, i + j) := by
  rw [MachineCore.runSlice_add, left]
  dsimp only
  rw [right]

inductive ValueCode (layout : List String) : Atom → Type where
  | slot {written : Atom} (term : SlotTerm) (passive : Eval.passiveArgument written = true)
      (lowered : lower layout written = some term) : ValueCode layout written
  | emptyExpression : ValueCode layout (.expression [])
  | equal {left right : Atom} (first : ValueCode layout left) (second : ValueCode layout right) :
      ValueCode layout (.expression [.symbol "==", left, right])
  | metatype {operand : Atom} (code : ValueCode layout operand) :
      ValueCode layout (.expression [.symbol "get-metatype", operand])
  | sequenceSize {operand : Atom} (code : ValueCode layout operand) :
      ValueCode layout (.expression [.symbol "size-atom", operand])

def lowerValue (layout : List String) : Nat → (written : Atom) → Option (ValueCode layout written)
  | depth, written =>
    if passive : Eval.passiveArgument written = true then
      match lowered : lower layout written with
      | none => none
      | some term => some (.slot term passive lowered)
    else
      match depth, written with
      | _, .expression [] => some .emptyExpression
      | remaining + 1, .expression [.symbol "==", left, right] => do
          let first ← lowerValue layout remaining left
          let second ← lowerValue layout remaining right
          pure (.equal first second)
      | remaining + 1, .expression [.symbol "get-metatype", operand] =>
          (lowerValue layout remaining operand).map .metatype
      | remaining + 1, .expression [.symbol "size-atom", operand] =>
          (lowerValue layout remaining operand).map .sequenceSize
      | _, _ => none

def ValueCode.debit {layout : List String} {written : Atom} : ValueCode layout written → Nat
  | .slot .. => 1
  | .emptyExpression => 2
  | .equal first second => 2 + first.debit + 3 + second.debit + 7
  | .metatype child => 2 + child.debit + 5
  | .sequenceSize child => 2 + child.debit + 5

def ValueCode.read {layout : List String} {written : Atom}
    (world : Effects.State) (slots : Array Atom) : ValueCode layout written → Option Atom
  | .slot term _ _ => force slots term
  | .emptyExpression => some (.expression [])
  | .equal first second => do
      let left ← first.read world slots
      let right ← second.read world slots
      pure (Effects.boolean (left == right))
  | .metatype code => (code.read world slots).map (StdLib.metatype world)
  | .sequenceSize code => (code.read world slots).bind PeTTaOccurrenceSlots.ReadySequence.Operation.size.read

theorem ValueCode.read_exact {layout : List String} {written value : Atom}
    (code : ValueCode layout written) (caller : Eval.Configuration) (bindings : Subst)
    (read : code.read caller.state (capture layout bindings.lookup) = some value) :
    sourceCore.runSlice code.debit (atSource caller bindings written) =
      (returned caller value, code.debit) := by
  induction code generalizing caller value with
  | @slot written term passive lowered =>
      rw [ValueCode.read, force_lower layout bindings written term lowered] at read
      have image := Option.some.inj read
      subst value
      cases written with
      | expression _ => contradiction
      | var _ | symbol _ | grounded _ => rfl
  | emptyExpression =>
      rw [ValueCode.read] at read
      cases read
      rfl
  | @equal left right first second ihLeft ihRight =>
      rw [ValueCode.read] at read
      obtain ⟨lv, leftRead, remaining⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨rv, rightRead, answer⟩ := Option.bind_eq_some_iff.mp remaining
      cases answer
      let entered := { caller with
        frames := .argument bindings (.function "==") [right] [] 0 :: caller.frames }
      let next := { caller with
        frames := .argument bindings (.function "==") [] [lv] 1 :: .sequence [] [] :: caller.frames }
      have front : sourceCore.runSlice 2
          (atSource caller bindings (.expression [.symbol "==", left, right])) =
          (atSource entered bindings left, 2) := rfl
      have middle : sourceCore.runSlice 3 (returned entered lv) =
          (atSource next bindings right, 3) := rfl
      have back : sourceCore.runSlice 7 (returned next rv) =
          (returned caller (Effects.boolean (lv == rv)), 7) := rfl
      exact join (join (join (join front (ihLeft entered leftRead)) middle) (ihRight next rightRead)) back
  | @metatype operand code ih =>
      rw [ValueCode.read] at read
      obtain ⟨item, childRead, rfl⟩ := Option.map_eq_some_iff.mp read
      let entered := { caller with frames := .argument bindings (.function "get-metatype") [] [] 0 :: caller.frames }
      have front : sourceCore.runSlice 2
          (atSource caller bindings (.expression [.symbol "get-metatype", operand])) =
          (atSource entered bindings operand, 2) := by
        rfl
      have back : sourceCore.runSlice 5 (returned entered item) =
          (returned caller (StdLib.metatype caller.state item), 5) := by
        rfl
      exact join (join front (ih entered childRead)) back
  | @sequenceSize operand code ih =>
      rw [ValueCode.read] at read
      obtain ⟨item, childRead, measured⟩ := Option.bind_eq_some_iff.mp read
      cases item with
      | var _ | symbol _ | grounded _ => cases measured
      | expression items =>
        change some (.grounded (.int items.length)) = some value at measured
        cases measured
        let entered := { caller with frames := .argument bindings (.function "size-atom") [] [] 0 :: caller.frames }
        have front : sourceCore.runSlice 2
            (atSource caller bindings (.expression [.symbol "size-atom", operand])) =
            (atSource entered bindings operand, 2) := rfl
        have back : sourceCore.runSlice 5 (returned entered (.expression items)) =
            (returned caller (.grounded (.int items.length)), 5) := rfl
        exact join (join front (ih entered childRead)) back

/-- The caller's slot numbers remain valid inside the bound body. -/
def bindLayout (layout : List String) (pattern : Atom) : List String :=
  layout ++ (atomFreeVars pattern).eraseDups.filter (· ∉ layout)

mutual
  inductive Code : List String → Atom → Type where
    | handoff {layout : List String} (written : Atom) : Code layout written
    | value {layout : List String} {written : Atom} (body : ValueCode layout written) : Code layout written
    | branch {layout : List String} {condition yes no : Atom} (guard : Option (ValueCode layout condition))
        (positive : Code layout yes) (negative : Code layout no) :
        Code layout (.expression [.symbol "if", condition, yes, no])
    | bind {layout : List String} {pattern initializer body : Atom}
        (producer : Option (ValueCode layout initializer)) (bodyCode : Code (bindLayout layout pattern) body) :
        Code layout (.expression [.symbol "let", pattern, initializer, body])
    | select {layout : List String} {key : Atom} {rows : List Atom} {cases : SpaceSemantics.Cases}
        (parsed : Eval.readCases rows = some cases) (producer : Option (ValueCode layout key))
        (arms : CaseCode layout cases) :
        Code layout (.expression [.symbol "case", key, .expression rows])
    | bindSequence {layout : List String} {pairs : List Atom} {body nested : Atom}
        (expanded : Eval.nestedLets pairs body = some nested) (bodyCode : Code layout nested) :
        Code layout (.expression [.symbol "let*", .expression pairs, body])

  inductive CaseCode : List String → SpaceSemantics.Cases → Type where
    | nil {layout : List String} : CaseCode layout []
    | cons {layout : List String} {pattern body : Atom} {cases : SpaceSemantics.Cases}
        (arm : Code (bindLayout layout pattern) body) (rest : CaseCode layout cases) :
        CaseCode layout ((pattern, body) :: cases)
end

private def lowerCases (visit : (layout : List String) → (body : Atom) → Code layout body)
    (layout : List String) : (cases : SpaceSemantics.Cases) → CaseCode layout cases
  | [] => .nil
  | (pattern, body) :: rest => .cons (visit (bindLayout layout pattern) body) (lowerCases visit layout rest)

/-- Compile a syntax subtree once. Fuel here bounds planning depth and has no
role in source evaluation. Each open boundary records its authored syntax. -/
def compileAt : Nat → (layout : List String) → (written : Atom) → Code layout written
  | 0, _, written => .handoff written
  | depth + 1, layout, written =>
    match written with
    | .expression [.symbol "if", condition, yes, no] =>
        .branch (lowerValue layout depth condition) (compileAt depth layout yes) (compileAt depth layout no)
    | .expression [.symbol "let", pattern, initializer, body] =>
        .bind (lowerValue layout depth initializer) (compileAt depth (bindLayout layout pattern) body)
    | .expression [.symbol "case", key, .expression rows] =>
        match parsed : Eval.readCases rows with
        | some cases => .select parsed (lowerValue layout depth key) (lowerCases (compileAt depth) layout cases)
        | none => .handoff (.expression [.symbol "case", key, .expression rows])
    | .expression [.symbol "let*", .expression pairs, body] =>
        match expanded : Eval.nestedLets pairs body with
        | some nested => .bindSequence expanded (compileAt depth layout nested)
        | none => .handoff (.expression [.symbol "let*", .expression pairs, body])
    | other =>
        match lowerValue layout depth other with
        | some value => .value value
        | none => .handoff other

def compile (layout : List String) (written : Atom) : Code layout written :=
  compileAt (PeTTaOccurrenceSlots.sourceVisits written + 1) layout written

structure BoundArm (layout : List String) where
  pattern : Atom
  body : Atom
  bindings : Subst
  code : Code (bindLayout layout pattern) body

def BoundArm.source {layout : List String} (arm : BoundArm layout) : Subst × Atom :=
  (arm.bindings, arm.body)

def CaseCode.pick {layout : List String} {cases : SpaceSemantics.Cases}
    (bindings : Subst) (value : Atom) : CaseCode layout cases → Option (BoundArm layout)
  | .nil => none
  | .cons (pattern := pattern) (body := body) arm rest =>
      match SpaceSemantics.matchValue bindings pattern value with
      | some found => some ⟨pattern, body, found, arm⟩
      | none => rest.pick bindings value

theorem CaseCode.pick_exact {layout : List String} {cases : SpaceSemantics.Cases}
    (arms : CaseCode layout cases) (bindings : Subst) (value : Atom) :
    (arms.pick bindings value).map BoundArm.source = SpaceSemantics.selectCase bindings value cases :=
  match arms with
  | .nil => rfl
  | .cons (pattern := pattern) _ tail => by
      cases matched : SpaceSemantics.matchValue bindings pattern value
      · simp [CaseCode.pick, SpaceSemantics.selectCase, matched, tail.pick_exact bindings value]
      · simp [CaseCode.pick, SpaceSemantics.selectCase, matched, BoundArm.source]
termination_by structural arms

private def afterBranch (caller : Eval.Configuration) (bindings : Subst) (selected : Atom) :
    Eval.Configuration :=
  { caller with control := .evaluate bindings selected, frames := .sequence [] [] :: caller.frames }

private theorem branch_exact {layout : List String} {condition yes no value : Atom}
    (guard : ValueCode layout condition) (caller : Eval.Configuration) (bindings : Subst)
    (read : guard.read caller.state (capture layout bindings.lookup) = some value) :
    sourceCore.runSlice (1 + guard.debit + 2)
      (atSource caller bindings (.expression [.symbol "if", condition, yes, no])) =
      (afterBranch caller bindings (if value == Effects.boolean true then yes else no), 1 + guard.debit + 2) := by
  let entered := { caller with frames := .branch bindings yes no :: caller.frames }
  have front : sourceCore.runSlice 1
      (atSource caller bindings (.expression [.symbol "if", condition, yes, no])) =
      (atSource entered bindings condition, 1) := by
    simp [MachineCore.runSlice, sourceCore, ProgramReplay.LiveRegistry.step_eq_indexed, Eval.step, atSource, entered]
  have back : sourceCore.runSlice 2 (returned entered value) =
      (afterBranch caller bindings (if value == Effects.boolean true then yes else no), 2) := by
    simp [MachineCore.runSlice, sourceCore, ProgramReplay.LiveRegistry.step_eq_indexed, Eval.step, returned,
      entered, afterBranch]
  exact join (join front (guard.read_exact entered bindings read)) back

private def afterSelection (caller : Eval.Configuration) :
    Option (Subst × Atom) → Eval.Configuration
  | none => { caller with control := .returned [] }
  | some (bindings, body) => afterBranch caller bindings body

private theorem selector_exact {layout : List String} {written producer value : Atom}
    (code : ValueCode layout producer) (caller entered : Eval.Configuration) (bindings : Subst)
    (selected : Option (Subst × Atom))
    (front : ProgramReplay.LiveRegistry.step (atSource caller bindings written) =
      some (atSource entered bindings producer))
    (read : code.read caller.state (capture layout bindings.lookup) = some value)
    (reached : entered.state = caller.state)
    (back : ProgramReplay.LiveRegistry.step (returned entered value) =
      some (PeTTaOccurrenceSlots.enterBodies caller selected.toList)) :
    sourceCore.runSlice (1 + code.debit + 2) (atSource caller bindings written) =
      (afterSelection caller selected, 1 + code.debit + 2) := by
  have access : code.read entered.state (capture layout bindings.lookup) = some value := reached ▸ read
  have enter : sourceCore.runSlice 1 (atSource caller bindings written) =
      (atSource entered bindings producer, 1) := by
    simp only [sourceCore, MachineCore.runSlice, front, Nat.zero_add]
  have finish : sourceCore.runSlice 2 (returned entered value) =
      (afterSelection caller selected, 2) := by
    simp only [MachineCore.runSlice, sourceCore, back]
    cases selected with
    | none => rfl
    | some arm => cases arm; rfl
  exact join (join enter (code.read_exact entered bindings access)) finish

private theorem bind_exact {layout : List String} {pattern initializer body value : Atom}
    (producer : ValueCode layout initializer) (caller : Eval.Configuration) (bindings : Subst)
    (read : producer.read caller.state (capture layout bindings.lookup) = some value) :
    sourceCore.runSlice (1 + producer.debit + 2)
      (atSource caller bindings (.expression [.symbol "let", pattern, initializer, body])) =
      (afterSelection caller ((SpaceSemantics.matchBinding bindings pattern value).map (·, body)),
        1 + producer.debit + 2) := by
  let entered := { caller with frames := .bind bindings pattern body :: caller.frames }
  refine selector_exact producer caller entered bindings _ rfl read rfl ?_
  rw [ProgramReplay.LiveRegistry.step_eq_indexed]
  change Eval.step (SpaceSemantics.index caller.state.core)
    (PeTTaOccurrenceSlots.bindingSource caller (.bind bindings pattern body) [value]) = _
  have resumed := PeTTaOccurrenceSlots.resumeLet_step
    (SpaceSemantics.index caller.state.core) caller bindings pattern body [value]
  cases matched : SpaceSemantics.matchBinding bindings pattern value <;>
    simpa [PeTTaOccurrenceSlots.resumeLet, matched] using resumed

private theorem case_exact {layout : List String} {key value : Atom}
    {rows : List Atom} {cases : SpaceSemantics.Cases}
    (parsed : Eval.readCases rows = some cases) (producer : ValueCode layout key)
    (caller : Eval.Configuration) (bindings : Subst)
    (read : producer.read caller.state (capture layout bindings.lookup) = some value) :
    sourceCore.runSlice (1 + producer.debit + 2)
      (atSource caller bindings (.expression [.symbol "case", key, .expression rows])) =
      (afterSelection caller (SpaceSemantics.selectCase bindings value cases), 1 + producer.debit + 2) := by
  let entered := { caller with frames := .select bindings cases :: caller.frames }
  refine selector_exact producer caller entered bindings _ ?_ read rfl ?_
  · rw [ProgramReplay.LiveRegistry.step_eq_indexed]
    exact Eval.transition_step (.case_enter rfl parsed)
  · rw [ProgramReplay.LiveRegistry.step_eq_indexed]
    change Eval.step (SpaceSemantics.index caller.state.core)
      (PeTTaOccurrenceSlots.bindingSource caller (.select bindings cases) [value]) = _
    have resumed := PeTTaOccurrenceSlots.resumeCase_step
      (SpaceSemantics.index caller.state.core) caller bindings cases [value]
    cases matched : SpaceSemantics.selectCase bindings value cases <;>
      simpa [PeTTaOccurrenceSlots.resumeCase, matched] using resumed

private theorem expand_exact {pairs : List Atom} {body nested : Atom}
    (expanded : Eval.nestedLets pairs body = some nested) (caller : Eval.Configuration) (bindings : Subst) :
    sourceCore.runSlice 1 (atSource caller bindings (.expression [.symbol "let*", .expression pairs, body])) =
      (atSource caller bindings nested, 1) := by
  have step : ProgramReplay.LiveRegistry.step
      (atSource caller bindings (.expression [.symbol "let*", .expression pairs, body])) =
      some (atSource caller bindings nested) := by
    rw [ProgramReplay.LiveRegistry.step_eq_indexed]
    exact Eval.transition_step (.let_star rfl expanded)
  simp only [sourceCore, MachineCore.runSlice, step, Nat.zero_add]

/-- Every residual dispatch that recurses spends at least one source transition.
The first argument limits dispatches independently of source fuel. -/
private def runCode : (rounds : Nat) → {layout : List String} → {written : Atom} →
    Code layout written → (caller : Eval.Configuration) → (bindings : Subst) →
    (slots : Array Atom) → (captured : slots = capture layout bindings.lookup) → (fuel : Nat) →
    Prefix sourceCore (atSource caller bindings written) fuel
  | 0, _, _, _, _, _, _, _, fuel => .stop sourceCore _ fuel .limit
  | rounds + 1, _, _, code, caller, bindings, slots, captured, fuel =>
  match code with
  | .handoff _ => .stop sourceCore _ fuel .refusal
  | .value producer =>
      if enough : producer.debit ≤ fuel then
        match read : producer.read caller.state slots with
        | none => .stop sourceCore _ fuel .refusal
        | some answer =>
            ⟨returned caller answer, producer.debit, enough,
              producer.read_exact caller bindings (captured ▸ read), .limit⟩
      else .stop sourceCore _ fuel .credit
  | .branch (yes := yes) (no := no) (some guard) positive negative =>
      if enough : 1 + guard.debit + 2 ≤ fuel then
        match read : guard.read caller.state slots with
        | none => .stop sourceCore _ fuel .refusal
        | some answer =>
            let debit := 1 + guard.debit + 2
            let advance := fun selected
                (same : (if answer == Effects.boolean true then yes else no) = selected) =>
              (⟨afterBranch caller bindings selected, debit, by omega, by
                  rw [← same]
                  exact branch_exact guard caller bindings (captured ▸ read)⟩ :
                Advance sourceCore _)
            if chosen : (answer == Effects.boolean true) = true then
              (runCode rounds positive (afterBranch caller bindings yes) bindings slots captured
                (fuel - debit)).prepend (advance yes (ite_eq_left chosen)) enough
            else
              (runCode rounds negative (afterBranch caller bindings no) bindings slots captured
                (fuel - debit)).prepend (advance no (ite_eq_right chosen)) enough
      else .stop sourceCore _ fuel .credit
  | .branch none _ _ | .bind none _ | .select _ none _ => .stop sourceCore _ fuel .refusal
  | .bind (pattern := pattern) (body := body) (some producer) bodyCode =>
      let debit := 1 + producer.debit + 2
      if enough : debit ≤ fuel then
        match read : producer.read caller.state slots with
        | none => .stop sourceCore _ fuel .refusal
        | some answer =>
            have follows := bind_exact (pattern := pattern) (body := body)
              producer caller bindings (captured ▸ read)
            match matched : SpaceSemantics.matchBinding bindings pattern answer with
            | none => ⟨afterSelection caller none, debit, enough, by simpa [matched] using follows, .limit⟩
            | some bound =>
                let target := afterBranch caller bound body
                let advance : Advance sourceCore _ :=
                  ⟨target, debit, by omega, by simpa [matched, afterSelection, target] using follows⟩
                (runCode rounds bodyCode target bound (capture _ bound.lookup) rfl
                  (fuel - debit)).prepend advance enough
      else .stop sourceCore _ fuel .credit
  | .select parsed (some producer) arms =>
      let debit := 1 + producer.debit + 2
      if enough : debit ≤ fuel then
        match read : producer.read caller.state slots with
        | none => .stop sourceCore _ fuel .refusal
        | some answer =>
            have follows := case_exact parsed producer caller bindings (captured ▸ read)
            have chosen := arms.pick_exact bindings answer
            match picked : arms.pick bindings answer with
            | none => ⟨afterSelection caller none, debit, enough, by
                simpa [← chosen, picked] using follows, .limit⟩
            | some arm =>
                let target := afterBranch caller arm.bindings arm.body
                let advance : Advance sourceCore _ :=
                  ⟨target, debit, by omega, by
                    simpa [← chosen, picked, BoundArm.source, afterSelection, target] using follows⟩
                (runCode rounds arm.code target arm.bindings (capture _ arm.bindings.lookup) rfl
                  (fuel - debit)).prepend advance enough
      else .stop sourceCore _ fuel .credit
  | .bindSequence (nested := nested) expanded bodyCode =>
      if enough : 1 ≤ fuel then
        let target := atSource caller bindings nested
        let advance : Advance sourceCore _ := ⟨target, 1, Nat.one_pos, expand_exact expanded caller bindings⟩
        (runCode rounds bodyCode target bindings slots captured (fuel - 1)).prepend advance enough
      else .stop sourceCore _ fuel .credit

/-- When source fuel cannot pay for the next segment, the original evaluator
receives the current configuration with the whole remaining allowance. -/
def Code.run {layout : List String} {written : Atom} (code : Code layout written)
    (caller : Eval.Configuration) (bindings : Subst) (slots : Array Atom)
    (captured : slots = capture layout bindings.lookup) (fuel : Nat) :
    Prefix sourceCore (atSource caller bindings written) fuel :=
  runCode fuel code caller bindings slots captured fuel

def Code.enter {layout : List String} {written : Atom} (code : Code layout written)
    (caller : Eval.Configuration) (bindings : Subst) (fuel : Nat) :
    Prefix sourceCore (atSource caller bindings written) fuel :=
  code.run caller bindings (capture layout bindings.lookup) rfl fuel

def Code.enterCaptured {layout : List String} {written : Atom} (code : Code layout written)
    (caller : Eval.Configuration) (bindings : Subst) (image : BindingVersions.Image)
    (kept : image.denote = bindings.lookup) (fuel : Nat) :
    Prefix sourceCore (atSource caller bindings written) fuel :=
  code.run caller bindings (capture layout image.denote) (congrArg (capture layout) kept) fuel

/-- Restrict prepared code to the consecutive observations that can precede
publication of equation alternatives. Each other occurrence remains a handoff. -/
def Code.branches {layout : List String} {written : Atom} : Code layout written → Code layout written
  | .branch guard yes no => .branch guard yes.branches no.branches
  | _ => .handoff written

def Code.enterBranches {layout : List String} {written : Atom} (code : Code layout written)
    (caller : Eval.Configuration) (bindings : Subst) (rounds fuel : Nat) :
    Prefix sourceCore (atSource caller bindings written) fuel :=
  runCode rounds code.branches caller bindings (capture layout bindings.lookup) rfl fuel

private theorem runBranches_keeps_capture {layout : List String} (rounds : Nat)
    {written : Atom} (code : Code layout written) (caller : Eval.Configuration)
    (bindings : Subst) (slots : Array Atom) (captured : slots = capture layout bindings.lookup)
    (fuel : Nat) :
    let target := (runCode rounds code.branches caller bindings slots captured fuel).target
    target.state = caller.state ∧ target.output = caller.output ∧
      ∃ occurrence, target.control = .evaluate bindings occurrence := by
  induction rounds generalizing written caller fuel with
  | zero => exact ⟨rfl, rfl, written, rfl⟩
  | succ remaining ih =>
    cases code <;> try exact ⟨rfl, rfl, _, rfl⟩
    case branch condition yes no guard positive negative =>
      cases guard with
      | none => exact ⟨rfl, rfl, _, rfl⟩
      | some guard =>
        simp only [Code.branches, runCode]
        split
        · split
          · exact ⟨rfl, rfl, _, rfl⟩
          · split
            · exact ih positive (afterBranch caller bindings yes) _
            · exact ih negative (afterBranch caller bindings no) _
        · exact ⟨rfl, rfl, _, rfl⟩

theorem Code.enterBranches_keeps_capture {layout : List String} {written : Atom}
    (code : Code layout written) (caller : Eval.Configuration) (bindings : Subst) (rounds fuel : Nat) :
    let target := (code.enterBranches caller bindings rounds fuel).target
    target.state = caller.state ∧ target.output = caller.output ∧
      ∃ occurrence, target.control = .evaluate bindings occurrence :=
  runBranches_keeps_capture rounds code caller bindings _ rfl fuel

/-- Source syntax and the particular binding image that a dispatch captured. -/
structure CapturedBody where
  layout : List String
  source : Atom
  bindings : Subst
  code : Code layout source

def CapturedBody.control (body : CapturedBody) : Eval.Control :=
  .evaluate body.bindings body.source

def BoundArm.capture {layout : List String} (arm : BoundArm layout) : CapturedBody :=
  ⟨bindLayout layout arm.pattern, arm.body, arm.bindings, arm.code⟩

def captureBranch {layout : List String} {yes no : Atom} (positive : Code layout yes)
    (negative : Code layout no) (bindings : Subst) (answer : Atom) : CapturedBody :=
  if answer == Effects.boolean true then ⟨layout, yes, bindings, positive⟩
  else ⟨layout, no, bindings, negative⟩

def CapturedBody.queue (caller : Eval.Configuration) (bodies : List CapturedBody) : Eval.Configuration :=
  { caller with control := .sequence (bodies.map CapturedBody.control) [] }

/-- Prepared body occurrences waiting for an evaluated producer. The proof
compares the ordered queue of authored continuations with the live frame,
including repeated answers produced at distinct visits. -/
structure ReadyFrame where
  frame : Subst → Eval.Frame
  select : Subst → List Atom → List CapturedBody
  exactStep : ∀ (caller : Eval.Configuration) (bindings : Subst) (answers : List Atom),
    ProgramReplay.LiveRegistry.step (PeTTaOccurrenceSlots.bindingSource caller (frame bindings) answers) =
      some (CapturedBody.queue caller (select bindings answers))

private def ReadyFrame.binding {layout : List String} (pattern body : Atom)
    (bodyCode : Code (bindLayout layout pattern) body) : ReadyFrame where
  frame := fun bindings => .bind bindings pattern body
  select := fun bindings answers => answers.filterMap fun value =>
    (SpaceSemantics.matchBinding bindings pattern value).map fun bound =>
      ⟨bindLayout layout pattern, body, bound, bodyCode⟩
  exactStep := by
    intro caller bindings answers
    rw [ProgramReplay.LiveRegistry.step_eq_indexed]
    simpa only [PeTTaOccurrenceSlots.bindingSource, PeTTaOccurrenceSlots.resumeLet, PeTTaOccurrenceSlots.enterBodies,
      List.map_filterMap, Option.map_map, Function.comp_def, CapturedBody.queue, CapturedBody.control] using
      (PeTTaOccurrenceSlots.resumeLet_step (SpaceSemantics.index caller.state.core)
        caller bindings pattern body answers)

private def ReadyFrame.caseOf {layout : List String} {cases : SpaceSemantics.Cases}
    (arms : CaseCode layout cases) : ReadyFrame where
  frame := fun bindings => .select bindings cases
  select := fun bindings answers => answers.filterMap fun value => (arms.pick bindings value).map BoundArm.capture
  exactStep := by
    intro caller bindings answers
    rw [ProgramReplay.LiveRegistry.step_eq_indexed]
    rw [PeTTaOccurrenceSlots.resumeCase_step]
    congr 1
    simp only [PeTTaOccurrenceSlots.resumeCase, PeTTaOccurrenceSlots.enterBodies, CapturedBody.queue,
      List.map_filterMap, Option.map_map, Function.comp_def]
    congr 2
    apply List.filterMap_congr
    intro value _
    rw [← arms.pick_exact bindings value, Option.map_map]
    rfl

/-- The two arms have the same slots as the caller. Let the ordinary
guard run, then use its answers in order, even when it yields many. -/
private def ReadyFrame.branch {layout : List String} {yes no : Atom}
    (positive : Code layout yes) (negative : Code layout no) : ReadyFrame where
  frame := fun bindings => .branch bindings yes no
  select := fun bindings answers => answers.map (captureBranch positive negative bindings)
  exactStep := by
    intro caller bindings answers
    rw [ProgramReplay.LiveRegistry.step_eq_indexed]
    change Eval.step (SpaceSemantics.index caller.state.core)
      (PeTTaOccurrenceSlots.branchSource caller bindings yes no answers) = _
    rw [PeTTaOccurrenceSlots.resumeBranch_step]
    simp only [CapturedBody.queue, PeTTaOccurrenceSlots.resumeBranch, List.map_map, Function.comp_def, captureBranch]
    congr 3
    apply List.map_congr_left
    intro answer _
    split <;> rfl

def Code.readyFrame {layout : List String} {written : Atom} : Code layout written → Option ReadyFrame
  | .branch _ positive negative => some (.branch positive negative)
  | .bind (pattern := pattern) (body := body) _ bodyCode => some (.binding pattern body bodyCode)
  | .select _ _ arms => some (.caseOf arms)
  | _ => none

private def withProducer (caller : Eval.Configuration) (bindings : Subst)
    (producer : Atom) (frame : Eval.Frame) : Eval.Configuration :=
  { caller with control := .evaluate bindings producer, frames := frame :: caller.frames }

/-- Source syntax for a producer and the captured continuation waiting for
its ordered answers. Only the administrative entry is executed here. -/
structure ProducerFocus (written : Atom) where
  producer : Atom
  pending : ReadyFrame
  debit : Nat
  positive : 0 < debit
  exactEntry : ∀ (caller : Eval.Configuration) (bindings : Subst),
    sourceCore.runSlice debit (atSource caller bindings written) =
      (withProducer caller bindings producer (pending.frame bindings), debit)

def Code.producerFocus {layout : List String} {written : Atom} : Code layout written → Option (ProducerFocus written)
  | .branch (condition := condition) _ positive negative =>
      some ⟨condition, .branch positive negative, 1, Nat.one_pos, fun _ _ => rfl⟩
  | .bind (pattern := pattern) (initializer := initializer) (body := body) _ bodyCode =>
      some ⟨initializer, .binding pattern body bodyCode, 1, Nat.one_pos, fun _ _ => rfl⟩
  | .select (key := key) (rows := rows) parsed _ arms =>
      some ⟨key, .caseOf arms, 1, Nat.one_pos, by
        intro caller bindings
        have step : ProgramReplay.LiveRegistry.step
            (atSource caller bindings (.expression [.symbol "case", key, .expression rows])) =
            some (withProducer caller bindings key ((ReadyFrame.caseOf arms).frame bindings)) := by
          rw [ProgramReplay.LiveRegistry.step_eq_indexed]
          exact Eval.transition_step (.case_enter rfl parsed)
        simp only [sourceCore, MachineCore.runSlice, step, Nat.zero_add]⟩
  | .bindSequence expanded bodyCode => bodyCode.producerFocus.map fun focus =>
      ⟨focus.producer, focus.pending, 1 + focus.debit, by omega, fun caller bindings =>
        join (expand_exact expanded caller bindings) (focus.exactEntry caller bindings)⟩
  | _ => none

def ProducerFocus.target {written : Atom} (focus : ProducerFocus written)
    (caller : Eval.Configuration) (bindings : Subst) : Eval.Configuration :=
  withProducer caller bindings focus.producer (focus.pending.frame bindings)

def ProducerFocus.enter {written : Atom} (focus : ProducerFocus written)
    (caller : Eval.Configuration) (bindings : Subst) (fuel : Nat) :
    Prefix sourceCore (atSource caller bindings written) fuel :=
  if fits : focus.debit ≤ fuel then
    ⟨focus.target caller bindings, focus.debit, fits, focus.exactEntry caller bindings, .limit⟩
  else .stop sourceCore _ fuel .credit

private def scheduleFirst (caller : Eval.Configuration) : List CapturedBody → Eval.Configuration
  | [] => { caller with control := .returned [] }
  | first :: rest =>
      { caller with
          control := first.control
          frames := .sequence (rest.map CapturedBody.control) [] :: caller.frames }

private theorem CapturedBody.schedule_exact (before caller : Eval.Configuration) (bodies : List CapturedBody)
    (dispatch : ProgramReplay.LiveRegistry.step before = some (CapturedBody.queue caller bodies)) :
    sourceCore.runSlice 2 before = (scheduleFirst caller bodies, 2) := by
  simp only [sourceCore, MachineCore.runSlice, dispatch]
  cases bodies <;> rfl

/-- An authored dispatch may supply an ordered queue. Enter its first body
while the source continuation retains the remaining captured occurrences. -/
def CapturedBody.enterQueue (before caller : Eval.Configuration) (bodies : List CapturedBody)
    (dispatch : ProgramReplay.LiveRegistry.step before = some (CapturedBody.queue caller bodies))
    (fuel : Nat) : Prefix sourceCore before fuel :=
  if fits : 2 ≤ fuel then
    let target := scheduleFirst caller bodies
    let advance : Advance sourceCore before :=
      ⟨target, 2, by decide, CapturedBody.schedule_exact before caller bodies dispatch⟩
    match first : bodies with
    | [] => ⟨target, 2, fits, advance.follows, .limit⟩
    | head :: _ =>
        let body := head.code.enter target head.bindings (fuel - 2)
        have entered : atSource target head.bindings head.source = target := by
          dsimp only [target]
          rw [first]
          rfl
        (entered ▸ body).prepend advance fits
  else .stop sourceCore _ fuel .credit

/-- After an ordinary producer has returned, enter the first prepared body
with its bindings. The pending answers stay in source order in the frame. -/
def ReadyFrame.resume (plan : ReadyFrame)
    (caller : Eval.Configuration) (bindings : Subst) (answers : List Atom) (fuel : Nat) :
    Prefix sourceCore (PeTTaOccurrenceSlots.bindingSource caller (plan.frame bindings) answers) fuel :=
  CapturedBody.enterQueue _ caller (plan.select bindings answers) (plan.exactStep caller bindings answers) fuel

/-- Use a prepared continuation only at its matching returned frame. The
caller supplies the bindings captured by that continuation. -/
def ReadyFrame.resumeAt (plan : ReadyFrame)
    (bindings : Subst) (fuel : Nat) : (reached : Eval.Configuration) → Option (Prefix sourceCore reached fuel)
  | ⟨world, .returned answers, frame :: rest, input, output⟩ =>
      if same : frame = plan.frame bindings then
        some (by
          subst frame
          exact plan.resume ⟨world, .returned answers, rest, input, output⟩ bindings answers fuel)
      else none
  | _ => none

theorem ReadyFrame.resume_exact (plan : ReadyFrame)
    (caller : Eval.Configuration) (bindings : Subst) (answers : List Atom) (fuel : Nat) :
    let source := PeTTaOccurrenceSlots.bindingSource caller (plan.frame bindings) answers
    let driven := plan.resume caller bindings answers fuel
    let later := sourceCore.runSlice (fuel - driven.used) driven.target
    (later.1, driven.used + later.2) = sourceCore.runSlice fuel source :=
  (plan.resume caller bindings answers fuel).continue_exact

/-- The live evaluator runs the producer once. A refused return hands back
the reached configuration with the producer's actual debit already paid. -/
def ProducerFocus.runSequence {written : Atom} (focus : ProducerFocus written)
    (caller : Eval.Configuration) (bindings : Subst) (producerFuel bodyFuel : Nat) :
    Prefix sourceCore (atSource caller bindings written) (focus.debit + producerFuel + bodyFuel) :=
  let live := sourceCore.runSlice producerFuel (focus.target caller bindings)
  have spent : live.2 ≤ producerFuel := sourceCore.runSlice_used_le producerFuel _
  have reached : sourceCore.runSlice (focus.debit + live.2) (atSource caller bindings written) =
      (live.1, focus.debit + live.2) :=
    join (focus.exactEntry caller bindings) (sourceCore.runSlice_replay_used producerFuel _)
  match focus.pending.resumeAt bindings bodyFuel live.1 with
  | none => ⟨live.1, focus.debit + live.2, by omega, reached, .refusal⟩
  | some suffix =>
      ⟨suffix.target, focus.debit + live.2 + suffix.used, by have := suffix.bounded; omega,
        join reached suffix.exactSteps, suffix.reason⟩

theorem ProducerFocus.runSequence_exact {written : Atom}
    (focus : ProducerFocus written) (caller : Eval.Configuration) (bindings : Subst)
    (producerFuel bodyFuel : Nat) :
    let fuel := focus.debit + producerFuel + bodyFuel
    let driven := focus.runSequence caller bindings producerFuel bodyFuel
    let later := sourceCore.runSlice (fuel - driven.used) driven.target
    (later.1, driven.used + later.2) = sourceCore.runSlice fuel (atSource caller bindings written) :=
  (focus.runSequence caller bindings producerFuel bodyFuel).continue_exact

theorem ProducerFocus.refused_return_keeps_live_state {written : Atom}
    (focus : ProducerFocus written) (caller : Eval.Configuration) (bindings : Subst)
    (producerFuel bodyFuel : Nat)
    (refused : focus.pending.resumeAt bindings bodyFuel
      (sourceCore.runSlice producerFuel (focus.target caller bindings)).1 = none) :
    let live := sourceCore.runSlice producerFuel (focus.target caller bindings)
    let driven := focus.runSequence caller bindings producerFuel bodyFuel
    driven.target = live.1 ∧ driven.used = focus.debit + live.2 ∧ driven.reason = .refusal := by
  simp [ProducerFocus.runSequence, refused]

/-- A guard or initializer can enter a nested frame with the same arms.
Only the caller's own returned frame opens its compiled continuation. -/
def ReadyFrame.isReturned (plan : ReadyFrame) (bindings : Subst)
    (outer : List Eval.Frame) (reached : Eval.Configuration) : Bool :=
  match reached.control with
  | .returned _ => decide (reached.frames = plan.frame bindings :: outer)
  | _ => false

private def ReadyFrame.advanceProducer (plan : ReadyFrame) (bindings : Subst)
    (outer : List Eval.Frame) (current : Eval.Configuration) : Option (Advance sourceCore current) :=
  if plan.isReturned bindings outer current then none
  else
    match next : ProgramReplay.LiveRegistry.step current with
    | none => none
    | some reached =>
      some ⟨reached, 1, Nat.one_pos, by simp only [sourceCore, MachineCore.runSlice, next, Nat.zero_add]⟩

/-- Follow the ordinary producer to its own return or the available credit.
Then resume the prepared consumer with the producer's actual source debit. -/
def ProducerFocus.runToReturn {written : Atom} (focus : ProducerFocus written)
    (caller : Eval.Configuration) (bindings : Subst) (fuel : Nat) :
    Prefix sourceCore (atSource caller bindings written) fuel :=
  if fits : focus.debit ≤ fuel then
    let start := focus.target caller bindings
    let entered : Advance sourceCore (atSource caller bindings written) :=
      ⟨start, focus.debit, focus.positive, focus.exactEntry caller bindings⟩
    let credit := fuel - focus.debit
    let live := Mettapedia.Machines.Specialization.Driving.run sourceCore
      (focus.pending.advanceProducer bindings caller.frames) credit credit start
    let continuation := if focus.pending.isReturned bindings caller.frames live.target then
        focus.pending.resumeAt bindings (credit - live.used) live.target
      else none
    let segment : Prefix sourceCore start credit := match continuation with
      | none => live
      | some suffix =>
          ⟨suffix.target, live.used + suffix.used, by have := live.bounded; have := suffix.bounded; omega,
            join live.exactSteps suffix.exactSteps, suffix.reason⟩
    Prefix.prepend entered fits segment
  else .stop sourceCore _ fuel .credit

theorem ProducerFocus.runToReturn_exact {written : Atom} (focus : ProducerFocus written)
    (caller : Eval.Configuration) (bindings : Subst) (fuel : Nat) :
    let driven := focus.runToReturn caller bindings fuel
    let later := sourceCore.runSlice (fuel - driven.used) driven.target
    (later.1, driven.used + later.2) = sourceCore.runSlice fuel (atSource caller bindings written) :=
  (focus.runToReturn caller bindings fuel).continue_exact

theorem Code.escape_keeps_execution {layout : List String} {written : Atom} (code : Code layout written)
    (caller : Eval.Configuration) (bindings : Subst) (image : BindingVersions.Image)
    (kept : image.denote = bindings.lookup) (fuel : Nat) :
    code.enterCaptured caller bindings image.escape ((BindingVersions.escape_exact image).trans kept) fuel =
      code.enterCaptured caller bindings image kept fuel := by
  unfold Code.enterCaptured
  congr 1
  exact congrArg (capture layout) (BindingVersions.escape_exact image)

theorem Code.continue_exact {layout : List String} {written : Atom} (code : Code layout written)
    (caller : Eval.Configuration) (bindings : Subst) (fuel : Nat) :
    let driven := code.enter caller bindings fuel
    let later := sourceCore.runSlice (fuel - driven.used) driven.target
    (later.1, driven.used + later.2) = sourceCore.runSlice fuel (atSource caller bindings written) :=
  (code.enter caller bindings fuel).continue_exact

theorem prefix_reaches {first : Eval.Configuration} {fuel : Nat}
    (driven : Prefix sourceCore first fuel) :
    ProgramReplay.LiveRegistry.theory.MultiStep first driven.target := by
  have reached (budget : Nat) (source : Eval.Configuration) :
      ProgramReplay.LiveRegistry.theory.MultiStep source (sourceCore.runSlice budget source).1 := by
    induction budget generalizing source with
    | zero => exact @Mettapedia.GSLT.GSLT.MultiStep.refl ProgramReplay.LiveRegistry.theory source
    | succ remaining ih =>
        cases next : ProgramReplay.LiveRegistry.step source with
        | none =>
            simpa only [MachineCore.runSlice, next] using
              (@Mettapedia.GSLT.GSLT.MultiStep.refl ProgramReplay.LiveRegistry.theory source)
        | some target =>
            have step : ProgramReplay.LiveRegistry.theory.Step source target :=
              (ProgramReplay.LiveRegistry.step_exact source target).mp next
            simpa only [MachineCore.runSlice, next] using
              (Mettapedia.GSLT.GSLT.MultiStep.step step (ih target))
  have before := reached driven.used first
  rw [driven.exactSteps] at before
  exact before

namespace Examples

private def caller : Eval.Configuration :=
  Eval.start (NamedSpaces.Store.new [] []) (.symbol "start")

private def row : Atom :=
  .expression [.symbol "=", .expression [.symbol "widget"], .symbol "implementation"]

private def environment : Subst :=
  [("enabled", Effects.boolean true), ("name", .symbol "widget")]

private def observe : Atom := .expression [.symbol "get-metatype", .var "name"]
private def live : Atom := .expression [.symbol "println!", .symbol "reached"]

private def nested : Atom :=
  .expression [.symbol "if", .var "enabled",
    .expression [.symbol "if", Effects.boolean true, observe, live], live]

theorem nested_disregards_untaken_effect :
    let driven := (compile ["enabled", "name"] nested).enter caller environment 16
    driven.used = 16 ∧ driven.target.control = .returned [.symbol "Symbol"] ∧ driven.target.output = [] :=
  ⟨rfl, rfl, rfl⟩

theorem nested_stops_before_unaffordable_observation :
    let driven := (compile ["enabled", "name"] nested).enter caller environment 15
    driven.used = 8 ∧ driven.target.control = .evaluate environment observe ∧
      driven.reason = .credit :=
  ⟨rfl, rfl, rfl⟩

theorem branch_prefix_reopens_at_the_first_nonbranch :
    let code := compile ["enabled", "name"] nested
    let driven := code.enterBranches caller environment 16 100
    driven.used = 8 ∧ driven.target.control = .evaluate environment observe ∧
      driven.reason = .refusal ∧ driven.target.output = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem branch_prefix_retains_the_second_branch_at_its_limit :
    let code := compile ["enabled", "name"] nested
    let driven := code.enterBranches caller environment 1 100
    driven.used = 4 ∧ driven.target.control =
      .evaluate environment (.expression [.symbol "if", Effects.boolean true, observe, live]) ∧
      driven.reason = .limit :=
  ⟨rfl, rfl, rfl⟩

/-- The same compiled code sees a new declaration immediately after a source
write. The captured slot still contains the original symbol. -/
theorem compiled_observation_after_write :
    let written := PeTTaOccurrenceSlots.writeSource caller [] (Effects.handleValue .self) row
    let changed := (sourceCore.runSlice 1 written).1
    let code := compile ["enabled", "name"] nested
    (code.enter caller environment 16).target.control = .returned [.symbol "Symbol"] ∧
      changed.state.core = [row] ∧
      (code.enter changed environment 16).target.control = .returned [.symbol "Grounded"] :=
  ⟨rfl, rfl, rfl⟩

theorem interleaved_branches_keep_their_slot_values :
    let first := BindingVersions.Image.shared (.root environment.lookup)
    let other : Subst := [("enabled", Effects.boolean true), ("name", .expression [])]
    let second := BindingVersions.Image.shared (.root other.lookup)
    let code := compile ["enabled", "name"] nested
    [(code.enterCaptured caller environment first rfl 16).target.control,
     (code.enterCaptured caller other second rfl 16).target.control,
     (code.enterCaptured caller environment first rfl 16).target.control] =
      [.returned [.symbol "Symbol"], .returned [.symbol "Expression"], .returned [.symbol "Symbol"]] :=
  rfl

theorem selected_effect_reopens_at_its_authored_occurrence :
    let written := .expression [.symbol "if", Effects.boolean true, live, .symbol "discard"]
    let driven := (compile [] written).enter caller [] 100
    let resumed := sourceCore.runSlice (100 - driven.used) driven.target
    driven.used = 4 ∧ driven.target.control = .evaluate [] live ∧
      driven.target.output = [] ∧ resumed.1.output = [.symbol "reached"] :=
  ⟨rfl, rfl, rfl, rfl⟩

private def arm (pattern body : Atom) : Atom := .expression [pattern, body]

theorem nested_binding_selects_first_case :
    let pattern := .expression [.symbol "pair", .var "left", .var "right"]
    let scrutinee := .expression [.symbol "get-metatype", .var "left"]
    let rows := [arm (.symbol "Grounded") live, arm (.symbol "Symbol") (.var "right"),
      arm (.var "catchAll") live]
    let body := .expression [.symbol "case", scrutinee, .expression rows]
    let written := .expression [.symbol "let", pattern, .var "pair", body]
    let env : Subst := [("pair", .expression [.symbol "pair", .symbol "widget", .symbol "payload"])]
    let reached := (compile ["pair"] written).enter caller env 16
    reached.used = 16 ∧ reached.target.control = .returned [.symbol "payload"] ∧ reached.target.output = [] := by
  decide +kernel

theorem binding_sequence_installs_slots_in_order :
    let names := ["a", "b", "c", "d", "e", "f", "g", "h"]
    let values := .symbol "source" :: (names.take 7).map Atom.var
    let pairs := List.zipWith (fun name value => arm (.var name) value) names values
    let written := .expression [.symbol "let*", .expression pairs, .var "h"]
    let reached := (compile [] written).enter caller [] 34
    reached.used = 34 ∧ reached.target.control = .returned [.symbol "source"] := by
  decide +kernel

theorem failed_binding_completes_empty_without_running_body :
    let written := .expression [.symbol "let", .symbol "expected", .symbol "other", live]
    let reached := (compile [] written).enter caller [] 4
    reached.used = 4 ∧ reached.target.control = .returned [] ∧ reached.target.output = [] := by
  decide +kernel

theorem malformed_case_falls_back_to_the_source_fault :
    let written := .expression [.symbol "case", .symbol "value", .expression [.symbol "bad-row"]]
    let reached := (compile [] written).enter caller [] 10
    let resumed := sourceCore.runSlice (10 - reached.used) reached.target
    reached.used = 0 ∧ reached.reason = .refusal ∧
      resumed.1.control = .fault (.invalidArguments "case") ∧ resumed.2 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem binding_resumption_reads_a_definition_installed_by_its_producer :
    let initializer := .expression [.symbol "add-atom", Effects.handleValue .self, row]
    let written := .expression [.symbol "let", .var "receipt", initializer, observe]
    let reached := (sourceCore.runSlice 14 (atSource caller environment written)).1
    let reports := (compile ["name"] written).readyFrame.bind fun plan =>
      (plan.resumeAt environment 20 reached).map fun driven =>
        (driven.used, driven.target.control, driven.target.state.core)
    reports = some (10, .returned [.symbol "Grounded"], [row]) := by
  decide +kernel

private def installingLet : Atom :=
  .expression [.symbol "let", .var "receipt",
    .expression [.symbol "add-atom", Effects.handleValue .self, row], observe]

theorem prepared_producer_then_body_reads_the_committed_definition :
    let result := (compile ["name"] installingLet).producerFocus.map fun focus =>
      let driven := focus.runSequence caller environment 13 20
      (driven.target.control, driven.target.state.core)
    result = some (.returned [.symbol "Grounded"], [row]) := by
  decide +kernel

theorem interrupted_producer_preserves_the_pending_frame :
    let result := (compile ["name"] installingLet).producerFocus.map fun focus =>
      let driven := focus.runSequence caller environment 0 20
      (driven.used, driven.target.frames, driven.target.state.core, driven.reason)
    result = some (1, [.bind environment (.var "receipt") observe], [], .refusal) := by
  decide +kernel

theorem refusal_after_an_inner_write_keeps_it_committed :
    let write := .expression [.symbol "add-atom", Effects.handleValue .self, row]
    let producer := .expression [.symbol "let", .var "inner", write, live]
    let written := .expression [.symbol "let", .var "outer", producer, observe]
    let result := (compile ["name"] written).producerFocus.map fun focus =>
      let driven := focus.runSequence caller environment 14 100
      let later := sourceCore.runSlice (focus.debit + 14 + 100 - driven.used) driven.target
      (driven.used, driven.reason, driven.target.state.core, later.1.state.core, later.1.output)
    result = some (15, .refusal, [row], [row], [.symbol "reached"]) := by
  decide +kernel

private def updatingConditional : Atom :=
  .expression [.symbol "if", .expression [.symbol "add-atom", Effects.handleValue .self, row], observe, live]

/-- The compiler suspends at the written guard. The selected arm observes
the definition installed by the ordinary evaluator while running that guard. -/
theorem live_guard_then_compiled_arm_reads_written_definition :
    let result := (compile ["name"] updatingConditional).producerFocus.map fun focus =>
      let driven := focus.runToReturn caller environment 34
      (driven.target.control, driven.target.state.core, driven.target.output)
    result = some (.returned [.symbol "Grounded"], [row], []) := by
  decide +kernel

theorem a_nested_lookalike_is_not_the_guards_return :
    let result := (compile ["name"] updatingConditional).producerFocus.map fun focus =>
      let likewise := focus.pending.frame environment
      let reached := { caller with control := .returned [Effects.boolean true], frames := [likewise, likewise] }
      focus.pending.isReturned environment caller.frames reached
    result = some false := by
  decide +kernel

theorem live_guard_resumes_compiled_binding_sequence :
    let write := .expression [.symbol "add-atom", Effects.handleValue .self, row]
    let body := .expression [.symbol "let*", .expression [arm (.var "kind") observe], .var "kind"]
    let written := .expression [.symbol "if", write, body, live]
    let result := (compile ["name"] written).producerFocus.map fun focus =>
      let driven := focus.runToReturn caller environment 40
      (driven.target.control, driven.target.state.core, driven.target.output)
    result = some (.returned [.symbol "Grounded"], [row], []) := by
  decide +kernel

theorem interrupted_guard_retains_the_compiled_arms :
    let result := (compile ["name"] updatingConditional).producerFocus.map fun focus =>
      let driven := focus.runSequence caller environment 0 20
      (driven.used, driven.target.frames, driven.target.state.core, driven.reason)
    result = some (1, [.branch environment observe live], [], .refusal) := by
  decide +kernel

theorem prepared_let_star_keeps_the_rest_of_the_binding_sequence :
    let write := .expression [.symbol "add-atom", Effects.handleValue .self, row]
    let written := .expression [.symbol "let*",
      .expression [arm (.var "receipt") write, arm (.var "kind") observe], .var "kind"]
    let result := (compile ["name"] written).producerFocus.map fun focus =>
      let driven := focus.runSequence caller environment 13 30
      (focus.debit, driven.target.control, driven.target.state.core)
    result = some (2, .returned [.symbol "Grounded"], [row]) := by
  decide +kernel

theorem binding_resumption_keeps_duplicate_answers_in_order :
    let answers := [.symbol "a", .symbol "a", .symbol "b"]
    let producer := .expression [.symbol "superpose", .expression answers]
    let body := .expression [.symbol "println!", .var "answer"]
    let written := .expression [.symbol "let", .var "answer", producer, body]
    let reached := (sourceCore.runSlice 12 (atSource caller [] written)).1
    let reports := (compile [] written).readyFrame.bind fun plan =>
      (plan.resumeAt [] 100 reached).map fun driven =>
        let rest := sourceCore.runSlice (100 - driven.used) driven.target
        (driven.used, rest.1.output)
    reports = some (2, answers) := by
  decide +kernel

theorem prepared_binding_refuses_a_different_frame :
    let written := .expression [.symbol "let", .var "x", .symbol "v", .var "x"]
    let reached := { caller with control := .returned [.symbol "v"], frames := [.collect] }
    (compile [] written).readyFrame.map (fun plan => (plan.resumeAt [] 100 reached).isNone) = some true := by
  decide +kernel

theorem observed_metatype_equality_selects_a_live_branch :
    let guard := .expression [.symbol "==", observe, .symbol "Grounded"]
    let written := .expression [.symbol "if", guard, live, .symbol "inert"]
    let write := PeTTaOccurrenceSlots.writeSource caller [] (Effects.handleValue .self) row
    let changed := (sourceCore.runSlice 1 write).1
    let code := compile ["name"] written
    let before := code.enter caller environment 100
    let after := code.enter changed environment 100
    before.target.control = .returned [.symbol "inert"] ∧ after.target.control = .evaluate environment live ∧
      (sourceCore.runSlice (100 - after.used) after.target).1.output = [.symbol "reached"] := by
  decide +kernel

theorem empty_expression_is_a_strict_equality_operand :
    let guard := .expression [.symbol "==", .expression [], .expression []]
    let written := .expression [.symbol "if", guard, .symbol "yes", live]
    let driven := (compile [] written).enter caller [] 100
    driven.target.control = .returned [.symbol "yes"] ∧ driven.used = 20 := by
  decide +kernel

private def sequenceBranch : Atom :=
  .expression [.symbol "if",
    .expression [.symbol "==", .expression [.symbol "size-atom", .var "items"], .grounded (.int 2)],
    .symbol "paired", live]

theorem ready_sequence_size_selects_the_branch :
    let captured : Subst := [("items", .expression [.symbol "a", .symbol "b"])]
    let driven := (compile ["items"] sequenceBranch).enter caller captured 100
    driven.used = 25 ∧ driven.target.control = .returned [.symbol "paired"] ∧ driven.target.output = [] :=
  ⟨rfl, rfl, rfl⟩

theorem sequence_size_defers_a_nonsequence_operand :
    let captured : Subst := [("items", .symbol "plain")]
    let driven := (compile ["items"] sequenceBranch).enter caller captured 100
    driven.used = 0 ∧ driven.target.control = .evaluate captured sequenceBranch ∧ driven.reason = .refusal :=
  ⟨rfl, rfl, rfl⟩

end Examples

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSourceSpecialization
