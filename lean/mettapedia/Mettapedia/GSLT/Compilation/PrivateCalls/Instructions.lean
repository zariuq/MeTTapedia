module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralTransitions
public import Mettapedia.GSLT.Compilation.EvaluationLocalWords

/-! # Resolving the instructions of a constructor word

The signature fixes each named port. The reader and its source
correspondence are shared by the paper compiler and private controller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationStructuralValues
open Control.LocalStrategy (namedSlot)

def readVisit (g : GrammarRule) (name : String) : Option (Physical.Port g) := do
  let slot ← namedSlot g.params name
  Physical.readPort g slot.val

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.EvaluationWord
open Mettapedia.OSLF.MeTTaIL Syntax
open Control.LocalStrategy (Item Word)
open ClosedPremises.Reference.Frames (readVisit)
open EvaluationStructuralValues.Physical (Port)

inductive Instruction (g : GrammarRule) where
  | visit (port : Port g) (mode : String)
  | guard (probe : Port g) (head : String) (positive : Bool) (port : Port g) (mode : String)
  | root

def checkedVisit (g : GrammarRule) (field : String) : Except String (Port g) :=
  match readVisit g field with
  | some port => .ok port
  | none => .error s!"{g.label}.{field}: expected an ordinary field at a base sort"

def readInstructionWith {g : GrammarRule} (port : String → Except String (Port g)) (mode : String) :
    Item String String → Except String (Instruction g)
  | .field field sub => do return .visit (← port field) (sub.getD mode)
  | .guarded guard field sub => do
    return .guard (← port guard.field) guard.head guard.positive (← port field) (sub.getD mode)
  | .root => .ok .root

def readInstruction (g : GrammarRule) (mode : String) : Item String String → Except String (Instruction g) :=
  readInstructionWith (checkedVisit g) mode

def readWord (g : GrammarRule) (mode : String) (word : Word) : Except String (List (Instruction g)) :=
  word.mapM (readInstruction g mode)

/-- Readback relates each resolved field, head test and target strategy
to the corresponding item of the author's word. -/
inductive Reads {g : GrammarRule} (mode : String) : Item String String → Instruction g → Prop where
  | root : Reads mode .root .root
  | visit {field sub port} (named : readVisit g field = some port) :
      Reads mode (.field field sub) (.visit port (sub.getD mode))
  | guard {condition field sub probe port} (tested : readVisit g condition.field = some probe)
      (named : readVisit g field = some port) :
      Reads mode (.guarded condition field sub)
        (.guard probe condition.head condition.positive port (sub.getD mode))

theorem readInstruction_iff {g : GrammarRule} {mode : String} {item : Item String String} {code : Instruction g} :
    readInstruction g mode item = .ok code ↔ Reads mode item code := by
  constructor
  · intro compiled
    cases item with
    | root => obtain rfl : code = .root := (Except.ok.inj compiled).symm; exact .root
    | field key sub =>
      cases checked : readVisit g key with
      | none => simp [readInstruction,readInstructionWith,checkedVisit,checked,bind,Except.bind] at compiled
      | some port =>
        have same : code = .visit port (sub.getD mode) := by
          simpa [readInstruction,readInstructionWith,checkedVisit,checked,bind,Except.bind,pure,Except.pure,eq_comm] using compiled
        subst code
        exact .visit checked
    | guarded condition key sub =>
      cases tested : readVisit g condition.field with
      | none => simp [readInstruction,readInstructionWith,checkedVisit,tested,bind,Except.bind] at compiled
      | some probe =>
        cases checked : readVisit g key with
        | none => simp [readInstruction,readInstructionWith,checkedVisit,tested,checked,bind,Except.bind] at compiled
        | some port =>
          have same : code = .guard probe condition.head condition.positive port (sub.getD mode) := by
            simpa [readInstruction,readInstructionWith,checkedVisit,tested,checked,bind,Except.bind,pure,Except.pure,eq_comm] using compiled
          subst code
          exact .guard tested checked
  · intro read
    cases read with
    | root => rfl
    | visit checked => simp [readInstruction,readInstructionWith,checkedVisit,checked,bind,Except.bind,pure,Except.pure]
    | guard tested checked => simp [readInstruction,readInstructionWith,checkedVisit,tested,checked,bind,Except.bind,pure,Except.pure]

theorem readWord_iff {g : GrammarRule} {mode : String} {word : Word} {steps : List (Instruction g)} :
    readWord g mode word = .ok steps ↔ List.Forall₂ (Reads mode) word steps := by
  induction word generalizing steps with
  | nil => cases steps <;> simp [readWord,pure,Except.pure]
  | cons item rest ih =>
    constructor
    · intro read
      have unfold_ : (do
          let head ← readInstruction g mode item
          let tail ← readWord g mode rest
          pure (head :: tail)) = .ok steps := by simpa [readWord,List.mapM_cons] using read
      cases headOk : readInstruction g mode item with
      | error err => simp [headOk,bind,Except.bind] at unfold_
      | ok head =>
        cases suffixOk : readWord g mode rest with
        | error err => simp [headOk,suffixOk,bind,Except.bind] at unfold_
        | ok suffix =>
          have equal : head :: suffix = steps := by
            simpa [headOk,suffixOk,bind,Except.bind,pure,Except.pure] using unfold_
          subst steps
          exact .cons (readInstruction_iff.mp headOk) (ih.mp suffixOk)
    · intro read
      cases read with
      | cons headOk tailOk =>
        have head := readInstruction_iff.mpr headOk
        have tail := ih.mpr tailOk
        unfold readWord at tail
        simp only [readWord,List.mapM_cons,head,tail,bind,Except.bind,pure,Except.pure]

def Known (p : EvaluationLocalWords.Program) (mode : String) : Prop :=
  (p.catalogue.lookup mode).isSome = true

def Instruction.target {g : GrammarRule} : Instruction g → Option String
  | .visit _ mode | .guard _ _ _ _ mode => some mode
  | .root => none

def CallsKnown (p : EvaluationLocalWords.Program) {g : GrammarRule} (steps : List (Instruction g)) : Prop :=
  ∀ item ∈ steps, ∀ {mode}, item.target = some mode → Known p mode

/-- Every constructor word of a declared mode resolves to its source
fields, and every mode named by an operand call has a declaration. -/
def WordCoverage (p : EvaluationLocalWords.Program) : Prop :=
  ∀ {mode}, Known p mode → ∀ {g}, g ∈ p.presentation.terms →
    ∃ steps : List (Instruction g),
      List.Forall₂ (Reads mode) (p.interface.word mode (.apply g.label [])) steps ∧ CallsKnown p steps

def checkCalls (p : EvaluationLocalWords.Program) {g : GrammarRule} (steps : List (Instruction g)) : Bool :=
  steps.all fun item => item.target.all fun mode => (p.catalogue.lookup mode).isSome

private theorem checkCalls_iff {p : EvaluationLocalWords.Program} {g : GrammarRule} {steps : List (Instruction g)} :
    checkCalls p steps = true ↔ CallsKnown p steps := by
  simp only [checkCalls,List.all_eq_true,CallsKnown]
  constructor
  · intro checked item member mode target
    simpa [target,Known] using checked item member
  · intro closed item member
    cases target : item.target with
    | none => simp
    | some mode => simpa [Known] using closed item member target

def checkWord (p : EvaluationLocalWords.Program) (mode : String) (g : GrammarRule) : Bool :=
  match readWord g mode (p.interface.word mode (.apply g.label [])) with
  | .ok steps => checkCalls p steps
  | .error _ => false

private theorem checkWord_iff {p : EvaluationLocalWords.Program} {mode : String} {g : GrammarRule} :
    checkWord p mode g = true ↔ ∃ steps : List (Instruction g),
      List.Forall₂ (Reads mode) (p.interface.word mode (.apply g.label [])) steps ∧ CallsKnown p steps := by
  constructor
  · intro checked
    cases found : readWord g mode (p.interface.word mode (.apply g.label [])) with
    | error err => simp [checkWord,found] at checked
    | ok steps => exact ⟨steps,readWord_iff.mp found,checkCalls_iff.mp (by simpa [checkWord,found] using checked)⟩
  · rintro ⟨steps,read,calls⟩
    simpa [checkWord,readWord_iff.mpr read] using checkCalls_iff.mpr calls

/-- Check the finite catalogue and signature before inspecting any input
term. The same field and word readers are used during emission. -/
def checkCoverage (p : EvaluationLocalWords.Program) : Bool :=
  p.catalogue.all fun entry => p.presentation.terms.all (checkWord p entry.1)

theorem checkCoverage_iff (p : EvaluationLocalWords.Program) : checkCoverage p = true ↔ WordCoverage p := by
  simp only [checkCoverage,List.all_eq_true,WordCoverage]
  constructor
  · intro checked mode known g member
    obtain ⟨entry,present,same⟩ := List.lookup_isSome_iff.mp known
    rw [beq_iff_eq.mp same]
    exact checkWord_iff.mp (checked entry present g member)
  · intro covered entry present g member
    have known : Known p entry.1 := List.lookup_isSome_iff.mpr ⟨entry,present,by simp⟩
    exact checkWord_iff.mpr (covered known member)

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.EvaluationWord
