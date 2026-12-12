module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseInstruction

/-!
# Linked premise plans

A plan links local levels and equation roots, not native
states. Its instructions have one occurrence directory.
A MATCH advances the local level; a TELL keeps the
level and advances only its equation root. Both append
one record and leave all previously available roots valid.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremisePlan

open Mettapedia.Logic.LP
open _root_.X86Registers
open Derivation (Role Store)
open FiringPremiseTape (Entry Equation)
open PackedEquations (Arena Node readWords)
open PackedOccurrences (Codes)
open NativeRoleGate (Ports WordAt)
open NativeEquationInputs (Operands)
open NativePremiseProgram (Instruction)
open NativeOccurrenceFrame (Placement)
open X86PlacedMemory (footprint)

universe u p
variable {σ : LPSignature.{u,u,p,u}} {capacity : ℕ} {slot : Word}

structure Context (σ : LPSignature) (capacity : ℕ) where
  codes : Codes (Term σ)
  store : Store (Term σ)
  packed : PackedOccurrences.Layout
  formed : PackedOccurrences.pack codes store = some packed
  snapshot : Placement packed
  agenda : NativeAgendaRecords.Layout capacity
  positive : 0 < capacity
  short : 24 * capacity ≤ 2 ^ 31

def Context.bank (context : Context σ capacity) : NativeEquationAppend.Bank capacity :=
  NativeEquationAgenda.bank context.agenda context.positive context.short

structure Cursor (σ : LPSignature) (slot : Word) where
  arena : Arena
  head : Word
  rootCell : WordAt slot
  uses : Ports slot
  level : ℕ
  entry : Entry σ

def Cursor.opened (arena : Arena) (first : WordAt slot) : Cursor σ slot :=
  ⟨arena, 0, first, NativeSymbolicOpen.emptyUses slot, 0, SymbolicExecution.initial σ⟩

def Cursor.takeStep (cursor : Cursor σ slot) (role : Role) (pattern atom : Term σ) (identity : ℕ)
    (useCell target : WordAt slot) (left right : Word) : Cursor σ slot :=
  ⟨cursor.arena.push ⟨cursor.head, left, right⟩, PackedEquations.next cursor.arena, target, cursor.uses.add useCell role,
    cursor.level + 1, cursor.entry.select role identity (cursor.entry.bindings.extend (pattern, atom))⟩

def Cursor.tellStep (cursor : Cursor σ slot) (lhs rhs : Term σ) (left right : Word) : Cursor σ slot :=
  ⟨cursor.arena.push ⟨cursor.head, left, right⟩, PackedEquations.next cursor.arena, cursor.rootCell, cursor.uses,
    cursor.level, {cursor.entry with bindings := cursor.entry.bindings.extend (lhs, rhs)}⟩

variable {context : Context σ capacity} {cursor : Cursor σ slot}

structure Selection (context : Context σ capacity) (cursor : Cursor σ slot) where
  ordinal : Fin context.packed.occurrences.size
  identity : ℕ
  atom : Term σ
  role : Role
  pattern : Term σ
  left : Word
  useCell : WordAt slot
  target : WordAt slot
  room : cursor.arena.size < capacity
  offered : PackedOccurrences.at? context.codes context.packed ordinal.val = some (identity, atom)
  allowed : role.allows cursor.entry identity = true
  patternRead : context.codes.decode left = some pattern

def Selection.right (op : Selection context cursor) : Word := context.packed.occurrences[op.ordinal.val].2
def Selection.node (op : Selection context cursor) : Node := ⟨cursor.head, op.left, op.right⟩
def Selection.result (op : Selection context cursor) : Cursor σ slot :=
  cursor.takeStep op.role op.pattern op.atom op.identity op.useCell op.target op.left op.right

def Selection.layout (op : Selection context cursor) :
    NativeSymbolicPremise.Layout slot (context.snapshot.banks op.ordinal).pointer capacity cursor.arena :=
  NativePremiseInstruction.layout context.snapshot op.ordinal cursor.uses op.useCell cursor.rootCell op.target
    (.literal op.left) context.bank op.room

def Selection.instruction (op : Selection context cursor) : Instruction σ capacity :=
  NativePremiseInstruction.select context.snapshot op.ordinal cursor.uses op.useCell cursor.rootCell op.target
    (.literal op.left) context.bank op.room op.node op.role op.pattern

structure Tell (context : Context σ capacity) (cursor : Cursor σ slot) where
  lhs : Term σ
  rhs : Term σ
  left : Word
  right : Word
  room : cursor.arena.size < capacity
  lhsRead : context.codes.decode left = some lhs
  rhsRead : context.codes.decode right = some rhs

def Tell.node (op : Tell context cursor) : Node := ⟨cursor.head, op.left, op.right⟩
def Tell.result (op : Tell context cursor) : Cursor σ slot :=
  cursor.tellStep op.lhs op.rhs op.left op.right
def Tell.operands (op : Tell context cursor) : Operands slot 0 :=
  ⟨cursor.rootCell, .literal op.left, .literal op.right⟩
def Tell.destination (op : Tell context cursor) : NativeEquationEffect.Destination capacity cursor.arena :=
  NativePremiseInputs.destination context.bank op.room cursor.rootCell
def Tell.instruction (op : Tell context cursor) : Instruction σ capacity :=
  NativePremiseInstruction.tell op.operands context.bank op.room op.node op.lhs op.rhs

inductive Step (context : Context σ capacity) : Cursor σ slot → Cursor σ slot → Type _
  | select {cursor : Cursor σ slot} (op : Selection context cursor) : Step context cursor op.result
  | tell {cursor : Cursor σ slot} (op : Tell context cursor) : Step context cursor op.result

variable {first last : Cursor σ slot}

def Step.instruction : Step context first last → Instruction σ capacity
  | .select op => op.instruction
  | .tell op => op.instruction

def Step.equation : Step context first last → Equation σ
  | .select op => (op.pattern, op.atom)
  | .tell op => (op.lhs, op.rhs)

def Step.writes : Step context first last → Finset ℕ
  | .select op => op.layout.writes op.node
  | .tell op => op.destination.writes op.node

def Step.clobbers : Step context first last → Finset Register
  | .select _ => NativePremiseInstruction.clobbers
  | .tell _ => NativePremiseInstruction.tellRegisters

theorem Step.clobbers_data (step : Step context first last) : step.clobbers ⊆ X86Execution.dataRegisters := by
  cases step with
  | select =>
    exact Finset.union_subset (by decide) (NativeSymbolicLookup.clobbers_data SymbolicPortCode.passReg)
  | tell =>
    exact Finset.union_subset (by decide) (Finset.union_subset
      NativeEquationInputs.clobbers_data (X86Immediate32.writes_data NativePremiseProgram.flag))

/-- A premise leaves the stack and the zero/one palette alone. -/
def heldRegisters : Finset Register := {.rsp, .r12, .r13}

theorem Step.held (step : Step context first last) : Disjoint heldRegisters step.clobbers := by
  cases step
  · change Disjoint heldRegisters NativePremiseInstruction.clobbers
    decide
  · change Disjoint heldRegisters NativePremiseInstruction.tellRegisters
    decide

structure Step.TellSpace (op : Tell context cursor) (image : NativeImage.View) (base : BitVec 48) : Prop where
  equations : op.destination.Geometry op.node image base
  uses : ∀ spot ∈ cursor.uses.taken ++ cursor.uses.read, Disjoint (footprint spot.cell.address) (op.destination.writes op.node)

def Step.Geometry (step : Step context first last) (image : NativeImage.View) (base : BitVec 48) : Prop :=
  match step with
  | .select op => op.layout.Geometry op.node image base
  | .tell op => Step.TellSpace op image base

theorem Step.source (step : Step context first last) :
    step.instruction.source.record context.store first.entry = some (last.entry, step.equation) := by
  cases step with
  | select op =>
    have selected : context.store.occurrences[op.ordinal.val]? = some (op.identity, op.atom) := by
      rw [← PackedOccurrences.at_exact context.codes context.formed]
      exact op.offered
    change (FiringPremiseTape.Op.select op.role op.pattern op.ordinal.val).record context.store _ = _
    simp only [FiringPremiseTape.Op.record, selected, Option.bind_some, SymbolicExecution.propose, if_pos op.allowed,
      Option.map_some, Selection.result, Cursor.takeStep, Step.equation]
  | tell => rfl

theorem Step.arena_size (step : Step context first last) : last.arena.size = first.arena.size + 1 := by
  cases step <;> exact Array.size_push _

theorem Step.newest (step : Step context first last) : last.head = BitVec.ofNat 64 last.arena.size := by
  rw [step.arena_size]
  cases step <;> rfl

theorem Step.older (step : Step context first last) (root : Word) (inside : root.toNat ≤ first.arena.size) :
    readWords last.arena root = readWords first.arena root := by
  cases step <;> exact PackedEquations.older_handles_unchanged PackedEquations.wordCodes _ _ root inside

theorem Step.level (step : Step context first last) : last.level = first.level + step.instruction.source.advance := by
  cases step <;> rfl

inductive Tape (context : Context σ capacity) : Cursor σ slot → Cursor σ slot → Type _
  | done (atCursor : Cursor σ slot) : Tape context atCursor atCursor
  | next {first middle last : Cursor σ slot} : Step context first middle → Tape context middle last → Tape context first last

def Tape.instructions : {a b : Cursor σ slot} → Tape context a b → List (Instruction σ capacity)
  | _, _, .done _ => []
  | _, _, .next first rest => first.instruction :: rest.instructions

def Tape.equations : {a b : Cursor σ slot} → Tape context a b → List (Equation σ)
  | _, _, .done _ => []
  | _, _, .next first rest => first.equation :: rest.equations

def Tape.writes : {a b : Cursor σ slot} → Tape context a b → Finset ℕ
  | _, _, .done _ => ∅
  | _, _, .next first rest => first.writes ∪ rest.writes

def Tape.clobbers : {a b : Cursor σ slot} → Tape context a b → Finset Register
  | _, _, .done _ => ∅
  | _, _, .next first rest => first.clobbers ∪ rest.clobbers

theorem Tape.clobbers_data (tape : Tape context first last) : tape.clobbers ⊆ X86Execution.dataRegisters := by
  induction tape with
  | done => exact Finset.empty_subset _
  | next head _ ih => exact Finset.union_subset head.clobbers_data ih

theorem Tape.held (tape : Tape context first last) : Disjoint heldRegisters tape.clobbers := by
  induction tape with
  | done => simp [Tape.clobbers]
  | next head _ ih => exact Finset.disjoint_union_right.mpr ⟨head.held, ih⟩

inductive Tape.Geometry (context : Context σ capacity) (image : NativeImage.View) (base : BitVec 48) :
    {first last : Cursor σ slot} → Tape context first last → Prop
  | done (atCursor : Cursor σ slot) : Geometry context image base (.done atCursor)
  | next {first middle last : Cursor σ slot} {head : Step context first middle} {rest : Tape context middle last} :
      head.Geometry image base → Geometry context image base rest → Geometry context image base (.next head rest)

theorem Tape.source (tape : Tape context first last) :
    FiringPremiseTape.run context.store first.entry (tape.instructions.map Instruction.source) =
      some (last.entry, tape.equations) := by
  induction tape with
  | done => rfl
  | next head rest ih =>
    simp only [Tape.instructions, List.map_cons, FiringPremiseTape.run, head.source, Option.bind_some,
      ih, Option.map_some, Tape.equations]

theorem Tape.size (tape : Tape context first last) : last.arena.size = first.arena.size + tape.instructions.length := by
  induction tape with
  | done => simp [Tape.instructions]
  | next head rest ih =>
    rw [ih, head.arena_size, Tape.instructions, List.length_cons]
    omega

theorem Tape.older (tape : Tape context first last) (root : Word) (inside : root.toNat ≤ first.arena.size) :
    readWords last.arena root = readWords first.arena root := by
  induction tape with
  | done => rfl
  | next head rest ih =>
    rw [ih (by rw [head.arena_size]; omega), head.older root inside]

theorem Tape.end_shape (tape : Tape context first last) :
    if tape.instructions.isEmpty then last = first else last.head = BitVec.ofNat 64 last.arena.size := by
  induction tape with
  | done => exact rfl
  | @next first middle last head rest ih =>
    change last.head = BitVec.ofNat 64 last.arena.size
    cases rest with
    | done => exact head.newest
    | next => exact ih

def levels (ops : List (FiringPremiseTape.Op σ)) : ℕ := (ops.map FiringPremiseTape.Op.advance).sum

theorem Tape.level (tape : Tape context first last) :
    last.level = first.level + levels (tape.instructions.map Instruction.source) := by
  induction tape with
  | done => rfl
  | next first later ih =>
    rw [ih, first.level]
    simp only [Tape.instructions, levels, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem levels_ports (world : Derivation.SymbolicFiring.LiveWorld σ) (role : Role)
    (ports : List (SymbolicPortCode.Port σ)) : levels (FiringPremiseTape.ports world role ports) = ports.length := by
  induction ports with
  | nil => rfl
  | cons port later ih =>
    rcases port with ⟨pattern, identity⟩
    change 1 + levels (FiringPremiseTape.ports world role later) = later.length + 1
    rw [ih, Nat.add_comm]

private theorem levels_tells (eqs : List (Equation σ)) : levels (eqs.map FiringPremiseTape.Op.tell) = 0 := by
  induction eqs with
  | nil => rfl
  | cons e rest ih =>
    change 0 + levels (rest.map FiringPremiseTape.Op.tell) = 0
    rw [Nat.zero_add, ih]

private theorem levels_append (left right : List (FiringPremiseTape.Op σ)) :
    levels (left ++ right) = levels left + levels right := by simp [levels]

theorem compiled_levels {rules : Derivation.SymbolicFiring.Rules σ} {world : Derivation.SymbolicFiring.LiveWorld σ}
    (trial : Derivation.SymbolicFiring.Attempt rules world) : levels (FiringPremiseTape.compile trial) = SymbolicPrepared.level trial := by
  simp only [FiringPremiseTape.compile, levels_append, levels_ports, levels_tells, Nat.add_zero, SymbolicPrepared.level]

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremisePlan
