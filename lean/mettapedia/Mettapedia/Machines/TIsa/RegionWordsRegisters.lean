module

public import Mettapedia.Machines.TIsa.RegionWords

/-!
# Placement of scoped words

A live environment is an injection into the finite register file. A
local removes one free register for its entire lifetime. Temporary
changes preserve all other registers and the machine storage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RegionWords

open SourceSyntax WordExecution FundedLoop


variable {m n : ℕ}

abbrev Places (n : ℕ) := Fin n → Reg

def Places.push (ρ : Places n) (r : Reg) : Places (n+1) := Fin.cases r ρ

/-- A local occupies a distinct register. Two parameters can still name
one local. Register zero belongs to the frame. -/
structure Layout (ρ : Places n) (free : List Reg) : Prop where
  distinct : Function.Injective ρ
  apart : ∀ i, ρ i ∉ free
  locals : ∀ i, ρ i ≠ 0
  fresh : free.Nodup
  reserved : 0 ∉ free

variable {ρ : Places n} {free : List Reg} {r : Reg}

theorem Layout.tail (l : Layout ρ (r :: free)) : Layout ρ free :=
  ⟨l.distinct, fun i h => l.apart i (List.mem_cons_of_mem _ h), l.locals,
   (List.nodup_cons.mp l.fresh).2, fun h => l.reserved (List.mem_cons_of_mem _ h)⟩

theorem Layout.unbound (l : Layout ρ (r :: free)) (i : Fin n) : ρ i ≠ r :=
  fun eq => l.apart i (List.mem_cons.mpr (.inl eq))

theorem Layout.push (l : Layout ρ (r :: free)) : Layout (ρ.push r) free := by
  refine ⟨?_, ?_, ?_, l.tail.fresh, l.tail.reserved⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · exact fun h => (l.unbound _ h.symm).elim
    · exact fun h => (l.unbound _ h).elim
    · exact fun h => congrArg Fin.succ (l.distinct h)
  · intro i
    cases i using Fin.cases with
    | zero => exact (List.nodup_cons.mp l.fresh).1
    | succ i => exact l.tail.apart i
  · intro i
    cases i using Fin.cases with
    | zero => exact fun eq => l.reserved (List.mem_cons.mpr (.inl eq.symm))
    | succ i => exact l.locals i

/-- An expression changes only its temporary registers. -/
structure Writes (temps : List Reg) (before after : State) : Prop
    extends WordLiveness.Storage after before where
  kept : ∀ q ∉ temps, after.registers q = before.registers q

namespace Writes

variable {a b c : State} {xs ys : List Reg}

theorem refl : Writes xs a a := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem mono (h : Writes xs a b) (sub : xs ⊆ ys) : Writes ys a b :=
  ⟨h.toStorage, fun q nq => h.kept q fun inx => nq (sub inx)⟩

theorem cons (h : Writes xs a b) (d : Reg) : Writes (d :: xs) a b :=
  h.mono (List.subset_cons_of_subset d (List.Subset.refl _))

theorem trans (h : Writes xs a b) (j : Writes xs b c) : Writes xs a c :=
  ⟨⟨j.regions.trans h.regions, j.frame.trans h.frame, j.memory.trans h.memory,
    j.budget.trans h.budget, j.spent.trans h.spent⟩, fun q nq => (j.kept q nq).trans (h.kept q nq)⟩

theorem write (h : Writes xs a b) (dest : Reg) (v : Word) (available : dest ∈ xs) :
    Writes xs a (b.write dest v) := by
  refine ⟨⟨h.regions, h.frame, h.memory, h.budget, h.spent⟩, ?_⟩
  intro q hq
  have ne : q ≠ dest := fun eq => hq (eq.symm ▸ available)
  simpa only [State.write, Function.update_of_ne ne] using h.kept q hq

theorem head (h : Writes (r :: xs) a b) (v : Word) : Writes (r :: xs) a (b.write r v) :=
  h.write r v List.mem_cons_self

end Writes

/-- Relate a lexical store to the live part of the target state. The
unused registers are arbitrary. A descriptor can be loaded through the
frame, and every capability has a representable one-past address. -/
structure Realizes (ρ : Places n) (x : Store n) (s : State) : Prop where
  vars : ∀ i, s.registers (ρ i) = x.locals i
  regions : s.regions = x.heap.regions
  bytes : s.memory = x.heap.memory
  budget : s.budget = x.heap.budget
  receipt : s.spent = x.heap.spent
  coherent : FrameWords.Coherent s
  valid : FundedLoop.Valid s
  fits : ∀ a, (x.heap.regions a).base.toNat + (x.heap.regions a).length.toNat < 2 ^ 64

namespace Realizes

variable {x : Store n} {s t : State}

theorem scratch (h : Realizes ρ x s) (l : Layout ρ free) (w : Writes free s t) :
    Realizes ρ x t := by
  refine ⟨fun i => (w.kept _ (l.apart i)).trans (h.vars i),
    w.regions.trans h.regions, w.memory.trans h.bytes, w.budget.trans h.budget,
    w.spent.trans h.receipt, ?_, ?_, h.fits⟩
  · unfold FrameWords.Coherent
    rw [w.frame, w.regions]
    exact h.coherent
  · rw [Valid, w.spent, w.budget]
    exact h.valid

theorem push (h : Realizes ρ x s) (v : Word) (hv : s.registers r = v) :
    Realizes (ρ.push r) (x.push v) s := by
  refine ⟨?_, h.regions, h.bytes, h.budget, h.receipt, h.coherent, h.valid, h.fits⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hv
  | succ i => exact h.vars i

theorem pop {y : Store (n+1)} (h : Realizes (ρ.push r) y s) :
    Realizes ρ y.pop s :=
  ⟨fun i => h.vars i.succ, h.regions, h.bytes, h.budget, h.receipt, h.coherent, h.valid, h.fits⟩

theorem set (h : Realizes ρ x s) (l : Layout ρ free) (i : Fin n) (v : Word) :
    Realizes ρ (x.set i v) (s.write (ρ i) v) := by
  refine ⟨?_, h.regions, h.bytes, h.budget, h.receipt, h.coherent, h.valid, h.fits⟩
  intro j
  by_cases same : j = i
  · subst j
    simp [Store.set, State.write]
  · have ne := mt (@l.distinct j i) same
    simpa only [Store.set, State.write, Function.update_of_ne ne, Function.update_of_ne same] using h.vars j

theorem credit_eq (h : Realizes ρ x s) : FundedLoop.credit s = x.heap.credit := by
  rw [credit, h.budget, h.receipt, Heap.credit]

theorem paid (h : Realizes ρ x s) (d : Funding.Grade) (enough : d.units.toNat ≤ x.heap.credit) :
    Realizes ρ (x.pay d) (pay s d.units) := by
  rw [← h.credit_eq] at enough
  refine ⟨h.vars, h.regions, h.bytes, h.budget, ?_, h.coherent, (charged d.units enough h.valid).1.valid, h.fits⟩
  exact congrArg (· + d.word) h.receipt

theorem base (h : Realizes ρ x s) (a : View) :
    s.frameWord (FrameWords.pointerSlot a.region) = (x.heap.regions a.region).base := by
  rw [(FrameWords.descriptor_words s h.coherent a.region).1, h.regions]

theorem length (h : Realizes ρ x s) (a : View) :
    s.frameWord (FrameWords.lengthSlot a.region) = (x.heap.regions a.region).length := by
  rw [(FrameWords.descriptor_words s h.coherent a.region).2, h.regions]

end Realizes

/-- Word statements with immediate operands and paid entries. No opaque
target operations are available. -/
abbrev Code := Extended.Form Empty

namespace Code

def meaning (code : Code) := Extended.meaning Empty.elim code

def run (code : Code) (s : State) := (meaning code).close.run s

def basic (i : Instr) : Code := (Stmt.instruction i).toStore

def pair (op : Op) (dst left : Reg) (right : Operand) : Code :=
  match op, right with
  | .binary op, .register r => basic (.binary op .u64 dst left r)
  | .binary op, .immediate k => Extended.literal (.plain op .u64) dst left k
  | .compare c, operand => basic (.compare c .u64 dst left operand)

theorem basic_run (i : Instr) (s : State) :
    run (basic i) s = execute s (.instruction i) :=
  Extended.conserves Empty.elim _ _

theorem seq_run (a b : Code) (s : State) :
    run (.seq a b) s = (run a s).thenContinue (run b) := by
  rw [run, meaning, Extended.meaning]
  rfl

theorem seq_plug (a b : Code) (k : Block) (s : State) :
    ((meaning (.seq a b)).plug k).run s = (run a s).thenContinue (fun t => ((meaning b).plug k).run t) := by
  rw [meaning, Extended.meaning]
  rfl

theorem immediate_run (dst : Reg) (value : Word) (s : State) :
    run (basic (.immediate .u64 dst value)) s = .continuing (s.write dst value) := by
  rw [basic_run, execute_instruction]
  rfl

theorem move_run (dst src : Reg) (s : State) :
    run (basic (.move .u64 dst src)) s = .continuing (s.write dst (s.registers src)) := by
  rw [basic_run, execute_instruction]
  rfl

theorem shift_run (op : Shift) (dst : Reg) (k : Fin 64) (s : State) :
    run (basic (.shift op .u64 dst dst k.val)) s =
      .continuing (s.write dst (op.evaluate (s.registers dst) k.val)) := by
  rw [basic_run, execute_instruction]
  simp only [instruction, scalarInstruction, Instruction.destination?, Instruction.reads, List.map_cons,
    List.map_nil, ScalarInstructions.evaluate, ScalarInstructions.shiftWord, ScalarInstructions.narrow,
    Bool.false_eq_true, ↓reduceIte, k.isLt]

theorem pair_run (op : Op) (dst left : Reg) (right : Operand) (s : State) :
    run (pair op dst left right) s = .continuing
      (s.write dst (op.eval (s.registers left) (BinaryOperand.value s right))) := by
  cases op with
  | compare c =>
    cases right <;> rw [pair, basic_run, execute_instruction] <;> rfl
  | binary b =>
    cases right with
    | register r =>
      rw [pair, basic_run, execute_instruction]
      rfl
    | immediate k =>
      rw [pair, run, meaning, Extended.literal_runs]
      rfl

theorem frame_run (dst : Reg) (ty : TypeTag) (slot : Fin 24) (s : State)
    (word : ty = .u64 ∨ ty = .pointer) :
    run (basic (.loadFrame ty dst slot)) s = .continuing (s.write dst (s.frameWord slot)) := by
  rcases word with rfl | rfl <;> rw [basic_run, execute_instruction] <;> rfl

end Code

end Mettapedia.Machines.TIsa.RegionWords
