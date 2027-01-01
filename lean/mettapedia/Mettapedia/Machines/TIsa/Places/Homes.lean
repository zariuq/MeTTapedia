module

public import Mettapedia.Machines.TIsa.Places.Assembly
public import Mettapedia.Machines.TIsa.Places.Operands

/-!
# Giving each register a distinct home

A simple total placement supplies a comparison for more economical
instruction choices. It uses only an injection of the live register
bank into the physical bank. Spare registers and condition bits are
arbitrary. Updating a home leaves both kinds of spare cell alone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


namespace Homes

variable {P F : Type} (p : Reg ↪ P)

/-- No representation of physical registers beyond their names is needed. -/
def bank : Edge P F := ⟨fun i => register (p i), Finset.univ⟩

variable {p} {s : State} {m : Frame P F}

theorem reads (h : Fits (bank p) s m) (i : Reg) : m.cpu.reg (p i) = s.registers i :=
  Option.some.inj (h.words i (Finset.mem_univ _))

theorem all (h : Fits (bank p) s m) : (fun i => m.cpu.reg (p i)) = s.registers :=
  funext (reads h)

/-- A realizable entry for every store and arbitrary unused registers. -/
theorem enter (p : Reg ↪ P) (s : State) (spare : P → Word) (flags : F → Bool) :
    ∃ m : Frame P F, Fits (bank p) s m := by
  let cpu : Machine P F := ⟨Function.extend p s.registers spare, flags, s.memory⟩
  refine ⟨⟨cpu, s.regions, s.frame, s.budget, s.spent⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro i _
  exact congrArg some (p.injective.extend_apply s.registers spare i)

theorem supplies (a : Edge P F) : Supplies a a := ⟨fun _ h => h, fun _ _ _ => rfl⟩

variable [DecidableEq P]

def write (p : Reg ↪ P) (m : Frame P F) (i : Reg) (v : Word) : Frame P F :=
  {m with cpu := m.cpu.put (p i) v}

theorem assigned (h : Fits (bank p) s m) (i : Reg) (v : Word) :
    Fits (bank p) (s.write i v) (write p m i v) := by
  refine ⟨?_, h.regions, h.frame, h.memory, h.budget, h.spent⟩
  intro j _
  change some ((m.cpu.put (p i) v).reg (p j)) = _
  by_cases same : j = i
  · subst j
    simp [Machine.put, State.write]
  · simp only [Machine.put, State.write, Function.update_of_ne same,
      Function.update_of_ne (p.injective.ne same), reads h]

def set (p : Reg ↪ P) (i : Reg) : Put P F := fun v m => some (write p m i v)

theorem sets (p : Reg ↪ P) (i : Reg) : Sets (bank p) (bank p) i (set (F := F) p i) :=
  fun _ m h v => ⟨write p m i v,rfl,assigned h i v⟩

omit [DecidableEq P] in
theorem stored (h : Fits (bank p) s m) (addr : ℕ) (bs : List (BitVec 8)) :
    Fits (bank p) (s.storeBytes addr bs) {m with cpu := m.cpu.putBytes addr bs} := by
  refine ⟨h.words, h.regions, h.frame, ?_, h.budget, h.spent⟩
  exact congrArg (fun mem => writeBytes mem addr bs) h.memory

/-- A target can take an immediate operand without dedicating a physical
register to the literal. -/
def immediate (p : Reg ↪ P) (op : BinaryOperand.Op) (dst src : Reg) (k : Word) :
    Action P F := fun m =>
  match op.apply (m.cpu.reg (p src)) k with
  | .error status => abortAt status m
  | .ok value => pass (write p m dst value)

theorem literal (p : Reg ↪ P) (op : BinaryOperand.Op) (dst src : Reg) (k : Word) :
    Runs (bank p) (bank p) (bank p) (.immediate op dst src k)
      (immediate (F := F) p op dst src k) := by
  intro s m h
  simp only [immediate, reads h, Block.immediate, BinaryOperand.run, BinaryOperand.value]
  cases op.apply (s.registers src) k with
  | ok v => exact .next (assigned h dst v)
  | error => exact .ret h

end Homes

end Mettapedia.Machines.TIsa.Places
