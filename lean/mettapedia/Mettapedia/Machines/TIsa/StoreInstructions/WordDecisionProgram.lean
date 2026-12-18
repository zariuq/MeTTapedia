module

public import Mettapedia.Machines.TIsa.WordExecution
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeDecisions

/-!
# A decision tree in SourceSyntax

The tree is the one used by the x86 decision emitter. Its t-ISA lowering
uses ordinary comparisons, branches and an immediate return tag. The
comparison scratch cannot overlap an input of the tree. Native registers
name t-ISA registers through `wire`, which exchanges `v0` and `v4`: `v0` is
the frame and holds no value, so no input of a readable tree is wired to it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.WordDecisionProgram

open NativeDecisions (Tree)
open SourceSyntax (Reg Stmt Instr)
abbrev WordState := WordExecution.State

def scratch : Reg := 5
def destination : Reg := 11
/-- The t-ISA register of a native register: its number modulo 12, with `v0` and `v4`
exchanged. -/
def wire (native : Fin 16) : Reg := Equiv.swap (0 : Reg) 4 ⟨native.val % 12, Nat.mod_lt _ (by decide)⟩

def tisa : Tree → Stmt
  | .leaf tag => .instruction (.immediate .u64 destination (tag.zeroExtend 64))
  | .test condition left right yes no =>
    .seq (.instruction (.compare condition .u64 scratch (wire left) (.register (wire right))))
      (.branch scratch (tisa yes) (tisa no))

/-- A tree whose inputs are registers below 12, none wired to the comparison scratch or to the
frame `v0`. -/
def Readable (tree : Tree) : Prop :=
  ∀ r ∈ tree.reads, r.val < 12 ∧ wire r ≠ scratch ∧ wire r ≠ 0

theorem readable_scratch {tree : Tree} (valid : Readable tree) (r : Fin 16) (inside : r ∈ tree.reads) :
    wire r ≠ scratch :=
  (valid r inside).2.1

theorem readable_frame {tree : Tree} (valid : Readable tree) (r : Fin 16) (inside : r ∈ tree.reads) :
    wire r ≠ 0 :=
  (valid r inside).2.2

structure Reached (tree : Tree) (regs : Fin 16 → Word) (before after : WordState) : Prop where
  result : after.registers destination = (tree.answer regs).zeroExtend 64
  registers : ∀ r, r ≠ scratch → r ≠ destination → after.registers r = before.registers r
  memory : after.memory = before.memory
  regions : after.regions = before.regions
  frame : after.frame = before.frame
  budget : after.budget = before.budget
  spent : after.spent = before.spent

theorem executes (tree : Tree) (regs : Fin 16 → Word) (before : WordState)
    (valid : Readable tree) (read : ∀ r ∈ tree.reads, before.registers (wire r) = regs r) :
    ∃ after, WordExecution.execute before (tisa tree) = .continuing after ∧ Reached tree regs before after := by
  induction tree generalizing before with
  | leaf tag =>
    let after := before.write destination (tag.zeroExtend 64)
    exact ⟨after, rfl, ⟨by simp [after, WordExecution.State.write, Tree.answer],
      fun r _ different => by simp [after, WordExecution.State.write, different],
      rfl, rfl, rfl, rfl, rfl⟩⟩
  | test condition left right yes no iy ino =>
    let entered : Tree := .test condition left right yes no
    let bit := condition.evaluate (regs left) (regs right)
    let middle := before.write scratch (booleanWord bit)
    have leftInput := read left (by simp [Tree.reads])
    have rightInput := read right (by simp [Tree.reads])
    have compare : WordExecution.instruction before
        (.compare condition .u64 scratch (wire left) (.register (wire right))) = .ok middle := by
      change @Except.ok ExitStatus WordState (before.write scratch
        (booleanWord (condition.evaluate (before.registers (wire left)) (before.registers (wire right))))) = .ok middle
      rw [leftInput, rightInput]
    have same (r : Fin 16) (h : r ∈ entered.reads) : middle.registers (wire r) = regs r := by
      have apart := readable_scratch valid r h
      simp [middle, WordExecution.State.write, apart, read r h]
    have flag : middle.registers scratch = booleanWord bit := by simp [middle, WordExecution.State.write]
    have choose : WordExecution.execute before (tisa entered) =
        WordExecution.execute middle (if bit then tisa yes else tisa no) := by
      simp only [entered, tisa, WordExecution.execute, compare, Structured.Flow.thenContinue]
      exact WordExecution.branch_bool middle scratch bit (tisa yes) (tisa no) flag
    have keep (r : Reg) (apart : r ≠ scratch) : middle.registers r = before.registers r := by
      simp [middle, WordExecution.State.write, apart]
    cases branch : bit with
    | false =>
      obtain ⟨after, ran, reaches⟩ := ino middle (fun r h => valid r (by simp [Tree.reads, h]))
        (fun r h => same r (by simp [entered, Tree.reads, h]))
      refine ⟨after, ?_, ⟨?_, fun r a b => (reaches.registers r a b).trans (keep r a),
        reaches.memory, reaches.regions, reaches.frame, reaches.budget, reaches.spent⟩⟩
      · simpa only [branch, Bool.false_eq_true, ite_false] using choose.trans (by simpa [branch] using ran)
      · simpa [Tree.answer, ← show bit = condition.evaluate (regs left) (regs right) from rfl, branch] using reaches.result
    | true =>
      obtain ⟨after, ran, reaches⟩ := iy middle (fun r h => valid r (by simp [Tree.reads, h]))
        (fun r h => same r (by simp [entered, Tree.reads, h]))
      refine ⟨after, ?_, ⟨?_, fun r a b => (reaches.registers r a b).trans (keep r a),
        reaches.memory, reaches.regions, reaches.frame, reaches.budget, reaches.spent⟩⟩
      · simpa only [branch, ite_true] using choose.trans (by simpa [branch] using ran)
      · simpa [Tree.answer, ← show bit = condition.evaluate (regs left) (regs right) from rfl, branch] using reaches.result

end Mettapedia.Machines.TIsa.StoreInstructions.WordDecisionProgram
