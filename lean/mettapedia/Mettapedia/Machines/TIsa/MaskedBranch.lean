module

public import Mettapedia.Machines.TIsa.BinaryOperand

/-!
# Branch on the zero flag of a bit test

An AND, comparison with zero, and conditional can use TEST and the
conditional jump. The two eliminated writes are independently observable.
Their destinations may coincide with one another or with either input.
The check uses the live inputs of the two successor programs, including
the caller's live set on fall-through.

See Intel 64 and IA-32 Architectures Software Developer's Manual, volume 2,
TEST and Jcc. Only the zero bit is promised here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.MaskedBranch

open SourceSyntax WordExecution WordLiveness

inductive Sense where
  | zero
  | nonzero
  deriving DecidableEq

def Sense.comparison : Sense → Comparison
  | .zero => .equal
  | .nonzero => .notEqual

def Sense.taken (sense : Sense) (zeroFlag : Bool) : Bool :=
  match sense with
  | .zero => zeroFlag
  | .nonzero => !zeroFlag

def test (x k : Word) : Bool := x &&& k == 0

def compare (sense : Sense) (tmp flag : Reg) (yes no : Stmt) : Stmt :=
  .seq (.instruction (.compare sense.comparison .u64 flag tmp (.immediate 0)))
    (.branch flag yes no)

def ordinary (sense : Sense) (x : Reg) (k : Operand) (tmp flag : Reg)
    (yes no : Stmt) (s : State) : Flow :=
  (BinaryOperand.run (.plain .band .u64) tmp x k s).thenContinue
    (execute · (compare sense tmp flag yes no))

def fused (sense : Sense) (x : Reg) (k : Operand) (yes no : Stmt) (s : State) : Flow :=
  let z := test (s.registers x) (BinaryOperand.value s k)
  execute s (if sense.taken z then yes else no)

theorem compare_exec (sense : Sense) (tmp flag : Reg) (yes no : Stmt)
    (s : State) (x k : Word) :
    let a := s.write tmp (x &&& k)
    let selected := sense.taken (test x k)
    execute a (compare sense tmp flag yes no) =
      execute (a.write flag (booleanWord selected)) (if selected then yes else no) := by
  intro a selected
  have observed : a.registers tmp = x &&& k := by simp [a,State.write]
  have result : sense.comparison.evaluate (a.registers tmp) 0 = selected := by
    rw [observed]
    cases sense <;> rfl
  have computed : execute a (.instruction (.compare sense.comparison .u64 flag tmp (.immediate 0))) =
      .continuing (a.write flag (booleanWord selected)) := by
    change Structured.Flow.continuing
      (a.write flag (booleanWord (sense.comparison.evaluate (a.registers tmp) 0))) = _
    rw [result]
  rw [compare,execute_seq,computed]
  exact branch_bool _ flag selected yes no (by simp [State.write])

theorem fuse (sense : Sense) (x : Reg) (k : Operand) (tmp flag : Reg)
    (yes no : Stmt) (s : State) (live : Finset Reg)
    (maskDead : tmp ∉ liveBefore yes live ∪ liveBefore no live)
    (flagDead : flag ∉ liveBefore yes live ∪ liveBefore no live) :
    Observes live (ordinary sense x k tmp flag yes no s) (fused sense x k yes no s) := by
  let a := s.registers x
  let b := BinaryOperand.value s k
  let which := sense.taken (test a b)
  change Observes live (execute (s.write tmp (a &&& b)) (compare sense tmp flag yes no))
    (execute s (if which then yes else no))
  rw [compare_exec sense tmp flag yes no s a b]
  apply statement_observes
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro r used
  have seen : r ∈ liveBefore yes live ∪ liveBefore no live := by
    split at used
    · exact Finset.mem_union_left _ used
    · exact Finset.mem_union_right _ used
  have ne₁ : r ≠ tmp := fun e => maskDead (e ▸ seen)
  have ne₂ : r ≠ flag := fun e => flagDead (e ▸ seen)
  simp only [State.write,Function.update_of_ne ne₁,Function.update_of_ne ne₂]

theorem literal_test (x k : Word) (i : ℕ) (within : i < 64)
    (mask : k = (1#64 <<< i)) : test x k = !x.getLsbD i := by
  subst k
  unfold test
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,Bool.not_eq_true']
  constructor
  · intro equality
    have bit := congrArg (fun w : Word => w.getLsbD i) equality
    simpa [within] using bit
  · intro absent
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases same : j = i
    · subst j
      simp [absent]
    · have off : j < i ∨ j - i ≠ 0 := by omega
      rcases off with low | high
      · simp [low]
      · simp [high]

namespace Controls

def state : State := {WordExecution.Controls.start with registers := fun _ => 7}

theorem mask_is_live :
    let read := Stmt.ret .completed 2
    WordExecution.Controls.returnsOf (ordinary .zero 1 (.immediate 2) 2 3 read read state) =
      some (.completed,2) ∧
    WordExecution.Controls.returnsOf (fused .zero 1 (.immediate 2) read read state) =
      some (.completed,7) := by decide +kernel

theorem flag_is_live :
    let read := Stmt.ret .completed 3
    WordExecution.Controls.returnsOf (ordinary .zero 1 (.immediate 2) 2 3 read read state) =
      some (.completed,0) ∧
    WordExecution.Controls.returnsOf (fused .zero 1 (.immediate 2) read read state) =
      some (.completed,7) := by decide +kernel

end Controls
end Mettapedia.Machines.TIsa.MaskedBranch
