module

public import Mettapedia.Machines.TIsa.FrameRegisters
public import Mettapedia.Machines.TIsa.MemoryCost

/-!
# Executing with preloaded frame words

The bank contains auxiliary registers disjoint from the logical
registers of the program. It is filled once at entry. A frame load
uses the bank on a hit and the ordinary field on a miss. Both paths
perform the same word check, even for an unused Boolean.

The extra counters record completed frame reads. A failing instruction
makes no change. Execution, including an exhausted run, has exactly
the word machine's complete result after forgetting the counters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FrameRegisters

open SourceSyntax WordExecution MemoryCost

variable {P : Type} {L : Layout P} {bank : P → Word}

structure Resident (L : Layout P) (bank : P → Word) where
  core : State
  calls : Slot → ℕ
  ready : Holds L core bank

def view (L : Layout P) (bank : P → Word) : Structured.Machine (Resident L bank) where
  read x := x.core.registers
  write x r v := ⟨x.core.write r v, x.calls, x.ready.change rfl rfl⟩
  budget x := x.core.budget
  spent x := x.core.spent
  setSpent x v := ⟨{x.core with spent := v}, x.calls, x.ready.change rfl rfl⟩

def issue (x : Resident L bank) : Instr → Except ExitStatus State
  | .loadFrame ty dst k =>
    match MemoryInstructions.checkedWord ty (fetch L x.core bank k) with
    | some v => .ok (x.core.write dst v)
    | none => .error .invalidInput
  | i => instruction x.core i

theorem issue_eq (x : Resident L bank) (i : Instr) : issue x i = instruction x.core i := by
  cases i
  case loadFrame ty _ k =>
    simp only [issue, fetch_iff.mpr x.ready, instruction]
    cases MemoryInstructions.checkedWord ty (x.core.frameWord k) <;> rfl
  all_goals rfl

theorem fixed {i : Instr} {s t : State} (result : instruction s i = .ok t) :
    t.frame = s.frame ∧ t.budget = s.budget := by
  cases i
  all_goals simp only [instruction, scalarInstruction, Instr.destination?] at result
  all_goals repeat' split at result
  all_goals cases result
  all_goals exact ⟨rfl, rfl⟩

def tally (counts : Slot → ℕ) : Instr → Slot → ℕ
  | .loadFrame _ _ k => Function.update counts k (counts k + 1)
  | _ => counts

def step (x : Resident L bank) (i : Instr) : Except ExitStatus (Resident L bank) :=
  match h : issue x i with
  | .ok t =>
    have preserved := fixed ((issue_eq x i).symm.trans h)
    .ok ⟨t, tally x.calls i, x.ready.change preserved.1 preserved.2⟩
  | .error e => .error e

def executeFrom (x : Resident L bank) (stmt : Stmt) : Structured.Flow (Resident L bank) :=
  Structured.execute (view L bank) step x stmt

theorem forget (x : Resident L bank) (stmt : Stmt) :
    (executeFrom x stmt).map Resident.core = execute x.core stmt := by
  have morph : Structured.Morphism (view L bank) machineView Resident.core :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  refine (Structured.execute_map morph step instruction id rfl ?_
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) stmt x).symm
  intro i
  refine ⟨i, rfl, fun y => ?_⟩
  rw [← issue_eq y i]
  unfold step
  split <;> assumption

/-- An empty demand vector is sufficient at initial entry. An arbitrary
choice of compatible physical storage implements the whole statement. -/
theorem preloaded [DecidableEq P] {s : State} (h : Compatible L s) (initial : P → Word)
    (stmt : Stmt) :
    let x : Resident L (preload L s initial) := ⟨s, fun _ => 0, ready h initial⟩
    (executeFrom x stmt).map Resident.core = execute s stmt :=
  forget _ _

end Mettapedia.Machines.TIsa.FrameRegisters
