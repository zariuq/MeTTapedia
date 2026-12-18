module

public import Mettapedia.Machines.TIsa.WordExecution
public import Mettapedia.Machines.TIsa.Derivation.Solutions
public import Mathlib.Tactic.Eqns
public meta import Lean.Meta.RecExt

/-!
# t-ISA with store instructions

t-ISA has scalar words, control, loops and memory; the rule engine's operations are not among
its instructions. This module extends t-ISA's semantics (`WordExecution`) with the instructions the
derived abstract machine of the transform calculus needs and t-ISA lacks (`Derivation.Instructions`):

* `size d`: the number of occurrences of the store, into a word register;
* `open level`: the match at `level` starts empty (a rule is entered);
* `premise role pattern level index d`: try the occurrence at the store index held in `index` for a
  premise, against the match at `level`; when the occurrence is allowed and its value matches, the
  extended match is the match at `level + 1`, and `d` is `1`, otherwise `0`;
* `test goal level d`: a determinate goal (tell, check, collect, produce) on the match at `level`,
  updating it in place; `d` is `1` when it is solved, otherwise `0`;
* `take level slot`, `make level slot`: publish the `slot`-th taken occurrence or made value of the
  match at `level`;
* `read level slot d`: the identity of the `slot`-th occurrence the match at `level` reads, into a
  word register. It changes neither the store nor the matches.

The store is the derived machine's store and matches are the derived machine's matches: the
extension is semantic, over the term syntax of a `Matcher`, and fixes no memory layout. Control,
loops, FUND and RETURN are t-ISA's one structured control (`Structured.execute`) over this machine's
words (`machineView`): the t-ISA source admits a store-effect profile, and placing a word state into a
store state is a map of machines, so executing a promoted word program is executing it in the word
profile (`execute_ofTIsa`), with the store and the matches untouched. Choice points are t-ISA loops:
the derived machine's backtracking over the occurrences of a premise is an `EARLY_EXIT_LOOP` over
store indices (`StoreInstructions.FiringLoop`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions

open SourceSyntax
open Derivation

universe u v w e

/-- The t-ISA Transform profile uses rule patterns and guards as operands.
The word-only profile does not require a term representation. -/
abbrev TransformOp (T : Type u) := SourceSyntax.StoreOp Role T (Determinate T)
abbrev Source (T : Type u) := SourceSyntax.Statement (TransformOp T) true

variable {T : Type u} {V : Type v} {B : Type w}

/-- **The state**: t-ISA's machine state, the store, and the match at each level. -/
structure State (V : Type v) (B : Type w) where
  machine : WordExecution.State
  store : Derivation.Store V
  levels : ℕ → Match V B

namespace State

/-- Write a word register. -/
def write (st : State V B) (dst : Reg) (value : Word) : State V B :=
  {st with machine := st.machine.write dst value}

/-- Set the match at a level. -/
def setLevel (st : State V B) (level : ℕ) (m : Match V B) : State V B :=
  {st with levels := Function.update st.levels level m}

end State

/-- A phase which has neither changed the budget nor paid a debit. -/
structure SameFuel (before after : State V B) : Prop where
  budget : after.machine.budget = before.machine.budget
  spent : after.machine.spent = before.machine.spent

theorem SameFuel.trans {first middle last : State V B} (one : SameFuel first middle) (two : SameFuel middle last) :
    SameFuel first last :=
  ⟨two.budget.trans one.budget, two.spent.trans one.spent⟩

/-- The registers, allowance and receipt of the word part, as structured control reads and
writes them. -/
def machineView : Structured.Machine (State V B) :=
  ⟨fun st => st.machine.registers, State.write, fun st => st.machine.budget, fun st => st.machine.spent,
    fun st spent => {st with machine := {st.machine with spent}}⟩

/-- Placing a word state into a state with a store and matches is a map of machines. -/
theorem placed_morphism (st : State V B) :
    Structured.Morphism WordExecution.machineView (machineView (V := V) (B := B))
      (fun machine => {st with machine}) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- How a statement ends: it continues, or the program returns. -/
abbrev Flow (V : Type v) (B : Type w) := Structured.Flow (State V B)

namespace Flow

/-- A t-ISA flow, with the store and the matches of a state. -/
def lift (st : State V B) : WordExecution.Flow → Flow V B :=
  Structured.Flow.map fun machine => {st with machine}

theorem lift_continuing (st : State V B) (machine : WordExecution.State) :
    lift st (.continuing machine) = .continuing {st with machine} := rfl

theorem lift_returned (st : State V B) (status : ExitStatus) (payload : Word) (machine : WordExecution.State) :
    lift st (.returned status payload machine) = .returned status payload {st with machine} := rfl

attribute [eqns lift_continuing lift_returned] lift
run_meta Lean.Meta.markAsRecursive ``lift

end Flow

/-- Only opening, extending, and testing a match are profile-specific.
Occurrence ordinals, result words, and take/make are shared. -/
structure StoreProfile (T : Type u) (G : Type u) (V : Type v) (B : Type w) where
  initial : Match V B
  attempt : Role → T → Match V B → (ℕ × V) → Option (Match V B)
  test : Derivation.Store V → G → Match V B → Option (Match V B)

def StoreProfile.step {G : Type u} (profile : StoreProfile T G V B) (st : State V B) :
    SourceSyntax.StoreOp Role T G → Except ExitStatus (State V B)
  | .size dst => .ok (st.write dst (BitVec.ofNat 64 st.store.occurrences.length))
  | .open level => .ok (st.setLevel level profile.initial)
  | .premise role pattern level index dst =>
      match st.store.occurrences[(st.machine.registers index).toNat]? with
      | none => .error .invalidInput
      | some x =>
          match profile.attempt role pattern (st.levels level) x with
          | some m' => .ok ((st.setLevel (level + 1) m').write dst 1)
          | none => .ok (st.write dst 0)
  | .test goal level dst =>
      match profile.test st.store goal (st.levels level) with
      | some m' => .ok ((st.setLevel level m').write dst 1)
      | none => .ok (st.write dst 0)
  | .take level slot =>
      match (st.levels level).taken[slot]? with
      | some o => .ok {st with store := st.store.remove o}
      | none => .error .invalidInput
  | .make level slot =>
      match (st.levels level).made[slot]? with
      | some w => .ok {st with store := st.store.add w}
      | none => .error .invalidInput
  | .read level slot dst =>
      match (st.levels level).read[slot]? with
      | some o => .ok (st.write dst (BitVec.ofNat 64 o))
      | none => .error .invalidInput

def StoreProfile.ground [DecidableEq V] (M : Matcher T V B) : StoreProfile T (Determinate T) V B :=
  ⟨Match.start M, Derivation.attempt M, fun store goal entry => goal.apply M store entry⟩

abbrev TransformOp.execute [DecidableEq V] (M : Matcher T V B) := (StoreProfile.ground M).step

abbrev EffectStep (effect : Type e) (V : Type v) (B : Type w) :=
  State V B → effect → Except ExitStatus (State V B)

/-- Read the instruction in its t-ISA profile. The word variant uses exactly
the existing word executor; the other variant uses the chosen store effect. -/
def executeInstructionWith {E : Type e} (step : EffectStep E V B)
    (st : State V B) (code : SourceSyntax.Instruction E true) :
    Except ExitStatus (State V B) :=
  match code.view with
  | .inl i =>
    match WordExecution.instruction st.machine i with
    | .ok machine => .ok {st with machine}
    | .error status => .error status
  | .inr op => step st op

abbrev executeInstruction [DecidableEq V] (M : Matcher T V B) :=
  executeInstructionWith (TransformOp.execute M)

export Structured (fail)

-- Each control function is `Structured`'s at this machine, with its equations registered by
-- `eqns`. Tagging it as recursive makes `simp` rewrite with those equations instead of
-- unfolding it into the general definition; `unfold` and `delta` still reach that definition.

/-- t-ISA's FUND. -/
def fund (st : State V B) (units : BitVec 32) : Flow V B := Structured.fund machineView st units

theorem fund_eq (st : State V B) (units : BitVec 32) :
    fund st units =
      if st.machine.budget - st.machine.spent < units.zeroExtend 64 then fail .exhausted st
      else .continuing {st with machine := {st.machine with spent := st.machine.spent + units.zeroExtend 64}} :=
  rfl

attribute [eqns fund_eq] fund
run_meta Lean.Meta.markAsRecursive ``fund

/-- t-ISA's loop guard. -/
def continueLoop (st : State V B) (guard : Option Reg) (next : State V B → Flow V B) : Flow V B :=
  Structured.continueLoop machineView st guard next

theorem continueLoop_none (st : State V B) (next : State V B → Flow V B) :
    continueLoop st none next = next st := rfl

theorem continueLoop_some (st : State V B) (next : State V B → Flow V B) (condition : Reg) :
    continueLoop st (some condition) next =
      if st.machine.registers condition = 1 then next st
      else if st.machine.registers condition = 0 then .continuing st
      else fail .invalidInput st := rfl

attribute [eqns continueLoop_none continueLoop_some] continueLoop
run_meta Lean.Meta.markAsRecursive ``continueLoop

/-- t-ISA's loops. -/
def loop (body : State V B → Flow V B) (index : Reg) (guard : Option Reg) : ℕ → State V B → Flow V B :=
  Structured.loop machineView body index guard

theorem loop_zero (body : State V B → Flow V B) (index : Reg) (guard : Option Reg) (st : State V B) :
    loop body index guard 0 st = .continuing st := rfl

theorem loop_succ (body : State V B → Flow V B) (index : Reg) (guard : Option Reg) (st : State V B)
    (remaining : ℕ) :
    loop body index guard remaining.succ st =
      continueLoop st guard fun start =>
        (body start).thenContinue fun following =>
          continueLoop following guard fun next =>
            loop body index guard remaining (next.write index (next.machine.registers index + 1)) := rfl

attribute [eqns loop_zero loop_succ] loop
run_meta Lean.Meta.markAsRecursive ``loop

/-- t-ISA's control is independent of how a store instruction interprets
its operands. In particular, branching, fuel, and failures are the same
throughout the ground and symbolic profiles. -/
def executeWith {E : Type e} (step : EffectStep E V B) (st : State V B)
    (statement : SourceSyntax.Statement E true) : Flow V B :=
  Structured.execute machineView (executeInstructionWith step) st statement

section Equations

variable {E : Type e} (step : EffectStep E V B) (st : State V B)

theorem executeWith_skip : executeWith step st .skip = .continuing st := rfl

theorem executeWith_instruction (code : SourceSyntax.Instruction E true) :
    executeWith step st (.instruction code) =
      match executeInstructionWith step st code with
      | .ok following => .continuing following
      | .error status => fail status st := by
  change Structured.execute machineView (executeInstructionWith step) st (.instruction code) = _
  simp only [Structured.execute]
  cases executeInstructionWith step st code <;> rfl

theorem executeWith_seq (first rest : SourceSyntax.Statement E true) :
    executeWith step st (.seq first rest) =
      (executeWith step st first).thenContinue (fun next => executeWith step next rest) :=
  rfl

theorem executeWith_branch (condition : Reg) (yes no : SourceSyntax.Statement E true) :
    executeWith step st (.branch condition yes no) =
      if st.machine.registers condition = 1 then executeWith step st yes
      else if st.machine.registers condition = 0 then executeWith step st no
      else fail .invalidInput st := rfl

theorem executeWith_counted (index bound : Reg) (cap : BitVec 32) (body : SourceSyntax.Statement E true) :
    executeWith step st (.counted index bound cap body) =
      if cap.toNat < (st.machine.registers bound).toNat then fail .unsupported st
      else loop (fun next => executeWith step next body) index none
        (st.machine.registers bound).toNat (st.write index 0) := rfl

theorem executeWith_early (index bound continuation : Reg) (cap : BitVec 32)
    (body : SourceSyntax.Statement E true) :
    executeWith step st (.early index bound continuation cap body) =
      if cap.toNat < (st.machine.registers bound).toNat then fail .unsupported st
      else loop (fun next => executeWith step next body) index (some continuation)
        (st.machine.registers bound).toNat (st.write index 0) := rfl

theorem executeWith_fund (units : BitVec 32) : executeWith step st (.fund units) = fund st units := rfl

theorem executeWith_ret (outcome : ExitStatus) (result : Reg) :
    executeWith step st (.ret outcome result) = .returned outcome (st.machine.registers result) st := rfl

end Equations

attribute [eqns executeWith_skip executeWith_instruction executeWith_seq executeWith_branch executeWith_counted
  executeWith_early executeWith_fund executeWith_ret] executeWith
run_meta Lean.Meta.markAsRecursive ``executeWith

abbrev execute [DecidableEq V] (M : Matcher T V B) := executeWith (TransformOp.execute M)

/-! ## t-ISA is a sub-language with the same semantics -/

/-- A word program has identical behavior in every store-effect
profile and never calls the store effect. -/
theorem executeWith_ofTIsa {E : Type e} (step : EffectStep E V B) (st : State V B) :
    ∀ (s : SourceSyntax.Stmt) (machine : WordExecution.State),
      executeWith step {st with machine} (s.toStore) =
        Flow.lift st (WordExecution.execute machine s) :=
  Structured.execute_map (placed_morphism st) WordExecution.instruction (executeInstructionWith step)
    SourceSyntax.Statement.toStore rfl
    (fun code => ⟨code.toStore, rfl, fun machine => by
      simp only [executeInstructionWith, SourceSyntax.Instruction.view_toStore]
      cases WordExecution.instruction machine code <;> rfl⟩)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

theorem execute_ofTIsa [DecidableEq V] (M : Matcher T V B) (st : State V B) :
    ∀ (s : SourceSyntax.Stmt) (machine : WordExecution.State),
      execute M {st with machine} (s.toStore) =
        Flow.lift st (WordExecution.execute machine s) :=
  executeWith_ofTIsa (TransformOp.execute M) st

section StoreUpdates

variable {G : Type u}

/-- Take the occurrences of slots `i, i+1, …` of the match at a level. -/
def takesFrom (level : ℕ) : ℕ → ℕ → SourceSyntax.Statement (SourceSyntax.StoreOp Role T G) true
  | _, 0 => .skip
  | i, n + 1 => .seq (.instruction (.transform (.take level i))) (takesFrom level (i + 1) n)

/-- Make the values of slots `i, i+1, …` of the match at a level. -/
def makesFrom (level : ℕ) : ℕ → ℕ → SourceSyntax.Statement (SourceSyntax.StoreOp Role T G) true
  | _, 0 => .skip
  | i, n + 1 => .seq (.instruction (.transform (.make level i))) (makesFrom level (i + 1) n)

theorem takesFrom_execute (profile : StoreProfile T G V B) (level : ℕ) (m : Match V B) :
    ∀ (n i : ℕ) (st : State V B), st.levels level = m → (m.taken.drop i).length = n →
      executeWith profile.step st (takesFrom level i n) =
        .continuing {st with store := st.store.takeAll (m.taken.drop i)}
  | 0, i, st, _, lengths => by
      have empty : m.taken.drop i = [] := List.eq_nil_of_length_eq_zero lengths
      simp [takesFrom, executeWith, empty, Store.takeAll]
  | n + 1, i, st, current, lengths => by
      cases dropped : m.taken.drop i with
      | nil => rw [dropped] at lengths; simp at lengths
      | cons o os =>
          have slot : m.taken[i]? = some o := by
            rw [← List.head?_drop, dropped]
            rfl
          have rest : m.taken.drop (i + 1) = os := by
            rw [← List.drop_drop, dropped]
            rfl
          rw [dropped] at lengths
          simp only [takesFrom, executeWith_seq]
          have first : executeWith profile.step st (.instruction (.transform (.take level i))) =
              .continuing {st with store := st.store.remove o} := by
            simp [executeWith, executeInstructionWith, SourceSyntax.Instruction.view, StoreProfile.step, current, slot]
          rw [first]
          simp only [Structured.Flow.thenContinue]
          rw [takesFrom_execute profile level m n (i + 1) {st with store := st.store.remove o} current
            (by rw [rest]; simpa using lengths), rest]
          rfl

theorem makesFrom_execute (profile : StoreProfile T G V B) (level : ℕ) (m : Match V B) :
    ∀ (n i : ℕ) (st : State V B), st.levels level = m → (m.made.drop i).length = n →
      executeWith profile.step st (makesFrom level i n) =
        .continuing {st with store := st.store.makeAll (m.made.drop i)}
  | 0, i, st, _, lengths => by
      have empty : m.made.drop i = [] := List.eq_nil_of_length_eq_zero lengths
      simp [makesFrom, executeWith, empty, Store.makeAll]
  | n + 1, i, st, current, lengths => by
      cases dropped : m.made.drop i with
      | nil => rw [dropped] at lengths; simp at lengths
      | cons w ws =>
          have slot : m.made[i]? = some w := by
            rw [← List.head?_drop, dropped]
            rfl
          have rest : m.made.drop (i + 1) = ws := by
            rw [← List.drop_drop, dropped]
            rfl
          rw [dropped] at lengths
          simp only [makesFrom, executeWith_seq]
          have first : executeWith profile.step st (.instruction (.transform (.make level i))) =
              .continuing {st with store := st.store.add w} := by
            simp [executeWith, executeInstructionWith, SourceSyntax.Instruction.view, StoreProfile.step, current, slot]
          rw [first]
          simp only [Structured.Flow.thenContinue]
          rw [makesFrom_execute profile level m n (i + 1) {st with store := st.store.add w} current
            (by rw [rest]; simpa using lengths), rest]
          rfl

/-- `read` writes the identity of an occurrence the match at the level reads, and changes nothing
else. -/
theorem read_execute (profile : StoreProfile T G V B) (st : State V B) (level slot : ℕ) (dst : Reg)
    {o : ℕ} (found : (st.levels level).read[slot]? = some o) :
    executeWith profile.step st (.instruction (.transform (.read level slot dst))) =
      .continuing (st.write dst (BitVec.ofNat 64 o)) := by
  simp [executeWith, executeInstructionWith, SourceSyntax.Instruction.view, StoreProfile.step, found]

end StoreUpdates

end Mettapedia.Machines.TIsa.StoreInstructions
