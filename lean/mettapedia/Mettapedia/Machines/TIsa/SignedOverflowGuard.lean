module

public import Mettapedia.Machines.TIsa.WordLiveness
public import Mettapedia.Machines.TIsa.SignedOverflow

/-!
# The emitted signed-overflow guard on t-ISA words

A checked signed sum is emitted as six t-ISA statements: the wrapped sum
`d := a + b`, the masks `t := a ^^^ d` and `u := b ^^^ d`, their conjunction
`t := t &&& u`, the signed test `f := t <s 0` and a branch on `f` to a
decline. A checked difference uses the masks `a ^^^ b` and `a ^^^ d`.

The host reads a finished run through `declines`: a run that ends with any
status other than `completed` declines the call, and so does a run that
completes with the host's decline code.

With the result register apart from the operands and the temporaries, the
guard branches exactly on `saddOverflow`/`ssubOverflow` of the operands. On
overflow every continuation declines. Otherwise the guard continues as the
unchecked BIN operation, observed through every continuation that reads none
of the three temporaries. Controls show that both premises are needed: a
result written over an operand hides an overflow, and a continuation that
reads a temporary sees a different answer.

A debit taken before an instruction that ends the run stays in the receipt,
and so does a debit taken before a guard that declines.

The checked instruction ends the run with `overflow` exactly on signed
overflow and otherwise is the unchecked BIN operation. The host declines
`overflow`, so the checked instruction and the guard agree at the host
boundary under the same register and liveness premises, and a debit taken
before an overflowing checked instruction stays in the receipt.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SignedOverflowGuard

open SourceSyntax WordExecution WordLiveness

/-! ## The host's reading of a run -/

/-- A finished run declines the call when it ends with a status other than
`completed`, or completes with the decline code. -/
def declines (code : Word) : Flow → Bool
  | .returned status payload _ => status != .completed || payload == code
  | .continuing _ => false

theorem declines_fail (code : Word) {status : ExitStatus} (other : status ≠ .completed)
    (state : State) : declines code (fail status state) = true := by
  simp [declines, fail, other]

theorem declines_thenContinue {code : Word} {flow : Flow} (declined : declines code flow = true)
    (next : State → Flow) : flow.thenContinue next = flow := by
  cases flow with
  | continuing => simp [declines] at declined
  | returned => rfl

/-- The emitted decline: load the decline code and complete with it. -/
def declineWith (code : Word) (register : Reg) : Stmt :=
  .seq (.instruction (.immediate .u64 register code)) (.ret .completed register)

theorem declineWith_flow (code : Word) (register : Reg) (state : State) :
    execute state (declineWith code register) =
      .returned .completed code (state.write register code) := by
  change execute (state.write register code) (.ret .completed register) = _
  simp [execute, State.write]

theorem declineWith_declines (code : Word) (register : Reg) (state : State) :
    declines code (execute state (declineWith code register)) = true := by
  simp [declineWith_flow, declines]

theorem ret_declines (code : Word) {status : ExitStatus} (other : status ≠ .completed)
    (register : Reg) (state : State) : declines code (execute state (.ret status register)) = true := by
  simp [execute, declines, other]

/-! ## Register steps -/

private theorem write_same (state : State) (register : Reg) (value : Word) :
    (state.write register value).registers register = value := by
  simp [State.write]

private theorem write_other {register other : Reg} (apart : other ≠ register) (state : State)
    (value : Word) : (state.write register value).registers other = state.registers other := by
  simp [State.write, Function.update_of_ne apart]

private theorem binary_step (state : State) (operation : Binary) (d a b : Reg) (rest : Stmt) :
    execute state (.seq (.instruction (.binary operation .u64 d a b)) rest) =
      execute (state.write d (operation.evaluate (state.registers a) (state.registers b))) rest :=
  rfl

private theorem compare_step (state : State) (f t : Reg) (rest : Stmt) :
    execute state (.seq (.instruction (.compare .lessSigned .u64 f t (.immediate 0))) rest) =
      execute (state.write f (booleanWord ((state.registers t).slt 0))) rest :=
  rfl

/-! ## The guards -/

/-- The guard of a sum: `d := a + b; t := a ^^^ d; u := b ^^^ d; t := t &&& u;
f := t <s 0; if f then decline`. -/
def guardedSum (d a b t u f : Reg) (decline : Stmt) : Stmt :=
  .seq (.instruction (.binary .add .u64 d a b))
    (.seq (.instruction (.binary .bxor .u64 t a d))
    (.seq (.instruction (.binary .bxor .u64 u b d))
    (.seq (.instruction (.binary .band .u64 t t u))
    (.seq (.instruction (.compare .lessSigned .u64 f t (.immediate 0)))
      (.branch f decline .skip)))))

/-- The guard of a difference: `d := a - b; t := a ^^^ b; u := a ^^^ d;
t := t &&& u; f := t <s 0; if f then decline`. -/
def guardedDifference (d a b t u f : Reg) (decline : Stmt) : Stmt :=
  .seq (.instruction (.binary .sub .u64 d a b))
    (.seq (.instruction (.binary .bxor .u64 t a b))
    (.seq (.instruction (.binary .bxor .u64 u a d))
    (.seq (.instruction (.binary .band .u64 t t u))
    (.seq (.instruction (.compare .lessSigned .u64 f t (.immediate 0)))
      (.branch f decline .skip)))))

/-- Each register a guard of a sum reads still holds what it needs: the
result is apart from both operands, the first mask from the second operand
and the result, the second mask from the first mask and the result, and the
flag from the result. Temporaries may reuse operand registers. -/
structure SumRegisters (d a b t u f : Reg) : Prop where
  resultLeft : d ≠ a
  resultRight : d ≠ b
  firstRight : t ≠ b
  firstResult : t ≠ d
  secondFirst : u ≠ t
  secondResult : u ≠ d
  flagResult : f ≠ d

/-- The same conditions for a difference, whose second mask reads the first operand. -/
structure DifferenceRegisters (d a b t u f : Reg) : Prop where
  resultLeft : d ≠ a
  resultRight : d ≠ b
  firstLeft : t ≠ a
  firstResult : t ≠ d
  secondFirst : u ≠ t
  secondResult : u ≠ d
  flagResult : f ≠ d

instance (d a b t u f : Reg) : Decidable (SumRegisters d a b t u f) :=
  decidable_of_iff (d ≠ a ∧ d ≠ b ∧ t ≠ b ∧ t ≠ d ∧ u ≠ t ∧ u ≠ d ∧ f ≠ d)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

instance (d a b t u f : Reg) : Decidable (DifferenceRegisters d a b t u f) :=
  decidable_of_iff (d ≠ a ∧ d ≠ b ∧ t ≠ a ∧ t ≠ d ∧ u ≠ t ∧ u ≠ d ∧ f ≠ d)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- The state after a sum guard's tests, from operands `x` and `y`. -/
def sumFinal (state : State) (d t u f : Reg) (x y : Word) : State :=
  ((((state.write d (x + y)).write t (x ^^^ (x + y))).write u (y ^^^ (x + y))).write t
    ((x ^^^ (x + y)) &&& (y ^^^ (x + y)))).write f (booleanWord (x.saddOverflow y))

/-- The state after a difference guard's tests, from operands `x` and `y`. -/
def differenceFinal (state : State) (d t u f : Reg) (x y : Word) : State :=
  ((((state.write d (x - y)).write t (x ^^^ y)).write u (x ^^^ (x - y))).write t
    ((x ^^^ y) &&& (x ^^^ (x - y)))).write f (booleanWord (x.ssubOverflow y))

theorem guardedSum_flow (state : State) {d a b t u f : Reg} (apart : SumRegisters d a b t u f)
    (decline : Stmt) :
    execute state (guardedSum d a b t u f decline) =
      if (state.registers a).saddOverflow (state.registers b) then
        execute (sumFinal state d t u f (state.registers a) (state.registers b)) decline
      else .continuing (sumFinal state d t u f (state.registers a) (state.registers b)) := by
  unfold guardedSum
  rw [binary_step, binary_step, binary_step, binary_step, compare_step]
  simp only [Binary.evaluate, write_same, write_other apart.resultLeft.symm,
    write_other apart.resultRight.symm, write_other apart.firstRight.symm,
    write_other apart.firstResult.symm, write_other apart.secondFirst.symm]
  have tested : ((state.registers a ^^^ (state.registers a + state.registers b)) &&&
      (state.registers b ^^^ (state.registers a + state.registers b))).slt 0 =
        (state.registers a).saddOverflow (state.registers b) :=
    (SignedOverflow.saddOverflow_eq_slt _ _).symm
  rw [tested, branch_bool _ f ((state.registers a).saddOverflow (state.registers b)) decline .skip
    (write_same _ _ _)]
  unfold sumFinal
  cases (state.registers a).saddOverflow (state.registers b) <;> rfl

theorem guardedDifference_flow (state : State) {d a b t u f : Reg}
    (apart : DifferenceRegisters d a b t u f) (decline : Stmt) :
    execute state (guardedDifference d a b t u f decline) =
      if (state.registers a).ssubOverflow (state.registers b) then
        execute (differenceFinal state d t u f (state.registers a) (state.registers b)) decline
      else .continuing (differenceFinal state d t u f (state.registers a) (state.registers b)) := by
  unfold guardedDifference
  rw [binary_step, binary_step, binary_step, binary_step, compare_step]
  simp only [Binary.evaluate, write_same, write_other apart.resultLeft.symm,
    write_other apart.resultRight.symm, write_other apart.firstLeft.symm,
    write_other apart.firstResult.symm, write_other apart.secondFirst.symm]
  have tested : ((state.registers a ^^^ state.registers b) &&&
      (state.registers a ^^^ (state.registers a - state.registers b))).slt 0 =
        (state.registers a).ssubOverflow (state.registers b) :=
    (SignedOverflow.ssubOverflow_eq_slt _ _).symm
  rw [tested, branch_bool _ f ((state.registers a).ssubOverflow (state.registers b)) decline .skip
    (write_same _ _ _)]
  unfold differenceFinal
  cases (state.registers a).ssubOverflow (state.registers b) <;> rfl

/-! ## Overflow declines -/

theorem guardedSum_declines (state : State) {d a b t u f : Reg} (apart : SumRegisters d a b t u f)
    (code : Word) (decline rest : Stmt) (declined : ∀ state, declines code (execute state decline) = true)
    (overflow : (state.registers a).saddOverflow (state.registers b) = true) :
    declines code (execute state (.seq (guardedSum d a b t u f decline) rest)) = true := by
  have ended := guardedSum_flow state apart decline
  rw [ite_eq_left overflow] at ended
  have inner := declined (sumFinal state d t u f (state.registers a) (state.registers b))
  rw [← ended] at inner
  change declines code ((execute state (guardedSum d a b t u f decline)).thenContinue _) = true
  rw [declines_thenContinue inner]
  exact inner

theorem guardedDifference_declines (state : State) {d a b t u f : Reg}
    (apart : DifferenceRegisters d a b t u f) (code : Word) (decline rest : Stmt)
    (declined : ∀ state, declines code (execute state decline) = true)
    (overflow : (state.registers a).ssubOverflow (state.registers b) = true) :
    declines code (execute state (.seq (guardedDifference d a b t u f decline) rest)) = true := by
  have ended := guardedDifference_flow state apart decline
  rw [ite_eq_left overflow] at ended
  have inner := declined (differenceFinal state d t u f (state.registers a) (state.registers b))
  rw [← ended] at inner
  change declines code ((execute state (guardedDifference d a b t u f decline)).thenContinue _) = true
  rw [declines_thenContinue inner]
  exact inner

/-! ## Without overflow the guard is the unchecked operation -/

private theorem final_agrees {state : State} {d t u f : Reg} (r m n k : Word) (flag : Word)
    (live : Finset Reg) (dead : t ∉ live ∧ u ∉ live ∧ f ∉ live) :
    Agree live ((((state.write d r).write t m).write u n).write t k |>.write f flag) (state.write d r) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro register present
  have notT : register ≠ t := fun same => dead.1 (same ▸ present)
  have notU : register ≠ u := fun same => dead.2.1 (same ▸ present)
  have notF : register ≠ f := fun same => dead.2.2 (same ▸ present)
  rw [write_other notF, write_other notT, write_other notU, write_other notT]

theorem guardedSum_observes (state : State) {d a b t u f : Reg} (apart : SumRegisters d a b t u f)
    (decline rest : Stmt) (live : Finset Reg)
    (dead : t ∉ liveBefore rest live ∧ u ∉ liveBefore rest live ∧ f ∉ liveBefore rest live)
    (clear : (state.registers a).saddOverflow (state.registers b) = false) :
    Observes live (execute state (.seq (guardedSum d a b t u f decline) rest))
      (execute state (.seq (.instruction (.binary .add .u64 d a b)) rest)) := by
  have continued := guardedSum_flow state apart decline
  rw [ite_eq_right (by simp [clear])] at continued
  change Observes live ((execute state (guardedSum d a b t u f decline)).thenContinue _) _
  rw [continued, binary_step]
  exact statement_observes rest live _ _ (final_agrees _ _ _ _ _ _ dead)

theorem guardedDifference_observes (state : State) {d a b t u f : Reg}
    (apart : DifferenceRegisters d a b t u f) (decline rest : Stmt) (live : Finset Reg)
    (dead : t ∉ liveBefore rest live ∧ u ∉ liveBefore rest live ∧ f ∉ liveBefore rest live)
    (clear : (state.registers a).ssubOverflow (state.registers b) = false) :
    Observes live (execute state (.seq (guardedDifference d a b t u f decline) rest))
      (execute state (.seq (.instruction (.binary .sub .u64 d a b)) rest)) := by
  have continued := guardedDifference_flow state apart decline
  rw [ite_eq_right (by simp [clear])] at continued
  change Observes live ((execute state (guardedDifference d a b t u f decline)).thenContinue _) _
  rw [continued, binary_step]
  exact statement_observes rest live _ _ (final_agrees _ _ _ _ _ _ dead)

/-- Without overflow the written word is the integer sum. -/
theorem guardedSum_writes (state : State) {d a b t u f : Reg} (apart : SumRegisters d a b t u f)
    (clear : (state.registers a).saddOverflow (state.registers b) = false) :
    ((sumFinal state d t u f (state.registers a) (state.registers b)).registers d).toInt =
      (state.registers a).toInt + (state.registers b).toInt := by
  unfold sumFinal
  rw [write_other apart.flagResult.symm, write_other apart.firstResult.symm,
    write_other apart.secondResult.symm, write_other apart.firstResult.symm, write_same]
  exact SignedOverflow.add_exact_of_clear _ _ clear

theorem guardedDifference_writes (state : State) {d a b t u f : Reg}
    (apart : DifferenceRegisters d a b t u f)
    (clear : (state.registers a).ssubOverflow (state.registers b) = false) :
    ((differenceFinal state d t u f (state.registers a) (state.registers b)).registers d).toInt =
      (state.registers a).toInt - (state.registers b).toInt := by
  unfold differenceFinal
  rw [write_other apart.flagResult.symm, write_other apart.firstResult.symm,
    write_other apart.secondResult.symm, write_other apart.firstResult.symm, write_same]
  exact SignedOverflow.sub_exact_of_clear _ _ clear

/-- The sum guard at the host boundary: on overflow the call declines,
otherwise the run is observed as the unchecked sum. -/
theorem guardedSum_boundary (state : State) {d a b t u f : Reg} (apart : SumRegisters d a b t u f)
    (code : Word) (decline rest : Stmt) (declined : ∀ state, declines code (execute state decline) = true)
    (live : Finset Reg)
    (dead : t ∉ liveBefore rest live ∧ u ∉ liveBefore rest live ∧ f ∉ liveBefore rest live) :
    if (state.registers a).saddOverflow (state.registers b) then
      declines code (execute state (.seq (guardedSum d a b t u f decline) rest)) = true
    else Observes live (execute state (.seq (guardedSum d a b t u f decline) rest))
      (execute state (.seq (.instruction (.binary .add .u64 d a b)) rest)) := by
  by_cases overflow : (state.registers a).saddOverflow (state.registers b) = true
  · rw [ite_eq_left overflow]
    exact guardedSum_declines state apart code decline rest declined overflow
  · rw [ite_eq_right overflow]
    exact guardedSum_observes state apart decline rest live dead (by simpa using overflow)

theorem guardedDifference_boundary (state : State) {d a b t u f : Reg}
    (apart : DifferenceRegisters d a b t u f) (code : Word) (decline rest : Stmt)
    (declined : ∀ state, declines code (execute state decline) = true) (live : Finset Reg)
    (dead : t ∉ liveBefore rest live ∧ u ∉ liveBefore rest live ∧ f ∉ liveBefore rest live) :
    if (state.registers a).ssubOverflow (state.registers b) then
      declines code (execute state (.seq (guardedDifference d a b t u f decline) rest)) = true
    else Observes live (execute state (.seq (guardedDifference d a b t u f decline) rest))
      (execute state (.seq (.instruction (.binary .sub .u64 d a b)) rest)) := by
  by_cases overflow : (state.registers a).ssubOverflow (state.registers b) = true
  · rw [ite_eq_left overflow]
    exact guardedDifference_declines state apart code decline rest declined overflow
  · rw [ite_eq_right overflow]
    exact guardedDifference_observes state apart decline rest live dead (by simpa using overflow)

/-! ## A debit before a run that ends -/

/-- The state after a debit that fits. -/
def debited (state : State) (units : BitVec 32) : State :=
  {state with spent := state.spent + units.zeroExtend 64}

/-- A debit taken before an instruction that ends the run stays in the
returned state, whatever status the instruction ends with. -/
theorem fund_then_failure (state : State) (units : BitVec 32) (code : Instr) (status : ExitStatus)
    (room : ¬state.budget - state.spent < units.zeroExtend 64)
    (fails : instruction (debited state units) code = .error status) :
    execute state (.seq (.fund units) (.instruction code)) =
      .returned status status.word (debited state units) := by
  have paid : fund state units = .continuing (debited state units) := by
    simp [fund, room, debited]
  change (fund state units).thenContinue (fun next => execute next (.instruction code)) = _
  rw [paid]
  change execute (debited state units) (.instruction code) = _
  simp only [execute, fails, fail]

/-- The receipt of that run includes the debit exactly. -/
theorem fund_then_failure_receipt (state : State) (units : BitVec 32) (code : Instr)
    (status : ExitStatus) (valid : state.spent.toNat ≤ state.budget.toNat)
    (fits : state.spent.toNat + units.toNat ≤ state.budget.toNat)
    (fails : instruction (debited state units) code = .error status) :
    (execute state (.seq (.fund units) (.instruction code))).after.spent.toNat =
      state.spent.toNat + units.toNat := by
  have debit : (units.zeroExtend 64).toNat = units.toNat := by
    simp only [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := units.isLt; omega)
  have difference : (state.budget - state.spent).toNat = state.budget.toNat - state.spent.toNat :=
    BitVec.toNat_sub_of_le valid
  have room : ¬state.budget - state.spent < units.zeroExtend 64 := by
    rw [BitVec.lt_def, debit, difference]
    omega
  have noWrap : state.spent.toNat + (units.zeroExtend 64).toNat < 2 ^ 64 := by
    rw [debit]
    have := state.budget.isLt
    omega
  rw [fund_then_failure state units code status room fails]
  change (state.spent + units.zeroExtend 64).toNat = _
  rw [BitVec.toNat_add_of_lt noWrap, debit]

/-- A debit taken before a sum guard that declines stays in the receipt. -/
theorem fund_then_guardedSum_declines (state : State) (units : BitVec 32)
    {d a b t u f c : Reg} (apart : SumRegisters d a b t u f) (code : Word) (rest : Stmt)
    (room : ¬state.budget - state.spent < units.zeroExtend 64)
    (overflow : (state.registers a).saddOverflow (state.registers b) = true) :
    ∃ after, execute state
        (.seq (.fund units) (.seq (guardedSum d a b t u f (declineWith code c)) rest)) =
      .returned .completed code after ∧ after.spent = state.spent + units.zeroExtend 64 := by
  have ended := guardedSum_flow (debited state units) apart (declineWith code c)
  rw [show (debited state units).registers = state.registers from rfl, ite_eq_left overflow,
    declineWith_flow] at ended
  have paid : fund state units = .continuing (debited state units) := by
    simp [fund, room, debited]
  refine ⟨(sumFinal (debited state units) d t u f (state.registers a) (state.registers b)).write c
    code, ?_, rfl⟩
  change (fund state units).thenContinue
    (fun next => execute next (.seq (guardedSum d a b t u f (declineWith code c)) rest)) = _
  rw [paid]
  change (execute (debited state units) (guardedSum d a b t u f (declineWith code c))).thenContinue
    (fun next => execute next rest) = _
  rw [ended]
  rfl

/-! ## The checked instruction -/

/-- A checked operation ends the run with `overflow`, keeping the state, exactly
when its integer result leaves the word range; otherwise it writes the wrapped
result. -/
theorem checked_flow (state : State) (operation : Checked) (d a b : Reg) :
    execute state (.instruction (.checked operation d a b)) =
      if operation.overflows (state.registers a) (state.registers b) then fail .overflow state
      else .continuing
        (state.write d (operation.evaluate (state.registers a) (state.registers b))) := by
  by_cases overflow : operation.overflows (state.registers a) (state.registers b) = true
  · rw [ite_eq_left overflow]
    simp only [execute, instruction, overflow, ↓reduceIte]
  · rw [ite_eq_right overflow]
    simp only [execute, instruction, overflow, Bool.false_eq_true, ↓reduceIte]

/-- Without overflow the checked sum is the unchecked BIN sum. -/
theorem checked_sum_clear (state : State) (d a b : Reg)
    (clear : (state.registers a).saddOverflow (state.registers b) = false) :
    execute state (.instruction (.checked .sadd d a b)) =
      execute state (.instruction (.binary .add .u64 d a b)) := by
  rw [checked_flow, ite_eq_right (by simp [Checked.overflows, clear])]
  rfl

/-- Without overflow the checked difference is the unchecked BIN difference. -/
theorem checked_difference_clear (state : State) (d a b : Reg)
    (clear : (state.registers a).ssubOverflow (state.registers b) = false) :
    execute state (.instruction (.checked .ssub d a b)) =
      execute state (.instruction (.binary .sub .u64 d a b)) := by
  rw [checked_flow, ite_eq_right (by simp [Checked.overflows, clear])]
  rfl

/-- The word a checked operation writes is its integer result. -/
theorem checked_writes_exact (state : State) (operation : Checked) (d a b : Reg)
    (clear : operation.overflows (state.registers a) (state.registers b) = false) :
    execute state (.instruction (.checked operation d a b)) =
      .continuing (state.write d (operation.evaluate (state.registers a) (state.registers b))) ∧
      (operation.evaluate (state.registers a) (state.registers b)).toInt =
        match operation with
        | .sadd => (state.registers a).toInt + (state.registers b).toInt
        | .ssub => (state.registers a).toInt - (state.registers b).toInt := by
  refine ⟨by rw [checked_flow, ite_eq_right (by simp [clear])], ?_⟩
  cases operation
  · exact SignedOverflow.add_exact_of_clear _ _ clear
  · exact SignedOverflow.sub_exact_of_clear _ _ clear

/-- The host declines an overflowing checked operation, whatever follows it. -/
theorem checked_overflow_declines (state : State) (operation : Checked) (d a b : Reg)
    (code : Word) (rest : Stmt)
    (overflow : operation.overflows (state.registers a) (state.registers b) = true) :
    declines code (execute state (.seq (.instruction (.checked operation d a b)) rest)) = true := by
  change declines code ((execute state (.instruction (.checked operation d a b))).thenContinue
    (fun next => execute next rest)) = true
  rw [checked_flow, ite_eq_left overflow]
  exact declines_fail code (by decide) state

/-- Two runs agree at the host when both decline, or when they are observed alike. -/
def HostAgrees (code : Word) (live : Finset Reg) (left right : Flow) : Prop :=
  (declines code left = true ∧ declines code right = true) ∨ Observes live left right

/-- The emitted sum guard and the checked sum agree at the host boundary for
every continuation that reads none of the guard's temporaries: both decline on
overflow; otherwise both continue from states that agree on every register
the continuation reads, the result holding the integer sum. -/
theorem guardedSum_matches_checked (state : State) {d a b t u f : Reg}
    (apart : SumRegisters d a b t u f) (code : Word) (decline rest : Stmt)
    (declined : ∀ state, declines code (execute state decline) = true) (live : Finset Reg)
    (dead : t ∉ liveBefore rest live ∧ u ∉ liveBefore rest live ∧ f ∉ liveBefore rest live) :
    HostAgrees code live (execute state (.seq (guardedSum d a b t u f decline) rest))
      (execute state (.seq (.instruction (.checked .sadd d a b)) rest)) := by
  by_cases overflow : (state.registers a).saddOverflow (state.registers b) = true
  · exact .inl ⟨guardedSum_declines state apart code decline rest declined overflow,
      checked_overflow_declines state .sadd d a b code rest overflow⟩
  · have clear : (state.registers a).saddOverflow (state.registers b) = false := by
      simpa using overflow
    have same : execute state (.seq (.instruction (.checked .sadd d a b)) rest) =
        execute state (.seq (.instruction (.binary .add .u64 d a b)) rest) := by
      change (execute state (.instruction (.checked .sadd d a b))).thenContinue
          (fun next => execute next rest) =
        (execute state (.instruction (.binary .add .u64 d a b))).thenContinue
          (fun next => execute next rest)
      rw [checked_sum_clear state d a b clear]
    rw [same]
    exact .inr (guardedSum_observes state apart decline rest live dead clear)

/-- The emitted difference guard and the checked difference agree at the host boundary. -/
theorem guardedDifference_matches_checked (state : State) {d a b t u f : Reg}
    (apart : DifferenceRegisters d a b t u f) (code : Word) (decline rest : Stmt)
    (declined : ∀ state, declines code (execute state decline) = true) (live : Finset Reg)
    (dead : t ∉ liveBefore rest live ∧ u ∉ liveBefore rest live ∧ f ∉ liveBefore rest live) :
    HostAgrees code live (execute state (.seq (guardedDifference d a b t u f decline) rest))
      (execute state (.seq (.instruction (.checked .ssub d a b)) rest)) := by
  by_cases overflow : (state.registers a).ssubOverflow (state.registers b) = true
  · exact .inl ⟨guardedDifference_declines state apart code decline rest declined overflow,
      checked_overflow_declines state .ssub d a b code rest overflow⟩
  · have clear : (state.registers a).ssubOverflow (state.registers b) = false := by
      simpa using overflow
    have same : execute state (.seq (.instruction (.checked .ssub d a b)) rest) =
        execute state (.seq (.instruction (.binary .sub .u64 d a b)) rest) := by
      change (execute state (.instruction (.checked .ssub d a b))).thenContinue
          (fun next => execute next rest) =
        (execute state (.instruction (.binary .sub .u64 d a b))).thenContinue
          (fun next => execute next rest)
      rw [checked_difference_clear state d a b clear]
    rw [same]
    exact .inr (guardedDifference_observes state apart decline rest live dead clear)

/-- A debit taken before an overflowing checked operation stays in the returned state. -/
theorem fund_then_checked_overflow (state : State) (units : BitVec 32) (operation : Checked)
    (d a b : Reg) (room : ¬state.budget - state.spent < units.zeroExtend 64)
    (overflow : operation.overflows (state.registers a) (state.registers b) = true) :
    execute state (.seq (.fund units) (.instruction (.checked operation d a b))) =
      .returned .overflow ExitStatus.overflow.word (debited state units) :=
  fund_then_failure state units _ .overflow room (by simp [instruction, debited, overflow])

/-- Its receipt includes the debit exactly. -/
theorem fund_then_checked_receipt (state : State) (units : BitVec 32) (operation : Checked)
    (d a b : Reg) (valid : state.spent.toNat ≤ state.budget.toNat)
    (fits : state.spent.toNat + units.toNat ≤ state.budget.toNat)
    (overflow : operation.overflows (state.registers a) (state.registers b) = true) :
    (execute state (.seq (.fund units) (.instruction (.checked operation d a b)))).after.spent.toNat =
      state.spent.toNat + units.toNat :=
  fund_then_failure_receipt state units _ .overflow valid fits
    (by simp [instruction, debited, overflow])

/-! ## Raw exits, receipts and published state

The host lemmas above relate the guard and the checked instruction through the
host's decline observation, which does not see the receipt: a decline that
first paid one more unit would satisfy them as well. The laws below are exact.
On overflow, the emitted guard with its actual decline returns `completed`
with the decline code from a state whose receipt, allowance, memory,
capabilities and frame are its input's. The checked instruction returns
`overflow` with its status word and its input state itself, so no wrapped
result is published. The two raw exits differ. A debit before either stays
in the receipt, and when the allowance cannot pay the debit the run ends
exhausted at the debit, so neither an overflow nor a decline is reported over
a failed debit. -/

/-- What a finished run publishes beside its status and payload: receipt,
allowance, memory, capabilities and frame. Registers are not observable after
a run. -/
structure SameProjection (before after : State) : Prop where
  spent : after.spent = before.spent
  budget : after.budget = before.budget
  memory : after.memory = before.memory
  regions : after.regions = before.regions
  frame : after.frame = before.frame

theorem guardedSum_decline_exact (state : State) {d a b t u f : Reg} (apart : SumRegisters d a b t u f)
    (code : Word) (register : Reg) (rest : Stmt)
    (overflow : (state.registers a).saddOverflow (state.registers b) = true) :
    ∃ after, execute state (.seq (guardedSum d a b t u f (declineWith code register)) rest) =
        .returned .completed code after ∧ SameProjection state after := by
  have ended := guardedSum_flow state apart (declineWith code register)
  rw [ite_eq_left overflow, declineWith_flow] at ended
  refine ⟨(sumFinal state d t u f (state.registers a) (state.registers b)).write register code, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  change (execute state (guardedSum d a b t u f (declineWith code register))).thenContinue
    (fun next => execute next rest) = _
  rw [ended]
  rfl

theorem guardedDifference_decline_exact (state : State) {d a b t u f : Reg}
    (apart : DifferenceRegisters d a b t u f) (code : Word) (register : Reg) (rest : Stmt)
    (overflow : (state.registers a).ssubOverflow (state.registers b) = true) :
    ∃ after, execute state (.seq (guardedDifference d a b t u f (declineWith code register)) rest) =
        .returned .completed code after ∧ SameProjection state after := by
  have ended := guardedDifference_flow state apart (declineWith code register)
  rw [ite_eq_left overflow, declineWith_flow] at ended
  refine ⟨(differenceFinal state d t u f (state.registers a) (state.registers b)).write register code, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  change (execute state (guardedDifference d a b t u f (declineWith code register))).thenContinue
    (fun next => execute next rest) = _
  rw [ended]
  rfl

/-- The checked instruction's overflow exit returns its input state itself. -/
theorem checked_overflow_exact (state : State) (operation : Checked) (d a b : Reg) (rest : Stmt)
    (overflow : operation.overflows (state.registers a) (state.registers b) = true) :
    execute state (.seq (.instruction (.checked operation d a b)) rest) =
      .returned .overflow ExitStatus.overflow.word state := by
  change (execute state (.instruction (.checked operation d a b))).thenContinue
    (fun next => execute next rest) = _
  rw [checked_flow, ite_eq_left overflow]
  rfl

/-- On overflow the raw exits differ: `overflow` with its status word, against
`completed` with the decline code. -/
theorem raw_exits_differ (state : State) {d a b t u f : Reg} (apart : SumRegisters d a b t u f)
    (code : Word) (register : Reg) (rest : Stmt)
    (overflow : (state.registers a).saddOverflow (state.registers b) = true) :
    execute state (.seq (.instruction (.checked .sadd d a b)) rest) ≠
      execute state (.seq (guardedSum d a b t u f (declineWith code register)) rest) := by
  obtain ⟨after, guarded, _⟩ := guardedSum_decline_exact state apart code register rest overflow
  rw [checked_overflow_exact state .sadd d a b rest overflow, guarded]
  intro same
  cases same

/-- **Exhaustion wins.** When the allowance cannot pay a debit, the run ends
exhausted at the debit with its input state, whatever follows. -/
theorem exhaustion_wins (state : State) (units : BitVec 32) (rest : Stmt)
    (short : state.budget - state.spent < units.zeroExtend 64) :
    execute state (.seq (.fund units) rest) = .returned .exhausted ExitStatus.exhausted.word state := by
  change (fund state units).thenContinue (fun next => execute next rest) = _
  simp only [fund, short, ↓reduceIte, fail, Structured.Flow.thenContinue]

/-- A covered debit before the guard stays in the receipt of its decline. -/
theorem fund_then_guardedSum_decline_exact (state : State) (units : BitVec 32) {d a b t u f : Reg}
    (apart : SumRegisters d a b t u f) (code : Word) (register : Reg) (rest : Stmt)
    (room : ¬state.budget - state.spent < units.zeroExtend 64)
    (overflow : (state.registers a).saddOverflow (state.registers b) = true) :
    ∃ after, execute state
        (.seq (.fund units) (.seq (guardedSum d a b t u f (declineWith code register)) rest)) =
        .returned .completed code after ∧ SameProjection (debited state units) after := by
  obtain ⟨after, guarded, same⟩ :=
    guardedSum_decline_exact (debited state units) apart code register rest overflow
  refine ⟨after, ?_, same⟩
  change (fund state units).thenContinue (fun next => execute next _) = _
  simp only [fund, room, ↓reduceIte, Structured.Flow.thenContinue]
  exact guarded

/-- A covered debit before the checked instruction stays in the receipt of its
overflow exit, which keeps the debited state. -/
theorem fund_then_checked_overflow_exact (state : State) (units : BitVec 32) (operation : Checked)
    (d a b : Reg) (rest : Stmt) (room : ¬state.budget - state.spent < units.zeroExtend 64)
    (overflow : operation.overflows (state.registers a) (state.registers b) = true) :
    execute state (.seq (.fund units) (.seq (.instruction (.checked operation d a b)) rest)) =
      .returned .overflow ExitStatus.overflow.word (debited state units) := by
  change (fund state units).thenContinue (fun next => execute next _) = _
  simp only [fund, room, ↓reduceIte, Structured.Flow.thenContinue]
  exact checked_overflow_exact (debited state units) operation d a b rest overflow

namespace Controls

/-- Registers `registers`, no capability, an allowance of `budget` and nothing spent. -/
def start (budget : Word) (registers : Registers) : State where
  registers := registers
  regions := fun _ => ⟨0, 0, .absent⟩
  frame := fun _ => 0
  memory := fun _ => none
  budget := budget
  spent := 0

/-- Status, payload and receipt of a returned run. -/
def outcome : Flow → Option (ExitStatus × Word × Word)
  | .returned status payload state => some (status, payload, state.spent)
  | .continuing _ => none

/-- The decline code of the prepared native host. -/
abbrev declineCode : Word := 2

/-- Operand registers 1 and 2 with values `x` and `y`, register 5 holding 7. -/
def operands (x y : Word) : State :=
  start 100 fun register => if register = 1 then x else if register = 2 then y else
    if register = 5 then 7 else 0

/-- The emitted assignment: result 3, operands 1 and 2, first mask 5, second
mask and flag 2, decline through register 1. It meets both register conditions. -/
theorem emitted_registers : SumRegisters 3 1 2 5 2 2 ∧ DifferenceRegisters 3 1 2 5 2 2 := by
  decide

/-- `INT64_MAX + 1` declines; `-1 + 1` continues with the wrapped result. -/
theorem emitted_sum_runs :
    outcome (execute (operands 0x7fffffffffffffff 1)
        (guardedSum 3 1 2 5 2 2 (declineWith declineCode 1))) = some (.completed, declineCode, 0) ∧
      (match execute (operands 0xffffffffffffffff 1)
          (guardedSum 3 1 2 5 2 2 (declineWith declineCode 1)) with
        | .continuing state => state.registers 3 == 0
        | .returned .. => false) = true := by
  decide +kernel

/-- `INT64_MIN - 1` declines. -/
theorem emitted_difference_declines :
    outcome (execute (operands 0x8000000000000000 1)
        (guardedDifference 3 1 2 5 2 2 (declineWith declineCode 1))) =
      some (.completed, declineCode, 0) := by
  decide +kernel

/-- Writing the result over the first operand hides the overflow of
`INT64_MAX + 1`: the guard continues. -/
theorem result_over_operand_hides_overflow :
    ¬SumRegisters 1 1 2 5 2 2 ∧
      (match execute (operands 0x7fffffffffffffff 1)
          (guardedSum 1 1 2 5 2 2 (declineWith declineCode 1)) with
        | .continuing _ => true
        | .returned .. => false) = true := by
  decide +kernel

/-- A continuation that returns the first mask register sees the mask, while
the unchecked sum leaves that register's earlier value. -/
theorem live_temporary_differs :
    outcome (execute (operands 1 2)
        (.seq (guardedSum 3 1 2 5 2 2 (declineWith declineCode 1)) (.ret .completed 5))) =
        some (.completed, 0, 0) ∧
      outcome (execute (operands 1 2)
        (.seq (.instruction (.binary .add .u64 3 1 2)) (.ret .completed 5))) =
        some (.completed, 7, 0) := by
  decide +kernel

/-- A debit of 3 before an instruction that ends the run: the receipt is 3.
An absent capability ends the load with `invalidInput`. -/
theorem debit_before_failed_load :
    outcome (execute (start 10 fun _ => 0)
        (.seq (.fund 3) (.instruction (.load .u64 .word64 0 1 2 0)))) =
      some (.invalidInput, ExitStatus.invalidInput.word, 3) := by
  decide +kernel

/-- A debit of 3 before a declining sum guard: the receipt is 3. -/
theorem debit_before_declined_sum :
    outcome (execute (operands 0x7fffffffffffffff 1)
        (.seq (.fund 3) (guardedSum 3 1 2 5 2 2 (declineWith declineCode 1)))) =
      some (.completed, declineCode, 3) := by
  decide +kernel

/-- A debit beyond the allowance is not taken: the run is exhausted before the
guard, with the receipt unchanged. -/
theorem refused_debit_is_not_taken :
    outcome (execute ({operands 0x7fffffffffffffff 1 with budget := 2})
        (.seq (.fund 3) (guardedSum 3 1 2 5 2 2 (declineWith declineCode 1)))) =
      some (.exhausted, ExitStatus.exhausted.word, 0) := by
  decide +kernel

/-- `INT64_MAX + 1` and `INT64_MIN - 1` end the run with `overflow`, word 5;
`-1 + 1` writes 0. -/
theorem checked_runs :
    outcome (execute (operands 0x7fffffffffffffff 1) (.instruction (.checked .sadd 3 1 2))) =
        some (.overflow, 5, 0) ∧
      outcome (execute (operands 0x8000000000000000 1) (.instruction (.checked .ssub 3 1 2))) =
        some (.overflow, 5, 0) ∧
      (match execute (operands 0xffffffffffffffff 1) (.instruction (.checked .sadd 3 1 2)) with
        | .continuing state => state.registers 3 == 0
        | .returned .. => false) = true := by
  decide +kernel

/-- On `INT64_MIN + INT64_MIN` the checked sum and the emitted guard both decline;
on `1 + 2` both continue with 3 in the result register. -/
theorem checked_and_guard_agree :
    declines declineCode (execute (operands 0x8000000000000000 0x8000000000000000)
        (.instruction (.checked .sadd 3 1 2))) = true ∧
      declines declineCode (execute (operands 0x8000000000000000 0x8000000000000000)
        (guardedSum 3 1 2 5 2 2 (declineWith declineCode 1))) = true ∧
      (match execute (operands 1 2) (.instruction (.checked .sadd 3 1 2)),
          execute (operands 1 2) (guardedSum 3 1 2 5 2 2 (declineWith declineCode 1)) with
        | .continuing checked, .continuing guarded =>
            checked.registers 3 == 3 && guarded.registers 3 == 3
        | _, _ => false) = true := by
  decide +kernel

/-- A debit of 3 before an overflowing checked sum: status `overflow`, receipt 3. -/
theorem debit_before_checked_overflow :
    outcome (execute (operands 0x7fffffffffffffff 1)
        (.seq (.fund 3) (.instruction (.checked .sadd 3 1 2)))) = some (.overflow, 5, 3) := by
  decide +kernel

/-- The separating example for the host observation. After `FUND 3` from
allowance 10, on `INT64_MAX + 1`: the emitted guard with its decline publishes
`(completed, 2)` with receipt 3; a decline that pays one more unit first also
declines, with receipt 4; the checked instruction publishes `(overflow, 5)`
with receipt 3. Both declines satisfy the host lemma; only the exact laws
separate their receipts. -/
theorem receipts_separate_declines :
    outcome (execute ({operands 0x7fffffffffffffff 1 with budget := 10})
        (.seq (.fund 3) (guardedSum 3 1 2 5 2 2 (declineWith declineCode 1)))) =
        some (.completed, 2, 3) ∧
      outcome (execute ({operands 0x7fffffffffffffff 1 with budget := 10})
        (.seq (.fund 3) (guardedSum 3 1 2 5 2 2 (.seq (.fund 1) (declineWith declineCode 1))))) =
        some (.completed, 2, 4) ∧
      outcome (execute ({operands 0x7fffffffffffffff 1 with budget := 10})
        (.seq (.fund 3) (.instruction (.checked .sadd 3 1 2)))) = some (.overflow, 5, 3) := by
  decide +kernel

/-- With allowance 2, `FUND 3` exhausts before the overflowing sum: status
`exhausted`, receipt 0, for the guard and for the checked instruction alike. -/
theorem exhaustion_before_overflow :
    outcome (execute ({operands 0x7fffffffffffffff 1 with budget := 2})
        (.seq (.fund 3) (.instruction (.checked .sadd 3 1 2)))) = some (.exhausted, 4, 0) := by
  decide +kernel

end Controls

end Mettapedia.Machines.TIsa.SignedOverflowGuard
