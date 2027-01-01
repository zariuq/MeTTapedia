module

public import Mettapedia.Machines.TIsa.FundedEmbedding
public import Mettapedia.Machines.TIsa.SignedLiteral
public import Mettapedia.Machines.TIsa.RemainingCredit

/-!
# Controls for funded arithmetic

Check that the receipt distinguishes the last paid entry from the
unpaid next call, and that observing a grant or adding a second debit
can invalidate a split. The examples distinguish the edges even when
the same input and destination register are used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Controls

open SourceSyntax WordExecution BinaryOperand
open SelfTailBackEdge.Examples (start outcome)

def initial (budget : Word) : State :=
  start budget (fun r => if r = 1 then 7 else 0)

def three : Funding.Grade := ⟨3,by decide⟩

def decrement : Stmt :=
  .seq (.instruction (.immediate .u64 2 1))
    (.instruction (.checked .ssub 1 1 2))

theorem enough_for_two :
    (visit three decrement 5 (initial 8)).after.registers 1 = 5 ∧
    (visit three decrement 5 (initial 8)).after.spent = 6 ∧
    credit (visit three decrement 5 (initial 8)).after = 2 := by decide +kernel

theorem one_more_unit :
    let pending := (visit three decrement 5 (initial 8)).after
    let fresh := regrant 9 pending
    (visit three decrement 3 fresh).after.registers 1 = 4 ∧
    (visit three decrement 3 fresh).after.spent = 9 := by decide +kernel

theorem exit_edges :
    let out := fun s => execute s (.ret .completed 1)
    let stop := Stmt.ret .refused 2
    outcome ((Turn.expand single .leave stop 2 (initial 0)).thenContinue out) =
      some (.refused,0,0) ∧
    outcome ((Turn.expand single .leave stop 2 (initial 1)).thenContinue out) =
      some (.completed,7,1) ∧
    outcome ((Turn.expand single (.ret .unsupported 2) stop 2 (initial 1)).thenContinue out) =
      some (.unsupported,0,1) := by decide +kernel

def readsGrant : Stmt := .seq (.instruction (.loadFrame .u64 1 20)) (.ret .completed 1)

theorem reading_changes_exit :
    independent readsGrant = false ∧
    outcome (visit single readsGrant 2 (initial 1)) = some (.completed,1,1) ∧
    outcome (visit single readsGrant 2 (initial 2)) = some (.completed,2,1) := by decide +kernel

def chargesAgain : Stmt := .seq (.fund 1) (.ret .completed 1)

theorem inner_debit_changes_exit :
    independent chargesAgain = false ∧
    outcome (visit single chargesAgain 2 (initial 1)) = some (.exhausted,ExitStatus.exhausted.word,1) ∧
    outcome (visit single chargesAgain 2 (initial 2)) = some (.completed,7,2) := by decide +kernel

theorem receipt_read_allowed :
    independent (.seq (.instruction (.loadFrame .u64 1 21)) decrement) = true := by decide

theorem clobbered_scratch :
    (execute (initial 0) (BinaryOperand.expand (.checked .ssub) 1 1 1 1)).after.registers 1 = 0 ∧
    (BinaryOperand.run (.checked .ssub) 1 1 (.immediate 1) (initial 0)).after.registers 1 = 6 := by
  decide +kernel

theorem overflow_before_write :
    let s := start 1 (fun _ => 0x7fffffffffffffff)
    let f := BinaryOperand.run (.checked .sadd) 1 1 (.immediate 1) s
    outcome f = some (.overflow,ExitStatus.overflow.word,0) ∧
    f.after.registers 1 = 0x7fffffffffffffff := by decide +kernel

theorem zero_rejected : Funding.Grade.of? 0 = none := by rfl

theorem misplaced :
    let leave : Extended.Form Empty := Extended.extra .leave
    Extended.wellScoped false leave = false ∧
    Extended.wellScoped false (Extended.funded single (.seq .skip leave) .skip) = true ∧
    Extended.wellScoped false (Extended.funded single (.seq leave .skip) .skip) = false ∧
    Extended.wellScoped false (Extended.funded single .skip leave) = false := by
  simp [Extended.wellScoped,Extended.funded,Extended.extra]

end Mettapedia.Machines.TIsa.FundedLoop.Controls
