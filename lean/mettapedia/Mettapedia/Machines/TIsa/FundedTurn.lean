module

public import Mettapedia.Machines.TIsa.FundedBackEdge

/-!
# The two normal exits from a funded loop

A turn is a tree of consecutive statements and tests. At a leaf,
`next` goes to the next entry, `leave` joins the code behind the loop,
and `ret` returns from the entire program. An unpaid entry runs the
pause statement, whose fall-through also reaches the code behind the loop.

No leaf can place LEAVE before another operation in the same turn.
Neither the statement flow nor the set of registers needs a new tag.
The continuations below describe the successors of the control edges.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop

open SourceSyntax WordExecution

inductive Turn where
  | next
  | leave
  | ret (status : ExitStatus) (source : Reg)
  | seq (first : Stmt) (rest : Turn)
  | branch (test : Reg) (yes no : Turn)
  deriving DecidableEq

namespace Turn

/-- Replace only self-call leaves by their successor. -/
def follow : Turn → (State → Flow) → State → Flow
  | .next, again, s => again s
  | .leave, _, s => .continuing s
  | .ret tag r, _, s => .returned tag (s.registers r) s
  | .seq first more, again, s =>
    (execute s first).thenContinue (more.follow again)
  | .branch c yes no, again, s =>
    if s.registers c = 1 then yes.follow again s
    else if s.registers c = 0 then no.follow again s
    else fail .invalidInput s

/-- The same decision tree gives the equation body by replacing a
self call with fall-through and a leave with the supplied exit. -/
def statement (exit : Stmt) : Turn → Stmt
  | .next => .skip
  | .leave => exit
  | .ret tag r => .ret tag r
  | .seq first more => .seq first (more.statement exit)
  | .branch c yes no => .branch c (yes.statement exit) (no.statement exit)

/-- A successor of NEXT can assume that the turn has minted no credit. -/
def enter (turn : Turn) (s : State) (h : Valid s) (again : ∀ t, Paid s t → Flow) : Flow :=
  match turn with
  | .next => again s (Paid.refl h)
  | .leave => .continuing s
  | .ret tag r => .returned tag (s.registers r) s
  | .seq first rest =>
    match done : execute s first with
    | .returned tag value t => .returned tag value t
    | .continuing t =>
      have paid : Paid s t := by
        have cost := execute_paid first s h
        rw [done] at cost
        exact cost
      enter rest t paid.valid fun u later => again u (paid.trans later)
  | .branch c yes no =>
    if s.registers c = 1 then enter yes s h again
    else if s.registers c = 0 then enter no s h again
    else fail .invalidInput s

theorem enter_eq (turn : Turn) (s : State) (h : Valid s)
    (again : ∀ t, Paid s t → Flow) (f : State → Flow)
    (same : ∀ t (spent : Paid s t), again t spent = f t) :
    turn.enter s h again = turn.follow f s := by
  induction turn generalizing s with
  | next => exact same _ _
  | leave | ret => rfl
  | branch c yes no iy ino =>
    rw [enter,follow]
    split
    · exact iy _ h _ same
    · split
      · exact ino _ h _ same
      · rfl
  | seq first rest ih =>
    rw [enter,follow]
    split
    · rename_i _ _ t done
      rw [done]
      rfl
    · rename_i t done
      conv_rhs => rw [done]
      exact ih _ _ _ (fun u _ => same u _)

/-- One decreasing measure. The strict decrease has already occurred
on entry. The body is free to do additional work with its own charges. -/
theorem smaller {s t : State} (d : Funding.Grade) (h : Valid s)
    (fits : d.units.toNat ≤ credit s) (p : Paid (pay s d.units) t) :
    credit t < credit s := by
  have := p.weaken
  have := (charged d.units fits h).2
  have := d.positive_toNat
  omega

variable (d : Funding.Grade) (turn : Turn) (pause : Stmt)

def run (s : State) (h : Valid s) : Flow :=
  if fits : d.units.toNat ≤ credit s then
    turn.enter (pay s d.units) (charged d.units fits h).1.valid
      fun t spent => run t spent.valid
  else execute s pause
termination_by credit s
decreasing_by exact smaller d h fits spent

/-- Explicit expansion for reasoning about finite programs. -/
def expand : ℕ → State → Flow
  | 0, s => execute s pause
  | k+1, s =>
    if d.units.toNat ≤ credit s then
      turn.follow (expand k) (pay s d.units)
    else execute s pause

theorem enough (k : ℕ) (s : State) (h : Valid s) (room : credit s / d.units.toNat ≤ k) :
    run d turn pause s h = expand d turn pause k s := by
  induction k generalizing s with
  | zero =>
    have short : ¬ d.units.toNat ≤ credit s := by
      intro fits
      have := (Nat.le_div_iff_mul_le d.positive_toNat).mpr
        (show 1 * d.units.toNat ≤ credit s by simpa using fits)
      omega
    rw [run,dite_eq_right short,expand]
  | succ k ih =>
    by_cases fits : d.units.toNat ≤ credit s
    · rw [run,dite_eq_left fits,expand,ite_eq_left fits]
      apply enter_eq
      intro t spent
      apply ih
      have less : credit t / d.units.toNat + 1 ≤ credit s / d.units.toNat := by
        apply (Nat.le_div_iff_mul_le d.positive_toNat).mpr
        rw [Nat.add_mul, Nat.one_mul]
        have start := (charged d.units fits h).2
        have carry := (Nat.div_mul_le_self (credit t) d.units.toNat).trans spent.weaken
        omega
      omega
    · rw [run,dite_eq_right fits,expand,ite_eq_right fits]

end Turn
end Mettapedia.Machines.TIsa.FundedLoop
