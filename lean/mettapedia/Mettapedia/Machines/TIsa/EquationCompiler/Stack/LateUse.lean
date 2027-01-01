module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.StrictUse
public import Mettapedia.Machines.TIsa.EquationCompiler.CheckedWords

/-!
# A single use after a waiting call can hide an overflow forever

Both versions contain one use of a checked addition. The delayed
version always calls itself first. Every turn saves one more
continuation, so there is no finite bound on the delay.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

namespace LateUse

def input : Env 1 := fun _ => 9223372036854775807

def failing : Expr (Fin 1) Word :=
  .pair (Checked.machine .plus) (.var 0) (.num 1)

theorem failed : failing.eval input = none := by
  simp only [failing,Expr.eval,Option.bind_eq_bind,Option.bind_some]
  rw [Checked.on_words]
  decide +kernel

/-- The selected word and the result of the call are used together. -/
def after (e : Expr (Fin 1) Word) : FunctionBody 1 :=
  .wait (.again (fun i => .var i))
    (.answer (.pair (Checked.machine .plus) (e.rename Fin.castSucc) (.var 1)))

def strict : FunctionBody 1 :=
  .assign (.answer failing)
    (.wait (.again (fun _ => .var 0))
      (.answer (.pair (Checked.machine .plus) (.var 1) (.var 2))))

theorem prompt (n : Nat) :
    drive strict (n+1) (enter input) = .handoff := by
  simp only [enter,drive,step,strict,turn,Value.eval,failed,drive_handoff]

def pending : Pending 1 :=
  ⟨[],⟨1,.answer (.pair (Checked.machine .plus) (failing.rename Fin.castSucc) (.var 1))⟩,input⟩

theorem delayed (n : Nat) (ks : List (Pending 1)) :
    drive (after failing) n (.next ⟨.call input,ks⟩) =
      .next ⟨.call input,List.replicate n pending ++ ks⟩ := by
  have operands_ok : operands (fun i : Fin 1 => .var i) input = some input :=
    operands_some.mpr fun _ => rfl
  induction n generalizing ks with
  | zero => rfl
  | succ n ih =>
    rw [drive,step]
    have first : turn (after failing) [] input ks =
        .next ⟨.call input,pending :: ks⟩ := by
      rw [after,turn,turn,operands_ok];rfl
    rw [first,ih,List.replicate_succ',List.append_assoc]; rfl

theorem not_immediate : ¬Immediate 1 after := by
  intro good
  have use := good.inline failing [] input []
  rw [eager,failed] at use
  have one : drive (after failing) 1 (enter input) = .handoff := use
  rw [enter,delayed] at one
  contradiction

theorem hidden (n : Nat) : drive (after failing) n (enter input) ≠ .handoff := by
  rw [enter,delayed]
  simp

/-- If the implementation allocates exactly n entries, the delayed
use reaches a space failure on entry n+1 regardless of prior contents. -/
theorem exhausted (n : Nat) (scratch : Memory) :
    attempt .table (after failing) (n * stride (after failing)) [n+1] input scratch = .full := by
  have safe : Admitted .table (after failing) := packed (by decide)
  have fits := visit_bound safe (n * stride (after failing)) n
    (begins input scratch) (by simp [entryBank,allowance,after,demand])
  have atN := attempt_ok (grants := [n]) (argsIn := input) (scratch := scratch)
    (limit := n * stride (after failing)) safe
  rw [attempt,resume,List.sum_singleton,enter,delayed,List.append_nil] at atN
  have reaches := atN.resolve_left fits.1
  rw [attempt,resume,List.sum_singleton,visit_add]
  generalize visit .table (after failing) (n * stride (after failing)) n
    (.next (entryBank input scratch)) = before at reaches ⊢
  cases reaches with
  | next earlier =>
    cases earlier with
    | call stack entry _ =>
      have high := stack.height
      rw [List.length_replicate] at high
      rw [visit,tick,ite_eq_left entry,after,execute,ite_eq_right]
      · rfl
      · rw [high]
        exact Nat.not_le.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos _))

end LateUse

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
