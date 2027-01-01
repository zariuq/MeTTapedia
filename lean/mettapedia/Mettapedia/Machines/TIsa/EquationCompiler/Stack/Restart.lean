module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Handoff

/-!
# Restarting a pure call with a larger private stack

A full stack gives no answer. A retry restarts from the saved inputs
on a fresh or reused allocation of arbitrary contents. The grants
describe the last attempt only. The resource bound is on words,
assuming successful allocation and representable addresses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m : Nat} {r : Route} {f : FunctionBody m}
    {grants : List Nat} {argsIn : Env m}

/-- The scratch supply is indexed by the attempt. Its contents need
not be zeroed, nor agree between attempts. -/
def restart (r : Route) (f : FunctionBody m) (grants : List Nat) (argsIn : Env m)
    (dst : Memory) (supply : Nat → Memory) : Nat → Nat → Event m
  | 0, cap => attempt r f cap grants argsIn (supply 0)
  | k+1, cap =>
    match attempt r f cap grants argsIn (supply (k+1)) with
    | .full =>
      restart r f grants (load (restore m (copy argsIn dst)) 0 m) dst supply k (cap*4)
    | .answer v => .answer v
    | .handoff => .handoff
    | .next z => .next z

theorem restart_ok (safe : Admitted r f) (dst : Memory) (supply : Nat → Memory) (k cap : Nat) :
    restart r f grants argsIn dst supply k cap = .full ∨
    Corresponds r f (drive f grants.sum (enter argsIn))
      (restart r f grants argsIn dst supply k cap) := by
  induction k generalizing cap with
  | zero => exact attempt_ok safe
  | succ k ih =>
    rw [restart,restore_args]
    have first := attempt_ok (grants := grants) (argsIn := argsIn) (limit := cap)
      (scratch := supply (k+1)) safe
    generalize attempt r f cap grants argsIn (supply (k+1)) = e at first ⊢
    cases e with
    | full => exact ih _
    | answer | handoff | next => assumption

theorem restarts_fit (safe : Admitted r f) (dst : Memory) (supply : Nat → Memory)
    {k cap : Nat} (room : grants.sum * allowance f ≤ cap * 4^k) :
    Corresponds r f (drive f grants.sum (enter argsIn))
      (restart r f grants argsIn dst supply k cap) := by
  induction k generalizing cap with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at room
    exact enough safe room
  | succ k ih =>
    rw [restart,restore_args]
    have first := attempt_ok (grants := grants) (argsIn := argsIn) (limit := cap)
      (scratch := supply (k+1)) safe
    generalize attempt r f cap grants argsIn (supply (k+1)) = e at first ⊢
    cases e with
    | full =>
      rw [Nat.pow_succ,Nat.mul_comm (4^k),← Nat.mul_assoc] at room
      exact ih room
    | answer | handoff | next => exact first.resolve_left (by simp)

theorem retries_needed (cap goal : Nat) (positive : 0 < cap) :
    ∃ k : Nat, goal ≤ cap * 4^k := by
  refine ⟨goal,?_⟩
  have large : goal < 4^goal := by
    induction goal with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  exact large.le.trans (Nat.le_mul_of_pos_left _ positive)

/-- The successful observation is independent of every private
allocation and of where the grants are divided. -/
theorem retry_answer_iff (safe : Admitted r f) (dst : Memory) (supply : Nat → Memory)
    (k cap : Nat) (room : grants.sum * allowance f ≤ cap * 4^k) (v : Word) :
    restart r f grants argsIn dst supply k cap = .answer v ↔
      ∃ n, n < grants.sum ∧ Returns f f argsIn n v := by
  have same := restarts_fit (argsIn := argsIn) safe dst supply room
  rw [← answer_iff]
  generalize restart r f grants argsIn dst supply k cap = e at same ⊢
  generalize drive f grants.sum (enter argsIn) = src at same ⊢
  cases same <;> simp

theorem retry_report (safe : Admitted r f) (dst : Memory) (supply : Nat → Memory) (k cap : Nat)
    (finished : restart r f grants argsIn dst supply k cap ≠ .full) :
    Correct r f argsIn grants.sum
      (report (copy argsIn dst) (restart r f grants argsIn dst supply k cap)) :=
  ((restart_ok safe dst supply k cap).resolve_left finished).report_ok dst

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
