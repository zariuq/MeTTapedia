module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Headroom
public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Readback

/-!
# Resuming a stack of lexical continuations

A visit performs at most its allowance of entries into the body or a
return site. A slice boundary leaves the bank unchanged. Failure of
a private allocation has a separate outcome, since it can be remedied
without changing the original arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m : Nat} {r : Route} {f : FunctionBody m}
    {out : Exit m} {actual : Event m}

def visit (r : Route) (f : FunctionBody m) (limit : Nat) : Nat → Event m → Event m
  | 0, e => e
  | n+1, .next z => visit r f limit n (tick r f limit z)
  | _+1, .full => .full
  | _+1, .handoff => .handoff
  | _+1, .answer v => .answer v

theorem visit_add (r : Route) (f : FunctionBody m) (limit a b : Nat) (e : Event m) :
    visit r f limit (a+b) e = visit r f limit b (visit r f limit a e) := by
  induction a generalizing e with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    cases e with
    | next _ => exact ih _
    | full | handoff | answer => cases b <;> rfl

theorem visit_ok (safe : Admitted r f) (limit n : Nat)
    (same : Corresponds r f out actual) :
    visit r f limit n actual = .full ∨
      Corresponds r f (drive f n out) (visit r f limit n actual) := by
  induction n generalizing out actual with
  | zero => exact .inr same
  | succ n ih =>
    cases same with
    | answer => exact .inr (.answer _)
    | handoff => exact .inr .handoff
    | next here =>
      rw [visit,drive]
      rcases tick_ok safe here limit with full|matchStep
      · rw [full]; cases n <;> exact .inl rfl
      · exact ih matchStep

/-- A bound on the prospective end is enough, independent of the
parameter values, control branch, and sizes of earlier slices. -/
theorem visit_bound (safe : Admitted r f) {z : Bank m} {job : Job m} (limit n : Nat)
    (here : Holds r f job z) (room : z.next + n * allowance f ≤ limit) :
    Within (z.next + n * allowance f) (visit r f limit n (.next z)) := by
  induction n generalizing z job with
  | zero => simp [visit,Within]
  | succ n ih =>
    rw [Nat.succ_mul] at room ⊢
    rw [visit]
    have bound := tick_bound safe here limit (by omega)
    have ok := (tick_ok safe here limit).resolve_left bound.1
    generalize h : tick r f limit z = e at ok bound ⊢
    generalize step f job = next at ok
    cases ok with
    | answer | handoff => cases n <;> simp [Within,visit]
    | @next job' z' after =>
      have le := bound.2 z' rfl
      exact (ih after (by omega)).weaken (by omega)

def slices (r : Route) (f : FunctionBody m) (limit : Nat) (grants : List Nat)
    (e : Event m) : Event m :=
  grants.foldl (fun state n => visit r f limit n state) e

theorem resume (r : Route) (f : FunctionBody m) (limit : Nat) (grants : List Nat)
    (e : Event m) :
    slices r f limit grants e = visit r f limit grants.sum e := by
  induction grants generalizing e with
  | nil => rfl
  | cons n rest ih =>
    rw [List.sum_cons,visit_add]
    exact ih _

def attempt (r : Route) (f : FunctionBody m) (limit : Nat) (grants : List Nat)
    (argsIn : Env m) (scratch : Memory) : Event m :=
  slices r f limit grants (.next (entryBank argsIn scratch))

variable {limit : Nat} {grants : List Nat} {argsIn : Env m} {scratch : Memory}

theorem attempt_ok (safe : Admitted r f) :
    attempt r f limit grants argsIn scratch = .full ∨
      Corresponds r f (drive f grants.sum (enter argsIn))
        (attempt r f limit grants argsIn scratch) := by
  rw [attempt,resume]
  exact visit_ok safe _ _ (.next (begins ..))

theorem enough (safe : Admitted r f) (room : grants.sum * allowance f ≤ limit) :
    Corresponds r f (drive f grants.sum (enter argsIn))
      (attempt r f limit grants argsIn scratch) := by
  refine (attempt_ok safe).resolve_left ?_
  rw [attempt,resume]
  exact (visit_bound safe limit grants.sum (begins argsIn scratch)
    (by simpa only [entryBank,Nat.zero_add] using room)).1

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
