module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Slices

/-!
# A private run reports an answer or returns the original call

At a handoff all local words may have changed. The argument prefix
comes from a copy made before the first turn. This also applies after
a pause, or after failures on a path below several pending calls.
The coordinates of a paused bank remain private to its owner.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m : Nat} {r : Route} {f : FunctionBody m}
    {limit : Nat} {grants : List Nat} {argsIn : Env m} {scratch : Memory}

/-- Copy all the argument words, preserving the rest of the destination. -/
def copy (argsIn : Env m) (dst : Memory) : Memory :=
  pushes argsIn 0 (List.finRange m) dst

theorem copied (argsIn : Env m) (dst : Memory) :
    load (copy argsIn dst) 0 m = argsIn := by
  funext i
  rw [load,copy,pushes_at,ite_eq_left (List.mem_finRange i)]

def restore (m : Nat) (backup : Memory) : Memory :=
  copy (load backup 0 m) (fun _ => 0)

theorem restore_args (argsIn : Env m) (dst : Memory) :
    load (restore m (copy argsIn dst)) 0 m = argsIn := by
  rw [restore,copied,copied]

theorem restore_control (backup : Memory) {i : Nat} (outside : m ≤ i) :
    restore m backup i = 0 := by
  rw [restore,copy,untouched _ _ _ _ _ (Or.inr (by omega))]

inductive Report (m : Nat) where
  | answer (v : Word)
  | turn (args : Env m)
  | paused (bank : Bank m)
  | grow

def report (backup : Memory) : Event m → Report m
  | .answer v => .answer v
  | .handoff => .turn (load (restore m backup) 0 m)
  | .next z => .paused z
  | .full => .grow

/-- This assertion compares the exposed result against the meaning
of the original call. A paused bank still implements the suspended
lexical job, so the owner can resume without decoding a source term. -/
inductive Correct (r : Route) (f : FunctionBody m) (argsIn : Env m) (budget : Nat) :
    Report m → Prop where
  | answer {n v} : n < budget → Returns f f argsIn n v → Correct r f argsIn budget (.answer v)
  | turn : drive f budget (enter argsIn) = .handoff →
      (∀ n v, ¬ Returns f f argsIn n v) → Correct r f argsIn budget (.turn argsIn)
  | paused {job z} : drive f budget (enter argsIn) = .next job →
      Holds r f job z → Correct r f argsIn budget (.paused z)

theorem handoff_excludes {budget : Nat} (stop : drive f budget (enter argsIn) = .handoff)
    (n : Nat) (v : Word) (derived : Returns f f argsIn n v) : False := by
  have clash := (answer_iff (f := f) (out := v) (budget+(n+1)) argsIn).mpr
    ⟨n,by omega,derived⟩
  rw [drive_add,stop,drive_handoff] at clash
  contradiction

theorem Corresponds.report_ok {budget : Nat} {e : Event m}
    (same : Corresponds r f (drive f budget (enter argsIn)) e) (dst : Memory) :
    Correct r f argsIn budget (report (copy argsIn dst) e) := by
  generalize mark : drive f budget (enter argsIn) = result at same
  cases same with
  | answer v =>
    obtain ⟨n,bound,proof⟩ := (answer_iff budget argsIn).mp mark
    exact .answer bound proof
  | handoff =>
    rw [report,restore_args]
    exact .turn mark (handoff_excludes mark)
  | next here => exact .paused mark here

theorem answer_exact {v : Word} (safe : Admitted r f)
    (finished : attempt r f limit grants argsIn scratch ≠ .full) :
    attempt r f limit grants argsIn scratch = .answer v ↔
      ∃ n, n < grants.sum ∧ Returns f f argsIn n v := by
  have step := (attempt_ok safe).resolve_left finished
  rw [← answer_iff]
  generalize attempt r f limit grants argsIn scratch = result at step ⊢
  generalize drive f grants.sum (enter argsIn) = source at step ⊢
  cases step <;> simp

theorem bounded_call (safe : Admitted r f) (room : grants.sum * allowance f ≤ limit)
    (dst scratch : Memory) (argsIn : Env m) :
    Correct r f argsIn grants.sum
      (report (copy argsIn dst) (attempt r f limit grants argsIn scratch)) :=
  (enough safe room).report_ok dst

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
