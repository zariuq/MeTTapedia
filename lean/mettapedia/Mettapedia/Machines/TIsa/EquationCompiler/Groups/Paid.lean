module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Capacity
public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Results

/-!
# Paid visits across function and return boundaries

One paid unit gives one body or one continuation regardless of the
callee. A position inside the list of grants does not affect the answer.
A capacity failure is the only result that requires more private space.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Env Bank Event Within Memory)

variable {F : Type} [DecidableEq F] {sig : Signature F} {code : Family sig}
  {table : Table code} {limit : Nat} {e : Event (width sig)} {x : Exit sig}

def visit (table : Table code) (limit : Nat) : Nat → Event (width sig) → Event (width sig)
  | 0, e => e
  | k+1, .next z => visit table limit k (tick table limit z)
  | _+1, .answer v => .answer v
  | _+1, .handoff => .handoff
  | _+1, .full => .full

theorem visit_add (table : Table code) (limit a b : Nat) (e : Event (width sig)) :
    visit table limit (a+b) e = visit table limit b (visit table limit a e) := by
  induction a generalizing e with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih =>
    rw [Nat.succ_add]
    cases e with
    | next _ => exact ih _
    | full | handoff | answer => cases b <;> rfl

theorem visit_ok (limit n : Nat) (same : Simulates table x e) :
    visit table limit n e = .full ∨ Simulates table (drive code n x) (visit table limit n e) := by
  induction n generalizing x e with
  | zero => exact .inr same
  | succ n ih =>
    cases same with
    | answer => exact .inr (.answer _)
    | handoff => exact .inr .handoff
    | pause here =>
      rw [visit,drive]
      rcases tick_ok here limit with full|matchStep
      · rw [full]; cases n <;> exact .inl rfl
      · exact ih matchStep

theorem visit_bound {z : Bank (width sig)} {job : Job sig} (limit n : Nat)
    (here : Represents table job z) (room : z.next + n * perTurn code ≤ limit) :
    Within (z.next + n * perTurn code) (visit table limit n (.next z)) := by
  induction n generalizing z job with
  | zero => simp [visit,Within]
  | succ n ih =>
    rw [Nat.succ_mul] at room ⊢
    rw [visit]
    have bound := tick_bound here limit (by omega)
    have ok := (tick_ok here limit).resolve_left bound.1
    generalize tick table limit z = event at ok bound ⊢
    generalize step code job = next at ok
    cases ok with
    | answer | handoff => cases n <;> simp [Within,visit]
    | @pause job' z' after =>
      have le := bound.2 z' rfl
      exact (ih after (by omega)).weaken (by omega)

def slices (table : Table code) (limit : Nat) (grants : List Nat)
    (e : Event (width sig)) : Event (width sig) :=
  grants.foldl (fun state n => visit table limit n state) e

theorem resume (table : Table code) (limit : Nat) (grants : List Nat) (e : Event (width sig)) :
    slices table limit grants e = visit table limit grants.sum e := by
  induction grants generalizing e with
  | nil => rfl
  | cons n rest ih =>
    rw [List.sum_cons,visit_add]
    exact ih _

def run (table : Table code) (limit : Nat) (grants : List Nat) (c : Call sig)
    (unused : Env (width sig)) (scratch : Memory) : Event (width sig) :=
  slices table limit grants (.next (beginCall table c unused scratch))

variable {grants : List Nat} {c : Call sig} {unused : Env (width sig)} {scratch : Memory}

theorem run_ok :
    run table limit grants c unused scratch = .full ∨
      Simulates table (drive code grants.sum (enter c)) (run table limit grants c unused scratch) := by
  rw [run,resume]
  exact visit_ok _ _ (.pause (initial ..))

theorem enough (room : grants.sum * perTurn code ≤ limit) :
    run table limit grants c unused scratch ≠ .full := by
  rw [run,resume]
  exact (visit_bound limit grants.sum (initial table c unused scratch)
    (by simpa only [beginCall,Nat.zero_add] using room)).1

theorem result_iff {v : Word} (ok : run table limit grants c unused scratch ≠ .full) :
    run table limit grants c unused scratch = .answer v ↔
      ∃ n, n < grants.sum ∧ Returns code (code c.name) c.args n v := by
  have law := run_ok.resolve_left ok
  rw [← answer_iff]
  generalize run table limit grants c unused scratch = event at law ⊢
  generalize drive code grants.sum (enter c) = source at law ⊢
  cases law <;> simp

theorem tail_iff (table : Table code) (c : Call sig) (unused : Env (width sig)) (scratch : Memory)
    (grants : List Nat) (v : Word) (tail : ∀ f, Stack.demand (code f) = 0) :
    run table 0 grants c unused scratch = .answer v ↔
      ∃ n, n < grants.sum ∧ Returns code (code c.name) c.args n v :=
  result_iff (enough (by rw [no_stack.mpr tail,Nat.mul_zero]))

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
