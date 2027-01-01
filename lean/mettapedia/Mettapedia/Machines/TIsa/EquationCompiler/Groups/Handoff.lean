module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Paid

/-!
# Recovering the active call before a failed turn

An empty stack at a function entry permits a local handoff, even
after a change of callee and arity. A waiting continuation keeps the
whole call live. Testing for emptiness after a return has popped its
frame would discard the caller. The cut below is immediately before
the failed turn. A replay refers to the same entry image, including
the private stack if it is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Env Bank Event Memory)

variable {F : Type} [DecidableEq F] {sig : Signature F} {code : Family sig}
    {table : Table code} {limit : Nat} {z : Bank (width sig)} {job : Job sig}

/-- A callee with no waiting caller is a tail of the entire computation. -/
def Job.expose (original : Call sig) : Job sig → Call sig
  | .start current [] => current
  | _ => original

def recover (table : Table code) (original : Call sig) (bank : Bank (width sig)) : Call sig :=
  if bank.next = 0 then
    match table.jump bank.dest with
    | some (.start f) => ⟨f,params sig f bank.params⟩
    | _ => original
  else original

theorem Represents.expose (here : Represents table job z) (original : Call sig) :
    recover table original z = job.expose original := by
  cases here with
  | @start c ks z stored dst args =>
    rw [recover,stored.height,dst,table.dispatch (entry code c.name)]
    cases ks with
    | nil => simp only [List.length_nil,Nat.zero_mul,↓reduceIte,args];rfl
    | cons k ks =>
      have nz : (k :: ks).length * stride code ≠ 0 :=
        Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      rw [ite_eq_right nz];rfl
  | @resume k v ks z stored _ _ =>
    have nz : z.next ≠ 0 := by
      rw [stored.height]
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    rw [recover,ite_eq_right nz];rfl

theorem before_error (n : Nat) (failed : visit table limit n (.next z) = .handoff) :
    ∃ k < n, ∃ before, visit table limit k (.next z) = .next before ∧
      tick table limit before = .handoff := by
  induction n generalizing z with
  | zero => contradiction
  | succ n ih =>
    rw [visit] at failed
    cases t : tick table limit z with
    | full | answer => rw [t] at failed;cases n <;> contradiction
    | handoff => exact ⟨0,Nat.succ_pos _,z,rfl,t⟩
    | next other =>
      rw [t] at failed
      obtain ⟨k,lt,before,atTurn,stop⟩ := ih failed
      exact ⟨k+1,Nat.succ_lt_succ lt,before,by rw [visit,t];exact atTurn,stop⟩

theorem at_turn {k : Nat} {before : Bank (width sig)} (here : Represents table job z)
    (replay : visit table limit k (.next z) = .next before)
    (stop : tick table limit before = .handoff) :
    ∃ task, drive code k (.pause job) = .pause task ∧ Represents table task before ∧
      step code task = .handoff := by
  have reached := visit_ok limit k (.pause here)
  rw [replay] at reached
  have same := reached.resolve_left (by simp)
  generalize drive code k (.pause job) = source at same ⊢
  cases same with
  | @pause task _ active =>
    refine ⟨task,rfl,active,?_⟩
    have finish := tick_ok active limit
    rw [stop] at finish
    have sim := finish.resolve_left (by simp)
    generalize step code task = result at sim ⊢
    cases sim
    rfl

theorem handoff (table : Table code) (limit : Nat) (grants : List Nat)
    (c : Call sig) (unused : Env (width sig)) (scratch : Memory)
    (failed : run table limit grants c unused scratch = .handoff) :
    ∃ k < grants.sum, ∃ before task,
      run table limit [k] c unused scratch = .next before ∧
      drive code k (enter c) = .pause task ∧ step code task = .handoff ∧
      recover table c before = task.expose c := by
  rw [run,resume] at failed
  obtain ⟨k,lt,before,replay,stop⟩ := before_error _ failed
  obtain ⟨task,semantic,active,error⟩ := at_turn (initial ..) replay stop
  exact ⟨k,lt,before,task,by rw [run,resume,List.sum_singleton];exact replay,
    semantic,error,active.expose _⟩

/-- Returning the original call on every handoff also preserves
meaning. No amount of additional time can turn that particular
handoff into an answer of the group equations. -/
theorem handoff_excludes {grants : List Nat} {c : Call sig} {unused : Env (width sig)}
    {scratch : Memory} (failed : run table limit grants c unused scratch = .handoff)
    {n : Nat} {v : Word} (derived : Returns code (code c.name) c.args n v) : False := by
  have endAt := run_ok (table := table) (limit := limit) (grants := grants) (c := c)
    (unused := unused) (scratch := scratch)
  rw [failed] at endAt
  have matchEnd := endAt.resolve_left (by simp)
  have impossible := (answer_iff (code := code) (out := v) (grants.sum+(n+1)) c).mpr
    ⟨n,by omega,derived⟩
  rw [drive_add] at impossible
  generalize drive code grants.sum (enter c) = state at matchEnd impossible
  cases matchEnd
  rw [drive_back] at impossible
  contradiction

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
