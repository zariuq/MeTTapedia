module

public import Mettapedia.Machines.TIsa.EquationCompiler.Turn

/-!
# Paid calls and the turn returned to the language

Payment precedes the turn, including a turn handed back. Thus replay
with one fewer payment exposes the exact parameters at handoff.
A zero allowance is an immediate pause, even on a constant function.
Every finite chain of grants that resumes only at pauses agrees with
the sum of the grants.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

variable {X V : Type}

inductive Stop (X V : Type) where
  | answer (v : V)
  | pause (args : X → V)
  | returnToSource (args : X → V)

structure Report (X V : Type) where
  spent : Nat
  stop : Stop X V

def Report.charge (k : Nat) (r : Report X V) : Report X V := ⟨k+r.spent,r.stop⟩

theorem Report.zero (r : Report X V) : r.charge 0 = r := by
  simp [charge]

theorem Report.sum (r : Report X V) (k l : Nat) :
    (r.charge l).charge k = r.charge (k+l) := by
  simp [charge,Nat.add_assoc]

abbrev Equation (X V : Type) := (X → V) → Result X V

def calls (f : Equation X V) : Nat → (X → V) → Report X V
  | 0, s => ⟨0,.pause s⟩
  | k+1, s =>
    match f s with
    | .answer v => ⟨1,.answer v⟩
    | .elsewhere => ⟨1,.returnToSource s⟩
    | .again t => (calls f k t).charge 1

def resume (f : Equation X V) (r : Report X V) (grant : Nat) : Report X V :=
  match r.stop with
  | .pause args => (calls f grant args).charge r.spent
  | _ => r

theorem resume_charge (f : Equation X V) (r : Report X V) (grant k : Nat) :
    resume f (r.charge k) grant = (resume f r grant).charge k := by
  rcases r with ⟨spent,answer|args|args⟩ <;> simp [resume, Report.charge,Nat.add_assoc]

theorem grants (f : Equation X V) (s : X → V) (a b : Nat) :
    resume f (calls f a s) b = calls f (a+b) s := by
  induction a generalizing s with
  | zero => simp [calls,resume,Report.zero]
  | succ a ih =>
    rw [calls,Nat.succ_add]
    conv => rhs; rw [calls]
    cases f s with
    | answer | elsewhere => rfl
    | again t => exact (resume_charge f (calls f a t) b 1).trans (congrArg (Report.charge 1) (ih t))

theorem chain (f : Equation X V) (s : X → V) (a : Nat) (more : List Nat) :
    more.foldl (resume f) (calls f a s) = calls f (a+more.sum) s := by
  induction more generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, grants, ih, List.sum_cons, Nat.add_assoc]

theorem paid (f : Equation X V) (s : X → V) (budget : Nat) :
    (calls f budget s).spent ≤ budget := by
  induction budget generalizing s with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [calls]
    cases f s with
    | answer | elsewhere => exact Nat.succ_le_succ (Nat.zero_le _)
    | again t =>
      change 1 + (calls f k t).spent ≤ k+1
      rw [Nat.add_comm]
      exact Nat.succ_le_succ (ih t)

theorem pause_spends_all {f : Equation X V} {s t : X → V} {budget : Nat}
    (paused : (calls f budget s).stop = .pause t) : (calls f budget s).spent = budget := by
  induction budget generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [calls] at paused ⊢
    cases eq : f s with
    | answer | elsewhere => simp [eq] at paused
    | again u =>
      simp only [eq,Report.charge] at paused
      exact (Nat.add_comm 1 _).trans (congrArg Nat.succ (ih paused))

theorem recover {f : Equation X V} {s t : X → V} {budget : Nat}
    (back : (calls f budget s).stop = .returnToSource t) :
    0 < (calls f budget s).spent ∧
    calls f ((calls f budget s).spent - 1) s =
      ⟨(calls f budget s).spent - 1,.pause t⟩ ∧ f t = .elsewhere := by
  induction budget generalizing s with
  | zero => cases back
  | succ k ih =>
    rw [calls] at back ⊢
    cases eq : f s with
    | answer => simp [eq] at back
    | elsewhere =>
      simp only [eq,Stop.returnToSource.injEq] at back
      subst t
      exact ⟨Nat.zero_lt_succ _,rfl,eq⟩
    | again u =>
      simp only [eq, Report.charge] at back
      obtain ⟨positive, prior, failed⟩ := ih back
      have count : (calls f k u).spent = ((calls f k u).spent - 1) + 1 := by omega
      simp only [Report.charge, Nat.add_sub_cancel_left]
      refine ⟨by omega,?_,failed⟩
      conv => lhs; arg 2; rw [count]
      rw [calls,eq]
      simp only [prior,Report.charge]
      congr 1
      omega

end Mettapedia.Machines.TIsa.EquationCompiler
