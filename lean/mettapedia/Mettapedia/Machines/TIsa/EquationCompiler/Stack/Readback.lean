module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Closures

/-!
# Reading an equation derivation from completed control

A completed run from a phrase in any surrounding continuation splits
at that phrase's return. This also applies when the producer itself
called the function and left other continuations on the stack.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m d : Nat} {f : FunctionBody m} {out : Word}

theorem split_return (budget : Nat) (b : Phrase m d) (p : Path) (x : Env d)
    (ks : List (Pending m))
    (endRun : drive f budget (turn b p x ks) = .answer out) :
    ∃ n v, n ≤ budget ∧ Returns f b x n v ∧
      drive f (budget-n) (deliver v ks) = .answer out := by
  induction budget using Nat.strongRecOn generalizing d b p x ks with
  | ind fuel less =>
    induction b generalizing p ks with
    | answer e =>
      rw [turn] at endRun
      cases re : e.eval x with
      | none => simp [re,drive_handoff] at endRun
      | some v =>
        rw [re] at endRun
        exact ⟨0,v,Nat.zero_le _,.answer re,endRun⟩
    | other => simp [turn,drive_handoff] at endRun
    | choose test truth a b yes no =>
      rw [turn] at endRun
      cases h : test.eval x with
      | none => simp [h,drive_handoff] at endRun
      | some v =>
        cases t : truth v
        · simp only [h,t,Bool.false_eq_true,↓reduceIte] at endRun
          obtain ⟨n,w,left,derive,rest⟩ := no _ _ _ endRun
          exact ⟨n,w,left,.choose h (by simpa only [t,Bool.false_eq_true,↓reduceIte] using derive),rest⟩
        · simp only [h,t,↓reduceIte] at endRun
          obtain ⟨n,w,left,derive,rest⟩ := yes _ _ _ endRun
          exact ⟨n,w,left,.choose h (by simpa only [t,↓reduceIte] using derive),rest⟩
    | assign a b inner =>
      rw [turn] at endRun
      cases h : a.eval x with
      | none => simp [h,drive_handoff] at endRun
      | some v =>
        rw [h] at endRun
        obtain ⟨n,w,left,derive,rest⟩ := inner (true::p) (extend x v) ks endRun
        exact ⟨n,w,left,.assign h derive,rest⟩
    | again args =>
      rw [turn] at endRun
      cases h : operands args x with
      | none => simp [h,drive_handoff] at endRun
      | some y =>
        rw [h] at endRun
        cases fuel with
        | zero => contradiction
        | succ k =>
          obtain ⟨n,w,left,derive,rest⟩ := less k (Nat.lt_succ_self k) f [] y ks endRun
          exact ⟨n+1,w,Nat.succ_le_succ left,.again h derive,by
            rwa [Nat.succ_sub_succ_eq_sub]⟩
    | @wait d a b head _ =>
      let saved : Pending m := ⟨p,⟨d,b⟩,x⟩
      obtain ⟨n,v,bound,produce,more⟩ := head (false::p) x (saved :: ks) endRun
      have positive : 0 < fuel - n := by
        by_contra shortage
        rw [show fuel-n = 0 by omega,drive] at more
        contradiction
      have eq : fuel - n = fuel - n - 1 + 1 := by omega
      rw [eq] at more
      obtain ⟨k,w,remaining,finish,rest⟩ :=
        less (fuel-n-1) (by omega) b (true::p) (extend x v) ks more
      exact ⟨n+1+k,w,by omega,.wait produce finish,by
        rwa [show fuel-(n+1+k) = fuel-n-1-k by omega]⟩

/-- Spending more time than a completed computation needs is harmless.
The extra allowance is never identified with actual expenditure. -/
theorem answer_iff (budget : Nat) (args : Env m) :
    drive f budget (enter args) = .answer out ↔
      ∃ n, n < budget ∧ Returns f f args n out := by
  constructor
  · intro done
    cases budget with
    | zero => contradiction
    | succ k =>
      obtain ⟨n,v,h,derived,rest⟩ := split_return (f := f) (out := out) k f [] args [] done
      simp only [deliver,drive_answer,Exit.answer.injEq] at rest
      exact ⟨n,Nat.lt_succ_of_le h,rest ▸ derived⟩
  · rintro ⟨n,lt,derived⟩
    rw [show budget = n+1+(budget-(n+1)) by omega,drive_add,derived.initial,drive_answer]

theorem single_answer {x : Env m} {a b : Word} {k l : Nat}
    (first : Returns f f x k a) (second : Returns f f x l b) : a = b := by
  have left := (answer_iff (f := f) (out := a) (k+l+1) x).mpr ⟨k,by omega,first⟩
  have right := (answer_iff (f := f) (out := b) (k+l+1) x).mpr ⟨l,by omega,second⟩
  exact Exit.answer.inj (left.symm.trans right)

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
