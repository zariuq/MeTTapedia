module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Semantics

/-!
# Recovering the evaluation of a group call

A complete answer can be split at the return from a subcomputation,
including when it jumps to a function of different arity. Extra
budget may be left over after an answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Env operands)

variable {F : Type} {sig : Signature F} {code : Family sig} {d : Nat} {out : Word}

theorem split_return (budget : Nat) (b : Code sig d) (x : Env d)
    (ks : List (Waiting sig))
    (endRun : drive code budget (turn b x ks) = .answer out) :
    ∃ n v, n ≤ budget ∧ Returns code b x n v ∧
      drive code (budget-n) (deliver v ks) = .answer out := by
  induction budget using Nat.strongRecOn generalizing d b x ks with
  | ind fuel less =>
    induction b generalizing ks with
    | answer e =>
      rw [turn] at endRun
      cases re : e.eval x with
      | none => simp [re,drive_back] at endRun
      | some v =>
        rw [re] at endRun
        exact ⟨0,v,Nat.zero_le _,.answer re,endRun⟩
    | other => simp [turn,drive_back] at endRun
    | choose test truth a b yes no =>
      rw [turn] at endRun
      cases h : test.eval x with
      | none => simp [h,drive_back] at endRun
      | some v =>
        cases t : truth v
        · simp only [h,t,Bool.false_eq_true,↓reduceIte] at endRun
          obtain ⟨n,w,left,derive,rest⟩ := no _ _ endRun
          exact ⟨n,w,left,.branch h (by simpa only [t,Bool.false_eq_true,↓reduceIte] using derive),rest⟩
        · simp only [h,t,↓reduceIte] at endRun
          obtain ⟨n,w,left,derive,rest⟩ := yes _ _ endRun
          exact ⟨n,w,left,.branch h (by simpa only [t,↓reduceIte] using derive),rest⟩
    | assign a b inner =>
      rw [turn] at endRun
      cases h : a.eval x with
      | none => simp [h,drive_back] at endRun
      | some v =>
        rw [h] at endRun
        obtain ⟨n,w,left,derive,rest⟩ := inner (Stack.extend x v) ks endRun
        exact ⟨n,w,left,.assign h derive,rest⟩
    | again args =>
      rw [turn] at endRun
      cases h : operands args.args x with
      | none => simp [h,drive_back] at endRun
      | some y =>
        rw [h] at endRun
        cases fuel with
        | zero => contradiction
        | succ k =>
          obtain ⟨n,w,left,derive,rest⟩ := less k (Nat.lt_succ_self k) (code args.target) y ks endRun
          exact ⟨n+1,w,Nat.succ_le_succ left,.call h derive,by
            rwa [Nat.succ_sub_succ_eq_sub]⟩
    | @wait d a b head _ =>
      let saved : Waiting sig := ⟨d,x,b⟩
      obtain ⟨n,v,bound,produce,more⟩ := head x (saved :: ks) endRun
      have positive : 0 < fuel - n := by
        by_contra shortage
        rw [show fuel-n = 0 by omega,drive] at more
        contradiction
      have eq : fuel - n = fuel - n - 1 + 1 := by omega
      rw [eq] at more
      obtain ⟨k,w,remaining,finish,rest⟩ :=
        less (fuel-n-1) (by omega) b (Stack.extend x v) ks more
      exact ⟨n+1+k,w,by omega,.wait produce finish,by
        rwa [show fuel-(n+1+k) = fuel-n-1-k by omega]⟩

theorem answer_iff (budget : Nat) (c : Call sig) :
    drive code budget (enter c) = .answer out ↔
      ∃ n, n < budget ∧ Returns code (code c.name) c.args n out := by
  constructor
  · intro done
    cases budget with
    | zero => contradiction
    | succ k =>
      obtain ⟨n,v,h,derived,rest⟩ :=
        split_return (code := code) (out := out) k (code c.name) c.args [] done
      simp only [deliver,drive_answer,Response.answer.injEq] at rest
      exact ⟨n,Nat.lt_succ_of_le h,rest ▸ derived⟩
  · rintro ⟨n,lt,derived⟩
    rw [show budget = n+1+(budget-(n+1)) by omega,drive_add,
      Returns.initial (c := c) derived,drive_answer]

theorem single_answer {c : Call sig} {a b : Word} {k l : Nat}
    (first : Returns code (code c.name) c.args k a)
    (second : Returns code (code c.name) c.args l b) : a = b := by
  have left := (answer_iff (code := code) (out := a) (k+l+1) c).mpr ⟨k,by omega,first⟩
  have right := (answer_iff (code := code) (out := b) (k+l+1) c).mpr ⟨l,by omega,second⟩
  exact Response.answer.inj (left.symm.trans right)

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
