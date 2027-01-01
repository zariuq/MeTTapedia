module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Restart
public import Mathlib.Data.Nat.Find

/-!
# Stack capacity and the cost of growth

A successful run at a smaller capacity gives the very same bank
at a larger one for the same initial storage. The least capacity
therefore describes every failure and success of that run.
Geometric retries reach it without trying each intermediate size.
The estimate counts allocated words over all attempts. Work repeated
before a failed push must be accounted for separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m d : Nat} {r : Route} {f : FunctionBody m}
    {grants : List Nat} {a b : Nat}

theorem execute_more (le : a ≤ b) (t : Phrase m d) (p : Path) (x : Env d)
    (old : Nat) (z : Bank m) (ok : execute r f a t p x old z ≠ .full) :
    execute r f b t p x old z = execute r f a t p x old z := by
  induction t generalizing p old z with
  | answer | other | again => rfl
  | choose test truth yes no h k =>
    rw [execute] at ok
    rw [execute,execute]
    cases hx : test.eval x with
    | none => rfl
    | some v =>
      rw [hx] at ok
      simp only at ok ⊢
      cases ht : truth v with
      | false => apply k; simpa only [ht,Bool.false_eq_true,↓reduceIte] using ok
      | true => apply h; simpa only [ht,↓reduceIte] using ok
  | assign e t h =>
    rw [execute] at ok
    rw [execute,execute]
    cases he : e.eval x with
    | none => rfl
    | some v => rw [he] at ok; exact h _ _ _ _ ok
  | wait t u ih _ =>
    rw [execute] at ok
    by_cases room : z.next + stride f ≤ a
    · rw [ite_eq_left room] at ok
      rw [execute,execute,ite_eq_left room,ite_eq_left (room.trans le)]
      exact ih _ _ _ _ ok
    · simp [room] at ok

theorem tick_more (le : a ≤ b) (z : Bank m) (ok : tick r f a z ≠ .full) :
    tick r f b z = tick r f a z := by
  unfold tick at ok ⊢
  split
  · exact execute_more le _ _ _ _ _ (by simpa only [*,↓reduceIte] using ok)
  · split
    · rfl
    · exact execute_more le _ _ _ _ _ (by simpa only [*,↓reduceIte] using ok)

theorem visit_more (le : a ≤ b) (n : Nat) (e : Event m) (ok : visit r f a n e ≠ .full) :
    visit r f b n e = visit r f a n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    cases e with
    | handoff | full | answer => rfl
    | next z =>
      rw [visit] at ok
      have first : tick r f a z ≠ .full := by
        intro bad
        rw [bad] at ok
        exact ok (by cases n <;> rfl)
      rw [visit,visit,tick_more le z first]
      exact ih _ ok

theorem attempt_more (le : a ≤ b) {argsIn : Env m} {scratch : Memory}
    (ok : attempt r f a grants argsIn scratch ≠ .full) :
    attempt r f b grants argsIn scratch = attempt r f a grants argsIn scratch := by
  simp only [attempt,resume] at ok ⊢
  exact visit_more le _ _ ok

/-- The mask of failing capacities is exactly one initial interval,
even when the computation ends in a handoff or a suspension. -/
theorem threshold (safe : Admitted r f) (grants : List Nat) (argsIn : Env m)
    (scratch : Memory) :
    ∃ h ≤ grants.sum * allowance f, ∀ cap,
      attempt r f cap grants argsIn scratch = .full ↔ cap < h := by
  classical
  have large : attempt r f (grants.sum * allowance f) grants argsIn scratch ≠ .full := by
    have corr := enough (argsIn := argsIn) (scratch := scratch) (grants := grants) safe le_rfl
    intro bad
    rw [bad] at corr
    generalize drive f grants.sum (enter argsIn) = src at corr
    cases corr
  have witness : ∃ h, attempt r f h grants argsIn scratch ≠ .full := ⟨_,large⟩
  refine ⟨Nat.find witness,Nat.find_min' witness large,fun cap => ⟨?_,?_⟩⟩
  · intro full
    by_contra outside
    have win := Nat.find_spec witness
    exact win ((attempt_more (Nat.le_of_not_gt outside) win).symm.trans full)
  · intro short
    exact not_not.mp (Nat.find_min witness short)

def storage (cap : Nat) : Nat → Nat
  | 0 => cap
  | k+1 => storage cap k + cap * 4^(k+1)

theorem total_storage (cap k : Nat) :
    3 * storage cap k + cap = 4 * (cap * 4^k) := by
  induction k with
  | zero => simp [storage]; omega
  | succ k ih =>
    rw [storage,Nat.pow_succ,← Nat.mul_assoc]
    omega

/-- Under a geometric schedule the total number of reserved words is
strictly below four thirds of the last allocation. -/
theorem geometric (k : Nat) (start : 0 < a) :
    3 * storage a k < 4 * (a * 4^k) := by
  have := total_storage a k
  omega

/-- The first adequate allocation is less than four times the
threshold whenever growth was necessary. -/
theorem first_adequate (cap need : Nat) (positive : 0 < cap) (short : cap < need) :
    ∃ k : Nat, (∀ j < k, cap * 4^j < need) ∧ need ≤ cap * 4^k ∧ cap * 4^k < 4 * need := by
  have witness := retries_needed cap need positive
  have early : ∀ j < Nat.find witness, cap * 4^j < need :=
    fun _ lt => Nat.lt_of_not_ge (Nat.find_min witness lt)
  refine ⟨_,early,Nat.find_spec witness,?_⟩
  have later : Nat.find witness ≠ 0 := by
    have h := Nat.find_spec witness
    intro zero
    rw [zero,Nat.pow_zero,Nat.mul_one] at h
    omega
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero later
  have less := early k (by omega)
  rw [eq,Nat.pow_succ,← Nat.mul_assoc]
  omega

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
