module

public import Mettapedia.GSLT.Memo.Recursion
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Naive `fib`, memoized

`fib (n + 2) = fib n + fib (n + 1)` as a recursion with two calls (`recursion`, `eval_eq`).

* **Without a table** the body is evaluated `2 * fib (n + 1) - 1` times (`length_callList`): 331,160,281 at
  `n = 40` (`plain_fib_40`), the count of calls the repro replayed for naive `fib 40`.
* **With the table filled as it runs**, keyed by the argument, the result is `fib n`, at most `n + 1` bodies are
  evaluated, and there are at most two lookups per evaluation and one more (`fill_cost`): at most 41 evaluations
  and 83 lookups at `n = 40`, against the repro's 41 misses and 79 lookups (38 hits).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo.Fib

open Mettapedia.GSLT.Dynamics.MemoizationObserver
open Recursion (Ledger)

/-- The body: two calls below `n + 2`. -/
def body : ℕ → Calls ℕ ℕ ℕ
  | 0 => .pure 0
  | 1 => .pure 1
  | n + 2 => .call n fun a => .call (n + 1) fun b => .pure (a + b)

/-- **Naive `fib` as a recursion.** -/
def recursion : Recursion ℕ ℕ where
  below := (· < ·)
  wf := wellFounded_lt
  body := body
  decreasing
    | 0 => .pure _
    | 1 => .pure _
    | n + 2 => .call (by omega) fun _ => .call (by omega) fun _ => .pure _

theorem eval_eq : recursion.eval = Nat.fib := by
  symm
  apply Recursion.eval_unique
  intro n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => exact Nat.fib_add_two

theorem trace_add_two (f : ℕ → ℕ) (n : ℕ) : (recursion.body (n + 2)).trace f = [n, n + 1] := rfl

/-- **Without a table**, `2 * fib (n + 1) - 1` body evaluations. -/
theorem length_callList : ∀ n, (recursion.callList n).length + 1 = 2 * Nat.fib (n + 1)
  | 0 => by rw [Recursion.length_callList]; rfl
  | 1 => by rw [Recursion.length_callList]; rfl
  | n + 2 => by
      rw [Recursion.length_callList, trace_add_two]
      have first := length_callList n
      have second := length_callList (n + 1)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two]
      omega

/-- Naive `fib 40` evaluates its body 331,160,281 times. -/
theorem plain_fib_40 : (recursion.callList 40).length = 331160281 := by
  have := length_callList 40
  rw [show Nat.fib 41 = 165580141 by rfl] at this
  omega

theorem reaches_le {n m : ℕ} (h : recursion.Reaches n m) : m ≤ n := by
  induction h with
  | refl => exact le_rfl
  | tail _ step ih => exact (le_of_lt (recursion.below_of_callsAt step)).trans ih

theorem body_atMost (n : ℕ) : (recursion.body n).AtMost 2 := by
  match n with
  | 0 => exact .pure 2 _
  | 1 => exact .pure 2 _
  | n + 2 => exact .call fun _ => .call fun _ => .pure 0 _

/-- **`fib` with the table filled as it runs**: the value, at most `n + 1` evaluations, and at most two lookups
per evaluation and one more. -/
theorem fill_cost (n : ℕ) :
    (recursion.fill id n Ledger.empty).1 = Nat.fib n ∧
      (recursion.fill id n Ledger.empty).2.missed.length ≤ n + 1 ∧
      (recursion.fill id n Ledger.empty).2.lookups ≤ 1 + 2 * (n + 1) := by
  have sound : SoundKey (fun y : Subtype (fun _ : ℕ => True) => id y.1) (fun y => recursion.eval y.1) :=
    fun a b same => by simp only [id] at same; rw [Subtype.ext same]
  have closed : ∀ x : ℕ, True → ∀ y, recursion.CallsAt x y → True := fun _ _ _ _ => trivial
  have misses : (recursion.fill id n Ledger.empty).2.missed.length ≤ n + 1 := by
    refine (recursion.fill_misses_le id (fun _ => True) closed sound (x := n) trivial (Finset.range (n + 1))
      fun y reach => Finset.mem_range.mpr (Nat.lt_succ_of_le (reaches_le reach))).trans ?_
    rw [Finset.card_range]
  refine ⟨?_, misses, ?_⟩
  · rw [recursion.fill_eval id (fun a b same => by rw [show a = b from same]), eval_eq]
  · exact (recursion.fill_lookups_le id (fun _ => True) closed sound (x := n) trivial 2 body_atMost).trans
      (by omega)

#print axioms eval_eq
#print axioms length_callList
#print axioms plain_fib_40
#print axioms fill_cost

end Mettapedia.GSLT.Memo.Fib
