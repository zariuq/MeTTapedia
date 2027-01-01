module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Sites
public import Mathlib.Data.List.FinRange

/-!
# Saving just the new lexical names

First entry saves the parameters and all newly bound locals. On
return, the previous stack slot is available for reuse. All the older
names are still in place there. A new call made by the continuation
saves only the result and any additional bindings. The position at
the end of the entry records where to continue next.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

abbrev Memory := Nat → Word

variable {n : Nat}

/-- The initialized prefix of the next slot, still present after a pop. -/
def Saved (x : Env n) (mem : Memory) (base count : Nat) :=
  ∀ i : Fin n, i.val < count → mem (base + i.val) = x i

theorem initial (x : Env n) (mem : Memory) (base : Nat) : Saved x mem base 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

def extend (x : Env n) (v : Word) : Env (n+1) := Fin.snoc x v

theorem Saved.extend {x : Env n} {mem : Memory} {base p : Nat}
    (prev : Saved x mem base p) (inside : p ≤ n) (v : Word) :
    Saved (Stack.extend x v) mem base p := by
  intro i hi
  cases i using Fin.lastCases with
  | last => exact absurd hi (Nat.not_lt_of_le inside)
  | cast j =>
    rw [Stack.extend,Fin.snoc_castSucc]
    exact prev j hi

/-- One write per newly introduced name. -/
def pushes (x : Env n) (base : Nat) (positions : List (Fin n)) (mem : Memory) :=
  positions.foldl (fun s i => Function.update s (base+i.val) (x i)) mem

theorem pushes_at (x : Env n) (base : Nat) (positions : List (Fin n)) (mem : Memory)
    (j : Fin n) :
    pushes x base positions mem (base+j.val) = if j ∈ positions then x j else mem (base+j.val) := by
  induction positions generalizing mem with
  | nil => simp [pushes]
  | cons i positions ih =>
    rw [show pushes x base (i::positions) mem =
      pushes x base positions (Function.update mem (base+i.val) (x i)) from rfl,ih]
    by_cases same : j = i
    · subst j; simp
    · simp [same,show j.val ≠ i.val from mt Fin.ext same]

theorem untouched (x : Env n) (base : Nat) (positions : List (Fin n)) (mem : Memory)
    (j : Nat) (away : j < base ∨ base+n ≤ j) :
    pushes x base positions mem j = mem j := by
  induction positions generalizing mem with
  | nil => rfl
  | cons i positions ih =>
    rw [show pushes x base (i::positions) mem =
      pushes x base positions (Function.update mem (base+i.val) (x i)) from rfl,ih,
      Function.update_of_ne (by omega)]

def fresh (n p : Nat) := (List.finRange n).drop p

theorem fresh_mem (i : Fin n) (p : Nat) : i ∈ fresh n p ↔ p ≤ i.val := by
  rw [fresh,List.mem_iff_get]
  constructor
  · rintro ⟨j,rfl⟩
    rw [List.get_eq_getElem,List.getElem_drop,List.getElem_finRange]
    exact Nat.le_add_right _ _
  · intro le
    refine ⟨⟨i.val-p,by simp;omega⟩,?_⟩
    rw [List.get_eq_getElem,List.getElem_drop,List.getElem_finRange]
    exact Fin.ext (by simp;omega)

theorem write_count (n p : Nat) : (fresh n p).length = n-p := by simp [fresh]

def push (mem : Memory) (base top p : Nat) (x : Env n) (tag : Word) :=
  Function.update (pushes x base (fresh n p) mem) (base+top) tag

theorem saved_names {x : Env n} {mem : Memory} {base top p : Nat}
    (earlier : Saved x mem base p) (fits : n ≤ top) (tag : Word) :
    Saved x (push mem base top p x tag) base n := by
  intro i _
  rw [push,Function.update_of_ne (by omega),pushes_at]
  simp only [fresh_mem]
  split
  · rfl
  · exact earlier _ (by omega)

theorem return_tag (x : Env n) (mem : Memory) (base top p : Nat) (tag : Word) :
    push mem base top p x tag (base+top) = tag := by simp [push]

theorem off_entry (x : Env n) (mem : Memory) {base top : Nat} (p : Nat) (tag : Word)
    (fits : n ≤ top) (j : Nat) (apart : j < base ∨ base+top < j) :
    push mem base top p x tag j = mem j := by
  rw [push,Function.update_of_ne (by omega),untouched _ _ _ _ _ (by omega)]

def load (mem : Memory) (base n : Nat) : Env n := fun i => mem (base+i.val)

theorem read_entry {x : Env n} {mem : Memory} {base : Nat} (all : Saved x mem base n) :
    load mem base n = x := funext fun i => all i i.isLt

/-- A continuation can read any subset of the saved names. -/
theorem read_demand {x : Env n} {mem : Memory} {base : Nat} (e : Expr (Fin n) Word)
    (reads : ∀ i ∈ e.reads, mem (base+i.val) = x i) :
    e.eval (load mem base n) = e.eval x := e.agree reads

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
