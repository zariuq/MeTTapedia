module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Linking
public import Mathlib.Data.List.Nodup

/-!
# Lexical declarations of mutually recursive functions

A new function introduces one name in the rest of the group. The
checker records each unfilled name in a list and removes it when
it meets a definition. Bodies can mention any name in their scope,
even before its definition. The separate linking judgment checks
the arities of these references.

The declarative criterion counts uses as a definition of each
binder, independently of declaration order. A reference at Main
does not count as a definition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

namespace Scope

/-- A definition is open over a scope of callee names. -/
structure Definition (X : Type) where
  arity : Nat
  body : Source X arity

inductive Program : Type → Type 1 where
  | main {X : Type} (f : X) : Program X
  | define {X : Type} (f : X) (definition : Definition X) (more : Program X) : Program X
  | new {X : Type} (more : Program (Option X)) : Program X

variable {X : Type} [decX : DecidableEq X]

def uses : {X : Type} → [DecidableEq X] → Program X → X → Nat
  | _, _, .main _, _ => 0
  | _, _, .define f _ p, x => if x = f then uses p x + 1 else uses p x
  | _, _, .new p, x => uses p (some x)

def bound : {X : Type} → [DecidableEq X] → Program X → Bool
  | _, _, .main _ => true
  | _, _, .define _ _ p => bound p
  | _, _, .new p => uses p none == 1 && bound p

def check : {X : Type} → [DecidableEq X] → Program X → List X → Bool
  | _, _, .main _, todo => todo.isEmpty
  | _, _, .define f _ p, todo => todo.contains f && check p (todo.erase f)
  | _, _, .new p, todo => check p (none :: todo.map some)

theorem erased (p : Program X) (f : X) (todo : List X) :
    (f ∈ todo ∧ ∀ x, uses p x = (todo.erase f).count x) ↔
      ∀ x, (if x = f then uses p x + 1 else uses p x) = todo.count x := by
  constructor
  · rintro ⟨hit,same⟩ x
    by_cases eq : x = f
    · subst x
      have positive := List.count_pos_iff.mpr hit
      have after := same f
      rw [List.count_erase_self] at after
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right eq,same,List.count_erase_of_ne eq]
  · intro all
    have old := all f
    rw [ite_eq_left rfl] at old
    refine ⟨List.count_pos_iff.mp (by omega),fun x => ?_⟩
    by_cases eq : x = f
    · subst x
      rw [List.count_erase_self]
      omega
    · simpa only [ite_eq_right eq,List.count_erase_of_ne eq] using all x

theorem count_some (todo : List X) (x : X) :
    @List.count (Option X) instBEqOfDecidableEq (some x) (none :: todo.map some) = todo.count x := by
  induction todo with
  | nil => rfl
  | cons y ys ih => simpa [List.count_cons] using ih

theorem count_bound (todo : List X) :
    @List.count (Option X) instBEqOfDecidableEq none (none :: todo.map some) = 1 := by
  induction todo with
  | nil => rfl
  | cons y ys ih => simpa [List.count_cons] using ih

theorem check_iff (p : Program X) (todo : List X) :
    check p todo ↔ bound p ∧ ∀ x, uses p x = todo.count x := by
  revert decX
  induction p with
  | main f =>
    intro inst
    simp only [check,bound,uses,true_and,List.isEmpty_iff]
    constructor
    · rintro rfl; simp
    · intro all
      cases todo with
      | nil => rfl
      | cons x xs =>
        have pos : 0 < (x :: xs).count x := List.count_pos_iff.mpr List.mem_cons_self
        exact (Nat.ne_of_gt pos (all x).symm).elim
  | define f d rest ih =>
    intro inst
    simp only [check,bound,uses,Bool.and_eq_true,List.contains_iff_mem,ih]
    rw [← erased]
    exact and_left_comm
  | new more ih =>
    intro inst
    rw [check,ih,bound,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨ok,all⟩
      exact ⟨⟨(all none).trans (count_bound todo),ok⟩,fun x => (all (some x)).trans (count_some todo x)⟩
    · rintro ⟨⟨once,ok⟩,all⟩
      refine ⟨ok,?_⟩
      rintro (_|x)
      · exact once.trans (count_bound todo).symm
      · exact (all x).trans (count_some todo x).symm

theorem closed (p : Program Empty) : check p [] ↔ bound p := by
  simp [check_iff]

end Scope

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
