module

public import Mettapedia.Machines.ConstraintPropagation.GuardedSelectors
public import Lean.Elab.Tactic.Omega

/-!
# Local calculations in conditional joins

The first two slots hold the operands and the third is reserved for
the output. An integer join can read its operands directly. A join on
paths starts with two lengths in the next slots. It can compare scores
derived from them without reading a path as an integer.

A sequence of pure calculations has two interpretations. One extends
a private frame by one value at a time. The other substitutes definitions
back into a single expression. A scope check excludes reads of the
result, forward references and all other ambient bindings. Consequently
a calculation can run separately in each admissible combination of
offers. The fold still uses the original occurrence order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.LocalJoinKeys

open OrderedAnswers IdempotentFeedback GuardedSelectors

variable {A B W P K : Type*}

inductive Expr (A : Type*) where
  | slot (i : Nat)
  | const (a : A)
  | unary (f : A → A) (arg : Expr A)
  | binary (f : A → A → A) (left right : Expr A)

abbrev Frame (A : Type*) := Nat → A

def eval (r : Frame A) : Expr A → A
  | .slot i => r i
  | .const a => a
  | .unary f x => f (eval r x)
  | .binary f x y => f (eval r x) (eval r y)

def subst (r : Frame (Expr A)) : Expr A → Expr A
  | .slot i => r i
  | .const a => .const a
  | .unary f x => .unary f (subst r x)
  | .binary f x y => .binary f (subst r x) (subst r y)

def available (lo stop i : Nat) := lo ≤ i ∧ i < stop ∧ i ≠ 2

def validIn (lo stop : Nat) : Expr A → Bool
  | .slot i => decide (lo ≤ i ∧ i < stop ∧ i ≠ 2)
  | .const _ => true
  | .unary _ x => validIn lo stop x
  | .binary _ x y => validIn lo stop x && validIn lo stop y

def check (lo : Nat) (out : Expr A) : Nat → List (Expr A) → Bool
  | n, [] => validIn lo n out
  | n, k :: ks => validIn lo n k && check lo out (n+1) ks

def execute : Nat → List (Expr A) → Frame A → Frame A
  | _, [], r => r
  | n, k :: ks, r => execute (n+1) ks (Function.update r n (eval r k))

def expand (out : Expr A) : Nat → List (Expr A) → Expr A
  | _, [] => out
  | n, k :: ks => subst (Function.update Expr.slot n k) (expand out (n+1) ks)

theorem eval_subst (r : Frame A) (env : Frame (Expr A)) (x : Expr A) :
    eval r (subst env x) = eval (fun i => eval r (env i)) x := by
  induction x <;> simp_all [subst, eval]

theorem eval_expand (out : Expr A) (ks : List (Expr A)) (n : Nat) (r : Frame A) :
    eval r (expand out n ks) = eval (execute n ks r) out := by
  induction ks generalizing n r with
  | nil => rfl
  | cons k ks ih =>
    rw [expand, eval_subst, execute, ← ih]
    congr 1
    funext i
    by_cases h : i = n <;> simp [h, eval]

theorem scoped_subst {lo n : Nat} {env : Frame (Expr A)}
    (ok : ∀ i, available lo (n+1) i → validIn lo n (env i) = true)
    (x : Expr A) (valid : validIn lo (n+1) x = true) :
    validIn lo n (subst env x) = true := by
  induction x with
  | slot i => exact ok i (by simpa [available, validIn] using valid)
  | const => rfl
  | unary _ _ ih => exact ih valid
  | binary _ _ _ l r =>
    simp only [validIn, Bool.and_eq_true] at valid
    simp only [subst, validIn, l valid.1, r valid.2, Bool.and_self]

theorem scoped_expand {lo n : Nat} (out : Expr A) (ks : List (Expr A))
    (ok : check lo out n ks = true) : validIn lo n (expand out n ks) = true := by
  induction ks generalizing n with
  | nil => exact ok
  | cons k ks ih =>
    simp only [check, Bool.and_eq_true] at ok
    rw [expand]
    apply scoped_subst _ _ (ih ok.2)
    intro i hi
    by_cases h : i = n
    · simpa [h] using ok.1
    · rw [Function.update_of_ne h]
      simp only [validIn, decide_eq_true_eq]
      unfold available at hi
      omega

def Agree (lo n : Nat) (r s : Frame A) := ∀ i, available lo n i → r i = s i

theorem eval_agree {lo n : Nat} {r s : Frame A} (h : Agree lo n r s)
    (x : Expr A) (ok : validIn lo n x = true) : eval r x = eval s x := by
  induction x with
  | slot i => exact h i (by simpa [available, validIn] using ok)
  | const => rfl
  | unary _ _ ih => simp only [eval, ih ok]
  | binary _ _ _ l r =>
    simp only [validIn, Bool.and_eq_true] at ok
    simp only [eval, l ok.1, r ok.2]

theorem private_frame {lo n : Nat} {r s : Frame A} (h : Agree lo n r s)
    (out : Expr A) (ks : List (Expr A)) (ok : check lo out n ks = true) :
    eval (execute n ks r) out = eval s (expand out n ks) := by
  rw [← eval_expand]
  exact eval_agree h _ (scoped_expand out ks ok)

theorem conditional_calculation {lo n : Nat} {r s : A → A → Frame A}
    (h : ∀ a b, Agree lo n (r a b) (s a b))
    (out : Expr A) (ks : List (Expr A)) (ok : check lo out n ks = true)
    (w : W) (xs : Rows W A) (start : A) :
    resolve w (retain (fun a b => eval (execute n ks (r a b)) out) start xs) =
      [(resolve w xs).foldl (fun a b => eval (s a b) (expand out n ks)) start] := by
  have same : (fun a b => eval (execute n ks (r a b)) out) =
      (fun a b => eval (s a b) (expand out n ks)) :=
    funext fun a => funext fun b => private_frame (h a b) out ks ok
  rw [same, resolve_fold]

/-- Comparison returns one of the payloads. Its operands can be different
calculations using several earlier keys, including lengths of paths.
The explicit execution and a comparison after substitution give the
same occurrences, in the same positions, even with exact feedback. -/
theorem conditional_selection {lo n : Nat} {r s : B → B → Frame A}
    (h : ∀ a b, Agree lo n (r a b) (s a b))
    (x y : Expr A) (ks : List (Expr A))
    (hx : check lo x n ks = true) (hy : check lo y n ks = true) (cmp : A → A → Prop)
    (w : W) (xs : Rows W (Input K P B)) (positions : List (K × P)) :
    resolve w (publish (change (choose fun a b =>
      cmp (eval (execute n ks (r a b)) x) (eval (execute n ks (r a b)) y)))
      (sources xs) positions) =
    positions.flatMap fun i => atPosition i.1 i.2
      ((resolve w xs).foldl (accept (choose fun a b =>
        cmp (eval (s a b) (expand x n ks)) (eval (s a b) (expand y n ks))))
        (fun _ => none) i.1) := by
  have same : (fun a b => cmp (eval (execute n ks (r a b)) x)
      (eval (execute n ks (r a b)) y)) =
      (fun a b => cmp (eval (s a b) (expand x n ks)) (eval (s a b) (expand y n ks))) := by
    funext a b
    rw [private_frame (h a b) x ks hx, private_frame (h a b) y ks hy]
  rw [same, stored_choice]

/-- A later key may use an earlier key. Its value is computed from the
operands even when unused slots initially contain unrelated integers. -/
theorem distance_score :
    let keys : List (Expr Int) := [.binary (· - ·) (.slot 1) (.slot 0),
                                   .unary abs (.slot 3)]
    let out : Expr Int := .binary (· + ·) (.slot 0) (.binary (· * ·) (.const 2) (.slot 4))
    let inputs : Frame Int := fun i => if i = 0 then 2 else if i = 1 then 5 else 77
    check 0 out 3 keys = true ∧ eval (execute 3 keys inputs) out = 8 := by
  decide

theorem bad_reads :
    check 0 (.slot 3 : Expr Int) 3 [.slot 2] = false ∧
    check 0 (.slot 3 : Expr Int) 3 [.slot 4, .const 1] = false ∧
    check 0 (.slot 3 : Expr Int) 3 [.slot 3] = false ∧
    check 3 (.slot 0 : Expr Int) 5 [] = false := by
  decide

/-- Without the check, callers agreeing on all inputs can get different
values merely because their result slots had different former contents. -/
theorem ambient_value :
    ∃ r s : Frame Nat, Agree 0 3 r s ∧
      eval (execute 3 [.slot 2] r) (.slot 3) ≠ eval (execute 3 [.slot 2] s) (.slot 3) := by
  refine ⟨fun _ => 0, fun i => if i = 2 then 1 else 0, ?_, by decide⟩
  intro i hi
  simp [hi.2.2]

end Mettapedia.Machines.ConstraintPropagation.LocalJoinKeys
