module

public import Mettapedia.GSLT.LanguageDef.SchemeSubstitution

/-!
# Values of binding trees

A binding tree over the heads `K` has a value in every set with an operation for each head. The value of a field below
a binder depends on the new variable. Instead of a function it is one value, for a variable that is new
(`TreeValues.newest`), and the values of the other variables are moved below the binder (`TreeValues.raise`). The sets
of terms are the first example: there a move is a substitution, and it can put a term in the place of the new variable.

* `act_eval`: a move acts on the value of a tree by acting on the values of its variables.
* `eval_substitute`: the value of a substitution.
* `Kept.eval`: a relation between values that all operations keep holds between the values of a tree, if it holds
  between those of its variables.
* `eval_fill`: the value of an instance of a scheme, from the values of its unknowns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Scheme

/-- **A set of values for the binding trees over the heads `K`.** A field comes with the number of its binders. -/
structure TreeValues (K : Type) where
  Value : Type
  /-- The ways to move a value to other surroundings. -/
  Move : Type
  act : Move → Value → Value
  /-- The move below a binder: the new variable stays. -/
  under : Move → Move
  /-- The move that makes room for a new variable. -/
  raise : Move
  /-- The new variable of a binder. -/
  newest : Value
  combine : K → List (Nat × Value) → Value
  act_newest (κ : Move) : act (under κ) newest = newest
  act_raise (κ : Move) (v : Value) : act (under κ) (act raise v) = act raise (act κ v)
  act_combine (κ : Move) (h : K) (fields : List (Nat × Value)) :
    act κ (combine h fields) = combine h (fields.map fun field => (field.1, act (under^[field.1] κ) field.2))

namespace TreeValues
variable {K : Type} (A : TreeValues K)

/-- Values for the variables, with one more in front. -/
def consValue {α : Type} (v : α) (ν : Nat → α) : Nat → α
  | 0 => v
  | i + 1 => ν i

/-- Values for the variables, with some more in front. -/
def supply {α : Type} : List α → (Nat → α) → Nat → α
  | [], ν => ν
  | v :: vs, ν => consValue v (supply vs ν)

/-- The values of the variables below `n` binders. -/
def inside : Nat → (Nat → A.Value) → Nat → A.Value
  | 0, ν => ν
  | n + 1, ν => consValue A.newest fun i => A.act A.raise (inside n ν i)

mutual
/-- **The value of a tree**, for these values of its variables. -/
def eval (ν : Nat → A.Value) : Term K → A.Value
  | .idx i => ν i
  | .node h fields => A.combine h (evalFields ν fields)

def evalFields (ν : Nat → A.Value) : Fields K → List (Nat × A.Value)
  | .nil => []
  | .cons n t rest => (n, eval (A.inside n ν) t) :: evalFields ν rest
end

/-! ## Below binders -/

theorem act_inside (κ : A.Move) (ν : Nat → A.Value) : ∀ n i : Nat,
    A.act (A.under^[n] κ) (A.inside n ν i) = A.inside n (fun j => A.act κ (ν j)) i
  | 0, _ => rfl
  | n + 1, 0 => by
      rw [Function.iterate_succ_apply']
      exact A.act_newest _
  | n + 1, i + 1 => by
      rw [Function.iterate_succ_apply']
      exact (A.act_raise _ _).trans (congrArg (A.act A.raise) (act_inside κ ν n i))

theorem inside_small (ν ν' : Nat → A.Value) : ∀ {n i : Nat}, i < n → A.inside n ν i = A.inside n ν' i
  | 0, _, small => absurd small (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | _ + 1, _ + 1, small => congrArg (A.act A.raise) (inside_small ν ν' (Nat.lt_of_succ_lt_succ small))

theorem inside_large (ν : Nat → A.Value) : ∀ n i : Nat, A.inside n ν (i + n) = (A.act A.raise)^[n] (ν i)
  | 0, _ => rfl
  | n + 1, i => by
      rw [Function.iterate_succ_apply', ← inside_large ν n i]
      rfl

/-! ## Moves -/

mutual
/-- **A move acts on the value of a tree by acting on the values of its variables.** -/
theorem act_eval (κ : A.Move) (ν : Nat → A.Value) (t : Term K) :
    A.act κ (A.eval ν t) = A.eval (fun i => A.act κ (ν i)) t := by
  match t with
  | .idx i => rfl
  | .node h fields => exact (A.act_combine κ h _).trans (congrArg (A.combine h) (act_evalFields κ ν fields))

theorem act_evalFields (κ : A.Move) (ν : Nat → A.Value) (fields : Fields K) :
    ((A.evalFields ν fields).map fun field => (field.1, A.act (A.under^[field.1] κ) field.2)) =
      A.evalFields (fun i => A.act κ (ν i)) fields := by
  match fields with
  | .nil => rfl
  | .cons n t rest =>
      refine congrArg₂ (fun v vs => (n, v) :: vs) ?_ (act_evalFields κ ν rest)
      exact (act_eval _ _ t).trans (congrArg (A.eval · t) (funext (A.act_inside κ ν n)))
end

theorem iterate_raise_eval (ν : Nat → A.Value) (t : Term K) : ∀ n : Nat,
    (A.act A.raise)^[n] (A.eval ν t) = A.eval (fun i => (A.act A.raise)^[n] (ν i)) t
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', iterate_raise_eval ν t n, act_eval]
      exact congrArg (A.eval · t) (funext fun i => (Function.iterate_succ_apply' _ n (ν i)).symm)

/-! ## Relations between values -/

/-- **A relation between values that the moves and all operations keep.** -/
structure Kept (R : A.Value → A.Value → Prop) : Prop where
  newest : R A.newest A.newest
  act (κ : A.Move) {v w : A.Value} : R v w → R (A.act κ v) (A.act κ w)
  combine (h : K) {fields fields' : List (Nat × A.Value)} :
    List.Forall₂ (fun v w => v.1 = w.1 ∧ R v.2 w.2) fields fields' → R (A.combine h fields) (A.combine h fields')

namespace Kept
variable {A} {R : A.Value → A.Value → Prop} (kept : A.Kept R)
include kept

theorem inside {ν ν' : Nat → A.Value} (related : ∀ i, R (ν i) (ν' i)) :
    ∀ n i : Nat, R (A.inside n ν i) (A.inside n ν' i)
  | 0, i => related i
  | _ + 1, 0 => kept.newest
  | n + 1, i + 1 => kept.act A.raise (inside related n i)

mutual
/-- **Related values for the variables give related values for a tree.** -/
theorem eval {ν ν' : Nat → A.Value} (related : ∀ i, R (ν i) (ν' i)) (t : Term K) : R (A.eval ν t) (A.eval ν' t) := by
  match t with
  | .idx i => exact related i
  | .node h fields => exact kept.combine h (evalFields related fields)

theorem evalFields {ν ν' : Nat → A.Value} (related : ∀ i, R (ν i) (ν' i)) (fields : Fields K) :
    List.Forall₂ (fun v w => v.1 = w.1 ∧ R v.2 w.2) (A.evalFields ν fields) (A.evalFields ν' fields) := by
  match fields with
  | .nil => exact .nil
  | .cons n t rest => exact .cons ⟨rfl, eval (kept.inside related n) t⟩ (evalFields related rest)
end
end Kept

/-! ## Substitution -/

theorem inside_shift (c n : Nat) (ν : Nat → A.Value) : ∀ d i : Nat,
    A.inside d ν (if i < c + d then i else i + n) = A.inside d (fun j => ν (if j < c then j else j + n)) i
  | 0, _ => rfl
  | d + 1, 0 => by
      rw [ite_eq_left (show 0 < c + (d + 1) from Nat.succ_pos _)]
      rfl
  | d + 1, i + 1 => by
      refine Eq.trans ?_ (congrArg (A.act A.raise) (inside_shift c n ν d i))
      by_cases small : i < c + d
      · rw [ite_eq_left (show i + 1 < c + (d + 1) from Nat.succ_lt_succ small), ite_eq_left small]
        rfl
      · rw [ite_eq_right (show ¬ i + 1 < c + (d + 1) from fun h => small (Nat.lt_of_succ_lt_succ h)),
          ite_eq_right small, Nat.succ_add]
        rfl

mutual
theorem eval_lift (c n : Nat) (ν : Nat → A.Value) (t : Term K) :
    A.eval ν (Term.lift c n t) = A.eval (fun i => ν (if i < c then i else i + n)) t := by
  match t with
  | .idx i =>
      rw [Term.lift, eval]
      by_cases small : i < c
      · rw [ite_eq_left small, ite_eq_left small, eval]
      · rw [ite_eq_right small, ite_eq_right small, eval]
  | .node h fields => exact congrArg (A.combine h) (evalFields_lift c n ν fields)

theorem evalFields_lift (c n : Nat) (ν : Nat → A.Value) (fields : Fields K) :
    A.evalFields ν (Term.Fields.lift c n fields) =
      A.evalFields (fun i => ν (if i < c then i else i + n)) fields := by
  match fields with
  | .nil => rfl
  | .cons d t rest =>
      refine congrArg₂ (fun v vs => (d, v) :: vs) ?_ (evalFields_lift c n ν rest)
      exact (eval_lift (c + d) n _ t).trans (congrArg (A.eval · t) (funext (A.inside_shift c n ν d)))
end

/-- The value of a tree after its variables made room for `n` new ones. -/
theorem eval_lift_zero (n : Nat) (ν : Nat → A.Value) (t : Term K) :
    A.eval ν (Term.lift 0 n t) = A.eval (fun i => ν (i + n)) t :=
  (A.eval_lift 0 n ν t).trans (congrArg (A.eval · t) (funext fun i => by rw [ite_eq_right (Nat.not_lt_zero i)]))

theorem eval_underBinders (σ : Nat → Term K) (ν : Nat → A.Value) (d i : Nat) :
    A.eval (A.inside d ν) (underBinders d σ i) = A.inside d (fun j => A.eval ν (σ j)) i := by
  by_cases small : i < d
  · rw [underBinders_below σ small, eval]
    exact A.inside_small _ _ small
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + d := ⟨i - d, (Nat.sub_add_cancel (Nat.le_of_not_lt small)).symm⟩
    rw [underBinders_above σ (Nat.le_add_left d j), Nat.add_sub_cancel, eval_lift_zero, inside_large,
      iterate_raise_eval]
    exact congrArg (A.eval · (σ j)) (funext (A.inside_large ν d))

mutual
/-- **The value of a substitution.** -/
theorem eval_substitute (σ : Nat → Term K) (ν : Nat → A.Value) (t : Term K) :
    A.eval ν (Term.substituteMany σ t) = A.eval (fun i => A.eval ν (σ i)) t := by
  match t with
  | .idx i => rw [Term.substituteMany_idx, eval]
  | .node h fields =>
      rw [substitute_node]
      exact congrArg (A.combine h) (evalFields_substitute σ ν fields)

theorem evalFields_substitute (σ : Nat → Term K) (ν : Nat → A.Value) (fields : Fields K) :
    A.evalFields ν (substituteFields σ fields) = A.evalFields (fun i => A.eval ν (σ i)) fields := by
  match fields with
  | .nil => rfl
  | .cons d t rest =>
      rw [substitute_fields_cons]
      refine congrArg₂ (fun v vs => (d, v) :: vs) ?_ (evalFields_substitute σ ν rest)
      exact (eval_substitute _ _ t).trans (congrArg (A.eval · t) (funext (A.eval_underBinders σ ν d)))
end

/-! ## Instances of schemes -/

variable {P N : Type} (operation : P → K) (value : N → (Nat → A.Value) → A.Value)

mutual
/-- **The value of an instance of a scheme.** An unknown has a value for all values of its variables: those of its
arguments, and then those of the surroundings, which are behind `depth` binders. -/
def evalScheme (depth : Nat) (ν : Nat → A.Value) : Term (P ⊕ N) → A.Value
  | .idx i => ν i
  | .node (.inl p) fields => A.combine (operation p) (evalSchemeFields depth ν fields)
  | .node (.inr n) fields => value n (supply (evalArguments depth ν fields) fun i => ν (i + depth))

def evalSchemeFields (depth : Nat) (ν : Nat → A.Value) : Fields (P ⊕ N) → List (Nat × A.Value)
  | .nil => []
  | .cons n t rest => (n, evalScheme (depth + n) (A.inside n ν) t) :: evalSchemeFields depth ν rest

def evalArguments (depth : Nat) (ν : Nat → A.Value) : Fields (P ⊕ N) → List A.Value
  | .nil => []
  | .cons n t rest => evalScheme (depth + n) ν t :: evalArguments depth ν rest
end

theorem supply_supplied (ν : Nat → A.Value) (depth : Nat) : ∀ (arguments : List (Term K)) (i : Nat),
    A.eval ν (supplied depth arguments i) = supply (arguments.map (A.eval ν)) (fun j => ν (j + depth)) i
  | [], i => by
      rw [supplied_above (Nat.zero_le i), eval]
      rfl
  | t :: _, 0 => rfl
  | t :: arguments, i + 1 => by
      have next : supplied depth (t :: arguments) (i + 1) = supplied depth arguments i := by
        rw [supplied, supplied, List.getElem?_cons_succ, List.length_cons, Nat.add_sub_add_right]
      rw [next]
      exact supply_supplied ν depth arguments i

mutual
/-- **The value of an instance is computed from the values of the unknowns.** -/
theorem eval_fill (trees : N → Term K) (depth : Nat) (ν : Nat → A.Value) (t : Term (P ⊕ N)) :
    A.eval ν (fill operation trees depth t) =
      A.evalScheme operation (fun n ν' => A.eval ν' (trees n)) depth ν t := by
  match t with
  | .idx i => rfl
  | .node (.inl p) fields => exact congrArg (A.combine (operation p)) (evalFields_fill trees depth ν fields)
  | .node (.inr n) fields =>
      refine (A.eval_substitute _ ν (trees n)).trans (congrArg (A.eval · (trees n)) (funext fun i => ?_))
      rw [supply_supplied, evalArguments_fill trees depth ν fields]

theorem evalFields_fill (trees : N → Term K) (depth : Nat) (ν : Nat → A.Value) (fields : Fields (P ⊕ N)) :
    A.evalFields ν (fillFields operation trees depth fields) =
      A.evalSchemeFields operation (fun n ν' => A.eval ν' (trees n)) depth ν fields := by
  match fields with
  | .nil => rfl
  | .cons n t rest =>
      exact congrArg₂ (fun v vs => (n, v) :: vs) (eval_fill trees (depth + n) (A.inside n ν) t)
        (evalFields_fill trees depth ν rest)

theorem evalArguments_fill (trees : N → Term K) (depth : Nat) (ν : Nat → A.Value) (fields : Fields (P ⊕ N)) :
    (children (fillFields operation trees depth fields)).map (A.eval ν) =
      A.evalArguments operation (fun n ν' => A.eval ν' (trees n)) depth ν fields := by
  match fields with
  | .nil => rfl
  | .cons n t rest =>
      exact congrArg₂ List.cons (eval_fill trees (depth + n) ν t) (evalArguments_fill trees depth ν rest)
end
end TreeValues

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
