module

meta import MeTTailCore.Tools.ReprMatchers
public import Mettapedia.GSLT.Dynamics.OrderedListFold
public import Mathlib.Data.Rat.Cast.Order

/-!
# Arithmetic for finite inference programs

The source has scalar expressions and compositional rules for evaluating
them. The target visits instructions in order, maintaining a stack. Each
instruction uses a single field operation or comparison. Complete execution
preserves both successful results and division by zero.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference

open Mettapedia.GSLT.Dynamics

inductive Operation
  | add | sub | mul | div | min | max
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.GSLT.Compilation.FiniteInference.Operation

def Operation.execute {R : Type} [Field R] [LinearOrder R] (op : Operation) (left right : R) : Option R :=
  match op with
  | .add => some (left + right)
  | .sub => some (left - right)
  | .mul => some (left * right)
  | .div => if right = 0 then none else some (left / right)
  | .min => some (Min.min left right)
  | .max => some (Max.max left right)

inductive Scalar (R : Type)
  | literal (value : R)
  | apply (op : Operation) (left right : Scalar R)
derive_exposed_repr _root_.Mettapedia.GSLT.Compilation.FiniteInference.Scalar

namespace Scalar

variable {R : Type} [Field R] [LinearOrder R]

def value : Scalar R → Option R
  | .literal x => some x
  | .apply op left right => (value left).bind fun a => (value right).bind (op.execute a)

inductive Evaluates : Scalar R → Option R → Prop where
  | literal (x : R) : Evaluates (.literal x) (some x)
  | apply {op : Operation} {left right : Scalar R} {a b : Option R}
      (leftRule : Evaluates left a) (rightRule : Evaluates right b) :
      Evaluates (.apply op left right) (a.bind fun x => b.bind (op.execute x))

theorem evaluates_iff (expr : Scalar R) (answer : Option R) :
    Evaluates expr answer ↔ value expr = answer := by
  constructor
  · intro e
    induction e with
    | literal => rfl
    | apply _ _ ea eb => simp only [value, ea, eb]
  · intro h
    subst answer
    induction expr with
    | literal x => exact .literal x
    | apply op _ _ ea eb => exact .apply (op := op) ea eb

inductive State (R : Type)
  | ready (expression : Scalar R)
  | result (value : Option R)

inductive Step : State R → State R → Prop where
  | calculate {expr : Scalar R} {answer : Option R} (premise : Evaluates expr answer) :
      Step (.ready expr) (.result answer)

/-- The source theory has a scalar result sort and an expression sort,
with a calculation rule licensed by the evaluation judgment. -/
def theory : GSLT where
  Term := State R
  equations := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  rewrites := Step
  rewrites_resp_left := by
    intro source source' target equal step
    subst source'
    exact ⟨target, step, rfl⟩
  rewrites_resp_right := by
    intro source target target' step equal
    subst target'
    exact step

end Scalar

inductive Instruction (R : Type)
  | push (value : R)
  | apply (op : Operation)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.GSLT.Compilation.FiniteInference.Instruction

namespace Instruction

variable {R : Type} [Field R] [LinearOrder R]

def execute : Option (List R) → Instruction R → Option (List R)
  | some stack, .push value => some (value :: stack)
  | some (right :: left :: stack), .apply op => (op.execute left right).map (· :: stack)
  | _, _ => none

def compile : Scalar R → List (Instruction R)
  | .literal x => [.push x]
  | .apply op left right => compile left ++ compile right ++ [.apply op]

theorem execute_failed (program : List (Instruction R)) :
    program.foldl execute none = none := by
  induction program with
  | nil => rfl
  | cons instruction rest ih => cases instruction <;> exact ih

theorem compile_stack (expression : Scalar R) (stack : List R) :
    (compile expression).foldl execute (some stack) =
      (expression.value).map (· :: stack) := by
  induction expression generalizing stack with
  | literal x => rfl
  | apply op left right leftIH rightIH =>
    simp only [compile, List.foldl_append, leftIH, Scalar.value]
    cases hleft : left.value with
    | none => simp [execute_failed, execute]
    | some a =>
      simp only [Option.map_some, Option.bind, rightIH]
      cases hright : right.value <;> simp [execute]

abbrev target : GSLT :=
  OrderedListFold.theory (execute (R := R))

/-- Observable compiler correspondence. Both the source rule and target
execution account for the successful or failed scalar result. -/
theorem reaches_result_iff (expression : Scalar R) (answer : Option R) :
    Nonempty (target.RewritePath (.active (compile expression) (some []))
      (.done (answer.map (fun value => [value])))) ↔
      Scalar.Step (.ready expression) (.result answer) := by
  constructor
  · rintro ⟨path⟩
    have result := (OrderedListFold.complete_path execute _ _ _ path).1
    rw [compile_stack] at result
    apply Scalar.Step.calculate
    apply (Scalar.evaluates_iff _ _).2
    cases value : expression.value <;> cases answer <;> simp_all
  · intro step
    cases step with
    | calculate evaluates =>
      have path := OrderedListFold.runPath execute (compile expression) (some [])
      rw [compile_stack, (Scalar.evaluates_iff _ _).1 evaluates] at path
      exact ⟨path⟩

end Instruction

namespace Scalar

variable {R : Type} [Field R] [LinearOrder R]

def sum (items : List (Scalar R)) : Scalar R :=
  items.foldr (.apply .add) (.literal 0)

theorem value_sum {items : List (Scalar R)} {values : List R}
    (agrees : items.map value = values.map some) :
    (sum items).value = some values.sum := by
  induction items generalizing values with
  | nil =>
    cases values <;> simp_all [sum, value]
  | cons item rest ih =>
    cases values with
    | nil => simp at agrees
    | cons first others =>
      have parts := List.cons.inj (by simpa only [List.map_cons] using agrees :
        value item :: rest.map value = some first :: others.map some)
      change (value item).bind (fun a => (sum rest).value.bind (Operation.execute .add a)) =
        some ((first :: others).sum)
      rw [parts.1, ih parts.2]
      rfl

end Scalar

end Mettapedia.GSLT.Compilation.FiniteInference
