module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval
public import Mettapedia.Languages.MeTTa.OSLFCore.MinimalOps

/-!
# HE's grounded integer table, as the model has it and as HE computes it

HE's grounded operations are a relation in the specification (`Spec.Eval.GroundedDispatch`). Two
instances are compared here.

* **The model's table** (`heOutcome`, `heDispatch`): the tree's HE source programs instantiate
  integer arithmetic from `OSLFCore.executeGroundedOp`, with a success carrying no bindings and
  `incorrectArgument` when the operation has no value (`HERangeSourceProgram.dispatch`,
  `TypedSquareSource.multiplication`). Its integers have no width, its `/` and `%` are Lean's `ediv`
  and `emod`, and it has no `==` on symbols.
* **HE's table** (`measuredOutcome`, `measuredDispatch`): the integer and Boolean operations of
  HE's standard library, operation by operation. Integers are 64-bit and a result that does not
  fit is the runtime error `IntegerOverflow`; `/` and `%` truncate toward zero (`Int.tdiv`,
  `Int.tmod`); a zero divisor is the runtime error `DivisionByZero`; `/` on anything but two numbers
  is a runtime error, while the other operations decline (`incorrectArgument`, after which HE's
  machine returns the call itself); `==` compares any two atoms; `not`, `and`, `or`, `xor` act on
  Booleans. The machine turns a runtime error `m` into the answer `(Error call m)`
  (`Completed.NativeOutcomeRel.runtimeError`). HE's floats are not modelled: the grounded values of
  the tree have no float.

## Results

* `measured_outcome_exact`, `measured_agrees`: on `+ - * < <= > >=` with two integers whose result
  fits in 64 bits, the tables give the same outcome.
* `division_agrees`, `modulo_agrees`: on `/` and `%` with a non-negative dividend and a positive
  divisor, they agree.
* `tables_part`: where they part, each with its smallest call: `(/ -7 2)` (`-3` against `-4`),
  `(% -7 2)` (`-1` against `1`), `(/ 7 0)` and `(% 7 0)` (`DivisionByZero` against no value),
  `(+ 9223372036854775807 1)` (`IntegerOverflow` against `2^63`), `(== a a)` (`True` against no
  value), `(/ a 2)` (a runtime error against no value).
* `division_truncates`: HE's `(/ 7 2)` is `3`, `(/ -7 2)` is `-3` and `(/ 7 -2)` is `-3`.
* `not_in_measured`, `cons_not_measured`: `not` is an operation of HE's table and not of the
  model's; `cons` is no grounded operation of HE.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.HE.GroundedIntegerTables

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue executeGroundedOp)
open Mettapedia.Languages.MeTTa.HE (Bindings GroundedResult)

/-! ## The model's table -/

/-- The names `OSLFCore.executeGroundedOp` executes on integers. -/
def heIntegerNames : List String := ["+", "-", "*", "/", "%", "<", "<=", ">", ">=", "=="]

/-- **The model's outcome** of a grounded call: the value of `OSLFCore.executeGroundedOp` as one
success without bindings, or `incorrectArgument` when it has none. -/
def heOutcome (operator : Atom) (arguments : List Atom) : GroundedResult :=
  match executeGroundedOp operator arguments with
  | some value => .ok [(value, Bindings.empty)]
  | none => .incorrectArgument

/-- **The model's grounded dispatch for integer operations**, as the tree's HE source programs
instantiate it from `OSLFCore.executeGroundedOp`. It agrees with HE's table on integer results
that fit in 64 bits (`measured_agrees`) and parts from it at `tables_part`. -/
def heDispatch : Spec.Eval.GroundedDispatch where
  executable operator := ∃ name, operator = .symbol name ∧ name ∈ heIntegerNames
  outcome operator arguments outcome := outcome = heOutcome operator arguments

/-- The integer operations compared. -/
inductive IntOp : String → Prop
  | plus : IntOp "+"
  | minus : IntOp "-"
  | times : IntOp "*"
  | less : IntOp "<"
  | lessEqual : IntOp "<="
  | greater : IntOp ">"
  | greaterEqual : IntOp ">="

/-- The value both tables give an integer operation. -/
def intValue : String → Int → Int → Atom
  | "+", a, b => .grounded (.int (a + b))
  | "-", a, b => .grounded (.int (a - b))
  | "*", a, b => .grounded (.int (a * b))
  | "<", a, b => .grounded (.bool (decide (a < b)))
  | "<=", a, b => .grounded (.bool (decide (a ≤ b)))
  | ">", a, b => .grounded (.bool (decide (b < a)))
  | ">=", a, b => .grounded (.bool (decide (b ≤ a)))
  | _, _, _ => .symbol "unknown"

/-- An integer argument. -/
abbrev num (n : Int) : Atom := .grounded (.int n)

theorem he_int_op {op : String} (known : IntOp op) (a b : Int) :
    executeGroundedOp (.symbol op) [num a, num b] = some (intValue op a b) := by
  cases known <;> rfl

/-- **The model's outcome of an integer operation is exactly one success with the shared value**,
for every pair of integers: the model's integers have no width. -/
theorem he_outcome_exact {op : String} (known : IntOp op) (a b : Int) (outcome : GroundedResult) :
    heDispatch.outcome (.symbol op) [num a, num b] outcome ↔
      outcome = .ok [(intValue op a b, Bindings.empty)] := by
  change outcome = heOutcome (.symbol op) [num a, num b] ↔ _
  rw [heOutcome, he_int_op known a b]

theorem he_executable {op : String} (known : IntOp op) : heDispatch.executable (.symbol op) := by
  cases known <;> exact ⟨_, rfl, by decide⟩

theorem intValue_data {op : String} (known : IntOp op) (a b : Int) :
    ∃ value : GroundedValue, intValue op a b = .grounded value := by
  cases known <;> exact ⟨_, rfl⟩

/-! ## HE's table -/

/-- The least integer HE stores (`i64::MIN`). -/
def i64Min : Int := -9223372036854775808

/-- The greatest integer HE stores (`i64::MAX`). -/
def i64Max : Int := 9223372036854775807

/-- An integer HE can store. -/
def Fits (n : Int) : Prop := i64Min ≤ n ∧ n ≤ i64Max

instance (n : Int) : Decidable (Fits n) := inferInstanceAs (Decidable (_ ∧ _))

/-- HE's checked integer result: the value when it fits, otherwise the runtime error
`IntegerOverflow`. -/
def checkedResult (n : Int) : GroundedResult :=
  if Fits n then .ok [(num n, Bindings.empty)] else .runtimeError "IntegerOverflow"

/-- A Boolean result. -/
def boolResult (value : Bool) : GroundedResult := .ok [(.grounded (.bool value), Bindings.empty)]

/-- **HE's outcome of a grounded call** for its integer and Boolean operations. -/
def measuredOutcome : Atom → List Atom → GroundedResult
  | .symbol "+", [.grounded (.int a), .grounded (.int b)] => checkedResult (a + b)
  | .symbol "-", [.grounded (.int a), .grounded (.int b)] => checkedResult (a - b)
  | .symbol "*", [.grounded (.int a), .grounded (.int b)] => checkedResult (a * b)
  | .symbol "/", [.grounded (.int a), .grounded (.int b)] =>
      if b = 0 then .runtimeError "DivisionByZero" else checkedResult (a.tdiv b)
  | .symbol "/", _ => .runtimeError "Divide expects two numbers: dividend and divisor"
  | .symbol "%", [.grounded (.int a), .grounded (.int b)] =>
      if b = 0 then .runtimeError "DivisionByZero" else .ok [(num (a.tmod b), Bindings.empty)]
  | .symbol "<", [.grounded (.int a), .grounded (.int b)] => boolResult (decide (a < b))
  | .symbol "<=", [.grounded (.int a), .grounded (.int b)] => boolResult (decide (a ≤ b))
  | .symbol ">", [.grounded (.int a), .grounded (.int b)] => boolResult (decide (b < a))
  | .symbol ">=", [.grounded (.int a), .grounded (.int b)] => boolResult (decide (b ≤ a))
  | .symbol "==", [left, right] => boolResult (decide (left = right))
  | .symbol "not", [.grounded (.bool value)] => boolResult (!value)
  | .symbol "and", [.grounded (.bool left), .grounded (.bool right)] => boolResult (left && right)
  | .symbol "or", [.grounded (.bool left), .grounded (.bool right)] => boolResult (left || right)
  | .symbol "xor", [.grounded (.bool left), .grounded (.bool right)] => boolResult (left ^^ right)
  | _, _ => .incorrectArgument

/-- The names of HE's integer and Boolean operations. -/
def measuredNames : List String :=
  ["+", "-", "*", "/", "%", "<", "<=", ">", ">=", "==", "not", "and", "or", "xor"]

/-- **HE's grounded dispatch for its integer and Boolean operations.** -/
def measuredDispatch : Spec.Eval.GroundedDispatch where
  executable operator := ∃ name, operator = .symbol name ∧ name ∈ measuredNames
  outcome operator arguments outcome := outcome = measuredOutcome operator arguments

theorem measuredDispatch_minimal : measuredDispatch.minimal = none := rfl

theorem measured_executable_iff (name : String) :
    measuredDispatch.executable (.symbol name) ↔ name ∈ measuredNames := by
  constructor
  · rintro ⟨other, same, member⟩
    cases same
    exact member
  · intro member
    exact ⟨name, rfl, member⟩

/-- **HE's outcome of an integer operation whose result fits** is exactly one success with the
shared value. -/
theorem measured_outcome_exact {op : String} (known : IntOp op) (a b : Int)
    (fits : ∀ n, intValue op a b = num n → Fits n) (outcome : GroundedResult) :
    measuredDispatch.outcome (.symbol op) [num a, num b] outcome ↔
      outcome = .ok [(intValue op a b, Bindings.empty)] := by
  change outcome = measuredOutcome (.symbol op) [num a, num b] ↔ _
  cases known with
  | plus =>
      have inRange := fits (a + b) rfl
      simp [measuredOutcome, checkedResult, inRange, intValue]
  | minus =>
      have inRange := fits (a - b) rfl
      simp [measuredOutcome, checkedResult, inRange, intValue]
  | times =>
      have inRange := fits (a * b) rfl
      simp [measuredOutcome, checkedResult, inRange, intValue]
  | less => simp [measuredOutcome, boolResult, intValue]
  | lessEqual => simp [measuredOutcome, boolResult, intValue]
  | greater => simp [measuredOutcome, boolResult, intValue]
  | greaterEqual => simp [measuredOutcome, boolResult, intValue]

/-- **The tables agree on integer results that fit.** -/
theorem measured_agrees {op : String} (known : IntOp op) (a b : Int)
    (fits : ∀ n, intValue op a b = num n → Fits n) :
    measuredOutcome (.symbol op) [num a, num b] = heOutcome (.symbol op) [num a, num b] := by
  have measured := (measured_outcome_exact known a b fits
    (measuredOutcome (.symbol op) [num a, num b])).mp rfl
  rw [measured, heOutcome, he_int_op known a b]

/-- **The tables agree on `/` with a non-negative dividend that fits and a positive divisor.** -/
theorem division_agrees {a b : Int} (nonneg : 0 ≤ a) (fits : a ≤ i64Max) (positive : 0 < b) :
    measuredOutcome (.symbol "/") [num a, num b] = heOutcome (.symbol "/") [num a, num b] ∧
      heOutcome (.symbol "/") [num a, num b] = .ok [(num (a / b), Bindings.empty)] := by
  have nonzero : b ≠ 0 := Int.ne_of_gt positive
  have quotientFits : Fits (a / b) := by
    refine ⟨?_, ?_⟩
    · exact Int.le_trans (by decide) (Int.ediv_nonneg nonneg (Int.le_of_lt positive))
    · exact Int.le_trans (Int.ediv_le_self b nonneg) fits
  have model : heOutcome (.symbol "/") [num a, num b] = .ok [(num (a / b), Bindings.empty)] := by
    simp [heOutcome, executeGroundedOp,
      Mettapedia.Languages.MeTTa.OSLFCore.GroundedType.execute, nonzero]
  refine ⟨?_, model⟩
  rw [model]
  simp [measuredOutcome, nonzero, checkedResult, Int.tdiv_eq_ediv_of_nonneg nonneg, quotientFits]

/-- **The tables agree on `%` with a non-negative dividend and a positive divisor.** -/
theorem modulo_agrees {a b : Int} (nonneg : 0 ≤ a) (positive : 0 < b) :
    measuredOutcome (.symbol "%") [num a, num b] = heOutcome (.symbol "%") [num a, num b] := by
  have nonzero : b ≠ 0 := Int.ne_of_gt positive
  simp [measuredOutcome, heOutcome, executeGroundedOp,
    Mettapedia.Languages.MeTTa.OSLFCore.GroundedType.execute, nonzero,
    Int.tmod_eq_emod_of_nonneg nonneg]

/-- **Where the tables part**, each with its smallest call: truncation against `ediv` and `emod`,
runtime errors against no value, `IntegerOverflow` against an unbounded sum, `==` on symbols, and
`/` on a symbol. -/
theorem tables_part :
    (measuredOutcome (.symbol "/") [num (-7), num 2] = .ok [(num (-3), Bindings.empty)] ∧
      heOutcome (.symbol "/") [num (-7), num 2] = .ok [(num (-4), Bindings.empty)]) ∧
    (measuredOutcome (.symbol "%") [num (-7), num 2] = .ok [(num (-1), Bindings.empty)] ∧
      heOutcome (.symbol "%") [num (-7), num 2] = .ok [(num 1, Bindings.empty)]) ∧
    (measuredOutcome (.symbol "/") [num 7, num 0] = .runtimeError "DivisionByZero" ∧
      heOutcome (.symbol "/") [num 7, num 0] = .incorrectArgument) ∧
    (measuredOutcome (.symbol "%") [num 7, num 0] = .runtimeError "DivisionByZero" ∧
      heOutcome (.symbol "%") [num 7, num 0] = .incorrectArgument) ∧
    (measuredOutcome (.symbol "+") [num 9223372036854775807, num 1] =
        .runtimeError "IntegerOverflow" ∧
      heOutcome (.symbol "+") [num 9223372036854775807, num 1] =
        .ok [(num 9223372036854775808, Bindings.empty)]) ∧
    (measuredOutcome (.symbol "==") [.symbol "a", .symbol "a"] =
        .ok [(.grounded (.bool true), Bindings.empty)] ∧
      heOutcome (.symbol "==") [.symbol "a", .symbol "a"] = .incorrectArgument) ∧
    (measuredOutcome (.symbol "/") [.symbol "a", num 2] =
        .runtimeError "Divide expects two numbers: dividend and divisor" ∧
      heOutcome (.symbol "/") [.symbol "a", num 2] = .incorrectArgument) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

/-- **HE's division truncates toward zero**: `(/ 7 2)` is `3` and `(/ -7 2)` is `-3`. -/
theorem division_truncates :
    measuredOutcome (.symbol "/") [num 7, num 2] = .ok [(num 3, Bindings.empty)] ∧
    measuredOutcome (.symbol "/") [num (-7), num 2] = .ok [(num (-3), Bindings.empty)] ∧
    measuredOutcome (.symbol "/") [num 7, num (-2)] = .ok [(num (-3), Bindings.empty)] :=
  ⟨by decide, by decide, by decide⟩

/-- **`not` is a grounded operation of HE, not of the model's table**; on a Boolean it answers, on a
symbol it declines. -/
theorem not_in_measured :
    measuredDispatch.executable (.symbol "not") ∧ ¬ heDispatch.executable (.symbol "not") ∧
      measuredOutcome (.symbol "not") [.grounded (.bool true)] =
        .ok [(.grounded (.bool false), Bindings.empty)] ∧
      measuredOutcome (.symbol "not") [.symbol "Yes"] = .incorrectArgument := by
  refine ⟨⟨"not", rfl, by decide⟩, ?_, rfl, rfl⟩
  rintro ⟨name, same, member⟩
  cases same
  revert member
  decide

/-- **`cons` is no grounded operation of HE.** -/
theorem cons_not_measured : ¬ measuredDispatch.executable (.symbol "cons") := by
  rintro ⟨name, same, member⟩
  cases same
  revert member
  decide

end Mettapedia.Languages.MeTTa.HE.GroundedIntegerTables
