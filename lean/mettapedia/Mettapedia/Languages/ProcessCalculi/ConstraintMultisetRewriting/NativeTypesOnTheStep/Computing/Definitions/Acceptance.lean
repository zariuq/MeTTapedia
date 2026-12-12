module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.Computing.Definitions.Development
import Mettapedia.Tools.KernelReflexivity
meta import Mettapedia.Tools.KernelReflexivity
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.Computing.Definitions.Development
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-!
# The acceptance table, by kernel evaluation and the generic theorem

Each verdict is a theorem by `decide +kernel`, at the budget written beside it; what it means is the
generic theorem (`qualify_function`, `qualify_closed`, `qualify_open`, `Checked.guarantee`) applied
to it, with no proof about the particular definition. `append`'s verdict is assembled from its
components at the same budget (`qualify_of_components`), one kernel evaluation each: evaluated whole,
it runs out of the kernel's time limit where its `cons` row compares two computed normal forms, so each
side's normal form is a theorem of its own (`append_cons_left`, `append_cons_right`).

| definition | budget | verdict | meaning |
|---|---|---|---|
| addition by rows (`addDef`) | 16 | function, closed | `addTerm` typed at `num → num → num`, both rows conversions |
| `append` on the package's addition (`appendDef`) | 24 | function, closed | its compiled term typed at its type, both rows conversions |
| `head` on a successor length (`headDef`) | 16 | function, open | typed over its own name; the cons row a conversion; at length zero the call is the stuck call |
| the interpreter's literal row (`evalDef`) | 24 | function, open | typed over its own name; the literal row a conversion; at `succ k` the call is the stuck call |
| `map` with a function argument (`mapDef`) | 24 | function, closed | typed, both rows conversions |
| `append xs ys = xs` (`keepDef`) | 16 | refused, row 0 | the row checker's proved refusal, for every settler |
| two rows for `zero` (`overlapDef`) | 16 | not decided: outside the class | rows typed, but no one method per case |
| recursion not on the predecessor (`loopDef`) | 16 | not decided: outside the class | the call is no call of the hypothesis |
| a type that mentions the vector (`selfDef`) | 32 | not decided: rows | the naive compilation is not certified either (`self_naive_not_certified`) |
| addition by rows at budget 0 | 0 | not decided: rows | a budget that runs out decides nothing |

The two-step development (addition by rows, `append` on it, `concat3` on both) is in
`OnDefinitions`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
namespace NativeTypesOnTheStep.Computing.Definitions

open Mettapedia.TypeTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation TypedEquality TypedEquality.Normalization
open ProgrammingOnTheStep.IndexedFamilies.Eliminator (pkg level1)
open TowerVectorsModel (numC vecC addC)
open Vectors (numRecAt vecNormalize)
open Vectors.Checker (Row appendDef headDef evalDef keepDef nilRow consRow)

/-! ## A verdict from its components -/

/-- **A row converts when its two sides normalize to one term.** -/
theorem rowConverts_of_normal {fuel b : Nat} {c : Tower.Tm b} {r : Row} {slots : List Slot}
    {case : Bool} {v : Tower.Tm (b + r.vars)}
    (left : (lhs b c r slots case).bind (vecNormalize level1 fuel) = some v)
    (right : vecNormalize level1 fuel (rhs b c r slots case) = some v) :
    rowConverts fuel b c r slots case = true := by
  unfold rowConverts
  cases sides : lhs b c r slots case with
  | none => simp [sides] at left
  | some l =>
      simp only [sides, Option.bind_some] at left
      simp [joins, left, right]

/-- **The function verdict from its components at one budget**, the converse of `qualify_checked`. -/
theorem qualify_of_components {fuel b : Nat} {d : Vectors.Checker.Definition} {c : Tower.Tm b}
    (base : b = baseOf d) (admitted : Vectors.Checker.checkDefinition fuel d = .admitted)
    (compiled : compile b d = some c)
    (typed : (typed? fuel (baseCtx d b) c (liftClosed d.type)).isSome = true)
    (converts : rowsConvert fuel b d c = true) (stuck : stuckConvert fuel b d c = true) :
    qualify fuel d = .function (covers d) := by
  subst base
  unfold qualify
  simp [admitted, compiled, typed, converts, stuck]

/-! ## `append`, component by component -/

/-- The compiled `append`: `λ A n. num-rec P (λ m xs ys. ys) (λ k ih m xs ys. pair (fst xs)
(ih m (snd xs) ys)) n`, `P = λ n. Π (m : num) (xs : vec A n) (ys : vec A m). vec A (add n m)`. -/
def appendTerm : Tower.Tm 0 :=
  .lam (.lam (numRecAt
    (.lam (.pi numC (.pi (vecC (.var 3) (.var 1)) (.pi (vecC (.var 4) (.var 1))
      (vecC (.var 5) (addC (.var 3) (.var 2)))))))
    (.lam (.lam (.lam (.var 0))))
    (.lam (.lam (.lam (.lam (.lam (.pair (.fst (.var 1))
      (.app (.app (.app (.var 3) (.var 2)) (.snd (.var 1))) (.var 0))))))))
    (.var 0)))

theorem append_compiles : compile 0 appendDef = some appendTerm := by kernel_reflexivity

theorem append_base : 0 = baseOf appendDef := by kernel_reflexivity

theorem append_covers : covers appendDef = true := by kernel_reflexivity

theorem append_rows_admitted : Vectors.Checker.checkDefinition 24 appendDef = .admitted := by
  kernel_reflexivity

theorem append_typed_certified :
    (typed? 24 (baseCtx appendDef 0) appendTerm (liftClosed appendDef.type)).isSome = true := by
  decide +kernel

theorem append_stuck : stuckConvert 24 0 appendDef appendTerm = true := by kernel_reflexivity

/-- The `nil` row's slots: `A`, the call index, `m`, `ys`. -/
def appendNilSlots : List Slot := [.param 0, .index, .param 2, .param 4]

/-- The `cons` row's slots: `A`, the call index, `m`, the predecessor `k`, the head and the tail of
`xs`, `ys`. -/
def appendConsSlots : List Slot := [.param 0, .index, .param 2, .pred, .head 3, .tail 3, .param 4]

theorem append_shapes :
    shapesOf appendDef = some [(nilRow, false, appendNilSlots), (consRow, true, appendConsSlots)] :=
  by rfl

theorem append_nil_converts : rowConverts 24 0 appendTerm nilRow appendNilSlots false = true := by
  kernel_reflexivity

/-- **The `cons` row's two sides meet** at `pair a (num-rec P (λ m xs ys. ys) S k m v ys)`, over the
row's variables (`A` is variable 6, `k` 3, `m` 4, `a` 2, `v` 1, `ys` 0). -/
def appendConsNormal : Tower.Tm 7 :=
  .pair (.var 2) (spine (numRecAt
      (.lam (.pi numC (.pi (vecC (.var 8) (.var 1)) (.pi (vecC (.var 9) (.var 1))
        (vecC (.var 10) (addC (.var 3) (.var 2)))))))
      (.lam (.lam (.lam (.var 0))))
      (.lam (.lam (.lam (.lam (.lam (.pair (.fst (.var 1))
        (.app (.app (.app (.var 3) (.var 2)) (.snd (.var 1))) (.var 0))))))))
      (.var 3))
    [.var 4, .var 1, .var 0])

theorem append_cons_left :
    ((lhs 0 appendTerm consRow appendConsSlots true).bind (vecNormalize level1 24) :
      Option (Tower.Tm 7)) = some appendConsNormal := by
  decide +kernel

theorem append_cons_right :
    (vecNormalize level1 24 (rhs 0 appendTerm consRow appendConsSlots true) : Option (Tower.Tm 7)) =
      some appendConsNormal := by
  kernel_reflexivity

theorem append_rows_convert : rowsConvert 24 0 appendDef appendTerm = true := by
  unfold rowsConvert
  rw [append_shapes]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨append_nil_converts, rowConverts_of_normal append_cons_left append_cons_right⟩

/-! ## The verdicts -/

/-- **Addition by rows is a closed function.** -/
theorem add_verdict : qualify 16 addDef = .function true := by kernel_reflexivity

/-- **`append` is a closed function**, from its components. -/
theorem append_verdict : qualify 24 appendDef = .function true := by
  have verdict := qualify_of_components append_base append_rows_admitted append_compiles
    append_typed_certified append_rows_convert append_stuck
  rwa [append_covers] at verdict

/-- **`head` is a function over its own name**: its rows do not cover. -/
theorem head_verdict : qualify 16 headDef = .function false := by kernel_reflexivity

/-- **The interpreter's literal row is a function over its own name.** -/
theorem eval_verdict : qualify 24 evalDef = .function false := by kernel_reflexivity

/-- **`map` is a closed function.** -/
theorem map_verdict : qualify 24 mapDef = .function true := by kernel_reflexivity

/-- **The shape HE lets through is refused**, at its only row. -/
theorem keep_verdict : qualify 16 keepDef = .refused 0 := by kernel_reflexivity

/-- **Overlapping rows are outside the class.** -/
theorem overlap_verdict : qualify 16 overlapDef = .undecided .outside := by kernel_reflexivity

/-- **Recursion not on the predecessor is outside the class.** -/
theorem loop_verdict : qualify 16 loopDef = .undecided .outside := by kernel_reflexivity

/-- **A declared type mentioning the vector is not decided by the rows.** -/
theorem self_verdict : qualify 32 selfDef = .undecided .rows := by kernel_reflexivity

/-- **A budget that runs out decides nothing.** -/
theorem add_budget : qualify 0 addDef = .undecided .rows := by kernel_reflexivity

/-- **The naive compilation of `self` is not certified**: its `nil` method answers `refl nil` where the
vector is a variable of `vec A zero`, and the checker finds no typing at budget 64. -/
theorem self_naive_not_certified :
    (compile 0 selfDef).map (fun c => (typed? 64 .nil c (liftClosed selfDef.type)).isSome) = some false := by
  decide +kernel

/-! ## What the verdicts mean, by the generic theorem -/

/-- **The compiled addition is typed at addition's declared type.** -/
theorem addTerm_typed : Typed pkg .nil addTerm (liftClosed addDef.type) := by
  obtain ⟨c, checked⟩ := qualify_closed add_verdict
  obtain rfl : c = addTerm := Option.some.inj (checked.compiled.symm.trans add_compiles)
  exact checked.guarantee.1

/-- **Addition's rows hold as conversions at every instance**, by the generic theorem. -/
theorem add_rows : ∃ c, compile 0 addDef = some c ∧ Checked addDef 0 c := by
  obtain ⟨c, checked⟩ := qualify_closed add_verdict
  exact ⟨c, checked.compiled, checked⟩

/-- **`append`, `map`: closed checked functions.** -/
theorem append_checked : ∃ c, Checked appendDef 0 c := qualify_closed append_verdict

theorem map_checked : ∃ c, Checked mapDef 0 c := qualify_closed map_verdict

/-- **`head`, the literal row: checked functions over their own name.** -/
theorem head_checked : ∃ c, Checked headDef 1 c := qualify_open head_verdict

theorem eval_checked : ∃ c, Checked evalDef 1 c := qualify_open eval_verdict

/-- **The refusal is the row checker's.** -/
theorem keep_refused_by_rows : Vectors.Checker.checkDefinition 16 keepDef = .refused 0 :=
  qualify_refused keep_verdict

end NativeTypesOnTheStep.Computing.Definitions

#print axioms NativeTypesOnTheStep.Computing.Definitions.rowConverts_of_normal
#print axioms NativeTypesOnTheStep.Computing.Definitions.qualify_of_components
#print axioms NativeTypesOnTheStep.Computing.Definitions.append_rows_convert
#print axioms NativeTypesOnTheStep.Computing.Definitions.add_verdict
#print axioms NativeTypesOnTheStep.Computing.Definitions.append_verdict
#print axioms NativeTypesOnTheStep.Computing.Definitions.head_verdict
#print axioms NativeTypesOnTheStep.Computing.Definitions.eval_verdict
#print axioms NativeTypesOnTheStep.Computing.Definitions.map_verdict
#print axioms NativeTypesOnTheStep.Computing.Definitions.keep_verdict
#print axioms NativeTypesOnTheStep.Computing.Definitions.overlap_verdict
#print axioms NativeTypesOnTheStep.Computing.Definitions.loop_verdict
#print axioms NativeTypesOnTheStep.Computing.Definitions.self_verdict
#print axioms NativeTypesOnTheStep.Computing.Definitions.add_budget
#print axioms NativeTypesOnTheStep.Computing.Definitions.self_naive_not_certified
#print axioms NativeTypesOnTheStep.Computing.Definitions.addTerm_typed
#print axioms NativeTypesOnTheStep.Computing.Definitions.add_rows
#print axioms NativeTypesOnTheStep.Computing.Definitions.append_checked
#print axioms NativeTypesOnTheStep.Computing.Definitions.map_checked
#print axioms NativeTypesOnTheStep.Computing.Definitions.head_checked
#print axioms NativeTypesOnTheStep.Computing.Definitions.eval_checked
#print axioms NativeTypesOnTheStep.Computing.Definitions.keep_refused_by_rows

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
