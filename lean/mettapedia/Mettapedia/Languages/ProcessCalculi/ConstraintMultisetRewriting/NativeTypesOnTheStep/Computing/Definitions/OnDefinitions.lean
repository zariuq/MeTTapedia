module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.Computing.Definitions.Acceptance
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.Computing.Definitions.Acceptance
import all Mathlib.Data.Multiset.Defs
/-!
# Definitions on definitions: append on the addition by rows

A checked function is a term of the package, so the checker runs over a later definition that uses it
with nothing generalized: the package, the row checker and the validation are the same.

* **Step one**: addition by rows is a closed function (`add_verdict`), exported as `addExport`.
* **Step two**: `append`, its declared type `vec A (add n m)` written with the exported addition, is a
  closed function (`appendR_checked`). Its `cons` row is typed because addition's own `succ` row
  computes in the type: `vec A (add (succ k) m)` and `Σ A (vec A (add k m))` convert
  (`appendR_type_computes`).
* **Step three**, `double` on this `append`, is in `OnDefinitionsDouble`.

Steps two and three are checked **component by component** (`Checked`), one kernel evaluation per
component, each with its own budget: one evaluation of a whole verdict exceeds the memory the gate
allows. Step two's rows are checked row by row, the `cons` row's two sides normalized one theorem
each (`appendR_cons_left`, `appendR_cons_right`). The guarantee is the same generic theorem
(`Checked.guarantee`).

| definition | rows admitted | compiled | typed | rows convert |
|---|---|---|---|---|
| `append` on addition by rows | budget 32 | `appendR_compiles` | budget 40 | budget 24 |
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
namespace NativeTypesOnTheStep.Computing.Definitions

open Mettapedia.TypeTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation TypedEquality TypedEquality.Normalization
open TowerVectorsModel (U0 numC zeroC succC ttC vecC)
open ProgrammingOnTheStep.IndexedFamilies.Eliminator (pkg level1)
open Vectors (numRecAt vecNormalize)
open Vectors.Checker (nilRow consRow)

theorem appendR_rows_admitted : Vectors.Checker.checkDefinition 32 appendRDef = .admitted := by
  decide +kernel

theorem appendR_typed_certified :
    (typed? 40 (baseCtx appendRDef 0) appendRTerm (liftClosed appendRDef.type)).isSome = true := by
  decide +kernel

theorem appendR_shapes :
    shapesOf appendRDef = some [(nilRow, false, appendNilSlots), (consRow, true, appendConsSlots)] :=
  by rfl

theorem appendR_nil_converts : rowConverts 24 0 appendRTerm nilRow appendNilSlots false = true := by
  decide +kernel

/-- **The `cons` row's two sides meet** at `pair a (num-rec P (λ m xs ys. ys) S k m v ys)`, where the
addition in `P` is the addition by rows at the variable `n`, as `num-rec` stuck on it. -/
def appendRConsNormal : Tower.Tm 7 :=
  .pair (.var 2) (spine (numRecAt
      (.lam (.pi numC (.pi (vecC (.var 8) (.var 1)) (.pi (vecC (.var 9) (.var 1))
        (vecC (.var 10) (spine (numRecAt (.lam (.pi numC numC)) (.lam (.var 0))
          (.lam (.lam (.lam (succC (.app (.var 1) (.var 0)))))) (.var 3)) [.var 2]))))))
      (.lam (.lam (.lam (.var 0))))
      (.lam (.lam (.lam (.lam (.lam (.pair (.fst (.var 1))
        (.app (.app (.app (.var 3) (.var 2)) (.snd (.var 1))) (.var 0))))))))
      (.var 3))
    [.var 4, .var 1, .var 0])

theorem appendR_cons_left :
    ((lhs 0 appendRTerm consRow appendConsSlots true).bind (vecNormalize level1 24) :
      Option (Tower.Tm 7)) = some appendRConsNormal := by
  decide +kernel

theorem appendR_cons_right :
    (vecNormalize level1 24 (rhs 0 appendRTerm consRow appendConsSlots true) : Option (Tower.Tm 7)) =
      some appendRConsNormal := by
  decide +kernel

theorem appendR_rows_convert : rowsConvert 24 0 appendRDef appendRTerm = true := by
  unfold rowsConvert
  rw [appendR_shapes]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨appendR_nil_converts, rowConverts_of_normal appendR_cons_left appendR_cons_right⟩

theorem appendR_stuck : stuckConvert 0 0 appendRDef appendRTerm = true := by decide +kernel

/-- **`append` on the addition by rows is a closed checked function.** -/
theorem appendR_checked : Checked appendRDef 0 appendRTerm :=
  ⟨appendR_covers.symm, ⟨32, appendR_rows_admitted⟩, appendR_compiles, ⟨40, appendR_typed_certified⟩,
    ⟨24, appendR_rows_convert⟩, ⟨0, appendR_stuck⟩⟩

/-- **Its compiled term is typed at its declared type**, which mentions the addition by rows. -/
theorem appendRTerm_typed : Typed pkg .nil appendRTerm (liftClosed appendRDef.type) :=
  appendR_checked.guarantee.1

/-- **The addition by rows computes in the type of `append`'s `cons` row**:
`vec A (add (succ k) m)` and `Σ A (vec A (add k m))` convert, over `A, k, m`. -/
theorem appendR_type_computes :
    Conv pkg.headEq
      (vecC (.var 2) (spine (liftClosed addExport) [succC (.var 1), .var 0]) : Tower.Tm 3)
      (.sigma (.var 2) (vecC (.var 3) (spine (liftClosed addExport) [.var 2, .var 1]))) pkg.computation :=
  joins_conv (fuel := 24) (by decide +kernel)

end NativeTypesOnTheStep.Computing.Definitions

#print axioms NativeTypesOnTheStep.Computing.Definitions.appendR_rows_admitted
#print axioms NativeTypesOnTheStep.Computing.Definitions.appendR_typed_certified
#print axioms NativeTypesOnTheStep.Computing.Definitions.appendR_rows_convert
#print axioms NativeTypesOnTheStep.Computing.Definitions.appendR_stuck
#print axioms NativeTypesOnTheStep.Computing.Definitions.appendR_checked
#print axioms NativeTypesOnTheStep.Computing.Definitions.appendRTerm_typed
#print axioms NativeTypesOnTheStep.Computing.Definitions.appendR_type_computes

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
