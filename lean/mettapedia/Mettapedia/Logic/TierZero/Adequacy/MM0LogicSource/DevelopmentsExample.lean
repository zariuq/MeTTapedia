module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Developments
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable

/-!
# A definition in the small table

The table of `SmallTable` with the definition `def Every: wff = all .x (P x);`. Its body has a dummy variable.

* The definition adds nothing (`every_adds_nothing`, an instance of `library_adds_nothing`). So `G` is not provable from
  `all x p` with the definition either (`schematic_not_provable_with_every`).
* **Without renaming of bound variables a definition can add something** (`definition_adds_something`). With the
  definition the kernel of MM0 derives `G` from `all x (P x)`: this converts to `Every`, and `Every` to `all y (P y)`.
  Without the definition it does not derive `G`, because no axiom of the table says that `all x (P x)` implies
  `all y (P y)`. So the theorems on libraries hold for `Provable` and not for `Derives`, which has no renaming.
* MM0 refuses a definition that mentions itself, a body of another sort, and a body that mentions a dummy variable
  outside a binder (`refused`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory Kernel.Derives)

/-- The defined formula. -/
abbrev Every : Preterm := .term 4

/-- `def Every: wff = all .x (P x);` -/
abbrev every : Admission := .definition 4 ⟨[], wff, ∅⟩ ⟨[nat], all 0 (P (.var 0))⟩

/-- The table with this definition. -/
def larger : Kernel.Theory := every.insert table

/-- **MM0 admits the definition.** -/
theorem every_admitted : Theory.Step table every larger := (Theory.step_eq_some_iff _ _ _).mp (by kernel_reflexivity)

/-- MM0 refuses `def loop: wff = loop;`, `def wrong {x: nat}: wff = x;` and `def open: wff = P .x;`. -/
theorem refused : Theory.step? table (.definition 4 ⟨[], wff, ∅⟩ ⟨[], .term 4⟩) = none ∧
    Theory.step? table (.definition 4 ⟨[.bound nat], wff, ∅⟩ ⟨[], .var 0⟩) = none ∧
    Theory.step? table (.definition 4 ⟨[], wff, ∅⟩ ⟨[nat], P (.var 0)⟩) = none :=
  ⟨by kernel_reflexivity, by kernel_reflexivity, by kernel_reflexivity⟩

/-! ## It adds nothing -/

/-- **What is said without `Every` is provable with the definition exactly when it is provable without it.** -/
theorem every_adds_nothing {ctx : Context} {hyps : List Preterm} {e : Preterm} (inside : Inside ctx)
    (typed : ∀ h ∈ e :: hyps, ∃ s, HasType table.termSignature ctx h [] s) :
    Provable larger ctx hyps e ↔ Provable table ctx hyps e :=
  library_adds_nothing ⟨_, table_runs⟩ (.cons every_admitted (.nil _)) (List.forall_mem_singleton.mpr trivial)
    (fun known => (by decide +kernel : ∀ p ∈ larger.terms, p.2.dependencies = ∅) _ (lookup_mem known)) inside typed

/-- `G` is not provable from `all x p` with the definition either. -/
theorem schematic_not_provable_with_every : ¬ Provable larger schematic [all 0 (.var 1)] G := fun h =>
  schematic_not_provable <| (every_adds_nothing
    (inside_of_wellFormed (T := table) ((Context.check_iff _ _).mp (by decide +kernel)))
    (List.forall_mem_cons.mpr ⟨⟨wff, (infer_eq_some_iff _ _ _ _ _).mp (by decide +kernel)⟩,
      List.forall_mem_singleton.mpr ⟨wff, (infer_eq_some_iff _ _ _ _ _).mp (by decide +kernel)⟩⟩)).mp h

/-! ## The kernel without renaming -/

/-- `Every` unfolds to `all x (P x)` for every bound variable `x`. -/
theorem every_unfolds (x : Fin 2) :
    Converts larger.termSignature larger.definitionSignature [.bound nat, .bound nat] Every
    (all x.val (P (.var x.val))) wff := by
  refine Converts.unfold (symbol := 4) (declaration := ⟨[], wff, ∅⟩) (arguments := []) (images := [x.val]) rfl
    ((Definition.unfold_eq_some_iff _ _ _ _ _ _ _).mp ?_) ((infer_eq_some_iff _ _ _ _ _).mp ?_)
  all_goals revert x; decide +kernel

/-- **With the definition, the kernel derives `G` from `all x (P x)`.** -/
theorem derived_with_every : Kernel.Derives larger.termSignature larger.definitionSignature larger.theoremSignature
    ([.bound nat] ++ [nat].map .bound) [all 0 (P (.var 0))] G := by
  have given : Kernel.Derives larger.termSignature larger.definitionSignature larger.theoremSignature
    [.bound nat, .bound nat] [all 0 (P (.var 0))] (all 0 (P (.var 0))) := .hypothesis (.head _)
  exact .theoremApp (index := 2) (arguments := [.var 0, .var 1, P (.var 0), P (.var 1)])
    (instantiation := ⟨[all 0 (P (.var 0)), all 1 (P (.var 1))], G⟩) rfl
    ((TheoremDecl.instantiate_eq_some_iff _ _ _ _ _).mp (by kernel_reflexivity))
    (.cons given (.cons (.conversion (.trans (.symm (every_unfolds 0)) (every_unfolds 1)) given) .nil))

/-- **Without renaming, a definition can add something**: the kernel derives `G` from `all x (P x)` with the definition,
and without it with no dummy variables. -/
theorem definition_adds_something : (∃ ds : List Nat, Kernel.Derives larger.termSignature larger.definitionSignature
      larger.theoremSignature ([.bound nat] ++ ds.map .bound) [all 0 (P (.var 0))] G) ∧
    ¬ ∃ ds : List Nat, Kernel.Derives table.termSignature table.definitionSignature table.theoremSignature
      ([.bound nat] ++ ds.map .bound) [all 0 (P (.var 0))] G :=
  ⟨⟨[nat], derived_with_every⟩, fun ⟨ds, h⟩ => not_derived ds h⟩

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable
