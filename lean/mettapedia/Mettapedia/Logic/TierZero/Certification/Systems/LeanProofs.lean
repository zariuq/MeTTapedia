module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Inference
public import Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Sorts
import all Init.Data.Repr

/-!
# Lean's typing as the definition of a proof language

A proof of Lean is a term, and it proves its types. The module `LeanProofs` says which these are, with one question,
`derive(t)`, and one clause for each former of terms: variables, sorts, constants, applications, abstractions and
function types. These are the terms of lean4lean's theory, the core of Lean: `let`, literals and projections are not
among them. The binders of the definition are the binders of Lean, and nothing in it counts or renames a variable.
**What one obtains by asking its question is exactly the typing of lean4lean's theory**, over any ordered environment
`env` with `U` universe parameters:

* `LeanProofs.definition` is the definition as the module states it (`definition_loaded`), and Lean's typing satisfies
  its six clauses (`host_satisfies`).
* In a well-formed context, the types that `derive(t)` gives are the types of the term (`typing_iff`, and
  `closed_typing_iff` for closed terms). So the definition agrees with the logic that it extends: `derive(t)` gives `A`
  exactly when the module `LeanLogic` derives `t ≡ t : A` (`asked_iff_derives`).
* Every term can be asked about (`write`, `write_injective`), and the clauses lead from the question to an expression
  that asks nothing more (`run_exists`): the operations of the definition remain.
* A runtime whose operations correspond to those of the host reports only types of the term (`runtime_sound`). A checker
  for the same terms and constants that satisfies the clauses, and takes only convertible types for equal, gives only
  types of Lean (`TypeTheory.Within.sound`). It may compare types more narrowly than Lean does.
* The verified type inference `Spec.infer` is such a checker (`inferring_satisfies`): it gives at most one type
  (`Infers.unique`), and that this is a type of Lean follows from the clauses (`Infers.hasType`).

In `Controls` the polymorphic identity function gets its type through the clauses. Two clauses are weakened, and Lean's
typing does not satisfy them: the one for applications without the check of the argument, and the one for abstractions
without the check that the domain is a type. In environments without equations, `(fun _ : Prop => Prop) Prop` has no
type, and no sort is a type of itself, so `Type : Type` is not obtained. This needs that different sorts are not
convertible, which is not among the proved facts of lean4lean; `Sorts` proves it with a model.

That the levels in a term are over the `U` parameters is not a clause: a term with other levels is none of the host's
terms, so a runtime finds this out when it reads the term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Controls

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean
open Lean4Lean
open ProofLanguage

/-! ## The identity function -/

/-- `fun (A : Sort u) (a : A) => a`. -/
def identity : VExpr := .lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0))

/-- `(A : Sort u) → A → A`. -/
def identityType : VExpr := .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))

theorem numeral_zero : Nat.repr 0 = "0" := by decide

/-- The function as an expression with binders. -/
theorem identity_written : write identity =
    .apply "lean:lam" [.apply "lean:sort" [.apply "lean:param" [.apply "0" []]],
      .lambda none (.apply "lean:lam" [.bvar 0, .lambda none (.bvar 0)])] := by
  rw [← numeral_zero]
  rfl

/-- What the clauses leave of the question about it: an expression over the operations. -/
def identityAnswer : Pattern :=
  .apply "AsSort" [.apply "Type" [.apply "lean:sort" [.apply "lean:succ" [.apply "lean:param" [.apply "0" []]]]],
    .lambda (some "u") (.apply "Under" [.apply "lean:sort" [.apply "lean:param" [.apply "0" []]],
      .lambda (some "x") (.apply "AsSort" [.apply "Type" [.apply "LocalType" [.bvar 0]],
        .lambda (some "u") (.apply "Under" [.apply "Local" [.bvar 1],
          .lambda (some "x") (.apply "Type" [.apply "LocalType" [.bvar 0]]),
          .lambda (some "c") (.apply "Type" [.apply "lean:pi" [.apply "Local" [.bvar 2],
            .lambda (some "x") (.apply "Instantiate" [.bvar 1, .bvar 0])]])])]),
      .lambda (some "c") (.apply "Type" [.apply "lean:pi" [.apply "lean:sort" [.apply "lean:param" [.apply "0" []]],
        .lambda (some "x") (.apply "Instantiate" [.bvar 1, .bvar 0])]])])]

/-- The operations in it. -/
def identityOperations : List String := "lean:param" :: "0" :: performing

/-- **The clauses lead there.** -/
theorem identity_run : Run identityOperations (ask identity) identityAnswer where
  steps := by
    have same : answerAt id identity = identityAnswer := by
      rw [identityAnswer, ← numeral_zero]
      rfl
    exact same ▸ answered id identity
  left := ⟨by decide, by decide, by decide⟩

/-- **The operations compute the type**, with types compared as they are written, and no other. -/
theorem identity_computed :
    (value (inferring .empty 1 .safe).model identityAnswer).types [] = {identityType} := by
  have inferred : Infers .empty 1 .safe [] identity identityType := ⟨3, by decide +kernel⟩
  ext A
  exact (answer_infers (core_of_reading (.empty .safe)) identity_run A).trans
    ⟨fun found => found.unique inferred, fun same => same ▸ inferred⟩

/-- So it is a type of the function in lean4lean's theory. -/
theorem identity_typed : VEnv.empty.HasType 1 [] identity identityType :=
  runtime_sound (reported := fun y A => A ∈ y.types []) .empty identity_run
    ((inferring_within (.empty .safe)).corresponds fun inside => absurd inside (by decide))
    (fun _ _ contains _ found => contains.types found) (identity_computed ▸ rfl)

/-- It is obtained by asking the question of the definition. -/
theorem identity_obtained : identityType ∈ (value (host .empty 1) (ask identity)).types [] :=
  (closed_typing_iff .empty identity identityType).mpr identity_typed

section Refused

variable {env : VEnv} {U : ℕ} (ordered : env.Ordered)
include ordered

/-- A variable that no context declares has no type. -/
theorem undeclared_untyped (T : VExpr) : ¬ env.HasType U [] (.bvar 0) T := fun typed => by
  obtain ⟨_, declared, _⟩ := (variable_iff ordered (Γ := []) trivial).mp typed
  cases declared

/-! ## An application whose argument is not checked -/

/-- `fun _ : Prop => Prop`, a function on propositions. -/
def onProp : VExpr := .lam (.sort .zero) (.sort .zero)

/-- **`(fun _ : Prop => Prop) Prop` is refused**, because `Prop` is not a proposition: it has no type, in any
well-formed context of an environment without equations. -/
theorem misapplied_refused (plain : ∀ df, ¬ env.defeqs df) {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U)) :
    typesOf (host env U) Γ (.app onProp (.sort .zero)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun T found =>
    Sorts.prop_not_argument ordered plain formed T ((typing_iff ordered formed _ T).mp found)

/-- The clause for applications without the check of the argument. -/
def unchecked : RewriteRule where
  name := "Application"
  typeContext := definition.rewrites[3].typeContext
  premises := []
  left := definition.rewrites[3].left
  right := .apply "AsPi" [.apply "derive" [.fvar "f"], .lambda (some "a") (.lambda (some "b")
    (.apply "Type" [.apply "Instantiate" [.bvar 0, .fvar "x"]]))]

/-- The function on propositions, and a term as its argument. -/
def applied (e : VExpr) : Valuation Value
  | "f", _ => .expression fun _ => some onProp
  | _, _ => .expression fun _ => some e

omit ordered in
/-- Without the check, the clause gives the type `Type` to the function on propositions at every term, for instance at
`Prop`. -/
theorem unchecked_answer (e : VExpr) :
    .sort (.succ .zero) ∈ (answer (host env U) unchecked (applied e)).types [] := by
  rw [answer_of_closed (by decide +kernel)]
  have formed : (theory env U).wellFormed [] := trivial
  have sort : env.HasType U [] (.sort .zero) (.sort (.succ .zero)) := .sort trivial
  change _ ∈ ((theory env U).binary "AsPi" ((theory env U).unary "derive" (applied e "f" []))
    (.bound fun _ => .bound fun b =>
      (theory env U).unary "Type" ((theory env U).binary "Instantiate" b.value (applied e "x" [])))).types []
  rw [TypeTheory.mem_asPi formed]
  refine ⟨.sort .zero, .sort (.succ .zero), (TypeTheory.mem_derive formed).mpr ⟨_, rfl, .lam sort (.sort trivial)⟩, ?_⟩
  simp only [Value.opened_bound]
  exact (TypeTheory.mem_type formed).mpr ⟨.sort (.succ .zero), rfl, .refl⟩

/-- **The check cannot be left out**: Lean's typing does not satisfy the clause without it, in any ordered
environment. An application to a variable that no context declares has no type. -/
theorem unchecked_refused : ¬ Satisfies (host env U) { definition with rewrites := [unchecked] } := by
  intro satisfies
  have found := unchecked_answer (env := env) (U := U) (.bvar 0)
  rw [← satisfies unchecked List.mem_cons_self, question_of_closed (by decide +kernel)] at found
  obtain ⟨_, read, typed⟩ := (TypeTheory.mem_derive (T := theory env U) (Γ := []) trivial).mp found
  cases read
  obtain ⟨_, _, _, argument, _⟩ := (app_iff ordered (Γ := []) trivial).mp typed
  exact undeclared_untyped ordered _ argument

/-! ## A function whose domain is not checked -/

/-- The clause for abstractions without the check that the domain is a type. -/
def unsorted : RewriteRule where
  name := "Abstraction"
  typeContext := definition.rewrites[4].typeContext
  premises := []
  left := definition.rewrites[4].left
  right := .apply "Under" [.fvar "a", .lambda (some "x") (.apply "derive" [.fvar "b"]),
    .lambda (some "c") (.apply "Type" [.apply "lean:pi" [.fvar "a",
      .lambda (some "x") (.apply "Instantiate" [.bvar 1, .bvar 0])]])]
  bindings := some {
    dependencies := [("a", []), ("b", [.base "Expr"])]
    occurrences := [{ name := "b", site := .left, path := [0, 1, 0], arguments := [.bvar 0] },
      { name := "b", site := .right, path := [1, 0, 0], arguments := [.apply "Local" [.bvar 0]] }] }

/-- **This check cannot be left out either**, in any ordered environment: the clause without it gives types to a
function whose domain is a variable that no context declares. -/
theorem unsorted_refused : ¬ Satisfies (host env U) { definition with rewrites := [unsorted] } := by
  intro satisfies
  have same := satisfies unsorted List.mem_cons_self fun _ _ => .expression fun _ => some (.bvar 0)
  have formed : (theory env U).wellFormed [] := trivial
  have answered : VExpr.forallE (.bvar 0) (.bvar 0) ∈ ((theory env U).ternary "Under"
      (.expression fun _ => some (.bvar 0))
      (.bound fun _ => (theory env U).unary "derive" (.expression fun _ => some (.bvar 0)))
      (.bound fun c => (theory env U).unary "Type" ((theory env U).binary "lean:pi"
        (.expression fun _ => some (.bvar 0))
        (.bound fun x => (theory env U).binary "Instantiate" c.value x.value)))).types [] := by
    rw [TypeTheory.mem_under formed]
    refine ⟨.bvar 0, rfl, .bvar 0, fun illFormed => ?_, ?_⟩
    · obtain ⟨_, _, typed⟩ := illFormed
      exact (undeclared_untyped ordered _ typed).elim
    · simp only [Value.opened_bound]
      exact (TypeTheory.mem_type formed).mpr ⟨_, TypeTheory.read_pi _ _ _, .refl⟩
  have asked : VExpr.forallE (.bvar 0) (.bvar 0) ∈ ((theory env U).unary "derive" ((theory env U).binary "lean:lam"
      (.expression fun _ => some (.bvar 0)) (.bound fun _ => .expression fun _ => some (.bvar 0)))).types [] :=
    (congrArg (fun value => VExpr.forallE (.bvar 0) (.bvar 0) ∈ value.types []) same).mpr answered
  obtain ⟨_, read, typed⟩ := (TypeTheory.mem_derive formed).mp asked
  cases read
  obtain ⟨_, _, domain, _⟩ := (lam_iff ordered (Γ := []) trivial).mp typed
  exact undeclared_untyped ordered _ domain

/-! ## `Type : Type` -/

/-- **No sort is among the types that are obtained for it**, in any well-formed context of an environment without
equations. -/
theorem sort_of_itself_refused (plain : ∀ df, ¬ env.defeqs df) {Γ : List VExpr} (formed : OnCtx Γ (env.IsType U))
    (u : VLevel) : .sort u ∉ typesOf (host env U) Γ (.sort u) := fun found =>
  Sorts.sort_not_self ordered plain formed u ((typing_iff ordered formed _ _).mp found)

end Refused

/-- **`Type : Type` is not obtained** by asking the definition. -/
theorem type_in_type_refused (U : ℕ) :
    .sort (.succ .zero) ∉ (value (host .empty U) (ask (.sort (.succ .zero)))).types [] :=
  sort_of_itself_refused .empty (fun _ => id) (Γ := []) trivial _

end Mettapedia.Logic.TierZero.Certification.Systems.LeanProofs.Controls
