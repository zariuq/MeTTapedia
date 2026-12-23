module

public import Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.Questions
public import Mettapedia.GSLT.Dedukti.ConfluenceApplied
import all Init.Data.Repr

/-!
# Dedukti's typing as the definition of a proof language

A proof of Dedukti is a term, and it proves its types. The module `DeduktiProofs` says which these are, with one
question, `derive(t)`, and one clause for each former of terms: variables, constants, `Type`, applications,
abstractions and products. **What one obtains by asking its question is exactly the typing of the λΠ-calculus modulo
rewriting**, for any signature of constants, definitions and rewrite rules:

* `DeduktiProofs.definition` is the definition as the module states it (`definition_loaded`), and the typing judgment
  satisfies its six clauses (`host_satisfies`).
* In any context, the types that `derive(t)` gives are the types of the term (`typing_iff`, and `closed_typing_iff` for
  closed terms). So the definition agrees with the logic that it extends: `derive(t)` gives `A` exactly when the module
  `DeduktiLogic` derives `t ∈ A` (`asked_iff_derives`).
* Every term can be asked about, and different terms are different questions (`write`, `write_injective`).

The question asks for all types of a term, so nothing here depends on confluence or termination. A checker computes one
type and compares it up to rewriting, and needs both for that.

In `Controls` a term is typable because of a rewrite rule, and has no type without it. Three clauses are weakened, and
the typing judgment does not satisfy them: applications without the check of the argument, abstractions without the
check that the domain is a type, and abstractions whose body may have the type `Kind`. The terms that they would admit
are `(λ x : Q. x) P`, the function on all types `λ A : Type. A`, and `λ x : Q. Type`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF (Term)
open Mettapedia.GSLT.Dedukti hiding RewriteRule Step
open Mettapedia.GSLT.Dedukti.Example (withRule withoutRule withoutRule_headed)
open Mettapedia.Logic.Relation (IsNormal)
open ProofLanguage

/-! ## A term that needs a rewrite rule -/

/-- **Modulo the rule `P ⟶ Q → Q`, the term `λ f : P. λ x : Q. f x` gets the type `P → Q → Q`.** -/
theorem typed_with_rule : Example.type ∈ (value (host withRule) (ask Example.term)).types [] :=
  (closed_typing_iff _ _).mpr Example.typable_with_rule

/-- **Without the rule it gets no type.** -/
theorem refused_without_rule : (value (host withoutRule) (ask Example.term)).types [] = ∅ :=
  Set.eq_empty_of_forall_notMem fun A found =>
    Unconditional.untypable_without_rule A ((closed_typing_iff _ _).mp found)

/-! ## An application whose argument is not checked -/

theorem confluent : Mettapedia.Logic.Relation.Confluent (Mettapedia.GSLT.Dedukti.Step withoutRule) :=
  confluent_of_orthogonal withoutRule_orthogonal

theorem type_Q (Γ : LFTyping.Ctx) : LambdaPiModulo withoutRule Γ (.con "Q") (.srt .type) := .con rfl

theorem Q_normal : IsNormal (Mettapedia.GSLT.Dedukti.Step withoutRule) (.con "Q") := by
  intro target step
  rcases step.con_inv.con_inv with defined | ⟨_, _, member, _, _⟩
  · have undefined : withoutRule.body "Q" = none := rfl
    rw [undefined] at defined
    cases defined
  · exact absurd member List.not_mem_nil

/-- `λ x : Q. x`. -/
def onQ : Term := .lam (.con "Q") (.var 0)

theorem onQ_typed : LambdaPiModulo withoutRule [] onQ (.pi (.con "Q") (.con "Q")) :=
  .lam (type_Q _) (type_Q _) (by decide : (⟨.type, .type, .type⟩ : LFProfile.ProductRule) ∈ _) (.var rfl)

/-- **`(λ x : Q. x) P` has no type**, because `P` is a type and no element of `Q`. -/
theorem misapplied_untyped (T : Term) : ¬ LambdaPiModulo withoutRule [] (.app onQ (.con "P")) T := by
  intro typed
  obtain ⟨A, B, function, argument, _⟩ := typed.app_inv
  obtain ⟨_, _, _, _, _, _, _, _, products⟩ := function.lam_inv
  obtain ⟨declared, found, sort⟩ := argument.con_inv
  have same : declared = .srt .type := (Option.some.inj found).symm
  subst same
  refine not_conv_of_normal confluent (srt_normal withoutRule_headed .type) Q_normal (by decide) ?_
  exact .trans _ _ _ sort (.symm _ _ (Conv.pi_injective confluent withoutRule_headed products).1)

/-- The clause for applications without the check of the argument. -/
def unchecked : RewriteRule where
  name := "Apply"
  typeContext := definition.rewrites[3].typeContext
  premises := []
  left := definition.rewrites[3].left
  right := .apply "AsPi" [.apply "derive" [.fvar "f"], .lambda (some "A") (.lambda (some "B")
    (.apply "Equal" [.apply "Instantiate" [.bvar 0, .fvar "a"]]))]

/-- The function on `Q` and the argument `P`. -/
def misapplied : Valuation Value
  | "f", _ => .expression fun _ => some onQ
  | _, _ => .expression fun _ => some (.con "P")

/-- Without the check the clause gives the type `Q` to `(λ x : Q. x) P`. -/
theorem unchecked_answer : .con "Q" ∈ (answer (host withoutRule) unchecked misapplied).types [] := by
  rw [answer_of_closed (by decide +kernel)]
  exact ⟨.con "Q", .con "Q", ⟨onQ, rfl, onQ_typed⟩, .con "Q", rfl, .inl rfl⟩

/-- **The check cannot be left out**: the typing judgment does not satisfy the clause without it. -/
theorem unchecked_refused : ¬ Satisfies (host withoutRule) { definition with rewrites := [unchecked] } := by
  intro satisfies
  have found := unchecked_answer
  rw [← satisfies unchecked List.mem_cons_self, question_of_closed (by decide +kernel)] at found
  obtain ⟨_, read, typed⟩ := found
  cases read
  exact misapplied_untyped _ typed

/-! ## Two conditions on abstractions -/

/-- The clause for abstractions with another right side. The body of the abstraction occurs in it at `path`. -/
def abstraction (right : Pattern) (path : List ℕ) : RewriteRule where
  name := "Abstract"
  typeContext := definition.rewrites[4].typeContext
  premises := []
  left := definition.rewrites[4].left
  right := right
  bindings := some {
    dependencies := [("A", []), ("t", [.base "Expr"])]
    occurrences := [{ name := "t", site := .left, path := [0, 1, 0], arguments := [.bvar 0] },
      { name := "t", site := .right, path := path, arguments := [.apply "Local" [.bvar 0]] }] }

/-- The product of the domain and the type of the body. -/
def product : Pattern :=
  .lambda (some "B") (.apply "Equal" [.apply "Pi" [.fvar "A",
    .lambda (some "x") (.apply "Instantiate" [.bvar 1, .bvar 0])]])

/-- The clause without the check that the domain is a type. -/
def unsorted : RewriteRule :=
  abstraction (.apply "Under" [.fvar "A", .lambda (some "x") (.apply "Typed" [.apply "derive" [.fvar "t"]]), product])
    [1, 0, 0, 0]

/-- The clause without the condition that the type of the body has a type. -/
def untyped : RewriteRule :=
  abstraction (.apply "Check" [.apply "derive" [.fvar "A"], .apply "Sort" [.apply "Type" []],
    .apply "Under" [.fvar "A", .lambda (some "x") (.apply "derive" [.fvar "t"]), product]]) [2, 1, 0, 0]

/-- A domain and a body. -/
def parts (A t : Term) : Valuation Value
  | "A", _ => .expression fun _ => some A
  | _, _ => .expression fun _ => some t

/-- **A function on all types, `λ A : Type. A`, has no type** in the λΠ-calculus: its domain `Type` is a `Kind`. -/
theorem polymorphic_untyped (T : Term) : ¬ LambdaPiModulo withoutRule [] (.lam (.srt .type) (.var 0)) T := by
  intro typed
  obtain ⟨_, _, _, _, domain, _, rule, _, _⟩ := typed.lam_inv
  obtain ⟨rfl, _⟩ := products_iff.mp rule
  have found : .srt .type ∈ typings withoutRule [] (.srt .type) := domain
  rw [typings_type] at found
  rcases found with same | ⟨same, _⟩
  · cases same
  · cases Conv.srt_injective confluent withoutRule_headed same

/-- **`λ x : A. Type` has no type**, in any signature: it would be `A → Kind`, and `Kind` has no type. -/
theorem large_untyped (Θ : Theory) (A : Term) : .pi A (.srt .kind) ∉ typings Θ [] (.lam A (.srt .type)) := by
  have none : ∀ (Γ : LFTyping.Ctx) (T : Term), ¬ LambdaPiModulo Θ Γ (.srt .kind) T := fun Γ T typed => by
    have found : T ∈ typings Θ Γ (.srt .kind) := typed
    rwa [typings_kind] at found
  rw [typings_lam]
  rintro ⟨_, B, ⟨_, s, typeB⟩, same | ⟨_, s', typed⟩⟩
  · cases same
    exact none _ _ typeB
  · have found : .srt s' ∈ typings Θ [] (.pi A (.srt .kind)) := typed
    rw [typings_pi] at found
    obtain ⟨_, _, typeKind, _⟩ := found
    exact none _ _ typeKind

/-- **The check of the domain cannot be left out**: the clause without it gives the type `Type → Type` to
`λ A : Type. A`. -/
theorem unsorted_refused : ¬ Satisfies (host withoutRule) { definition with rewrites := [unsorted] } := by
  intro satisfies
  have same := satisfies unsorted List.mem_cons_self (parts (.srt .type) (.var 0))
  have answered : Term.pi (.srt .type) (.srt .type) ∈ (ternary "Under" (.expression fun _ => some (.srt .type))
      (.bound fun _ => unary withoutRule "Typed" (unary withoutRule "derive" (.expression fun _ => some (.var 0))))
      (.bound fun B => unary withoutRule "Equal" (binary "Pi" (.expression fun _ => some (.srt .type))
        (.bound fun x => binary "Instantiate" B.value x.value)))).types [] :=
    ⟨_, rfl, .srt .type, ⟨⟨_, rfl, .var rfl⟩, .kind, .sort rfl⟩, _, read_pi _ _ [], .inl rfl⟩
  have asked : Term.pi (.srt .type) (.srt .type) ∈ (unary withoutRule "derive" (binary "Lam"
      (.expression fun _ => some (.srt .type)) (.bound fun _ => .expression fun _ => some (.var 0)))).types [] :=
    (congrArg (fun value => Term.pi (.srt .type) (.srt .type) ∈ value.types []) same).mpr answered
  obtain ⟨_, read, typed⟩ := asked
  cases read
  exact polymorphic_untyped _ typed

/-- **The condition on the type of the body cannot be left out either**: the clause without it gives the type
`Q → Kind` to `λ x : Q. Type`. -/
theorem untyped_refused : ¬ Satisfies (host withoutRule) { definition with rewrites := [untyped] } := by
  intro satisfies
  have same := satisfies untyped List.mem_cons_self (parts (.con "Q") (.srt .type))
  have answered : Term.pi (.con "Q") (.srt .kind) ∈ (ternary "Check"
      (unary withoutRule "derive" (.expression fun _ => some (.con "Q"))) (unary withoutRule "Sort" (.atom "Type"))
      (ternary "Under" (.expression fun _ => some (.con "Q"))
        (.bound fun _ => unary withoutRule "derive" (.expression fun _ => some (.srt .type)))
        (.bound fun B => unary withoutRule "Equal" (binary "Pi" (.expression fun _ => some (.con "Q"))
          (.bound fun x => binary "Instantiate" B.value x.value))))).types [] :=
    ⟨_, rfl, ⟨_, rfl, type_Q []⟩, _, rfl, .srt .kind, ⟨_, rfl, .sort rfl⟩, _, read_pi _ _ [], .inl rfl⟩
  have asked : Term.pi (.con "Q") (.srt .kind) ∈ (unary withoutRule "derive" (binary "Lam"
      (.expression fun _ => some (.con "Q")) (.bound fun _ => .expression fun _ => some (.srt .type)))).types [] :=
    (congrArg (fun value => Term.pi (.con "Q") (.srt .kind) ∈ value.types []) same).mpr answered
  obtain ⟨_, read, typed⟩ := asked
  cases read
  exact large_untyped _ _ typed

end Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs.Controls
