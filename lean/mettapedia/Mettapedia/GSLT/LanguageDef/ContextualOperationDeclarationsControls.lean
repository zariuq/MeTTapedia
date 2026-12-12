module

public import Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarationsText
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Corpus
import all Init.Prelude

/-! # Authored binding operations and their scope and typing controls -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations.Controls

open scoped Text
open ModuleSource.InductiveSyntax
open DependentSignatures
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

def tabulate := contextual_operations%
  "Operations { Tabulate (n : Nat, body : [i : Fin n] Nat) : Vec Nat n; }"

def globals : Scope Unit 0 := fun x =>
  if x ∈ ["Nat", "Fin", "Vec"] then some (.const (.mkSimple x)) else none

def typesOf (ops : List Operation) : Option (List (String × Tm Unit 0)) :=
  (profiles globals (fun _ _ => none) Lean.Name.mkSimple [] ops).map fun rows =>
    rows.map fun (name, profile) => (name, profile.type)

def c {n : Nat} (name : String) : Tm Unit n := .const (.mkSimple name)

/-- The length parameter is bound in the slot domain and remains the
length of the result vector after the slot's local index is discharged. -/
theorem tabulate_type : typesOf tabulate = some [("Tabulate", .pi (c "Nat")
    (.pi (.pi (.app (c "Fin") (.var 0)) (c "Nat"))
      (.app (.app (c "Vec") (c "Nat")) (.var 1))))] := by decide +kernel

/-- A local shadows the outer n only after its own domain. Leaving the
argument restores the outer n at the operation's result. -/
theorem nested_shadow :
    typesOf (contextual_operations% "Operations {
      Choose (n : Nat, x : Fin n, body : [n : Nat, j : Fin n] Fin n) : Fin n;
    }") = some [("Choose", .pi (c "Nat") (.pi (.app (c "Fin") (.var 0))
      (.pi (.pi (c "Nat") (.pi (.app (c "Fin") (.var 0)) (.app (c "Fin") (.var 1))))
        (.app (c "Fin") (.var 2)))))] := by decide +kernel

theorem later_local_unavailable :
    typesOf (contextual_operations%
      "Operations { Bad (body : [i : Fin j, j : Nat] Nat) : Nat; }") = none := by decide +kernel

theorem local_cannot_escape :
    typesOf (contextual_operations%
      "Operations { Bad (body : [i : Nat] Nat) : Fin i; }") = none := by decide +kernel

theorem duplicate_operation_refused :
    typesOf (contextual_operations%
      "Operations { Run () : Nat; Run (n : Nat) : Nat; }") = none := by decide +kernel

theorem invalid_local_data_refused : readArgument
    (.expression [.symbol "slot", .symbol "body", .expression [.symbol "i"], .symbol "Nat"]) = none := by
  rfl

namespace Tree

open DependentSignatures.Corpus
open PositiveInductiveVectorTreeGuest
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open NativeNaturalVectorFamilies

/-- The branch case binds its length, which occurs in both vector sorts. -/
def operations := contextual_operations% "Operations {
  Fold (P : Type, S : Answer -> P,
        B : [n : Nat] Vector n VectorTree -> Vector n P -> P,
        input : VectorTree) : P;
}"

theorem fold_declaration : operations.map Operation.declaration = [VectorTree.fold] := rfl

/-- On the actual module the binder-aware interface agrees up to checked
conversion with the type of the separately elaborated fold implementation. -/
theorem fold_implementation :
    ∃ type, declaredType VectorTree.source VectorTree.globals
        (operations.map Operation.declaration) VectorTree.qualify "Fold" = some type ∧
      Conv ResultFold.checkingRules.headEq type ResultFold.foldType ResultFold.checkingRules.computation ∧
      FormationSensitive.Judgment ResultFold.checkingRules .nil ResultFold.foldTerm ResultFold.foldType := by
  rw [fold_declaration]
  exact VectorTree.fold_agrees

/-- Erasing the branch case's length argument still leaves a syntactically
well-scoped declaration. Its claimed type fails the same conversion check. -/
def wrongOperations := contextual_operations% "Operations {
  Fold (P : Type, S : Answer -> P,
        B : VectorTree -> P -> P, input : VectorTree) : P;
}"

local instance : DecidableRel ResultFold.checkingRules.headEq :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.headEq u v))

theorem wrong_fold_type_fails :
    let declared := declaredType VectorTree.source VectorTree.globals
      (wrongOperations.map Operation.declaration) VectorTree.qualify "Fold"
    declared.isSome = true ∧ declared.any
      (fun type => convertible ResultFold.checkingRules ResultFold.checkingDecoder type ResultFold.foldType) = false :=
  by decide +kernel

/-- The unaugmented authored module still supplies its constructor type. -/
theorem original_module_preserved :
    (declaredType VectorTree.source VectorTree.globals
      ((contextual_operations% "Operations {}").map Operation.declaration) VectorTree.qualify "solved") =
      some solvedType := by decide +kernel

end Tree

end Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations.Controls
