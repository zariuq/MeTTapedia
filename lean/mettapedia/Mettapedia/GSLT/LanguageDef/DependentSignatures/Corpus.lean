module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures
public import Mettapedia.GSLT.LanguageDef.IndexedInductiveAppendSource
public import Mettapedia.GSLT.LanguageDef.PositiveInductiveSearchTreeElaboration
public import Mettapedia.GSLT.LanguageDef.PositiveInductiveVectorTreeElaboration
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-!
# Dependent operation interfaces for three authored indexed programs

The source files declare families, constructors and rewrite clauses. The
operation interfaces below are separate inputs. Each selected interface
is compared with the type of the independently elaborated function.
In particular the VectorTree example uses the constant-result fold.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.Corpus

open ModuleSource.InductiveSyntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open NativeNaturalVectorFamilies

abbrev nm := Term.name
def app2 (f a b : Term) := Term.app (.app f a) b

def moduleProfiles (source : ModuleSource.Module) (globals : Scope Tower.Head 0)
    (extra : List Declaration) (qualify : String → Lean.Name) :
    Option (List (String × Profile Tower.Head)) := do
  let rows ← IndexedInductive.OperationSource.selectModule source
  elaborate globals (fun _ _ => none) rows.families extra qualify

def declaredType (source : ModuleSource.Module) (globals : Scope Tower.Head 0) (extra : List Declaration)
    (qualify : String → Lean.Name) (symbol : String) : Option (Tower.Tm 0) := do
  let rows ← moduleProfiles source globals extra qualify
  return (← rows.lookup symbol).type

/-- Replay only core computations, including beta for interpreted library
symbols. The selected declaration rules remain available in the conclusion. -/
def convertible (R : Rules Tower.Head) (decoder : StructuralConversionCode.RootDecoder R.computation)
    [DecidableRel R.headEq] (left right : Tower.Tm 0) : Bool :=
  (StructuralConversionSearch.compare decoder (fun _ => none) (headEq := R.headEq) 16 left right).isSome

theorem convertible_sound {R : Rules Tower.Head} {decoder : StructuralConversionCode.RootDecoder R.computation} [DecidableRel R.headEq] {left right : Tower.Tm 0}
    (h : convertible R decoder left right = true) : Conv R.headEq left right R.computation := by
  obtain ⟨recipe, accepted⟩ := Option.isSome_iff_exists.mp h
  exact StructuralConversionSearch.compare_sound _ _ _ _ _ recipe accepted

namespace NatVec

abbrev source := IndexedInductive.AppendSource.IndexedNatVecAppend.module

def qualify : String → Lean.Name
  | "Nat" => natName | "Zero" => zeroName | "Succ" => succName
  | "Vec" => vecName | "Nil" => vnilName | "Cons" => vconsName
  | x => Lean.Name.mkSimple x

/-- Addition here is the function reconstructed from the authored Add rows. -/
def globals : Scope Tower.Head 0
  | "Type" => some (sortTm elementLevel)
  | "Add" => some (.lam (.lam (Programs.add (.var 1) (.var 0))))
  | _ => none

theorem add_implementation : globals "Add" =
    IndexedInductive.AppendSource.proposedAddition.map (fun body => .lam (.lam body)) := by
  rw [IndexedInductive.AppendSource.addition_matches_reference]
  rfl

def append : Declaration :=
  ⟨"Append", [⟨"A", nm "Type"⟩, ⟨"n", nm "Nat"⟩, ⟨"m", nm "Nat"⟩,
    ⟨"xs", app2 (nm "Vec") (nm "A") (nm "n")⟩,
    ⟨"ys", app2 (nm "Vec") (nm "A") (nm "m")⟩],
    app2 (nm "Vec") (nm "A") (app2 (nm "Add") (nm "n") (nm "m"))⟩

def typeOf := declaredType source globals [append] qualify

theorem constructor_types : typeOf "Cons" = some vconsType ∧
    typeOf "Nil" = some vnilType ∧ typeOf "Vec" = some vecType := by decide +kernel

local instance : DecidableRel Programs.rules.headEq :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.headEq u v))

theorem append_signature_checked :
    (typeOf "Append").any (fun type => convertible Programs.rules Programs.decoder type Programs.appendType) = true := by
  decide +kernel

/-- The result length of the interface for the actual textual program
is convertible to the independently computed result length. -/
theorem append_agrees (body : Tower.Tm 0)
    (emitted : IndexedInductive.AppendSource.proposedAppend = some body) :
    ∃ type, typeOf "Append" = some type ∧
      Conv Programs.rules.headEq type Programs.appendType Programs.rules.computation ∧
      FormationSensitive.Judgment Programs.rules .nil body Programs.appendType := by
  obtain ⟨ty, found, agrees⟩ := (Option.any_eq_true _ _).mp append_signature_checked
  exact ⟨ty, found, convertible_sound agrees, IndexedInductive.AppendSource.append_typed body emitted⟩

/-- Changing the dependent result to the first length loses the checked conversion. -/
example : (declaredType source globals
    [{append with result := app2 (nm "Vec") (nm "A") (nm "n")}] qualify "Append").any
      (fun type => convertible Programs.rules Programs.decoder type Programs.appendType) = false := by decide +kernel

end NatVec

namespace SearchTree

abbrev source := PositiveInductiveSearchTreeElaboration.AgentSearch.module

open PositiveInductiveSearchTreeGuest

def qualify : String → Lean.Name
  | "SearchTree" => treeName | "solved" => solvedName | "branch" => branchName
  | x => Lean.Name.mkSimple x

def globals : Scope Tower.Head 0
  | "Type" => some (sortTm level)
  | "List" => some (.const NativeIndexedFamilies.Intrinsic.listName)
  | _ => none

def fold : Declaration :=
  ⟨"Fold", [⟨"A", nm "Type"⟩, ⟨"B", nm "Type"⟩, ⟨"leaf", .arrow (nm "A") (nm "B")⟩,
    ⟨"node", .arrow (.app (nm "List") (nm "B")) (nm "B")⟩,
    ⟨"input", .app (nm "SearchTree") (nm "A")⟩], nm "B"⟩

def typeOf := declaredType source globals [fold] qualify

theorem types_match : typeOf "SearchTree" = some familyType ∧ typeOf "solved" = some solvedType ∧
    typeOf "branch" = some branchType ∧ typeOf "Fold" = some PositiveInductiveSearchTreeElaboration.foldType := by
  decide +kernel

theorem fold_typed (body : Tower.Tm 0)
    (emitted : PositiveInductiveSearchTreeElaboration.proposedFunction = some body) :
    ∃ type, typeOf "Fold" = some type ∧ FormationSensitive.Judgment inventoryRules .nil body type :=
  ⟨_, types_match.2.2.2, PositiveInductiveSearchTreeElaboration.source_typed body emitted⟩

example : declaredType source globals [] qualify "Fold" = none := by decide +kernel
example : moduleProfiles source globals [fold, fold] qualify = none := by rfl

end SearchTree

namespace VectorTree

abbrev source := PositiveInductiveVectorTreeElaboration.AgentVectorSearch.module
open PositiveInductiveVectorTreeGuest

def qualify : String → Lean.Name
  | "VectorTree" => treeName | "solved" => solvedName | "branch" => branchName
  | x => Lean.Name.mkSimple x

/-- The source writes the length first. The native family takes the
element type first. Express the argument permutation as a lambda. -/
def globals : Scope Tower.Head 0
  | "Type" => some (sortTm level)
  | "Answer" => some answerTm
  | "Nat" => some natTm
  | "Vector" => some (.lam (.lam (vecApp (.var 0) (.var 1))))
  | _ => none

def fold : Declaration :=
  ⟨"Fold", [⟨"P", nm "Type"⟩, ⟨"S", .arrow (nm "Answer") (nm "P")⟩,
    ⟨"B", .pi "n" (nm "Nat")
      (.arrow (app2 (nm "Vector") (nm "n") (nm "VectorTree"))
        (.arrow (app2 (nm "Vector") (nm "n") (nm "P")) (nm "P")))⟩,
    ⟨"input", nm "VectorTree"⟩], nm "P"⟩

def typeOf := declaredType source globals [fold] qualify
local instance : DecidableRel ResultFold.checkingRules.headEq :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.headEq u v))

theorem constructor_types : typeOf "solved" = some solvedType ∧
    (typeOf "branch").any (fun type => convertible ResultFold.checkingRules ResultFold.checkingDecoder type branchType) = true := by
  decide +kernel

theorem fold_signature_checked :
    (typeOf "Fold").any (fun type => convertible ResultFold.checkingRules ResultFold.checkingDecoder type ResultFold.foldType) = true := by
  decide +kernel

theorem fold_agrees :
    ∃ type, typeOf "Fold" = some type ∧
      Conv ResultFold.checkingRules.headEq type ResultFold.foldType ResultFold.checkingRules.computation ∧
      FormationSensitive.Judgment ResultFold.checkingRules .nil ResultFold.foldTerm ResultFold.foldType := by
  obtain ⟨ty, found, agrees⟩ := (Option.any_eq_true _ _).mp fold_signature_checked
  exact ⟨ty, found, convertible_sound agrees, ResultFold.fold_typed⟩

/-- An omitted length dependency cannot be resolved by the later field. -/
example : moduleProfiles source globals
    [{ fold with arguments := [⟨"xs", app2 (nm "Vector") (nm "n") (nm "VectorTree")⟩, ⟨"n",nm "Nat"⟩] }]
    qualify = none := by rfl

end VectorTree
end Mettapedia.GSLT.LanguageDef.DependentSignatures.Corpus
