module

public import Mettapedia.GSLT.LanguageDef.IndexedOperations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.IndexedInductiveGuestDeclarations
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeNaturalVectorPrograms
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-! # A declared tabulation operator in the public module syntax

A slot body may depend on a locally bound position of the requested
length. The position is unavailable at the result. The public file
declares the usual finite-index family and the operation signature;
the operation has no implementation or computational row in this file.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Mettapedia.GSLT.LanguageDef.IndexedOperations.Tabulation

open ModuleSource.Commands
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies

#module_file "../../../../../metta/gslt/examples/IndexedTabulate.module"
#module_roundtrip IndexedTabulate

Module Escaping {
  Theory Data() {
    Inductives { Fin parameters () indices (size : Nat) : «Type» {} }
    Operations { Tabulate (n : Nat, body : [i : Fin n] Nat) : Vec Nat i; }
  }
  theory Data()
}

Module WrongSort {
  Theory Data() {
    Inductives { Fin parameters () indices (size : Nat) : «Type» {} }
    Operations { Tabulate (n : Nat, body : [i : Fin n] Nat) : Vec Nat (Fin n); }
  }
  theory Data()
}

def globals : Globals Tower.Head
  | "Nat" => some natTm
  | "Type" => some (sortTm elementLevel)
  | "Vec" => some (.const vecName)
  | "Succ" => some (.const succName)
  | _ => none

def qualify (s : String) : Lean.Name := .str `Tabulation s
def fin {n : Nat} (size : Tower.Tm n) := Tm.app (.const (qualify "Fin")) size

/-- The selected type language already supplies Nat and Vec. The three
new opaque declaration types are read from the indexed family itself. -/
def readEntries : Option (List (DeclName × Declaration.Entry Tower.Head)) := do
  let data ← select IndexedTabulate.module
  let rows ← ContextualOperationDeclarations.profiles globals (fun _ _ => none) qualify data.core.families []
  return rows.map (fun (entry : String × DependentSignatures.Profile Tower.Head) => (qualify entry.1, (⟨entry.2.type,none⟩ : Declaration.Entry Tower.Head)))

def entries := readEntries.get (by decide +kernel)

abbrev signature := Declaration.Signature.ofList entries
abbrev rules := Declaration.extendRules Programs.rules signature
abbrev decoder := DeclarationConversionCode.ofList Programs.rules Programs.decoder entries

local instance : DecidableRel rules.headTyping := fun a b => inferInstanceAs (Decidable (Tower.rules.headTyping a b))
local instance : DecidablePred rules.isUniverse := fun a => inferInstanceAs (Decidable (Tower.rules.isUniverse a))
local instance : ∀ a b c, Decidable (rules.join a b c) := fun a b c => inferInstanceAs (Decidable (Tower.rules.join a b c))
local instance : DecidableRel rules.cumulative := fun a b => inferInstanceAs (Decidable (Tower.rules.cumulative a b))
local instance : DecidableRel rules.headEq := fun a b => inferInstanceAs (Decidable (Tower.rules.headEq a b))

def choices : FormationSensitiveElaboration.Choices Tower.Head decoder.Code where
  headType := Programs.choices.headType
  join := Programs.choices.join
  cumulative := Programs.choices.cumulative
  normalize := fun fuel term => (StructuralConversionSearch.produce decoder.decode (fun _ => none) fuel term).term
  conversion := fun fuel l r => StructuralConversionSearch.compare decoder (fun _ => none) (headEq := rules.headEq) fuel l r

def checked := IndexedOperations.admit (R := rules) decoder choices 96 globals (fun _ _ => none) qualify

def computedTypes (source : ModuleSource.Module) :=
  (checked source).map fun g => g.operations.map fun e => (e.declaration.name,e.profile.type)

abbrev expected : Tower.Tm 0 :=
  .pi natTm (.pi (.pi (fin (.var 0)) natTm) (vecApp natTm (.var 1)))

theorem reads_and_checks : computedTypes IndexedTabulate.module = some [("Tabulate",expected)] := by decide +kernel

theorem formed : ∃ level, rules.isUniverse level ∧ FormationSensitive.Judgment rules .nil expected (.head level) := by
  obtain ⟨g,_,ed⟩ := Option.map_eq_some_iff.mp reads_and_checks
  have listed : ("Tabulate",expected) ∈ g.operations.map (fun e => (e.declaration.name,e.profile.type)) :=
    ed ▸ List.mem_singleton_self _
  obtain ⟨entry,_,same⟩ := List.mem_map.mp listed
  exact ⟨entry.universeHead,entry.universe_valid,(Prod.mk.inj same).2 ▸ entry.formed⟩

theorem selected_family : (entries.map Prod.fst) = ["Fin","First","Next"].map qualify := by decide +kernel

local instance : DecidableRel Programs.rules.headTyping := fun a b => inferInstanceAs (Decidable (Tower.rules.headTyping a b))
local instance : DecidablePred Programs.rules.isUniverse := fun a => inferInstanceAs (Decidable (Tower.rules.isUniverse a))
local instance : ∀ a b c, Decidable (Programs.rules.join a b c) := fun a b c => inferInstanceAs (Decidable (Tower.rules.join a b c))
local instance : DecidableRel Programs.rules.cumulative := fun a b => inferInstanceAs (Decidable (Tower.rules.cumulative a b))
local instance : DecidableRel Programs.rules.headEq := fun a b => inferInstanceAs (Decidable (Tower.rules.headEq a b))

theorem prefix_formation : (IndexedInductive.Guest.Declarations.elaborate Programs.rules Programs.decoder choices 96 [] entries).isSome = true := by
  decide +kernel

theorem escapes : (checked Escaping.module).isNone = true := by decide +kernel

/-- This notation resolves all the names. The length of Vec nevertheless
requires a natural and the supplied Fin n is a type. -/
theorem wrong_length_sort :
    ((select WrongSort.module).bind (fun s => s.profiles globals (fun _ _ => none) qualify)).isSome = true ∧
    (checked WrongSort.module).isNone = true := by decide +kernel

theorem ordinary_boundary :
    (match ModuleSource.elaborateOperations [] IndexedTabulate.module with
      | .error .requiresIndexedAdmission => true | _ => false) = true := by decide +kernel

end Mettapedia.GSLT.LanguageDef.IndexedOperations.Tabulation
