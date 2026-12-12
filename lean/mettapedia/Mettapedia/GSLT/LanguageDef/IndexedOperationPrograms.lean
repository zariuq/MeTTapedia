module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.FairNativeProfiles
public meta import Mettapedia.GSLT.LanguageDef.DependentSignatures.FairNativeProfiles
public import Mettapedia.GSLT.LanguageDef.IndexedOperations
public meta import Mettapedia.GSLT.LanguageDef.IndexedOperations
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralFoldCases
public meta import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralFoldCases
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.HostedAppend
public meta import Mettapedia.GSLT.LanguageDef.DependentSignatures.HostedAppend
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-! # The three checked indexed backends under in-module interfaces

The original three module files do not declare an Operations block. Add
the public text of each interface to its exact family and rewrite source.
Linking verifies the resulting closed type against the known implementation
and retains the original backend's finite Transform program. Changing the
declared result or the raw rewrite inventory can disable that link.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
namespace Mettapedia.GSLT.LanguageDef.IndexedOperations.Corpus

open ModuleSource.Commands
open ContextualOperationDeclarations (Operation)
open IndexedInductive.OperationSource (DirectModule selectModule)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions
open DependentSignatures

variable {H : Type}

/-- The expected type and checked body of an interpreted library name.
Introducing a fresh transparent declaration lets the ordinary application
checker type its partial applications, including inside another signature. -/
structure DefinedName (R : Rules H) where
  symbolName : Lean.Name
  meaning : Implementation R
  fresh : R.constantType symbolName = none

def DefinedName.entries {H : Type} {R : Rules H} (a : DefinedName R) :
    List (DeclName × Declaration.Entry H) := [(a.symbolName,⟨a.meaning.type,some a.meaning.body⟩)]

abbrev DefinedName.signature {H : Type} {R : Rules H} (a : DefinedName R) := Declaration.Signature.ofList a.entries
abbrev DefinedName.rules {H : Type} {R : Rules H} (a : DefinedName R) := Declaration.extendRules R a.signature
abbrev DefinedName.decoder {H : Type} {R : Rules H} (a : DefinedName R)
    (D : StructuralConversionCode.RootDecoder R.computation) := DeclarationConversionCode.ofList R D a.entries

def DefinedName.choices {H : Type} {R : Rules H} [DecidableEq H] [DecidableRel R.headEq]
    (a : DefinedName R) (D : StructuralConversionCode.RootDecoder R.computation)
    (base : FormationSensitiveElaboration.Choices H D.Code) :
    FormationSensitiveElaboration.Choices H (a.decoder D).Code :=
  let step {n : Nat} (t : Tm H n) : Option ((a.decoder D).Code n) := match t with
    | .const x => if x = a.symbolName then some (.delta x) else none
    | _ => none
  { headType := base.headType, join := base.join, cumulative := base.cumulative
    normalize := fun fuel term => (StructuralConversionSearch.produce (a.decoder D).decode step fuel term).term
    conversion := fun fuel l r => StructuralConversionSearch.compare (a.decoder D) step (headEq := R.headEq) fuel l r }

def DefinedName.includeBody {H : Type} {R : Rules H} (a : DefinedName R) (p : Implementation R) : Implementation a.rules :=
  ⟨p.body,p.type,by
    simpa only [Ctx.mapHead_id,Tm.mapHead_id] using p.typed.mapHead (Declaration.includeMorphism R a.signature)⟩

#module_file "../../../../../metta/gslt/examples/IndexedOperationInterfaces.module"

def rowsFor (theoryName : String) : Option (List Operation) :=
  (ModuleSource.elaborateOperations [] {IndexedOperationInterfaces.module with entry := some ([theoryName],[])}).toOption

def execute (selected : Option FramedTransform.Machine) (input : NamesOnTheStep.Expr) : List NamesOnTheStep.Expr :=
  selected.elim [] (fun m => Executable.successors m.hooks m.rows input)

section Discovery
open StructuralTreeFolds (heads scalars wire)
variable {n : Nat} {R : Rules Tower.Head} (D : StructuralConversionCode.RootDecoder R.computation)
variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
variable [DecidableRel R.cumulative] [DecidableRel R.headEq]
variable (inventory : List (Schema Tower.Head)) (Γ : Tower.Ctx n)
variable (choices : FormationSensitiveElaboration.Choices Tower.Head D.Code) (fuel : Nat)

variable (atoms : ReceiptCodecs.Symbols Tower.Head D.Code)

/-- Recover a proposed certificate directly from the input. Also inspect a
finite prefix of all encoded certificates to cover non-principal displays
and substitutions that matching alone cannot reconstruct. -/
def proposals : StructuralOpenGuards.Supply D inventory Γ := fun index input =>
  StructuralConvertedPrograms.discover (R := R) heads scalars D inventory Γ choices fuel index input ++
    FairReceiptSearch.stages (ReceiptCodecs.instanceCodec D atoms inventory Γ) (fun _ => []) fuel

def discoverMachine : FramedTransform.Machine :=
  ⟨StructuralConvertedPrograms.emitted heads scalars inventory,
    StructuralConvertedPrograms.hooks (R := R) heads scalars D inventory Γ
      (proposals D inventory Γ choices fuel atoms)⟩

theorem discovery_ready : FramedTransform.Ready (discoverMachine D inventory Γ choices fuel atoms) := by
  intro r listed
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
  exact StructuralOpenGuards.ready i _ _

/-- All finite executions are sound. Every typed root instance fires at some
finite budget of this one computable provider. -/
theorem discover_iff (formed : FormationSensitive.ContextFormation R Γ) (a s t : Tower.Tm n) :
    InstanceAt R {r | r ∈ inventory} Γ a s t ↔ ∃ k,
      let m := discoverMachine D inventory Γ choices k atoms
      (wire n).store (a,t) ∈ Executable.successors m.hooks m.rows ((wire n).store (a,s)) := by
  constructor
  · intro step
    obtain ⟨c,ok⟩ := (Receipts.instance_iff D inventory formed a s t).mp step
    let codec := ReceiptCodecs.instanceCodec D atoms inventory Γ
    let k := FairReceiptSearch.ticket (Mettapedia.OSLF.Binding.WireCodec.Binary.encodeWith codec c)
    refine ⟨k,(StructuralConvertedPrograms.program_exact (R := R) heads scalars D inventory Γ _ a s _).mpr ?_⟩
    exact ⟨c.index,c,List.mem_append_right _ (FairReceiptSearch.published codec (fun _ => []) c),rfl,t,ok,rfl⟩
  · rintro ⟨k,step⟩
    apply (StructuralConvertedPrograms.source_iff (R := R) heads scalars D inventory Γ formed a s t).mpr
    exact ⟨_,step⟩

/-- A successful input-directed proposal fires at its own budget. Fair
enumeration also checks the remaining proposals at that budget. -/
theorem proposed_fires (a : Tower.Tm n) (i : Fin inventory.length) (σ : Sub Tower.Head inventory[i].arity n)
    (covered : Matching.covered inventory[i].left = true)
    (checked : (Hosting.propose D inventory (Γ := Γ) a choices fuel i σ).bind (fun c => c.endpoints D a) =
      some (Presentation.subst σ inventory[i].left,Presentation.subst σ inventory[i].right)) :
    let m := discoverMachine D inventory Γ choices fuel atoms
    (wire n).store (a,Presentation.subst σ inventory[i].right) ∈ Executable.successors m.hooks m.rows
      ((wire n).store (a,Presentation.subst σ inventory[i].left)) := by
  let quick := StructuralConvertedPrograms.discover (R := R) heads scalars D inventory Γ choices fuel
  obtain ⟨j,c,mem,index,t,ends,same⟩ :=
    (StructuralConvertedPrograms.program_exact (R := R) heads scalars D inventory Γ quick _ _ _).mp
      (StructuralConvertedPrograms.discovered_instance (R := R) heads scalars D inventory Γ choices fuel a i σ covered checked)
  exact (StructuralConvertedPrograms.program_exact (R := R) heads scalars D inventory Γ _ _ _ _).mpr
    ⟨j,c,List.mem_append_left _ mem,index,t,ends,same⟩

end Discovery

namespace Append
open NativeNaturalVectorFamilies
open DependentSignatures.Corpus.NatVec (globals qualify)
abbrev original := DependentSignatures.Corpus.NatVec.source
def core := (selectModule original).get (by decide +kernel)
def source := attach core ((rowsFor "NatVectors").get (by decide +kernel))
namespace Annotated
def module := source
end Annotated
#module_roundtrip Annotated

local instance : DecidableRel Programs.rules.headTyping := fun a b => inferInstanceAs (Decidable (Tower.rules.headTyping a b))
local instance : DecidablePred Programs.rules.isUniverse := fun a => inferInstanceAs (Decidable (Tower.rules.isUniverse a))
local instance : ∀ a b c, Decidable (Programs.rules.join a b c) := fun a b c => inferInstanceAs (Decidable (Tower.rules.join a b c))
local instance : DecidableRel Programs.rules.cumulative := fun a b => inferInstanceAs (Decidable (Tower.rules.cumulative a b))
local instance : DecidableRel Programs.rules.headEq := fun a b => inferInstanceAs (Decidable (Tower.rules.headEq a b))

def addAlias : DefinedName Programs.rules where
  symbolName := qualify "Add"
  meaning := ⟨.lam (.lam (Programs.add (.var 1) (.var 0))),.pi natTm (.pi natTm natTm),
    ConvertedConstructorPlaces.checks_sound (R := Programs.rules) Programs.decoder Programs.choices 192 (by decide +kernel)⟩
  fresh := by decide +kernel

/-- Add is itself an authored operation. Its name resolves through the
operation group when it occurs in the declared result type of Append. -/
def declaredGlobals : Globals Tower.Head
  | "Type" => some (sortTm elementLevel)
  | _ => none

abbrev externalRules := addAlias.rules
abbrev externalDecoder := addAlias.decoder Programs.decoder
abbrev externalChoices := addAlias.choices Programs.decoder Programs.choices
local instance : DecidableRel externalRules.headTyping := fun a b => inferInstanceAs (Decidable (Tower.rules.headTyping a b))
local instance : DecidablePred externalRules.isUniverse := fun a => inferInstanceAs (Decidable (Tower.rules.isUniverse a))
local instance : ∀ a b c, Decidable (externalRules.join a b c) := fun a b c => inferInstanceAs (Decidable (Tower.rules.join a b c))
local instance : DecidableRel externalRules.cumulative := fun a b => inferInstanceAs (Decidable (Tower.rules.cumulative a b))
local instance : DecidableRel externalRules.headEq := fun a b => inferInstanceAs (Decidable (Tower.rules.headEq a b))
def implementation : Implementation Programs.rules :=
  ⟨Programs.appendTerm,Programs.appendType,
    IndexedInductive.AppendSource.append_typed _ IndexedInductive.AppendSource.append_matches_reference⟩

def checked := IndexedOperations.admit (R := externalRules) externalDecoder externalChoices 192 declaredGlobals (fun _ _ => none) qualify

def authorize (m : ModuleSource.Module) := (checked m).bind (link (R := externalRules)
  externalDecoder externalChoices 192 core "Append" (addAlias.includeBody implementation))

theorem licensed : (authorize source).isSome = true := by decide +kernel

theorem addition_licensed : ((checked source).bind
    (link (R := externalRules) externalDecoder externalChoices 192 core "Add" (addAlias.includeBody addAlias.meaning))).isSome = true := by
  decide +kernel

theorem append_interface :
    (select source).map (fun d => d.operations.map Operation.declaration) =
      some [⟨"Add",[⟨"n",.name "Nat"⟩,⟨"m",.name "Nat"⟩],.name "Nat"⟩,DependentSignatures.Corpus.NatVec.append] := by
  decide +kernel

theorem absent : (checked original).isSome = true ∧ (authorize original).isNone = true := by decide +kernel

def wrong := attach core ((rowsFor "WrongVectors").get (by decide +kernel))

theorem wrong_result : (checked wrong).isSome = true ∧ (authorize wrong).isNone = true := by decide +kernel

open StructuralTreeFolds (heads scalars wire)
abbrev rows := CorpusSteps.Append.inventory
abbrev context : Tower.Ctx 0 := .nil

def certificate : Receipts.Instance Programs.decoder rows context :=
  (Hosting.propose (R := Programs.rules) Programs.decoder rows (Γ := context) HostedAppend.type Programs.choices 96
    ⟨3,by decide⟩ HostedAppend.assignment).get (by decide +kernel)

theorem endpoints : certificate.endpoints (R := Programs.rules) Programs.decoder HostedAppend.type =
    some (HostedAppend.start,HostedAppend.finish) := by decide +kernel

abbrev supply : StructuralOpenGuards.Supply Programs.decoder rows context := fun _ _ => [certificate]

def atContext {n : Nat} (Γ : Tower.Ctx n) (fuel : Nat) : FramedTransform.Machine :=
  discoverMachine (R := Programs.rules) Programs.decoder rows Γ Programs.choices fuel FairNativeProfiles.natVec

theorem open_add :
    let machine := atContext (.snoc (.nil : Tower.Ctx 0) natTm) 96
    (wire 1).store (natTm,(.var 0 : Tower.Tm 1)) ∈ Executable.successors machine.hooks machine.rows
      ((wire 1).store (natTm,Programs.add zeroTm (.var 0))) := by
  let i : Fin rows.length := ⟨0,by decide +kernel⟩
  let σ : Sub Tower.Head rows[i].arity 1 := fun _ => .var 0
  exact proposed_fires (R := Programs.rules) Programs.decoder rows (.snoc .nil natTm) Programs.choices 96
    FairNativeProfiles.natVec natTm i σ (by decide +kernel) (by decide +kernel)

theorem atContext_ready {n : Nat} (Γ : Tower.Ctx n) (k : Nat) : FramedTransform.Ready (atContext Γ k) :=
  discovery_ready (R := Programs.rules) Programs.decoder rows Γ Programs.choices k FairNativeProfiles.natVec

theorem atContext_iff {n : Nat} (Γ : Tower.Ctx n) (formed : FormationSensitive.ContextFormation Programs.rules Γ)
    (a x y : Tower.Tm n) : InstanceAt Programs.rules {row | row ∈ rows} Γ a x y ↔
      ∃ k, let m := atContext Γ k
           (wire n).store (a,y) ∈ Executable.successors m.hooks m.rows ((wire n).store (a,x)) :=
  discover_iff (R := Programs.rules) Programs.decoder rows Γ Programs.choices FairNativeProfiles.natVec formed a x y

def artifact : FramedTransform.Machine :=
  ⟨StructuralConvertedPrograms.emitted heads scalars rows,
    StructuralConvertedPrograms.hooks (R := Programs.rules) heads scalars Programs.decoder rows context supply⟩
def installed (m : ModuleSource.Module) := if (authorize m).isSome then some artifact else none
def run (m : ModuleSource.Module) := execute (installed m)

theorem executes : (wire 0).store (HostedAppend.type,HostedAppend.finish) ∈
    run source ((wire 0).store (HostedAppend.type,HostedAppend.start)) := by
  simp only [run,execute,installed,licensed,ite_true,Option.elim_some,artifact]
  apply (StructuralConvertedPrograms.program_exact (R := Programs.rules) heads scalars Programs.decoder rows context supply _ _ _).mpr
  exact ⟨certificate.index,certificate,.head _,rfl,_,endpoints,rfl⟩

theorem changed_rewrite_refused :
    (authorize (attach {core with rules := core.rules.reverse} ((rowsFor "NatVectors").get (by decide +kernel)))).isNone = true := by
  decide +kernel

/-- The selected source installs fixed schemas. Replacing the demo's finite
evidence provider gives the exact root-instance characterization at every
formed context and every convertible caller display. -/
theorem all_root_instances {m : ModuleSource.Module} (accepted : (authorize m).isSome = true) {n : Nat}
    (Γ : Tower.Ctx n) (formed : FormationSensitive.ContextFormation Programs.rules Γ) (a x y : Tower.Tm n) :
    InstanceAt Programs.rules {r | r ∈ rows} Γ a x y ↔
      ∃ offers : StructuralOpenGuards.Supply Programs.decoder rows Γ,
        (wire n).store (a,y) ∈ Executable.successors
          (StructuralConvertedPrograms.hooks (R := Programs.rules) heads scalars Programs.decoder rows Γ offers)
          ((installed m).elim [] FramedTransform.Machine.rows) ((wire n).store (a,x)) := by
  simp only [installed,accepted,ite_true,Option.elim_some,artifact]
  exact StructuralConvertedPrograms.source_iff (R := Programs.rules) heads scalars Programs.decoder rows Γ formed a x y

end Append

namespace SearchTree
open PositiveInductiveSearchTreeElaboration PositiveInductiveSearchTreeGuest
open DependentSignatures.Corpus.SearchTree (globals qualify)
abbrev original := DependentSignatures.Corpus.SearchTree.source
def core := (selectModule original).get (by decide +kernel)
def source := attach core ((rowsFor "SearchTrees").get (by decide +kernel))
namespace Annotated
def module := source
end Annotated
#module_roundtrip Annotated

attribute [local instance]
  StructuralFoldCases.SearchTree.instDecidableRelHeadHeadTypingInventoryRules
  StructuralFoldCases.SearchTree.instDecidablePredHeadIsUniverseInventoryRules
  StructuralFoldCases.SearchTree.instDecidableJoinHeadInventoryRules
  StructuralFoldCases.SearchTree.instDecidableRelHeadCumulativeInventoryRules
  StructuralFoldCases.SearchTree.instDecidableRelHeadHeadEqInventoryRules

def implementation : Implementation inventoryRules :=
  ⟨_,foldType,source_typed _ function_emitted⟩

def authorize (m : ModuleSource.Module) := admitImplementation (R := inventoryRules) inventoryDecoder inventoryChoices 192
  globals (fun _ _ => none) qualify m core "Fold" implementation

theorem fold_interface : (select source).map (fun s => s.operations.map Operation.declaration) =
    some [DependentSignatures.Corpus.SearchTree.fold] := by decide +kernel

theorem licensed : (authorize source).isSome = true := by decide +kernel

open StructuralFoldCases.SearchTree (rows probes offer)
open StructuralTreeFolds (heads scalars wire)

def atContext {n : Nat} (Γ : Tower.Ctx n) (fuel : Nat) : FramedTransform.Machine :=
  discoverMachine (R := inventoryRules) inventoryDecoder rows Γ inventoryChoices fuel FairNativeProfiles.searchTree

theorem atContext_ready {n : Nat} (Γ : Tower.Ctx n) (k : Nat) : FramedTransform.Ready (atContext Γ k) :=
  discovery_ready (R := inventoryRules) inventoryDecoder rows Γ inventoryChoices k FairNativeProfiles.searchTree

theorem atContext_iff {n : Nat} (Γ : Tower.Ctx n) (formed : FormationSensitive.ContextFormation inventoryRules Γ)
    (a x y : Tower.Tm n) : InstanceAt inventoryRules {row | row ∈ StructuralFoldCases.SearchTree.rows} Γ a x y ↔
      ∃ k, let m := atContext Γ k
           (wire n).store (a,y) ∈ Executable.successors m.hooks m.rows ((wire n).store (a,x)) :=
  discover_iff (R := inventoryRules) inventoryDecoder rows Γ inventoryChoices FairNativeProfiles.searchTree formed a x y

def artifact : FramedTransform.Machine :=
  ⟨StructuralConvertedPrograms.emitted heads scalars rows,
    StructuralConvertedPrograms.hooks (R := inventoryRules) heads scalars inventoryDecoder rows StructuralFoldCases.SearchTree.context
      (StructuralFoldCases.supply inventoryDecoder StructuralFoldCases.SearchTree.context rows offer probes)⟩
def installed (m : ModuleSource.Module) := if (authorize m).isSome then some artifact else none
def run (m : ModuleSource.Module) := execute (installed m)

theorem executes (q : StructuralFoldCases.Probe rows 5) (included : q ∈ probes) :
    (wire 5).store (q.display,q.target) ∈ run source ((wire 5).store (q.display,q.source)) := by
  simp only [run,execute,installed,licensed,ite_true,Option.elim_some,artifact]
  exact (StructuralFoldCases.SearchTree.source_and_transform q included).2

/-- The selected source installs fixed schemas. Replacing the demo's finite
evidence provider gives the exact root-instance characterization at every
formed context and every convertible caller display. -/
theorem all_root_instances {m : ModuleSource.Module} (accepted : (authorize m).isSome = true) {n : Nat}
    (Γ : Tower.Ctx n) (formed : FormationSensitive.ContextFormation inventoryRules Γ) (a x y : Tower.Tm n) :
    InstanceAt inventoryRules {r | r ∈ StructuralFoldCases.SearchTree.rows} Γ a x y ↔
      ∃ offers : StructuralOpenGuards.Supply inventoryDecoder rows Γ,
        (wire n).store (a,y) ∈ Executable.successors
          (StructuralConvertedPrograms.hooks (R := inventoryRules) heads scalars inventoryDecoder rows Γ offers)
          ((installed m).elim [] FramedTransform.Machine.rows) ((wire n).store (a,x)) := by
  simp only [installed,accepted,ite_true,Option.elim_some,artifact]
  exact StructuralConvertedPrograms.source_iff (R := inventoryRules) heads scalars inventoryDecoder rows Γ formed a x y

end SearchTree

namespace VectorTree
open PositiveInductiveVectorTreeGuest ResultFold
open DependentSignatures.Corpus.VectorTree (globals qualify)
abbrev original := DependentSignatures.Corpus.VectorTree.source
def core := (selectModule original).get (by decide +kernel)
def source := attach core ((rowsFor "VectorTrees").get (by decide +kernel))
namespace Annotated
def module := source
end Annotated
#module_roundtrip Annotated

attribute [local instance]
  StructuralFoldCases.VectorTree.instDecidableRelHeadHeadTypingCheckingRules
  StructuralFoldCases.VectorTree.instDecidablePredHeadIsUniverseCheckingRules
  StructuralFoldCases.VectorTree.instDecidableJoinHeadCheckingRules
  StructuralFoldCases.VectorTree.instDecidableRelHeadCumulativeCheckingRules
  StructuralFoldCases.VectorTree.instDecidableRelHeadHeadEqCheckingRules

def vectorAlias : DefinedName checkingRules where
  symbolName := `IndexedOperations.VectorByLength
  meaning := ⟨.lam (.lam (NativeNaturalVectorFamilies.vecApp (.var 0) (.var 1))),
    .pi NativeNaturalVectorFamilies.natTm (.pi (sortTm level) (sortTm level)),
    ConvertedConstructorPlaces.checks_sound (R := checkingRules) checkingDecoder declarationChoices 192 (by decide +kernel)⟩
  fresh := by decide +kernel

def declaredGlobals (spelling : String) : Option (Tower.Tm 0) :=
  if spelling = "Vector" then some (.const vectorAlias.symbolName) else globals spelling

abbrev externalRules := vectorAlias.rules
abbrev externalDecoder := vectorAlias.decoder checkingDecoder
abbrev externalChoices := vectorAlias.choices checkingDecoder declarationChoices
section OperationChecking
local instance : DecidableRel externalRules.headTyping := fun a b => inferInstanceAs (Decidable (Tower.rules.headTyping a b))
local instance : DecidablePred externalRules.isUniverse := fun a => inferInstanceAs (Decidable (Tower.rules.isUniverse a))
local instance : ∀ a b c, Decidable (externalRules.join a b c) := fun a b c => inferInstanceAs (Decidable (Tower.rules.join a b c))
local instance : DecidableRel externalRules.cumulative := fun a b => inferInstanceAs (Decidable (Tower.rules.cumulative a b))
local instance : DecidableRel externalRules.headEq := fun a b => inferInstanceAs (Decidable (Tower.rules.headEq a b))
def implementation : Implementation checkingRules := ⟨foldTerm,foldType,ResultFold.fold_typed⟩

def authorize (m : ModuleSource.Module) := admitImplementation (R := externalRules) externalDecoder externalChoices 256
  declaredGlobals (fun _ _ => none) qualify m core "Fold" (vectorAlias.includeBody implementation)

theorem fold_interface : (select source).map (fun s => s.operations.map Operation.declaration) =
    some [DependentSignatures.Corpus.VectorTree.fold] := by decide +kernel

theorem licensed : (authorize source).isSome = true := by decide +kernel

end OperationChecking

open StructuralFoldCases.VectorTree (rows probes offer)
open StructuralTreeFolds (heads scalars wire)

def atContext {n : Nat} (Γ : Tower.Ctx n) (fuel : Nat) : FramedTransform.Machine :=
  discoverMachine (R := checkingRules) checkingDecoder rows Γ declarationChoices fuel FairNativeProfiles.vectorTree

theorem atContext_ready {n : Nat} (Γ : Tower.Ctx n) (k : Nat) : FramedTransform.Ready (atContext Γ k) :=
  discovery_ready (R := checkingRules) checkingDecoder rows Γ declarationChoices k FairNativeProfiles.vectorTree

theorem atContext_iff {n : Nat} (Γ : Tower.Ctx n) (formed : FormationSensitive.ContextFormation checkingRules Γ)
    (a x y : Tower.Tm n) : InstanceAt checkingRules {row | row ∈ StructuralFoldCases.VectorTree.rows} Γ a x y ↔
      ∃ k, let m := atContext Γ k
           (wire n).store (a,y) ∈ Executable.successors m.hooks m.rows ((wire n).store (a,x)) :=
  discover_iff (R := checkingRules) checkingDecoder rows Γ declarationChoices FairNativeProfiles.vectorTree formed a x y

def artifact : FramedTransform.Machine :=
  ⟨StructuralConvertedPrograms.emitted heads scalars rows,
    StructuralConvertedPrograms.hooks (R := checkingRules) heads scalars checkingDecoder rows StructuralFoldCases.VectorTree.context
      (StructuralFoldCases.supply checkingDecoder StructuralFoldCases.VectorTree.context rows offer probes)⟩
def installed (m : ModuleSource.Module) := if (authorize m).isSome then some artifact else none
def run (m : ModuleSource.Module) := execute (installed m)

theorem executes (q : StructuralFoldCases.Probe rows 4) (included : q ∈ probes) :
    (wire 4).store (q.display,q.target) ∈ run source ((wire 4).store (q.display,q.source)) := by
  simp only [run,execute,installed,licensed,ite_true,Option.elim_some,artifact]
  exact (StructuralFoldCases.VectorTree.source_and_transform q included).2

/-- The selected source installs fixed schemas. Replacing the demo's finite
evidence provider gives the exact root-instance characterization at every
formed context and every convertible caller display. -/
theorem all_root_instances {m : ModuleSource.Module} (accepted : (authorize m).isSome = true) {n : Nat}
    (Γ : Tower.Ctx n) (formed : FormationSensitive.ContextFormation checkingRules Γ) (a x y : Tower.Tm n) :
    InstanceAt checkingRules {r | r ∈ StructuralFoldCases.VectorTree.rows} Γ a x y ↔
      ∃ offers : StructuralOpenGuards.Supply checkingDecoder rows Γ,
        (wire n).store (a,y) ∈ Executable.successors
          (StructuralConvertedPrograms.hooks (R := checkingRules) heads scalars checkingDecoder rows Γ offers)
          ((installed m).elim [] FramedTransform.Machine.rows) ((wire n).store (a,x)) := by
  simp only [installed,accepted,ite_true,Option.elim_some,artifact]
  exact StructuralConvertedPrograms.source_iff (R := checkingRules) heads scalars checkingDecoder rows Γ formed a x y

end VectorTree

inductive Backend where
  | append | searchTree | vectorTree
  deriving DecidableEq, Repr

def Backend.atContext {n : Nat} (b : Backend) (Γ : Tower.Ctx n) (fuel : Nat) : FramedTransform.Machine :=
  match b with
  | .append => Append.atContext Γ fuel
  | .searchTree => SearchTree.atContext Γ fuel
  | .vectorTree => VectorTree.atContext Γ fuel

def Backend.core : Backend → DirectModule
  | .append => Append.core
  | .searchTree => SearchTree.core
  | .vectorTree => VectorTree.core

def Backend.annotated : Backend → ModuleSource.Module
  | .append => Append.source
  | .searchTree => SearchTree.source
  | .vectorTree => VectorTree.source

def Backend.accepts (b : Backend) (m : ModuleSource.Module) : Bool :=
  match b with
  | .append => (Append.authorize m).isSome
  | .searchTree => (SearchTree.authorize m).isSome
  | .vectorTree => (VectorTree.authorize m).isSome

def Backend.theory : Backend → Rules Tower.Head
  | .append => NativeNaturalVectorFamilies.Programs.rules
  | .searchTree => PositiveInductiveSearchTreeGuest.inventoryRules
  | .vectorTree => PositiveInductiveVectorTreeGuest.ResultFold.checkingRules

def Backend.inventory : Backend → List (Schema Tower.Head)
  | .append => Append.rows
  | .searchTree => StructuralFoldCases.SearchTree.rows
  | .vectorTree => StructuralFoldCases.VectorTree.rows

theorem Backend.atContext_iff (b : Backend) {n : Nat} (Γ : Tower.Ctx n)
    (formed : FormationSensitive.ContextFormation b.theory Γ) (a x y : Tower.Tm n) :
    InstanceAt b.theory {row | row ∈ b.inventory} Γ a x y ↔ ∃ k,
      let m := b.atContext Γ k
      (StructuralTreeFolds.wire n).store (a,y) ∈ Executable.successors m.hooks m.rows
        ((StructuralTreeFolds.wire n).store (a,x)) := by
  cases b with
  | append => exact Append.atContext_iff Γ formed a x y
  | searchTree => exact SearchTree.atContext_iff Γ formed a x y
  | vectorTree => exact VectorTree.atContext_iff Γ formed a x y

/-- The selected schemas realize each typed root instance by a physical
Transform firing on singleton stores at some finite search budget. -/
theorem Backend.fires_iff (b : Backend) {n : Nat} (Γ : Tower.Ctx n)
    (formed : FormationSensitive.ContextFormation b.theory Γ) (a x y : Tower.Tm n) :
    InstanceAt b.theory {row | row ∈ b.inventory} Γ a x y ↔ ∃ k,
      FramedTransform.Fires (b.atContext Γ k) ((StructuralTreeFolds.wire n).store (a,x))
        ((StructuralTreeFolds.wire n).store (a,y)) := by
  apply (b.atContext_iff Γ formed a x y).trans
  apply exists_congr
  intro k
  apply FramedTransform.executable_iff
  cases b with
  | append => exact Append.atContext_ready Γ k
  | searchTree => exact SearchTree.atContext_ready Γ k
  | vectorTree => exact VectorTree.atContext_ready Γ k

/-- Identify a registered source by its full direct presentation. -/
def identify (core : DirectModule) : Option Backend :=
  if core = Append.core then some .append
  else if core = SearchTree.core then some .searchTree
  else if core = VectorTree.core then some .vectorTree
  else none

theorem identified {c : DirectModule} {b : Backend} (found : identify c = some b) : c = b.core := by
  unfold identify at found
  repeat' split at found
  all_goals first | contradiction | (cases found; assumption)

/-- The three previously checked source inventories form this executable
catalogue. A changed presentation, missing declaration, or failed type
comparison has no installed program. Generic signature checking is provided
by IndexedOperations.admit independently of catalogue membership. -/
def registered (source : ModuleSource.Module) : Option Backend := do
  let d ← select source
  let backend ← identify d.core
  if backend.accepts source then some backend else none

theorem registered_append : registered Append.source = some .append := by
  have parsed : select Append.source = some ⟨Append.core,((rowsFor "NatVectors").get (by decide +kernel))⟩ := select_attach _ _
  simp [registered,parsed,identify,Backend.accepts,Append.licensed]

theorem registered_search : registered SearchTree.source = some .searchTree := by
  have parsed : select SearchTree.source = some ⟨SearchTree.core,((rowsFor "SearchTrees").get (by decide +kernel))⟩ := select_attach _ _
  have ne : SearchTree.core ≠ Append.core := by decide +kernel
  simp [registered,parsed,identify,Backend.accepts,ne,SearchTree.licensed]

theorem registered_vector : registered VectorTree.source = some .vectorTree := by
  have parsed : select VectorTree.source = some ⟨VectorTree.core,((rowsFor "VectorTrees").get (by decide +kernel))⟩ := select_attach _ _
  have na : VectorTree.core ≠ Append.core := by decide +kernel
  have ns : VectorTree.core ≠ SearchTree.core := by decide +kernel
  simp [registered,parsed,identify,Backend.accepts,na,ns,VectorTree.licensed]

theorem unrecognized {m : ModuleSource.Module} {s : Source} (found : select m = some s)
    (otherA : s.core ≠ Append.core) (otherS : s.core ≠ SearchTree.core) (otherV : s.core ≠ VectorTree.core) :
    registered m = none := by simp [registered,found,identify,otherA,otherS,otherV]

/-- The declarations here are well-formed, but the stated Append result
omits the second input length. The registered implementation therefore
cannot be installed at that interface by this checker. -/
theorem wrong_registration : registered Append.wrong = none := by
  have parsed : select Append.wrong = some ⟨Append.core,((rowsFor "WrongVectors").get (by decide +kernel))⟩ := select_attach _ _
  have absent := Option.isNone_iff_eq_none.mp Append.wrong_result.2
  simp [registered,parsed,identify,Backend.accepts,absent]

end Mettapedia.GSLT.LanguageDef.IndexedOperations.Corpus
