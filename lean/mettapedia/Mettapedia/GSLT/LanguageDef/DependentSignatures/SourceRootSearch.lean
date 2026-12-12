module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.SuppliedSlots
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.SuppliedSlots
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.HostedAppend
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.HostedAppend
import all Mathlib.Data.Multiset.Defs
/-! # Running indexed addition and append directly from the source term

The observed input chooses the matching rule instances. Type and conversion
checking decide which proposals emit Transform rules before they execute.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.SourceRootSearch

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open Mettapedia.GSLT.Compilation.OSLFReferenceOnTheStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions

local instance : DecidableRel Programs.rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred Programs.rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (Programs.rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel Programs.rules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel Programs.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

open HostedAppend (start finish type eqs encoding)

open CorpusSteps.Append (inventory)

/-- Start with just the query term, context and expected type. Try all four
qualified module rules, recover their substitutions, and check proposals. -/
def pool (expected input : Tower.Tm 0) :=
  Matching.proposals Programs.decoder eqs inventory (Γ := .nil) expected Programs.choices 96 input

def targets (expected input : Tower.Tm 0) :=
  Hosting.frontier (Receipts.Move.endpoints Programs.decoder expected) (pool expected input) input

def emitFor (expected input : Tower.Tm 0) :=
  GroundProgram.emit encoding (Receipts.Move.endpoints Programs.decoder expected) (pool expected input)

theorem inventory_covered : inventory.all (fun s => Matching.covered s.left) = true := by decide +kernel

theorem append_from_source : targets type start = [finish] := by decide +kernel

/-- The same schema variable occurs in the left length and in the constructor
index. The two numerals here disagree. -/
def inconsistent : Tower.Tm 0 := Programs.append natTm (succApp zeroTm) zeroTm
  (vconsApp natTm (succApp zeroTm) zeroTm (vnilApp natTm)) (vnilApp natTm)

theorem inconsistent_rejected : targets type inconsistent = [] := by decide +kernel

theorem transform_from_source (builtins : Executable.Builtins) :
    Executable.successors builtins (emitFor type start) (encoding.store start) = [encoding.store finish] := by
  rw [emitFor,GroundProgram.same_successors,show Hosting.frontier _ (pool type start) start = [finish] from append_from_source]
  rfl


/-- Synthesis receives neither an assignment nor a displayed sort. -/
def inferred (source : Tower.Tm 0) :=
  InferredRootPrograms.infer Programs.decoder inventory (Γ := .nil) Programs.choices 96 source

def typedEndpoints (input : Tower.Tm 0) :=
  (inferred input).filterMap (InferredRootPrograms.endpoints Programs.decoder inventory)

theorem append_synthesizes :
    typedEndpoints start = [((type,start),(type,finish))] ∧ typedEndpoints inconsistent = [] := by decide +kernel

def emitInferred (input : Tower.Tm 0) :=
  InferredRootPrograms.emit Programs.decoder inventory encoding (inferred input)

theorem inferred_transform (B : Executable.Builtins) :
    let encoder := InferredRootPrograms.typedEncoding encoding
    let emitted := emitInferred start
    Executable.successors B emitted (encoder.store (type,start)) = [encoder.store (type,finish)] := by
  dsimp only
  rw [emitInferred,InferredRootPrograms.emit,GroundProgram.same_successors]
  have result : Hosting.frontier (InferredRootPrograms.endpoints Programs.decoder inventory)
      (inferred start) (type,start) = [(type,finish)] := by decide +kernel
  rw [result]
  rfl

/-- Matching discovers which of the four rows fires on both calls. The
second call takes the first returned term as its input. -/
theorem discovered_chain :
    (targets natTm HostedAppend.Addition.first).flatMap (targets natTm) = [HostedAppend.Addition.last] ∧
      targets natTm HostedAppend.Addition.last = [] := by decide +kernel

namespace OneSided

/-- A separate example schema, using the same dependent Nat presentation.
The variable on the right has declared sort Nat and no occurrence on the left. -/
def choose : Schema Tower.Head :=
  ⟨1,.snoc .nil natTm,zeroTm,.var 0,natTm,natTm⟩

def offeredTargets (offers : List (Tower.Tm 0)) : List (Tower.Tm 0) :=
  let proposals := SuppliedSlots.propose Programs.decoder [choose] (Γ := .nil) Programs.choices 96 zeroTm
    (fun _ _ => offers)
  (proposals.filterMap (InferredRootPrograms.endpoints Programs.decoder [choose])).map (fun edge => edge.2.2)

/-- Zero and its successor are admissible; the type Nat itself is not a
term of the requested sort. The caller may also supply no candidates. -/
theorem choices_checked :
    offeredTargets [zeroTm,natTm,succApp zeroTm] = [zeroTm,succApp zeroTm] ∧ offeredTargets [] = [] := by decide +kernel

end OneSided

end Mettapedia.GSLT.LanguageDef.DependentSignatures.SourceRootSearch
