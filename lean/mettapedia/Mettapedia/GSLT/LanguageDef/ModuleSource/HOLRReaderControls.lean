module

public import Mettapedia.GSLT.Corpus.HOLRStream
public import Mettapedia.OSLF.MeTTaIL.Engine

/-! # The assembled HOL byte reader and its declaration origins

The component readers elaborate at their own entries. Their combined
format uses the same instantiated prefix, schema and equality declarations
throughout the shared input. Re-instantiating a declaration over its own
result produces an origin collision.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.HOLRReaderControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Corpus


/-- Prefix, schema and equality are still independently usable from their
original public entry expressions, as are all four reading stages. -/
theorem standalone :
    HOLRPrefix.language.toOption.isSome = true ∧ HOLRSchema.language.toOption.isSome = true ∧
    HOLREquality.language.toOption.isSome = true ∧ HOLRHeader.language.toOption.isSome = true ∧
    HOLRRecords.language.toOption.isSome = true ∧ HOLRTrailer.language.toOption.isSome = true ∧
    HOLRFinal.language.toOption.isSome = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [holPrefix_loaded]; rfl
  all_goals decide +kernel

theorem data_inventory : (holRData.types.length,holRData.terms.length,holRData.rewrites.length) = (23,134,0) := by
  decide +kernel

theorem stream_inventory : (holRStream.types.length,holRStream.terms.length,holRStream.rewrites.length) = (23,158,255) := by
  decide +kernel

def commonLabels := ["HOLRPrefix","HOLRKernelId","HOLRSchema","BytesEqual","BytesEqualNext"]

/-- The declarations on the shared paths appear once each in the final format.
The combined reader retains reductions from all seven components. -/
theorem stream_declarations_and_reactions :
    commonLabels.all (fun label => (holRStream.terms.map GrammarRule.label).count label == 1) = true ∧
    ["PinnedPrefix","SchemaPart0","BytesEqualEmpty","Start","LoopEmpty","EndCountRead","StreamRead"].all
      (fun label => (holRStream.rewrites.map RewriteRule.name).count label == 1) = true := by decide +kernel

protected def declaredRuleNames (source : «Module») : List String := source.theories.flatMap fun t =>
  match t.body with
  | .extend _ blocks => blocks.flatMap fun block => match block with
    | .rewrites rows => rows.map RewriteRule.name
    | _ => []
  | _ => []
open Mettapedia.GSLT.LanguageDef.ModuleSource.HOLRReaderControls (declaredRuleNames)

/-- Every component's authored reductions occur in order, following the
full byte-record library. This compares the entire 255-name sequence. -/
theorem ordered_rewrites : holRStream.rewrites.map RewriteRule.name =
    byteRecords.rewrites.map RewriteRule.name ++
      [HOLRPrefix.module,HOLRSchema.module,HOLREquality.module,HOLRHeader.module,
        HOLRRecords.module,HOLRTrailer.module,HOLRFinal.module].flatMap declaredRuleNames := by decide +kernel

protected abbrev emptyBytes : Pattern := .apply "BNil" []
open Mettapedia.GSLT.LanguageDef.ModuleSource.HOLRReaderControls (emptyBytes)

/-- A request enters the public stream reader, and byte equality of two
empty sequences executes in the same loaded language. -/
theorem stream_steps :
    Mettapedia.OSLF.MeTTaIL.Engine.rewriteStepWithPremises holRStream (.apply "ReadHOLRStream" [emptyBytes]) =
      [.apply "ValidateHOLRPrefix" [.apply "ReadHOLRPrefix" [emptyBytes]]] ∧
    Mettapedia.OSLF.MeTTaIL.Engine.rewriteStepWithPremises holRStream (.apply "BytesEqual" [emptyBytes,emptyBytes]) =
      [.apply "Bit1" []] ∧
    Mettapedia.OSLF.MeTTaIL.Engine.rewriteStepWithPremises holRStream (.apply "ReadHOLRStream" []) = [] := by
  decide +kernel

/-- Both mutations preserve the original imports and the parameter
declaration of Format. Only its body changes. -/
protected def changeBody (body : Expr) : «Module» :=
  {HOLRStream.module with theories := HOLRStream.module.theories.map fun t =>
    if t.name = "Format" then {t with body} else t}
open Mettapedia.GSLT.LanguageDef.ModuleSource.HOLRReaderControls (changeBody)

protected def useData (part : Expr) := Expr.letIn "h" (.apply ["data","Data"] [.ref "r"]) part
open Mettapedia.GSLT.LanguageDef.ModuleSource.HOLRReaderControls (useData)

/-- Applying the original public Format to a value with structurally
matching constructors still requires its particular Signature instance. -/
def wrongInterface := changeBody (useData (.apply ["prefix","Format"] [.ref "h"]))

theorem nominal_refusal :
    (match elaborate HOLRStream.library wrongInterface with
    | .error (.notInstance targetTheory parameter expectedTheory) => (targetTheory,parameter,expectedTheory) == ("HOLRPrefix.Format","r","HOLRPrefix.Signature")
    | _ => false) = true := by decide +kernel

/-- Constructing the prefix declarations again on the same input produces
identical labels with two distinct instance origins. -/
def duplicatePrefix := changeBody (useData (.apply ["prefix","Signature"] [.ref "h"]))

theorem different_origins_refused :
    (match elaborate HOLRStream.library duplicatePrefix with
    | .error (.collision (some (first,second))) =>
      first.label == second.label && ["HOLRPrefix","HOLRKernelId"].contains first.label.2 &&
        first.origin.inst != second.origin.inst
    | _ => false) = true := by decide +kernel

end Mettapedia.GSLT.LanguageDef.ModuleSource.HOLRReaderControls
