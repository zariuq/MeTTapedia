module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveSource

public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveSource
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.KernelPrimitiveSource
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # The complete represented declarations on both sides of the primitive interface -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 32768
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Primitive
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.CoreReduction

protected def language (name : String) (row : Theory) := { LanguageDef.empty name with
  «types» := Blocks.typeRows row, terms := Blocks.constructors row, «rewrites» := Blocks.finalRules row }
open Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Primitive (language)
def primLanguage := language primName primRow
def kernelLanguage := language kernelName Certificate.row
def kernelRelations : List LogicRelationDecl := [⟨"identity",[.base "Name",.base "Tp",.base "Tm"]⟩]

private def normalize (l : LanguageDef) := CollectionLiteralKinds.rekindLanguage
  (explicitSubstLanguage (bindNamesLanguage (etaLongLanguage (canonicalGrammar l))))

private theorem flat_independent (n : Nat) :
    flatten kernelName (supplied n) = flatten kernelName (supplied 0) := by
  have binary (i : Nat) : binaryCollectionLabels (supplied i) = [] := by
    have h : (supplied i).binaryCollections = [] := rfl
    simp [binaryCollectionLabels,h]
  have lex (i : Nat) : (supplied i).lexical.isEmpty = true := rfl
  simp only [flatten,presentationGrammar,lex,ite_true,binary,raw_independent n]
  rfl

theorem prim_represented : represent primName required = primLanguage := by rfl
private theorem kernel_flat : flatten kernelName (supplied 0) = kernelLanguage := by rfl
private theorem kernel_canonical : normalize kernelLanguage = kernelLanguage := by rfl
theorem kernel_represented (n : Nat) : represent kernelName (supplied n) = kernelLanguage :=
  (congrArg normalize ((flat_independent n).trans kernel_flat)).trans kernel_canonical

theorem required_arity : BinderArity.first? (flattenRaw primName required) = none := by rfl
private theorem rawArity : BinderArity.first? (flattenRaw kernelName (supplied 0)) = none := by rfl
theorem supplied_arity (n : Nat) : BinderArity.first? (flattenRaw kernelName (supplied n)) = none := by
  rw [raw_independent,rawArity]

/-- The kernel can interleave its own declarations with the primitives.
Every original declaration, including each rewrite's premises and binding
specification, occurs in the original relative order. -/
theorem ordered_declarations :
    List.Sublist primLanguage.types kernelLanguage.types ∧
    List.Sublist primLanguage.terms kernelLanguage.terms ∧
    List.Sublist primLanguage.rewrites kernelLanguage.rewrites := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls.LeanExportToMegalodonView.Primitive

end
